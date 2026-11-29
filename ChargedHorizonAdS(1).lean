import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Charged area–angular momentum–cosmological constant inequality

Kernel-checkable analytic/algebraic core of the accompanying proof of the
negative-cosmological-constant case of Gabach Clément–Reiris–Simon (6.1).
The geometric MOTS stability reduction and identification of Kerr–Newman–AdS
data are supplied in the mathematical manuscript, not postulated as axioms.
-/

open MeasureTheory Set
open scoped Interval

namespace ChargedHorizonAdS

noncomputable section

def I (f : ℝ → ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, f x

def magnetic (t x u v du dv : ℝ) : ℝ :=
  (1 + t^2*x^2)*(du^2+dv^2) + 2*t*(u*dv-v*du)

/-- The determinant/rotation identity that removes electromagnetic angular momentum. -/
theorem magnetic_identity (t x u v du dv : ℝ) :
    (du-t*x*dv-t*v)^2 + (dv+t*x*du+t*u)^2 =
      magnetic t x u v du dv + t^2*(u^2+v^2+2*x*(u*du+v*dv)) := by
  unfold magnetic
  ring

/-- The other square is the exact uncharged angular calibration. -/
theorem angular_square (t x f w : ℝ) (hf : 0 < f) :
    2*t*w ≤ (1+t^2*x^2)*w^2/f + t^2*f/(1+t^2*x^2) := by
  have hB : 0 < 1+t^2*x^2 := by positivity
  have heq : (1+t^2*x^2)*w^2/f + t^2*f/(1+t^2*x^2) - 2*t*w =
      ((1+t^2*x^2)*w-t*f)^2 / ((1+t^2*x^2)*f) := by
    field_simp
    <;> ring
  apply sub_nonneg.mp
  rw [heq]
  exact div_nonneg (sq_nonneg _) (mul_nonneg hB.le hf.le)

/-- Elementary endpoint energy bound, in integral form. -/
theorem mean_square (g : ℝ → ℝ) (a : ℝ) (hg : Continuous g)
    (hmean : I g = 2*a) : 2*a^2 ≤ I (fun x => (g x)^2) := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hng : 0 ≤ I (fun x => (g x-a)^2) :=
    intervalIntegral.integral_nonneg_of_forall hab (fun x => sq_nonneg (g x-a))
  have hgs : Continuous (fun x => (g x)^2) := by fun_prop
  have hga : Continuous (fun x => (2*a)*g x) := by fun_prop
  have hsub : Continuous (fun x => (g x)^2-(2*a)*g x) := by fun_prop
  have hconst : IntervalIntegrable (fun _ : ℝ => a^2) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hformula : I (fun x => (g x-a)^2) = I (fun x => (g x)^2)-2*a*I g+2*a^2 := by
    unfold I
    have hfun : (fun x => (g x-a)^2) = (fun x => (g x)^2-(2*a)*g x+a^2) := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_add (hsub.intervalIntegrable _ _) hconst,
      intervalIntegral.integral_sub (hgs.intervalIntegrable _ _) (hga.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hformula, hmean] at hng
  linarith

/-- Full electromagnetic estimate, proved for smooth real components with
    prescribed opposite endpoint values.  No sign restriction on t. -/
theorem magnetic_endpoint_bound (t qe qb : ℝ) (u v du dv : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x) (hv : ∀ x, HasDerivAt v (dv x) x)
    (hdu : Continuous du) (hdv : Continuous dv)
    (huL : u (-1) = -qe) (huR : u 1 = qe)
    (hvL : v (-1) = -qb) (hvR : v 1 = qb) :
    2*(1-t^2)*(qe^2+qb^2) ≤ I (fun x => magnetic t x (u x) (v x) (du x) (dv x)) := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  let d1 : ℝ → ℝ := fun x => du x-t*x*dv x-t*v x
  let d2 : ℝ → ℝ := fun x => dv x+t*x*du x+t*u x
  let d3 : ℝ → ℝ := fun x => (u x)^2+(v x)^2+2*x*(u x*du x+v x*dv x)
  have hc1 : Continuous d1 := by dsimp [d1]; fun_prop
  have hc2 : Continuous d2 := by dsimp [d2]; fun_prop
  have hc3 : Continuous d3 := by dsimp [d3]; fun_prop
  have hD1 (x : ℝ) : HasDerivAt (fun y => u y-t*y*v y) (d1 x) x := by
    convert (hu x).sub (((hasDerivAt_const x t).mul (hasDerivAt_id x)).mul (hv x)) using 1 <;>
      simp [d1] <;> ring
  have hD2 (x : ℝ) : HasDerivAt (fun y => v y+t*y*u y) (d2 x) x := by
    convert (hv x).add (((hasDerivAt_const x t).mul (hasDerivAt_id x)).mul (hu x)) using 1 <;>
      simp [d2] <;> ring
  have hD3 (x : ℝ) : HasDerivAt (fun y => y*((u y)^2+(v y)^2)) (d3 x) x := by
    convert (hasDerivAt_id x).mul (((hu x).pow 2).add ((hv x).pow 2)) using 1 <;>
      simp [d3] <;> ring
  have hI1 : I d1 = 2*qe := by
    unfold I
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD1 x) (hc1.intervalIntegrable _ _)]
    rw [huL, huR, hvL, hvR]
    ring
  have hI2 : I d2 = 2*qb := by
    unfold I
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD2 x) (hc2.intervalIntegrable _ _)]
    rw [huL, huR, hvL, hvR]
    ring
  have hI3 : I d3 = 2*(qe^2+qb^2) := by
    unfold I
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD3 x) (hc3.intervalIntegrable _ _)]
    rw [huL, huR, hvL, hvR]
    ring
  have h1 := mean_square d1 qe hc1 hI1
  have h2 := mean_square d2 qb hc2 hI2
  have hcM : Continuous (fun x => magnetic t x (u x) (v x) (du x) (dv x)) := by
    unfold magnetic; fun_prop
  have hc1s : Continuous (fun x => (d1 x)^2) := by fun_prop
  have hc2s : Continuous (fun x => (d2 x)^2) := by fun_prop
  have hc3s : Continuous (fun x => t^2*d3 x) := by fun_prop
  have hidentity : I (fun x => (d1 x)^2)+I (fun x => (d2 x)^2) =
      I (fun x => magnetic t x (u x) (v x) (du x) (dv x)) + t^2*I d3 := by
    unfold I
    rw [← intervalIntegral.integral_add (hc1s.intervalIntegrable _ _) (hc2s.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcM.intervalIntegrable _ _) (hc3s.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    exact magnetic_identity t x (u x) (v x) (du x) (dv x)
  rw [hI3] at hidentity
  nlinarith

/-- Exact metric-independent stability budget after integration by parts. -/
theorem budget_identity (lam t : ℝ) :
    2*(1+t^2)-lam*(2+2*t^2/3) = 2*((1-lam)+t^2*(1-lam/3)) := by ring

/-- Combine the angular and electromagnetic estimates.  J is normalized
    as 2*J_phys/R²; Q2 is Q_phys²/R². -/
theorem combine_budgets (p q Q2 j t W C E G : ℝ)
    (hcharge : 2*(1-t^2)*Q2 ≤ E+2*t*C)
    (hgrav : 2*t*W ≤ G)
    (hbudget : G+E ≤ 2*(p+t^2*q))
    (hj : 2*j = W-C) :
    2*t*j ≤ (p-Q2)+t^2*(q+Q2) := by
  nlinarith [congrArg (fun z : ℝ => t*z) hj]

/-- Optimization over every signed calibration parameter, with no
    division by the charge deficit and no exceptional extremal endpoint. -/
theorem optimize (p q Q2 j : ℝ) (hq : 0 < q+Q2)
    (hfamily : ∀ t : ℝ, 2*t*j ≤ (p-Q2)+t^2*(q+Q2)) :
    j^2 ≤ (p-Q2)*(q+Q2) := by
  have h := hfamily (j/(q+Q2))
  have hh : (j/(q+Q2))*(q+Q2) = j := by field_simp
  have he : (j/(q+Q2))^2*(q+Q2) = (j/(q+Q2))*j := by
    rw [pow_two, mul_assoc, hh]
  rw [he] at h
  have hh' : j/(q+Q2)*j ≤ p-Q2 := by linarith
  have hm := mul_le_mul_of_nonneg_right hh' hq.le
  calc
    j^2 = (j/(q+Q2)*j)*(q+Q2) := by rw [mul_comm (j/(q+Q2)) j, mul_assoc, hh]; ring
    _ ≤ (p-Q2)*(q+Q2) := hm

/-- Full normalized conjectured inequality, from the proved calibration family. -/
theorem charged_AdS_bound (lam Q2 j : ℝ) (hl : lam ≤ 0) (hQ : 0 ≤ Q2)
    (hfamily : ∀ t : ℝ, 2*t*j ≤ (1-lam-Q2)+t^2*(1-lam/3+Q2)) :
    j^2+Q2^2 ≤ (1-lam)*(1-lam/3)-2*lam*Q2/3 := by
  have hpos : 0 < 1-lam/3+Q2 := by linarith
  have h := optimize (1-lam) (1-lam/3) Q2 j hpos hfamily
  nlinarith

def gravity (t x f w : ℝ) : ℝ :=
  (1+t^2*x^2)*w^2/f + t^2*f/(1+t^2*x^2)

def emEnergy (t x du dv : ℝ) : ℝ := (1+t^2*x^2)*(du^2+dv^2)

/-- Main profile-level theorem: actual interval integrals, not merely an
    assumption of the desired one-parameter scalar inequality. The one
    geometric input is the integrated stability budget in the manuscript. -/
theorem horizon_profile_bound (lam qe qb j : ℝ) (hl : lam ≤ 0)
    (f w u v du dv : ℝ → ℝ) (hw : Continuous w)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < f x)
    (hu : ∀ x, HasDerivAt u (du x) x) (hv : ∀ x, HasDerivAt v (dv x) x)
    (hdu : Continuous du) (hdv : Continuous dv)
    (huL : u (-1) = -qe) (huR : u 1 = qe)
    (hvL : v (-1) = -qb) (hvR : v 1 = qb)
    (hG : ∀ t : ℝ, IntervalIntegrable (fun x => gravity t x (f x) (w x)) volume (-1) 1)
    (hbudget : ∀ t : ℝ,
      I (fun x => gravity t x (f x) (w x)) + I (fun x => emEnergy t x (du x) (dv x)) ≤
        2*((1-lam)+t^2*(1-lam/3)))
    (hj : 2*j = I w - I (fun x => u x*dv x-v x*du x)) :
    j^2+(qe^2+qb^2)^2 ≤ (1-lam)*(1-lam/3)-2*lam*(qe^2+qb^2)/3 := by
  apply charged_AdS_bound lam (qe^2+qb^2) j hl (by positivity)
  intro t
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hE : Continuous (fun x => emEnergy t x (du x) (dv x)) := by
    unfold emEnergy; fun_prop
  have hC : Continuous (fun x => (2*t)*(u x*dv x-v x*du x)) := by fun_prop
  have hmag := magnetic_endpoint_bound t qe qb u v du dv hu hv hdu hdv huL huR hvL hvR
  have hmagE : I (fun x => magnetic t x (u x) (v x) (du x) (dv x)) =
      I (fun x => emEnergy t x (du x) (dv x)) + 2*t*I (fun x => u x*dv x-v x*du x) := by
    change I (fun x => emEnergy t x (du x) (dv x) + (2*t)*(u x*dv x-v x*du x)) = _
    unfold I
    rw [intervalIntegral.integral_add (hE.intervalIntegrable _ _) (hC.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  rw [hmagE] at hmag
  have hw' : Continuous (fun x => (2*t)*w x) := by fun_prop
  have hgrav := intervalIntegral.integral_mono_on_of_le_Ioo
    (by norm_num : (-1 : ℝ) ≤ 1) (hw'.intervalIntegrable _ _) (hG t)
    (fun x hx => angular_square t x (f x) (w x) (hf x hx))
  rw [intervalIntegral.integral_const_mul] at hgrav
  exact combine_budgets (1-lam) (1-lam/3) (qe^2+qb^2) j t (I w)
    (I (fun x => u x*dv x-v x*du x)) (I (fun x => emEnergy t x (du x) (dv x)))
    (I (fun x => gravity t x (f x) (w x))) hmag hgrav (hbudget t) hj

/-- Clearing denominators in the equality ODE for the proposed extremal
    metric.  N=(1-x²)(1+b(1-lam/3)+(lam*b/3)x²), B=1+b*x². -/
theorem equality_ode_numerator (lam b Q2 x : ℝ)
    (h : 1-lam = b*(1-lam/3)+(1+b)*Q2) :
    let a := 1+b*(1-lam/3)
    let c := lam*b/3
    let N := a+(c-a)*x^2-c*x^4
    let N1 := 2*(c-a)*x-4*c*x^3
    let N2 := 2*(c-a)-12*c*x^2
    (1+b*x^2)*N2-2*b*x*N1+2*b*N+2*Q2*(1+b)^2+2*lam*(1+b*x^2)^2 = 0 := by
  dsimp
  linear_combination -2*(1+b)*h

end

end ChargedHorizonAdS

#print axioms ChargedHorizonAdS.magnetic_endpoint_bound
#print axioms ChargedHorizonAdS.charged_AdS_bound
#print axioms ChargedHorizonAdS.equality_ode_numerator
#print axioms ChargedHorizonAdS.horizon_profile_bound
