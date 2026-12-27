module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Harmony
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Kernel symmetry by one-dimensional Poisson summation
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

def bow (r d : ℝ) : ℂ := Complex.exp (-π * r + 2*π*ii*d)

theorem bow_norm (r d) : ‖bow r d‖ = Real.exp (-π * r) := by
  simp [bow,Complex.norm_exp]

theorem bow_eq_beat (x : ℂ) : bow (2*x.im) x.re = beat x := by
  unfold bow beat
  congr 1
  apply Complex.ext <;> simp
  ring

theorem bow_swap {a : ℝ} (ha : 0 < a) (r d u s : ℝ) :
    (∑' n : ℤ, bow (r + a*(n+u)^2) (d+s*n)) =
    (√a : ℂ)⁻¹ * ∑' k : ℤ, bow (r + a⁻¹*(k-s)^2) (d+u*(k-s)) := by
  let c := bow (r+a*u^2) d
  let b : ℂ := -a*u+ii*s
  have h (n : ℤ) :
      bow (r + a*(n+u)^2) (d+s*n) =
        c * Complex.exp (-π*a*n^2 + 2*π*b*n) := by
    unfold c bow b
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h]
  rw [tsum_mul_left,Complex.tsum_exp_neg_quadratic (show 0 < (a:ℂ).re from ha),
    Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,one_div ((a:ℂ)^_), mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  have e : ii*b = -s - ii * a * u := by
    unfold b
    linear_combination s * Complex.I_sq
  rw [e]
  unfold c bow
  rw [← Complex.exp_add]
  congr 1
  push_cast

  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  linear_combination -(a*u)^2 * Complex.I_sq

private theorem gauNat {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Summable fun n : ℕ => Real.exp (-a * (n+u)^2) := by
  refine .of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (Real.summable_exp_neg_nat.mul_left (Real.exp (1/(4*a)-u)))
  intro n
  rw [← Real.exp_add,Real.exp_le_exp]
  field_simp
  nlinarith only [sq_nonneg (2*a*((n:ℝ)+u)-1)]

theorem gau {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Summable fun n : ℤ => Real.exp (-a * (n+u)^2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simp only [Int.cast_natCast]; exact gauNat ha u
  · refine (gauNat ha (-u)).congr fun n => ?_
    push_cast
    ring_nf

theorem bow_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r u v : ℝ) (d : ℤ → ℤ → ℝ) :
    Summable (Function.uncurry fun p k : ℤ =>
      bow (r + a*(p+u)^2 + b*(k+v)^2) (d p k)) := by
  apply Summable.of_norm
  refine (((gau (mul_pos Real.pi_pos ha) u).mul_of_nonneg
    (gau (mul_pos Real.pi_pos hb) v) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).mul_left (Real.exp (-π*r))).congr fun pk => ?_
  rw [Function.uncurry_apply_pair,bow_norm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

namespace Triple

def mx (c d p b : ℤ) : Mat := !![-p,b;c,d]

abbrev Bottom := {c : ℤ // 32 ∣ c} × ℤ

def bins : (Bottom × ℤ × ℤ) ≃ Rack where
  toFun t := ⟨mx t.1.1 t.1.2 t.2.1 t.2.2,t.1.1.2⟩
  invFun M := ((⟨M.val 1 0,M.2⟩,M.val 1 1),-M.val 0 0,M.val 0 1)
  left_inv t := Prod.ext rfl (Prod.ext (neg_neg _) rfl)
  right_inv M := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [mx]

def stack (c d : ℤ) (v z : ℍ) :=
  ∑' p, ∑' b, atom .tone (mx c d p b) v z

theorem hall_stacks (v z : ℍ) :
    hall v z = ∑' r : Bottom, stack r.1 r.2 v z := by
  have h := bins.hasSum_iff.mpr (hall_sum v z)
  rw [← h.tsum_eq,h.summable.tsum_prod]
  exact tsum_congr (fun r => (h.summable.prod_factor r).tsum_prod)

def axis (v z : ℍ) := z.im*cm.im/v.im
def start (c d : ℤ) (v z : ℍ) :=
  z.im*v.im/cm.im * ‖c*(cm : ℂ)+d‖^2
def shift (c d : ℤ) (v : ℍ) (p : ℤ) :=
  -(p+c*v.re)*cm.re - v.re*d
def first (c d : ℤ) (v z : ℍ) (p : ℤ) :=
  start c d v z + axis v z * (p+c*v.re)^2

variable (c d : ℤ) (v z : ℍ) (p b : ℤ)

theorem axis_pos : 0 < axis v z :=
  div_pos (mul_pos z.im_pos cm.im_pos) v.im_pos

theorem plane :
    ‖strain (mx c d p b) v.re‖^2 =
      (b + shift c d v p)^2 + cm.im^2 * (p+c*v.re)^2 := by
  simp [strain,Complex.sq_norm,Complex.normSq_apply,mx,topRow,botRow,shift]
  ring

theorem rise :
    2 * (phase (mx c d p b) v z).im =
    first c d v z p + (axis z v)⁻¹ * (b + shift c d v p)^2 := by
  rw [phase_im, (eq_div_iff (scale_pos v).ne').mpr (Q_form _ v),plane]
  have e : botRow (mx c d p b) = c*(cm : ℂ)+d := rfl
  rw [e]
  unfold first start axis scale
  have hv := v.im_pos
  have hz := z.im_pos
  have hy := cm.im_pos
  field_simp
  ring

theorem windup :
    (phase (mx c d p b) v z).re = -z.re*p*d + -(c*z.re)*b := by
  simp [phase_re,mx,Matrix.det_fin_two]
  ring

def dual (c d : ℤ) (v z : ℍ) (p k : ℤ) :=
  bow (first c d v z p + axis z v * (k+c*z.re)^2)
    (-z.re*p*d + shift c d v p * (k+c*z.re))

theorem flip (k : ℤ) :
    dual c d v z p k = dual c d z v k p := by
  unfold dual first
  rw [show start c d v z = start c d z v from by rw [start,mul_comm z.im,start]]
  congr 1
  · exact add_right_comm ..
  · unfold shift; ring

theorem dual_sum : Summable (Function.uncurry (dual c d v z)) :=
  bow_sum (axis_pos _ _) (axis_pos _ _) _ _ _ _

theorem stack_dual :
    stack c d v z = √(z.im*v.im*cm.im) * ∑' p, ∑' k, dual c d v z p k := by
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [atom,coeff,← bow_eq_beat,rise,windup]
  rw [tsum_mul_left,bow_swap (inv_pos.mpr (axis_pos _ _)),← mul_assoc]
  simp only [inv_inv,sub_neg_eq_add]
  congr 1

  rw [Real.sqrt_inv,Complex.ofReal_inv,inv_inv]
  have hz := z.im_pos
  have e : z.im*v.im*cm.im = z.im^2 * axis z v := by
    unfold axis
    field_simp
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz.le,Complex.ofReal_mul]

theorem stack_flip : stack c d v z = stack c d z v := by
  rw [stack_dual,stack_dual,mul_comm z.im v.im,
    ← (dual_sum c d v z).tsum_comm]
  congr 1
  exact tsum_congr (fun k => tsum_congr (fun p => flip ..))

end Triple

theorem auburn : Auburn := by
  intro v z
  rw [Triple.hall_stacks,Triple.hall_stacks]
  exact tsum_congr (fun _ => Triple.stack_flip ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
