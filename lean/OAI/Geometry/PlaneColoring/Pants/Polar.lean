module

public import OAI.Geometry.PlaneColoring.Pants.Angle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

open Real (pi)
local notation "TAU" => (2 * Real.pi)

def unit (u : UnitAddCircle) : ℂ := AddCircle.toCircle u

@[fun_prop] lemma continuous_unit : Continuous unit :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma unit_inj : Function.Injective unit :=
  fun _ _ h => AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

@[simp] lemma norm_unit (u) : ‖unit u‖ = 1 := Circle.norm_coe _

lemma unit_coe (a : ℝ) : unit a = Complex.exp (↑(TAU * a) * Complex.I) := by
  rw [unit, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

lemma unit_zero : unit 0 = 1 := by simp [unit]

lemma unit_add (u v) : unit (u+v) = unit u * unit v := by
  simp [unit, AddCircle.toCircle_add]

lemma unit_neg (u) : unit (-u) = conj (unit u) := by
  rw [← Complex.inv_eq_conj (norm_unit u)]
  simp [unit, AddCircle.toCircle_neg]

lemma unit_sub (u v) : unit (u-v) = unit u * conj (unit v) := by
  rw [sub_eq_add_neg, unit_add, unit_neg]

def turn (z : ℂ) : UnitAddCircle := ((z.arg / TAU : ℝ) : UnitAddCircle)

lemma continuousAt_turn {z : ℂ} (hz : z ≠ 0) : ContinuousAt turn z := by
  let h := AddCircle.homeomorphAddCircle TAU 1 (by positivity) one_ne_zero
  have e : turn = h ∘ ((↑) ∘ Complex.arg : ℂ → Real.Angle) := by
    ext w
    change turn w = h (w.arg : AddCircle TAU)
    rw [turn, div_eq_mul_inv]
    simpa only [mul_one] using
      (AddCircle.homeomorphAddCircle_apply_mk TAU 1 (by positivity) one_ne_zero w.arg).symm
  rw [e]
  exact h.continuous.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz)

lemma unit_turn (z) : ‖z‖ • unit (turn z) = z := by
  rw [turn, unit_coe, mul_div_cancel₀ _ (by positivity : TAU ≠ 0)]
  exact Complex.norm_mul_exp_arg_mul_I z

lemma turn_eq {z : ℂ} (hz : z ≠ 0) {u}
    (e : ‖z‖ • unit u = z) : turn z = u :=
  unit_inj (smul_right_injective _ (norm_ne_zero_iff.mpr hz)
    ((unit_turn z).trans e.symm))

lemma turn_unit (u) : turn (unit u) = u := by
  apply turn_eq
  · exact norm_ne_zero_iff.mp (by simp)
  · simp

def polar (p x : ℂ) : UnitAddCircle := turn (x - p)

lemma unit_polar (p x) : dist x p • unit (polar p x) = x - p := by
  rw [dist_eq_norm]
  exact unit_turn _

lemma continuousOn_polar {s} {p} (hp : p ∉ s) : ContinuousOn (polar p) s := by
  intro x hx
  have hx' : x ≠ p := by rintro rfl; exact hp hx
  have hh : ContinuousAt (fun z => z - p) x := by fun_prop
  exact ((continuousAt_turn (sub_ne_zero.mpr hx')).comp (f := fun z => z - p) hh).continuousWithinAt

lemma unit_re (u) : (unit u).re = Real.cos (TAU * ‖u‖) := by
  obtain ⟨a, rfl, ha⟩ : ∃ a : ℝ, (a : UnitAddCircle) = u ∧ |a| ≤ |(1:ℝ)| / 2 := by
    refine ⟨_, turn_unit _, ?_⟩
    rw [abs_one, abs_div, abs_of_pos (by positivity : 0 < TAU),
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [Complex.neg_pi_lt_arg (unit u), Complex.arg_le_pi (unit u)]
  rw [unit_coe, Complex.exp_ofReal_mul_I_re,
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr ha]
  rw [← Real.cos_abs (TAU * a), abs_mul, abs_of_pos (by positivity : 0 < TAU)]

lemma norm_le_half (u : UnitAddCircle) : ‖u‖ ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period 1 (x := u) one_ne_zero

lemma re_le_of_third {u} (hu : 1/3 ≤ ‖u‖) : (unit u).re ≤ -(1/2) := by
  rw [unit_re, ← Real.cos_pi_div_three, ← Real.cos_pi_sub]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · linarith [Real.pi_pos]
  · nlinarith [norm_le_half u, Real.pi_pos]
  · nlinarith [Real.pi_pos]

lemma norm_sub_units (u v) {r s : ℝ} :
    ‖r • unit u - s • unit v‖^2 = r^2+s^2-2 * r * s * (unit (u-v)).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_smul, norm_smul, norm_unit, norm_unit, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, unit_sub]
  rw [show conj (s • unit v) = s • conj (unit v) by simp [Complex.real_smul], smul_mul_assoc, mul_smul_comm, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]
  ring

lemma le_of_third {u v} (h : 1/3 ≤ dist u v) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r^2+s^2+r*s ≤ ‖r • unit u - s • unit v‖^2 := by
  rw [dist_eq_norm] at h
  rw [norm_sub_units]
  linarith [mul_le_mul_of_nonneg_left (re_le_of_third h) (mul_nonneg hr hs)]

lemma unit_eq_neg_of_half {u v} (h : 1/2 ≤ dist u v) : unit v = -unit u := by
  rw [dist_eq_norm] at h
  have e := le_antisymm (norm_le_half (u-v)) h
  have e' := norm_sub_units u v (r := 1) (s := -1)
  rw [unit_re, e, show TAU * (1/2) = Real.pi by ring, Real.cos_pi] at e'
  suffices unit u + unit v = 0 by exact eq_neg_of_add_eq_zero_right this
  simpa using (show ‖(1:ℝ) • unit u - (-1:ℝ) • unit v‖^2 = 0 by rw [e']; norm_num)

lemma realLift_of_pos {s} {f : ℂ → UnitAddCircle} (hf : ContinuousOn f s)
    (hp : ∀ x ∈ s, 0 < (unit (f x)).re) : RealLift f s := by
  have hc : ContinuousOn (fun x => (unit (f x)).arg) s := by
    intro x hx
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (.inl (hp x hx)))).comp_continuousWithinAt
      (f := fun x => unit (f x)) (continuous_unit.comp_continuousOn hf x hx)
  exact ⟨fun x => (unit (f x)).arg / TAU, hc.div_const _, fun x _ => turn_unit _⟩

lemma realLift_const (u : UnitAddCircle) (s : Set ℂ) : RealLift (fun _ => u) s :=
  ⟨fun _ => (unit u).arg / TAU, continuousOn_const, fun _ _ => turn_unit _⟩

lemma RealLift.diff_iff {f g : ℂ → UnitAddCircle} {s}
    (h : RealLift (fun x => g x - f x) s) : RealLift f s ↔ RealLift g s := by
  obtain ⟨a, ha, ea⟩ := h
  constructor
  · rintro ⟨b, hb, eb⟩
    exact ⟨fun x => a x + b x, ha.add hb, fun x hx => by
      rw [AddCircle.coe_add, ea x hx, eb x hx, sub_add_cancel]⟩
  · rintro ⟨b, hb, eb⟩
    exact ⟨fun x => b x - a x, hb.sub ha, fun x hx => by
      rw [AddCircle.coe_sub, ea x hx, eb x hx, sub_sub_cancel]⟩

lemma RealLift.transfer_half {f g : ℂ → UnitAddCircle} {s}
    (h : RealLift (fun x => g x - f x) s)
    (hc : IsConnected (halfCover f s)) : IsConnected (halfCover g s) := by
  obtain ⟨a, ha, ea⟩ := h
  let b : ℂ → UnitAddCircle := fun x => (a x / 2 : ℝ)
  have hb : ContinuousOn b s :=
    (AddCircle.continuous_mk' 1).comp_continuousOn (ha.div_const _)
  have eb (x) (hx : x ∈ s) : b x + b x = g x - f x := by
    rw [show b x = ((a x / 2 : ℝ) : UnitAddCircle) by rfl,
      ← AddCircle.coe_add, add_halves, ea x hx]
  let m := fun xu : ℂ × UnitAddCircle => (xu.1, xu.2 + b xu.1)
  have hm : ContinuousOn m (halfCover f s) := continuousOn_fst.prodMk
    (continuousOn_snd.add (hb.comp continuousOn_fst (fun _ h => h.1)))
  have e : m '' halfCover f s = halfCover g s := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,u⟩, ⟨hx,hu⟩, rfl⟩
      refine ⟨hx, ?_⟩
      change u+u = f x at hu
      change u+b x+(u+b x)=g x
      rw [add_add_add_comm, hu, eb x hx]
      abel
    · rintro ⟨x,u⟩ ⟨hx,hu⟩
      refine ⟨(x,u-b x), ⟨hx, ?_⟩, by simp [m]⟩
      change u+u = g x at hu
      change u-b x+(u-b x)=f x
      rw [sub_add_sub_comm, hu, eb x hx, sub_sub_cancel]
  rw [← e]
  exact hc.image m hm

lemma RealLift.no_half {f : ℂ → UnitAddCircle} {s}
    (h : RealLift f s) : ¬ IsConnected (halfCover f s) := by
  intro hc
  obtain ⟨a, ha, ea⟩ := h
  have hn : RealLift (fun x => 0 - f x) s :=
    ⟨fun x => -a x, ha.neg, fun x hx => by simp only [AddCircle.coe_neg, ea x hx, zero_sub]⟩
  let K := halfCover (fun _ => 0) s
  have hk : IsConnected K := hn.transfer_half hc
  obtain ⟨⟨x,u⟩, hx, hu⟩ := hk.nonempty
  let b : UnitAddCircle := (1/2 : ℝ)
  have hb : b+b = 0 := by
    dsimp [b]
    rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]
  have hbm : unit b = -1 := by
    rw [show b = ((1/2 : ℝ) : UnitAddCircle) by rfl, unit_coe,
      show TAU*(1/2)=Real.pi by ring, Complex.exp_pi_mul_I]
  have h0 : (x,0) ∈ K := ⟨hx, add_zero _⟩
  have hc' : ContinuousOn (fun p => (unit p.2).re) K := by fun_prop
  obtain ⟨⟨y,v⟩, ⟨_,hv⟩, he⟩ := hk.isPreconnected.intermediate_value
    (show (x,b) ∈ K from ⟨hx, hb⟩) h0 hc' (show 0 ∈ _ from by simp [unit_zero, hbm])
  change v+v = 0 at hv
  change (unit v).re = 0 at he
  have hr := congrArg (fun z => (unit z).re) hv
  simp [unit_add, unit_zero, he] at hr
  nlinarith

end OAI.Geometry.PlaneColoring.Pants
