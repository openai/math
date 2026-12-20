module

public import OAI.NumberTheory.HeckeWeil.AR.Cost
public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR MeasureTheory

variable {X : Type*} [Flags X]

/-- Pairing with an indicator. -/
def value (x : Obj X) (p : X) : ℝ := pair (ind x) p

/-- Rank in the upper level. -/
def upper (x : Obj X) (p : X) (t : ℝ) := len (x ⊓ cut p t)

/-- Value integrand. -/
def density (x : Obj X) (p : X) (t : ℝ) :=
  upper x p t - if t ≤ 0 then len x else 0

theorem upper_anti (x : Obj X) (p : X) : Antitone (upper x p) :=
  fun _ _ h => len_mono (inf_le_inf_left _ (antitone_cut p h))

variable [CutTheory X]

omit [CutTheory X] in
theorem value_top (p : X) : value ⊤ p = len p := by simp [value]

theorem value_anchor (x : Obj X) (t : ℝ) : value x (anchor t) = t * len x := by simp [value]

theorem value_shift (x : Obj X) (p : X) (t : ℝ) :
    value x (shift p t) = value x p + t * len x := by
  simp [value, pair_shift_right]

private theorem density_eq (x : Obj X) (p : X) :
    density x p = layer (fun u => pair (ind u) (ind x)) p := by
  funext t
  rw [density, upper, layer, pair_ind, pair_ind, top_inf_eq, inf_comm]

variable [ScoreTheory X]

theorem integrable_density (x : Obj X) (p : X) : Integrable (density x p) := by
  rw [density_eq]
  exact integrable_layer_pair ..

theorem value_integral (x : Obj X) (p : X) : value x p = ∫ t, density x p t := by
  simp only [density_eq]
  rw [integral_layer_pair, value, pair_comm]

variable {p q : X} {x y : Obj X}

theorem value_mono (x : Obj X) (h : p ≤ q) : value x p ≤ value x q := by
  rw [value_integral, value_integral]
  exact integral_mono (integrable_density ..) (integrable_density ..)
    (fun t => sub_le_sub (len_mono (inf_le_inf_left _ (cut_mono h t))) le_rfl)

private theorem subId (x y z w : Obj X) (p q r s : X)
    (rank : len x - len y = len z - len w)
    (h : ∀ t, len (x ⊓ cut p t) - len (y ⊓ cut q t) =
      len (z ⊓ cut r t) - len (w ⊓ cut s t)) :
    value x p - value y q = value z r - value w s := by
  simp only [value_integral]
  rw [← integral_sub (integrable_density ..) (integrable_density ..),
    ← integral_sub (integrable_density ..) (integrable_density ..)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [density, upper]
  split <;> linarith [h t]

theorem meetBill (x : Obj X) (p : X) (t : ℝ) :
    value (x ⊓ cut p t) p - t * len (x ⊓ cut p t) =
      value x (p ⊔ anchor t) - t * len x := by
  rw [← value_anchor, ← value_anchor x]
  refine subId _ _ _ _ _ _ _ _ (by simp) (fun s => ?_)
  rw [cut_anchor, cut_sup, cut_anchor]
  split
  next h =>
    rw [inf_eq_left.mpr ((inf_le_right (a := x)).trans (antitone_cut p h))]
    simp
  next h =>
    rw [inf_assoc, inf_eq_right.mpr (antitone_cut p (le_of_not_ge h))]
    simp

theorem joinBill (x : Obj X) (p : X) (t : ℝ) :
    value (cut p t ⊔ x) p - value (cut p t) p =
      value x (p ⊓ anchor t) - t * len (x ⊓ cut p t) := by
  rw [← value_anchor]
  refine subId _ _ _ _ _ _ _ _ (by rw [inf_comm x]; linarith [len_val (cut p t) x]) (fun s => ?_)
  rw [cut_inf, cut_anchor]
  split
  next h =>
    have le := antitone_cut p h
    rw [sup_inf_assoc_of_le x le, inf_eq_left.mpr le, inf_top_eq, inf_top_eq,
        sup_comm, ← gap_eq_sup, gap_eq, inf_assoc, inf_eq_right.mpr le]
  next h =>
    have le := antitone_cut p (le_of_not_ge h)
    rw [inf_eq_right.mpr (le.trans le_sup_left), inf_eq_right.mpr le]
    simp

theorem pair_at_cut (p : X) (t : ℝ) :
    value (cut p t) p - t * len (cut p t) = call 0 p t := by
  have h := meetBill ⊤ p t
  rw [top_inf_eq, value_top, ← value_anchor ⊤, value_top] at h
  rw [call, shift_origin, gap_eq_sup, h]

theorem cap_formula (x : Obj X) (p : X) {a b : ℝ} (hab : a ≤ b) :
    value x (clip p a b) = a * len x + ∫ t in a..b, upper x p t := by
  rw [← value_anchor, ← sub_eq_iff_eq_add', value_integral, value_integral,
    ← integral_sub (integrable_density ..) (integrable_density ..),
    intervalIntegral.integral_of_le hab, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioc a b)]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    simp [density, upper, cut_clip, cut_anchor, ht.1.not_ge, ht.2]
  · intro t ht
    rcases le_or_gt t a with l | l
    · simp [density, upper, cut_clip, cut_anchor, l]
    · have ne : ¬ t ≤ b := fun h => ht ⟨l, h⟩
      simp [density, upper, cut_clip, cut_anchor, l.not_ge, ne]

/-- Off mass above threshold `t`: integral of the gap of the upper level modulo `x`. -/
def outside (x : Obj X) (p : X) (t : ℝ) :=
  let q := (shift p (-t)) ⊔ 0
  len q - value x q

theorem outside_eq (x : Obj X) (p : X) (t : ℝ) :
    outside x p t =
      value (cut p t) p - value (x ⊓ cut p t) p - t * gap (cut p t) x := by
  unfold outside; dsimp only
  have h := meetBill ⊤ p t
  rw [top_inf_eq] at h
  rw [← value_top, show shift p (-t) ⊔ 0 = shift (p ⊔ anchor t) (-t) by simp [shift_sup, shift_anchor],
    value_shift, value_shift, gap_eq, inf_comm (cut p t)]
  linear_combination meetBill x p t - h

theorem value_price (x y : Obj X) {c : ℝ} (hc : 0 ≤ c) {p : X} (hp : InCap 0 c p) :
    value x p - value y p ≤ c * gap x y := by
  rw [← hp.clip_eq, cap_formula x p hc, cap_formula y p hc,
    zero_mul, zero_mul, zero_add, zero_add,
    ← intervalIntegral.integral_sub (upper_anti x p).intervalIntegrable
      (upper_anti y p).intervalIntegrable]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..c, gap x y := intervalIntegral.integral_mono_on hc
      ((upper_anti x p).intervalIntegrable.sub (upper_anti y p).intervalIntegrable)
      intervalIntegrable_const (fun _ _ => (sub_le_gap ..).trans (gap_inf_right_le ..))
    _ = _ := by simp

/-- Scope of the supporting property (used with augmented costs). -/
structure Supports (g : Obj X → WithTop ℝ) (p : X) : Prop where
  submod : Submod g
  support (x : Obj X) : (↑(-value x p) : WithTop ℝ) ≤ g x
  equal (t : ℝ) : g (cut p t) = ↑(-value (cut p t) p)

namespace Supports

variable {g : Obj X → WithTop ℝ}
variable (h : Supports g p)
include h

theorem drop (x : Obj X) (t : ℝ) :
    g (x ⊓ cut p t) ≤ g x + ↑(value x (p ⊓ anchor t) - t * len (x ⊓ cut p t)) := by
  have ineq := (add_le_add_right (h.support (cut p t ⊔ x)) _).trans (h.submod (cut p t) x)
  rw [inf_comm, h.equal] at ineq
  refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (ineq.trans ?_)
  rw [← joinBill, add_assoc, ← WithTop.coe_add, sub_add_eq_add_sub, add_neg_cancel,
    zero_sub, add_comm]

theorem raise (x : Obj X) (t : ℝ) :
    g (cut p t ⊔ x) ≤ g x + ↑(-outside x p t - t * gap (cut p t) x : ℝ) := by
  have ineq := (add_le_add_left (h.support (cut p t ⊓ x)) _).trans (h.submod (cut p t) x)
  rw [inf_comm, h.equal, add_comm] at ineq
  refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (ineq.trans ?_)
  rw [add_assoc, ← WithTop.coe_add, add_comm _ (g x)]
  exact add_le_add le_rfl (WithTop.coe_le_coe.mpr (by rw [outside_eq]; linarith))

end Supports

/-- Tail estimate, in normalized temperature units. -/
theorem value_tail {b k a H R : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hr : 1 ≤ R)
    (h : ∀ t, 1 ≤ t → k * upper x p (b + t) ≤ a + H / t) :
    k * value x (p ⊓ anchor (b + R)) ≤
      (b + 1) * (k * len x) + R * a + H * Real.log R := by
  refine (mul_le_mul_of_nonneg_left
    (value_mono x (show p ⊓ _ ≤ clip p (b + 1) (b + R) from le_sup_left)) hk).trans ?_
  rw [cap_formula _ _ (by linarith), ← intervalIntegral.integral_comp_add_left]
  have i1 : Antitone (fun t => upper x p (b + t)) := fun _ _ le => upper_anti x p (by linarith)
  have i2 : IntervalIntegrable (fun t => H * t⁻¹) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact continuousOn_const.mul (continuousOn_id.inv₀
      (fun t ht => (zero_lt_one.trans_le ht.1).ne'))
  have u : k * (∫ t in (1 : ℝ)..R, upper x p (b + t)) ≤
      ∫ t in (1 : ℝ)..R, a + H * t⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hr (i1.intervalIntegrable.const_mul _)
      (intervalIntegrable_const.add i2) (fun t ht => by rw [← div_eq_mul_inv]; exact h t ht.1)
  rw [intervalIntegral.integral_add intervalIntegrable_const i2,
    intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hr),
    div_one, intervalIntegral.integral_const, smul_eq_mul] at u
  linear_combination u + ha

end OAI.NumberTheory.HeckeWeil.JM
