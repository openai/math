module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Fractions
public import OAI.NumberTheory.Langlands.ArrowSys.GradingBasic
public import OAI.NumberTheory.Langlands.BTLamp

/-!
# Basic calculus in a scene

Ranks and shifts with pair and transport. Closure of lamps under arrow
operations: for grades by tagging the second axis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

namespace ArrowSys

open scoped Ac

variable {C : Ac} {P : C → Type _} [∀ X, Lattice (P X)]
variable (A : ArrowSys P) {X Y : C}

/-- Tagging the second axis extracts the two grades. -/
theorem tag {p : P (bip X Y)} {x : P X} {y : P Y}
    (h : A.arr x bip.inl p) (k : A.arr p bip.snd y) :
    p ⊔ A.pair x y = A.pair (A.fst p) y ∧ p ⊓ A.pair x y = A.pair x (A.ker p) := by
  have hx : x ≤ A.fst p := by
    simpa [A.arr_id] using A.arr_seq h (A.arr_proj p)
  have hy : A.ker p ≤ y := by
    simpa [A.arr_id] using A.arr_seq (A.arr_fiber p) k
  constructor
  · refine le_antisymm (sup_le ((A.le_pair ..).mpr ⟨A.arr_proj p, k⟩)
      (A.pair_mono hx le_rfl)) ?_
    have j : A.arr y bip.inr (p ⊔ A.pair x y) :=
      A.mono_right (A.pair_inr ..) le_sup_right
    refine (A.pair_le ..).mpr ⟨A.arr_fst.mpr ?_, j⟩
    rw [← add_neg_cancel_right (bip.fst ≫ₐ bip.inl) (bip.snd ≫ₐ bip.inr), bip.total]
    exact A.arr_add (A.arr_id.mpr le_sup_left) (A.arr_neg (A.arr_seq k j))
  · refine le_antisymm ?_ (le_inf ((A.pair_le ..).mpr ⟨h, A.arr_fiber p⟩)
      (A.pair_mono le_rfl hy))
    have j : A.arr (p ⊓ A.pair x y) bip.fst x :=
      A.anti_left (A.pair_fst ..) inf_le_right
    refine (A.le_pair ..).mpr ⟨j, A.arr_ker.mpr ?_⟩
    rw [← add_neg_cancel_right (bip.snd ≫ₐ bip.inr) (bip.fst ≫ₐ bip.inl),
      add_comm (bip.snd ≫ₐ bip.inr), bip.total]
    exact A.arr_add (A.arr_id.mpr inf_le_left) (A.arr_neg (A.arr_seq j h))

end ArrowSys

namespace Arrows.Scene

variable {C : Ac.{0}} (S : Scene C) {X Y : C}

theorem rk_anchor (X) (a : ℝ) : rk (S.anchor X a) = BT.mass (S.P X) * a := by
  rw [anchor, rk_shift, S.rk_zero, zero_add]

theorem arr_shift_iff (x : S.P X) (f : Mor X Y) (y : S.P Y) (t : ℝ) :
    S.arrow.arr (shift x t) f (shift y t) ↔ S.arrow.arr x f y :=
  ⟨fun h => by simpa using S.arr_shift (-t) h, S.arr_shift t⟩

section
variable (e : IsoA X Y)

theorem tr_shift (x : S.P X) (t : ℝ) :
    S.arrow.tr e (shift x t) = shift (S.arrow.tr e x) t :=
  (S.arrow.tr_eq ..).mpr
    ⟨S.arr_shift t (S.arrow.tr_hom ..), S.arr_shift t (S.arrow.tr_inv ..)⟩

@[simp] theorem tr_zero : S.arrow.tr e 0 = 0 :=
  (S.arrow.tr_eq ..).mpr ⟨S.origin _, S.origin _⟩

theorem tr_anchor (t : ℝ) : S.arrow.tr e (S.anchor X t) = S.anchor Y t := by
  rw [anchor, tr_shift, tr_zero]; rfl

theorem rk_tr (x : S.P X) : rk (S.arrow.tr e x) = rk x := by
  simpa [S.rk_zero, sub_eq_zero] using S.grading.tr_offset e x 0

theorem gap_tr (x x' : S.P X) : gap (S.arrow.tr e x) (S.arrow.tr e x') = gap x x' := by
  rw [gap, ← S.arrow.tr_inf, rk_tr, rk_tr, gap]

theorem dist_tr (x x' : S.P X) : dist (S.arrow.tr e x) (S.arrow.tr e x') = dist x x' := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂]
  simp_rw [← tr_shift, gap_tr]

end

theorem pair_shift (x : S.P X) (y : S.P Y) (t : ℝ) :
    S.arrow.pair (shift x t) (shift y t) = shift (S.arrow.pair x y) t := by
  rw [le_antisymm_iff, S.arrow.pair_le, S.arrow.le_pair]
  simp only [arr_shift_iff]
  exact ⟨⟨S.arrow.pair_inl .., S.arrow.pair_inr ..⟩, S.arrow.pair_fst .., S.arrow.pair_snd ..⟩

theorem pair_zero (X Y) : S.arrow.pair (0 : S.P X) (0 : S.P Y) = 0 := by
  simpa using S.pair_anchor X Y 0

theorem rk_pair (x : S.P X) (y : S.P Y) : rk (S.arrow.pair x y) = rk x + rk y :=
  S.grading.pair x y

theorem gap_pair (x x' : S.P X) (y y' : S.P Y) :
    gap (S.arrow.pair x y) (S.arrow.pair x' y') = gap x x' + gap y y' := by
  rw [gap, ← S.arrow.pair_inf, rk_pair, rk_pair, gap, gap]
  ring

theorem mass_pair (X Y) : BT.mass (S.P (bip X Y)) = BT.mass (S.P X) + BT.mass (S.P Y) := by
  simpa [pair_anchor, rk_anchor] using S.rk_pair (S.anchor X 1) (S.anchor Y 1)

theorem fst_anchor (X Y) (t : ℝ) :
    S.arrow.fst (S.anchor (bip X Y) t) = S.anchor X t := by
  rw [← pair_anchor, S.arrow.fst_pair]

theorem ker_anchor (X Y) (t : ℝ) :
    S.arrow.ker (S.anchor (bip X Y) t) = S.anchor Y t := by
  rw [← pair_anchor, S.arrow.ker_pair]

theorem tag {p : S.P (bip X Y)} {a b : ℝ}
    (ha : S.anchor _ a ≤ p) (hb : p ≤ S.anchor _ b) :
    let u := S.arrow.pair (S.anchor X a) (S.anchor Y b)
    p ⊔ u = S.arrow.pair (S.arrow.fst p) (S.anchor Y b) ∧
      p ⊓ u = S.arrow.pair (S.anchor X a) (S.arrow.ker p) :=
  S.arrow.tag (S.arrow.mono_right (S.arr_anchor ..) ha) (S.arrow.anti_left (S.arr_anchor ..) hb)

/-! ### Lamps -/

theorem isLamp_iff (x : S.P X) : IsLamp x ↔ 0 ≤ x ∧ x ≤ S.anchor X 1 ∧
    gap x (S.anchor X (1/2)) = rk x / 2 := by
  have e : rk x = rk x - rk (0 : S.P X) := by rw [S.rk_zero, sub_zero]
  rw [e]
  exact ⟨fun h => ⟨h.nonneg, h.le_one, h.tight⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem isLamp_tr_iff (e : IsoA X Y) (x : S.P X) :
    IsLamp (S.arrow.tr e x) ↔ IsLamp x := by
  rw [S.isLamp_iff, S.isLamp_iff, ← tr_zero S e, ← tr_anchor S e, ← tr_anchor S e _,
    gap_tr, rk_tr, S.arrow.tr_le_tr, S.arrow.tr_le_tr]

theorem isLamp_tr (e : IsoA X Y) {x : S.P X} (hx : IsLamp x) : IsLamp (S.arrow.tr e x) :=
  (S.isLamp_tr_iff ..).mpr hx

theorem isLamp_pair_right (x : S.P X) {y : S.P Y} (hy : IsLamp y) :
    IsLamp (S.arrow.pair x y) ↔ IsLamp x := by
  obtain ⟨hy₀, hy₁, hy₂⟩ := (S.isLamp_iff _).mp hy
  rw [S.isLamp_iff, S.isLamp_iff, ← pair_zero, ← pair_anchor, ← pair_anchor S X Y,
    S.arrow.pair_le_pair, S.arrow.pair_le_pair, gap_pair, rk_pair, hy₂, add_div, add_left_inj,
    and_iff_left hy₀, and_iff_left hy₁]

theorem isLamp_pair_left {x : S.P X} (hx : IsLamp x) (y : S.P Y) :
    IsLamp (S.arrow.pair x y) ↔ IsLamp y := by
  rw [← S.isLamp_tr_iff (bip.swap X Y), S.arrow.tr_swap_pair, S.isLamp_pair_right y hx]

theorem isLamp_pair {x : S.P X} {y : S.P Y} (hx : IsLamp x) (hy : IsLamp y) :
    IsLamp (S.arrow.pair x y) :=
  (S.isLamp_pair_right _ hy).mpr hx

theorem isLamp_grade [LampOK (S.P (bip X Y))] {p : S.P (bip X Y)} (hp : IsLamp p) :
    IsLamp (S.arrow.fst p) ∧ IsLamp (S.arrow.ker p) := by
  obtain ⟨h, k⟩ := S.tag ((S.anchor_zero _).le.trans hp.nonneg)
    (show p ≤ S.anchor _ 1 from hp.le_one)
  have hz : IsLamp (S.anchor X 0) := S.anchor_zero X ▸ isLamp_zero
  have ho : IsLamp (S.anchor Y 1) := isLamp_one
  have t := S.isLamp_pair hz ho
  rw [← S.isLamp_pair_right _ ho, ← h, ← S.isLamp_pair_left hz (S.arrow.ker p), ← k]
  exact ⟨hp.sup t, hp.inf t⟩

end Arrows.Scene
end OAI.NumberTheory.Langlands
