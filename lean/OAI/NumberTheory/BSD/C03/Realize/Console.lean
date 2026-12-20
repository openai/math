module

public import OAI.NumberTheory.BSD.C03.Charge
public import OAI.NumberTheory.BSD.C03.Flip
public import Mathlib.Data.DFinsupp.Defs

@[expose] public section
noncomputable section
open Classical OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Realize

/-- All the local windows of one register together with specialization.
Specialization is defined on all cuts. The lattices need not be complete for
this part of the construction. -/
structure Console {V : Type} (ν : V → ℝ) (L : Type 1) [RankLat L] where
  pos (v) : 0 < ν v
  Lat (v : V) : Type 1
  [shiftLat (v) : ShiftLat (Lat v)]
  [strict (v) : Strict (Lat v)]
  capped {v} (z : Lat v) : Capped z
  spec (v) : L → ℝ → Lat v
  isSpec (v) : IsSpec (spec v)

namespace Console

attribute [instance] shiftLat strict

variable {V : Type} {ν : V → ℝ} {L : Type 1} [RankLat L] (C : Console ν L)

def J (v : V) : L → C.Lat v → ℝ := specCharge (C.spec v)

def Angle (h : L → WithTop ℝ) : Prop :=
  ∀ (x y : L) (s : Finset V) (t : V → ℝ), (∀ v ∈ s, 0 ≤ t v) →
    h (x ⊓ y) + h (x ⊔ y) + ↑(∑ v ∈ s, ν v * defect (C.spec v) x y (t v) : ℝ) ≤ h x + h y

abbrev Ref := Π₀ v, C.Lat v

def bonus (Z : C.Ref) (x : L) : ℝ :=
  ∑ v ∈ Z.support, ν v * C.J v x (Z v)

theorem bonus_sum (Z : C.Ref) (x : L) {s : Finset V} (hs : Z.support ⊆ s) :
    C.bonus Z x = ∑ v ∈ s, ν v * C.J v x (Z v) := by
  apply Finset.sum_subset hs
  intro v _ hv
  have : Z v = 0 := by simpa using hv
  rw [this, J, (C.isSpec v).specCharge_zero, mul_zero]

@[simp] theorem bonus_zero (x : L) : C.bonus 0 x = 0 := by simp [bonus]

theorem bonus_single {v} (z : C.Lat v) (x : L) :
    C.bonus (DFinsupp.single v z) x = ν v * C.J v x z := by
  rw [C.bonus_sum _ _ DFinsupp.support_single_subset, Finset.sum_singleton,
    DFinsupp.single_eq_same]

theorem bonus_bot (Z : C.Ref) : C.bonus Z ⊥ = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [J, (C.isSpec v).specCharge_bot (C.capped _), mul_zero]

theorem continuous_bonus (Z : C.Ref) : Continuous (C.bonus Z) := by
  apply continuous_finsetSum
  intro v _
  exact continuous_const.mul ((C.isSpec v).continuous_specCharge (C.capped _))

abbrev Buffer (V : Type) := Π₀ _ : V, ℝ

def budget (ν : V → ℝ) (b : Buffer V) : ℝ :=
  ∑ v ∈ b.support, ν v * b v

theorem budget_sum (ν : V → ℝ) (b : Buffer V) {s : Finset V} (hs : b.support ⊆ s) :
    budget ν b = ∑ v ∈ s, ν v * b v := by
  apply Finset.sum_subset hs
  intro v _ hv
  have : b v = 0 := by simpa using hv
  rw [this, mul_zero]

structure Room (Z W : C.Ref) (b : Buffer V) : Prop where
  nonneg (v) : 0 ≤ b v
  le (v) : Z v ≤ shift (W v) (b v)
  ge (v) : W v ≤ shift (Z v) (b v)

theorem exists_room (Z W : C.Ref) : ∃ b, C.Room Z W b := by
  choose t ht hz hw using fun v => (C.capped (Z v)).common (C.capped (W v))
  let s := Z.support ∪ W.support
  let b : Buffer V := DFinsupp.mk s (fun v => t v - -t v)
  have hall (v) :
      0 ≤ b v ∧ Z v ≤ shift (W v) (b v) ∧ W v ≤ shift (Z v) (b v) := by
    by_cases hv : v ∈ s
    · rw [show b v = t v - -t v by simp [b, hv]]
      exact ⟨by linarith only [ht v], (hz v).le_shift (hw v), (hw v).le_shift (hz v)⟩
    · have he : Z v = 0 ∧ W v = 0 := by simpa [s] using hv
      simp [he.1, he.2, b, hv]
  exact ⟨b, fun v => (hall v).1, fun v => (hall v).2.1, fun v => (hall v).2.2⟩

theorem Room.budget_nonneg {C : Console ν L} {Z W : C.Ref} {b : Buffer V}
    (h : C.Room Z W b) : 0 ≤ budget ν b :=
  Finset.sum_nonneg fun v _ => mul_nonneg (C.pos v).le (h.nonneg v)

theorem Room.variation {C : Console ν L} {Z W : C.Ref} {b : Buffer V}
    (h : C.Room Z W b) (x y : L) :
    |(C.bonus Z x - C.bonus W x) - (C.bonus Z y - C.bonus W y)| ≤ budget ν b * dist x y := by
  let s := Z.support ∪ W.support ∪ b.support
  have hz : Z.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hw : W.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hb : b.support ⊆ s := Finset.subset_union_right
  simp_rw [C.bonus_sum _ _ hz, C.bonus_sum _ _ hw, budget_sum ν b hb, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro v _
  simp only [← mul_sub, abs_mul, abs_of_pos (C.pos v), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((C.isSpec v).specCharge_variation x y
    (C.capped _) (C.capped _) (h.le v) (h.ge v)) (C.pos v).le

theorem bonus_bdd (Z : C.Ref) : ∃ M, ∀ x : L, C.bonus Z x ≤ M := by
  obtain ⟨b, hb⟩ := C.exists_room Z 0
  refine ⟨budget ν b * total L, fun x => ?_⟩
  have h := hb.variation x ⊥
  simpa [bonus_bot] using abs_le.mp (h.trans
    (mul_le_mul_of_nonneg_left (dist_le_total ..) hb.budget_nonneg)) |>.2

def bill (h : L → WithTop ℝ) (Z : C.Ref) (x : L) : WithBot ℝ :=
  negTop (h x) + C.bonus Z x

@[simp] theorem bill_zero (h : L → WithTop ℝ) (x : L) :
    C.bill h 0 x = negTop (h x) := by simp [bill]

@[simp] theorem bill_eq_bot (h : L → WithTop ℝ) (Z : C.Ref) (x : L) :
    C.bill h Z x = ⊥ ↔ h x = ⊤ := by simp [bill]

theorem bill_bdd {h : L → WithTop ℝ} (hh : ∀ x, 0 ≤ h x) (Z : C.Ref) :
    ∃ M : ℝ, ∀ x, C.bill h Z x ≤ M := by
  obtain ⟨M, hM⟩ := C.bonus_bdd Z
  refine ⟨M, fun x => ?_⟩
  exact (add_le_of_nonpos_left (negTop_nonpos.mpr (hh x))).trans (WithBot.coe_le_coe.mpr (hM x))

theorem bill_usc {h : L → WithTop ℝ} (hh : LowerSemicontinuous h) (Z : C.Ref) :
    UpperSemicontinuous (C.bill h Z) := by
  have eq : C.bill h Z = (fun x => negTop (h x + ↑(-(C.bonus Z x) : ℝ))) := by
    funext x
    rw [bill, negTop_add, negTop_coe, neg_neg]
  rw [eq]
  exact negTop_usc (hh.add (WithTop.continuous_coe.comp (C.continuous_bonus Z).neg).lowerSemicontinuous)

private theorem balance (a b c d : WithTop ℝ) (A B C D : ℝ) :
    negTop a + A + (negTop b + B) ≤ negTop c + C + (negTop d + D) ↔
    c + d + ↑(A + B - (C + D) : ℝ) ≤ a + b := by
  rw [← negBot_le_negBot]
  simp only [negBot_add, negBot_negTop, negBot_coe]
  rw [add_add_add_comm c, add_add_add_comm a, ← WithTop.coe_add, ← WithTop.coe_add,
    WT.le_slide, add_assoc, ← WithTop.coe_add]
  rw [show -C + -D + -(-A + -B) = A + B - (C + D) by ring]

private theorem bonus_diff (Z : C.Ref) (x y : L) {s} (hs : Z.support ⊆ s) :
    C.bonus Z x + C.bonus Z y - (C.bonus Z (x ⊓ y) + C.bonus Z (x ⊔ y)) =
    ∑ v ∈ s, ν v * (C.J v x (Z v) + C.J v y (Z v) -
      (C.J v (x ⊓ y) (Z v) + C.J v (x ⊔ y) (Z v))) := by
  simp only [C.bonus_sum _ _ hs, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem angle_iff (h : L → WithTop ℝ) : C.Angle h ↔
    ∀ Z x y, C.bill h Z x + C.bill h Z y ≤ C.bill h Z (x ⊓ y) + C.bill h Z (x ⊔ y) := by
  simp only [bill, balance]
  constructor
  · intro hh Z x y
    rw [C.bonus_diff Z x y (Finset.Subset.refl _)]
    choose b hb hz _ using fun v => (C.capped (Z v)).common (C.capped (Z v))
    refine le_trans ?_ (hh x y Z.support (fun v => b v - -b v)
      (fun v _ => by linarith only [hb v]))
    refine add_le_add le_rfl (WithTop.coe_le_coe.mpr (Finset.sum_le_sum ?_))
    intro v _
    exact mul_le_mul_of_nonneg_left ((C.isSpec v).specCharge_defect_le x y
      (by linarith only [hb v]) (hz v)) (C.pos v).le
  · intro hh x y s t ht
    let Z : C.Ref := DFinsupp.mk s fun v => C.spec v x (t v) ⊓ C.spec v y (t v)
    have hZ : Z.support ⊆ s := by
      intro v hv
      by_contra h
      exact DFinsupp.mem_support_iff.mp hv (by simp [Z, h])
    refine le_trans ?_ (hh Z x y)
    rw [C.bonus_diff Z x y hZ]
    refine add_le_add le_rfl (WithTop.coe_le_coe.mpr (Finset.sum_le_sum ?_))
    intro v hv
    apply mul_le_mul_of_nonneg_left _ (C.pos v).le
    rw [show Z v = C.spec v x (t v) ⊓ C.spec v y (t v) by simp [Z, hv]]
    exact ((C.isSpec v).specCharge_defect_eq x y (ht v hv)).ge

end Console
end OAI.NumberTheory.BSD.Realize
