module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutHom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutLift
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import Mathlib.Tactic.Abel

/-!
# Rank and directed gap calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}
variable {R R' T T' X Y : Cut S} {I J : Ivl S}

namespace Cut

theorem gap_def (X Y : Cut S) : X.gap Y = X.rk - (X ⊓ Y).rk := rfl

theorem rk_sup (X Y : Cut S) : (X ⊔ Y).rk = X.rk + Y.rk - (X ⊓ Y).rk :=
  eq_sub_of_add_eq (Cut.rk_sup_add_rk_inf ..)

theorem rk_inf (X Y : Cut S) : (X ⊓ Y).rk = X.rk + Y.rk - (X ⊔ Y).rk :=
  eq_sub_of_add_eq' (Cut.rk_sup_add_rk_inf ..)

protected theorem gap_eq (X Y : Cut S) : X.gap Y = (X ⊔ Y).rk - Y.rk := by
  rw [Cut.gap, rk_sup]; abel

protected theorem rk_sup_eq (X Y : Cut S) : (X ⊔ Y).rk = X.gap Y + Y.rk := by
  rw [Cut.gap_eq, sub_add_cancel]

@[simp] protected theorem gap_self (X : Cut S) : X.gap X = 0 := by
  rw [Cut.gap, inf_idem, sub_self]

protected theorem gap_of_le (h : X ≤ Y) : X.gap Y = 0 := by
  rw [Cut.gap, inf_of_le_left h, sub_self]

protected theorem gap_of_ge (h : Y ≤ X) : X.gap Y = X.rk - Y.rk := by
  rw [Cut.gap, inf_of_le_right h]

@[simp] protected theorem gap_bot (X : Cut S) : X.gap ⊥ = X.rk := by
  rw [Cut.gap_of_ge bot_le, Cut.rk_bot, sub_zero]

@[simp] protected theorem bot_gap (X : Cut S) : (⊥ : Cut S).gap X = 0 := Cut.gap_of_le bot_le

theorem rk_ker_add_rk_ran (R : Cut S) : R.ker.rk + R.ran.rk = R.rk := by
  obtain ⟨_, _, _, _, _, rfl⟩ := R.exists_place_pair
  rw [← place_ker, ← place_ran, rk_place, rk_place, rk_place]
  exact S.len.ker_add_ran _

theorem rk_mulVal_add_rk_dom (R : Cut S) : R.mulVal.rk + R.dom.rk = R.rk := by
  obtain ⟨_, _, _, _, _, rfl⟩ := R.exists_place_pair
  rw [← place_mulVal, ← place_dom, rk_place, rk_place, rk_place]
  exact S.len.mulVal_add_dom _

@[simp] theorem rk_rev (R : Cut S) : R.rev.rk = R.rk := by
  rw [← rk_ker_add_rk_ran, ker_rev, ran_rev, rk_mulVal_add_rk_dom]

@[simp] theorem rk_prod (X Y : Cut S) : (X.prod Y).rk = X.rk + Y.rk := by
  rw [← rk_ker_add_rk_ran, ker_prod, ran_prod]

@[simp] theorem gap_rev (R T : Cut S) : R.rev.gap T.rev = R.gap T := by
  rw [Cut.gap, ← rev_inf, rk_rev, rk_rev, Cut.gap]

@[simp] theorem gap_prod (R T X Y : Cut S) :
    (R.prod T).gap (X.prod Y) = R.gap X + T.gap Y := by
  rw [Cut.gap, prod_inf_prod, rk_prod, rk_prod, Cut.gap, Cut.gap]; abel

theorem rk_image (R X : Cut S) :
    (R.image X).rk = R.mulVal.rk + (R.dom ⊓ X).rk - (R.ker ⊓ X).rk := by
  let I := X.ivl
  have c (Y : Cut S) : I.clamp Y = Y ⊓ X := sup_bot_eq _
  have e := (rk_ker_add_rk_ran (I.ident ≫ₖ R)).trans (rk_mulVal_add_rk_dom _).symm
  rw [ker_seq, ran_seq, mulVal_seq, dom_seq, I.rev_ident, I.ran_ident, I.mulVal_ident,
    I.image_ident, I.image_ident, c, c, show I.lo = ⊥ from rfl, image_bot] at e
  exact eq_sub_of_add_eq' e

/-- Rank of composition in terms of the four pieces. -/
theorem rk_seq (R T : Cut S) :
    (R ≫ₖ T).rk = R.ker.rk + T.mulVal.rk + (R.ran ⊓ T.dom).rk - (R.mulVal ⊓ T.ker).rk := by
  rw [← rk_mulVal_add_rk_dom, mulVal_seq, dom_seq, rk_image, rk_image, mulVal_rev, dom_rev,
    ker_rev, inf_comm T.dom, inf_comm T.ker]; abel


@[gcongr] theorem rk_mono' (h : X ≤ Y) : X.rk ≤ Y.rk := Cut.rk_mono h
variable [IsOrderedAddMonoid G]

theorem rk_sup_le (X Y : Cut S) : (X ⊔ Y).rk ≤ X.rk + Y.rk := by
  rw [rk_sup, sub_le_self_iff]; exact Cut.rk_nonneg _

protected theorem gap_nonneg (X Y : Cut S) : 0 ≤ X.gap Y := sub_nonneg.mpr (Cut.rk_mono inf_le_left)

@[simp] protected theorem gap_nonpos : X.gap Y ≤ 0 ↔ X ≤ Y :=
  ⟨fun h => inf_eq_left.mp (Cut.eq_of_le_of_rk_ge inf_le_left (sub_nonpos.mp h)),
    fun h => (Cut.gap_of_le h).le⟩

@[simp] protected theorem gap_eq_zero : X.gap Y = 0 ↔ X ≤ Y :=
  ⟨fun h => Cut.gap_nonpos.mp h.le, Cut.gap_of_le⟩

protected theorem gap_mono_left (h : X ≤ Y) (T : Cut S) : X.gap T ≤ Y.gap T := by
  rw [Cut.gap_eq, Cut.gap_eq]
  exact sub_le_sub (Cut.rk_mono (sup_le_sup h le_rfl)) le_rfl

protected theorem gap_anti_right (h : X ≤ Y) (T : Cut S) : T.gap Y ≤ T.gap X :=
  sub_le_sub le_rfl (Cut.rk_mono (inf_le_inf le_rfl h))

@[gcongr] protected theorem gap_mono (h : R ≤ X) (k : Y ≤ T) : R.gap T ≤ X.gap Y :=
  (Cut.gap_mono_left h _).trans (Cut.gap_anti_right k _)

protected theorem gap_triangle (X Y R : Cut S) : X.gap R ≤ X.gap Y + Y.gap R := by
  calc
    _ ≤ (X ⊔ Y).gap R := Cut.gap_mono_left le_sup_left _
    _ ≤ _ := by
      rw [Cut.gap, Cut.rk_sup_eq X Y, gap_def Y, ← add_sub_assoc]
      exact sub_le_sub le_rfl (Cut.rk_mono (inf_le_inf le_sup_right le_rfl))

theorem sub_le_gap (X Y : Cut S) : X.rk - Y.rk ≤ X.gap Y :=
  sub_le_sub le_rfl (Cut.rk_mono inf_le_right)

theorem rk_le_gap_add (X Y : Cut S) : X.rk ≤ X.gap Y + Y.rk :=
  sub_le_iff_le_add.mp (sub_le_gap ..)

/-- Coupled gap principle in rank geometry. -/
private theorem gap_pair {X X' X₀ Y Y' Y₀ : Cut S}
    (hX : X₀ ≤ X ⊓ X') (hY : Y₀ ≤ Y ⊓ Y') :
    X.gap X' + Y.gap Y' ≤ (X.rk + Y.rk) - (X₀.rk + Y₀.rk) := by
  rw [Cut.gap, Cut.gap, sub_add_sub_comm]
  exact sub_le_sub le_rfl (add_le_add (Cut.rk_mono hX) (Cut.rk_mono hY))

protected theorem gap_sup_add_gap_inf (R R' T T' : Cut S) :
    (R ⊔ T).gap (R' ⊔ T') + (R ⊓ T).gap (R' ⊓ T') ≤ R.gap R' + T.gap T' := by
  rw [gap_def R, gap_def T, sub_add_sub_comm, ← Cut.rk_sup_add_rk_inf R T,
    ← Cut.rk_sup_add_rk_inf (R ⊓ R')]

  apply gap_pair
  · exact le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  · exact le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_inf inf_le_right inf_le_right)

protected theorem gap_sup (R R' T T' : Cut S) :
    (R ⊔ T).gap (R' ⊔ T') ≤ R.gap R' + T.gap T' :=
  (le_add_of_nonneg_right (Cut.gap_nonneg ..)).trans (Cut.gap_sup_add_gap_inf ..)

protected theorem gap_inf (R R' T T' : Cut S) :
    (R ⊓ T).gap (R' ⊓ T') ≤ R.gap R' + T.gap T' :=
  (le_add_of_nonneg_left (Cut.gap_nonneg ..)).trans (Cut.gap_sup_add_gap_inf ..)

theorem gap_ker_add_gap_ran (R T : Cut S) :
    R.ker.gap T.ker + R.ran.gap T.ran ≤ R.gap T := by
  rw [gap_def R, ← rk_ker_add_rk_ran R, ← rk_ker_add_rk_ran (R ⊓ T)]
  exact gap_pair (ker_inf R T).le (le_inf (ran_mono inf_le_left) (ran_mono inf_le_right))

theorem gap_mulVal_add_gap_dom (R T : Cut S) :
    R.mulVal.gap T.mulVal + R.dom.gap T.dom ≤ R.gap T := by
  simpa only [ker_rev, ran_rev, gap_rev] using gap_ker_add_gap_ran R.rev T.rev

theorem gap_ker (R T : Cut S) : R.ker.gap T.ker ≤ R.gap T :=
  (le_add_of_nonneg_right (Cut.gap_nonneg ..)).trans (gap_ker_add_gap_ran ..)

theorem gap_ran (R T : Cut S) : R.ran.gap T.ran ≤ R.gap T :=
  (le_add_of_nonneg_left (Cut.gap_nonneg ..)).trans (gap_ker_add_gap_ran ..)

theorem gap_mulVal (R T : Cut S) : R.mulVal.gap T.mulVal ≤ R.gap T :=
  (le_add_of_nonneg_right (Cut.gap_nonneg ..)).trans (gap_mulVal_add_gap_dom ..)

theorem gap_dom (R T : Cut S) : R.dom.gap T.dom ≤ R.gap T :=
  (le_add_of_nonneg_left (Cut.gap_nonneg ..)).trans (gap_mulVal_add_gap_dom ..)

omit [IsOrderedAddMonoid G] in
theorem rk_seq' (R T : Cut S) :
    (R ≫ₖ T).rk = (R.rk + T.rk) - ((R.ran ⊔ T.dom).rk + (R.mulVal ⊓ T.ker).rk) := by
  rw [rk_seq, rk_sup, ← rk_ker_add_rk_ran R, ← rk_mulVal_add_rk_dom T]; abel

theorem gap_seq (R R' T T' : Cut S) :
    (R ≫ₖ T).gap (R' ≫ₖ T') ≤ R.gap R' + T.gap T' := by
  calc
    _ ≤ (R ≫ₖ T).rk - ((R ⊓ R') ≫ₖ (T ⊓ T')).rk :=
      sub_le_sub le_rfl (Cut.rk_mono
        (le_inf (seq_mono inf_le_left inf_le_left) (seq_mono inf_le_right inf_le_right)))
    _ ≤ _ := by
      rw [rk_seq', rk_seq', Cut.gap, Cut.gap, sub_add_sub_comm]
      rw [sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]
      gcongr <;> exact inf_le_left

theorem gap_image (R T X Y : Cut S) :
    (R.image X).gap (T.image Y) ≤ R.gap T + X.gap Y := by
  rw [add_comm]
  simpa only [prod_seq, gap_prod, Cut.gap_self, zero_add] using
    gap_seq ((⊥ : Cut S).prod X) ((⊥ : Cut S).prod Y) R T

theorem gap_image_right (R X Y : Cut S) :
    (R.image X).gap (R.image Y) ≤ X.gap Y := by
  simpa only [Cut.gap_self, zero_add] using gap_image R R X Y

/-- Sharp formula for the gap on images by a fixed relation. -/
theorem gap_image_eq (R X Y : Cut S) :
    (R.image X).gap (R.image Y) = (X ⊓ R.dom).gap ((Y ⊓ R.dom) ⊔ R.ker) := by
  apply le_antisymm
  · simpa only [image_inf_dom, image_sup_ker] using
      gap_image_right R (X ⊓ R.dom) ((Y ⊓ R.dom) ⊔ R.ker)
  · refine le_trans (Cut.gap_mono_left (le_sup_left (b := R.ker)) _) ?_
    rw [← rev_image_image, ← rev_image_image]
    exact gap_image_right ..

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
