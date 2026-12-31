module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithTail

/-!
# Tail projections and tensor products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {X Y Z : R.C} {d : ℝ}

structure IsTail (d : ℝ) (f : Mor X Y) : Prop where
  epic : f.Epic
  exact : ExactA (v.lower (-max d 0) X) f

theorem isTail_cut (d : ℝ) (X : R.C) : v.IsTail d (v.cutTail d X) :=
  ⟨v.cutTail_epic d X, v.cutTail_exact_max d X⟩

namespace IsTail

variable {v} {f : Mor X Y}

theorem ker (hf : v.IsTail d f) : f.ker = (v.lower (-max d 0) X).range :=
  hf.exact.range.symm

theorem killed (hf : v.IsTail d f) : v.Killed (max d 0) Y := by
  rw [← v.lower_eq_zero (le_max_right ..)]
  apply ((v.shift_exact _).map_epic hf.epic).cancel.mp
  rw [v.lower_nat, hf.exact.seq_eq_zero, Mor.seq_zero]

theorem isIso (hf : v.IsTail d f) (hx : v.Killed (max d 0) X) : f.IsIso :=
  Mor.isIso_iff.mpr
    ⟨hf.exact.monic_iff.mpr ((v.lower_eq_zero hx.1).mpr hx), hf.epic⟩

def iso {g : Mor X Z} (hf : v.IsTail d f) (hg : v.IsTail d g) : IsoA Y Z :=
  hf.epic.iso hg.epic (hf.ker.trans hg.ker.symm)

@[simp] theorem iso_hom {g : Mor X Z} (hf : v.IsTail d f) (hg : v.IsTail d g) :
    f ≫ₐ (hf.iso hg).hom = g := Mor.Epic.iso_hom ..

@[simp] theorem iso_inv {g : Mor X Z} (hf : v.IsTail d f) (hg : v.IsTail d g) :
    g ≫ₐ (hf.iso hg).inv = f := Mor.Epic.iso_inv ..

theorem post (hf : v.IsTail d f) {i : Mor Y Z} (hi : i.IsIso) : v.IsTail d (f ≫ₐ i) :=
  ⟨hf.epic.seq hi.epic, (ExactA.seq_mono hi.monic).mpr hf.exact⟩

theorem pre (hf : v.IsTail d f) {i : Mor Z X} (hi : i.IsIso) : v.IsTail d (i ≫ₐ f) := by
  refine ⟨hi.epic.seq hf.epic, fun x => ?_⟩
  rw [Mor.seq_apply, hf.exact]
  rw [((v.shift (-max d 0)).map_isIso hi).epic.exists]
  exact exists_congr fun y => by rw [← Mor.seq_apply, v.lower_nat, Mor.seq_apply,
    hi.monic.eq_iff]

theorem tensor_left (hf : v.IsTail d f) (Z : R.C) : v.IsTail d (Z ◁ₐ f) := by
  obtain ⟨h,k⟩ := R.rightExact_left Z hf.exact hf.epic
  refine ⟨k, ?_⟩
  rw [v.lower_tensor, ExactA.epi_seq (IsoA.hom_epic _)]
  exact h

theorem tensor_right (hf : v.IsTail d f) (Z : R.C) : v.IsTail d (f ▷ₐ Z) := by
  have h := ((hf.tensor_left Z).pre (tBraid X Z).hom_isIso).post (tBraid Y Z).inv_isIso
  rw [← tBraid_nat, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] at h
  exact h

theorem tensor {W : R.C} {g : Mor Z W} (hf : v.IsTail d f) (hg : v.IsTail d g) :
    v.IsTail d (f ⊗ₐ g) := by
  rw [← wr_seq_wl]
  exact (hf.tensor_right Z).post ((hg.tensor_left Y).isIso (hf.killed.tensor_right Z))

end IsTail

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
