module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Keys

/-!
# Mapping tests for one rational cut, as in `../../Decks/Keys`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Decks
open scoped Ac

namespace Plume

variable {R : Arith} {A : R.Bundle} {U : A.Cut} (q : A.Rational U)

abbrev inc : Mor q.subbundle.inB A.inB := (A.sat U).incl
abbrev drop : Mor A.inB q.quotBundle.inB := (A.sat U).proj

lemma inc_split (h : U = ⊤) : ∃ j, j ≫ₐ inc q = aid _ := by
  have t : (A.sat U).incl.IsIso :=
    (A.sat U).incl_monic.isIso (Mor.epic_iff_range.mpr
      ((A.sat U).range_incl.trans (h.symm ▸ A.sat_top)))
  exact ⟨t.iso.inv, t.iso.inv_hom⟩

lemma drop_split (h : U = ⊥) : ∃ j, drop q ≫ₐ j = aid _ := by
  have t : (A.sat U).proj.IsIso :=
    (Mor.monic_iff_ker.mpr
      ((A.sat U).ker_proj.trans (h.symm ▸ A.sat_bot))).isIso (A.sat U).proj_epic
  exact ⟨t.iso.inv, t.iso.hom_inv⟩

variable {v : R.Place} (σ : Specialization v) [σ.Good]
  {a b : ℝ} (hab : a ≤ b) {X : R.G} (N : Form X)

include hab

lemma test_ge (g : Mor A.gen X) :
    (σ.strip a b A U).form.Integral N g ↔
      (A.form.shift v a).Integral N g ∧
      (q.subbundle.form.shift v b).Integral N (R.gen.map (inc q) ≫ₐ g) := by
  have t : ((v.reduce a b).map (R.obj.map (inc q))).push ⊤ = σ.sp a b A U := by
    rw [Mor.push_top, σ.sp_of_sat a b q]
    rfl
  rw [Specialization.strip, ← t]
  exact push_test v hab q.subbundle A (inc q) N g

lemma test_gt (g : Mor X A.gen) :
    N.Integral (σ.strip a b A U).form g ↔
      N.Integral (A.form.shift v b) g ∧
      N.Integral (q.quotBundle.form.shift v a) (g ≫ₐ R.gen.map (drop q)) := by
  have t : ((v.reduce a b).map (R.obj.map (drop q))).pull ⊥ = σ.sp a b A U := by
    have := q.isSat.2
    rw [Mor.pull_bot, σ.sp_of_sat a b q]
    exact (v.short_reduce a b (A.sat U).short).exact.range.symm
  rw [Specialization.strip, ← t]
  exact pull_test v hab A q.quotBundle (drop q) N g

end Plume
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
