module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.RatSub
public import OAI.NumberTheory.Langlands.Serre.Desc
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-!
# The code category as Serre quotient

The functor to the rational category identifies it with the
Serre quotient modulo torsion. The functor itself (not the
quotient constructed on formal fractions) is also symmetric
monoidal, `toRatT`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith)

/-- The torsion subcategory. -/
def torsionSerre : Serre R.C where
  null := IsTorsion
  zero := inferInstance
  exact := fun _ _ _ _ _ => R.torsion_exact

lemma toRat_kernel (X : R.C) :
    IsZeroA (R.toRat X) ↔ IsTorsion X :=
  ⟨fun h => ⟨R.ratClass.gen.map_isZero h⟩,
   fun h => rat_faithful.of_map_isZero h.zero⟩

lemma toRat_inverts : R.toRat.Inverts R.torsionSerre.Weak :=
  Serre.inverts toRat_exact fun X => (R.toRat_kernel X).mpr

lemma toRat_surjective_sub (X : R.C) :
    Function.Surjective (R.toRat.sub (X := X)) := by
  intro V
  obtain ⟨U,h⟩ := (R.ratBundle X).rational_ratSub V
  refine ⟨(R.tors X).proj.pull U, ?_⟩
  apply rat_faithful.sub_injective
  rw [← toRat_exact.seq_sub]
  change R.η.sub _ = _
  rw [R.exact.sub_pull]
  exact ((tors_isIso X).iso.pull_eq_push _).trans h

/-- Equivalence compatible with the quotient map by `Q.seq_desc`. -/
theorem toRat_quotient (Q : R.torsionSerre.Quo) :
    (Q.desc R.toRat R.toRat_inverts).IsEquiv := by
  have e := Q.desc_exact R.toRat R.toRat_inverts toRat_exact
  have f : (Q.desc R.toRat R.toRat_inverts).Faithful :=
    e.faithful_iff.mpr fun X h =>
      (Q.null_iff_isZero (Q.repr X)).mp ((R.toRat_kernel _).mp h)
  refine ⟨f.full_of_sub_surjective ?_, f,
    fun A => ⟨Q.F (A : R.Bundle).obj, ⟨Bundle.toRatIso A⟩⟩⟩
  intro X V
  obtain ⟨U,rfl⟩ := R.toRat_surjective_sub (Q.repr X) V
  refine ⟨Q.F.sub U, (Q.exact.seq_sub _ U).symm.trans ?_⟩
  change ((Q.desc R.toRat R.toRat_inverts).map (Q.F.map U.incl)).range =
    (R.toRat.map U.incl).range
  rw [Q.desc_map]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
