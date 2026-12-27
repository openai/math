module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Quintic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.Exhibit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Periods
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Heights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height

/-!
# The quintic result
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common P6.Three89 BSDSpec.Abelian
open BSDSpec.Quintic (Columns)

variable (c : Chart (Ω ℚ))

public local instance columnField : NumberField H := {}

private lemma done [Places H] :
    Nat.card (A F1).Sha = 80 ∧ Function.Surjective (recipe c).visible ∧
      Function.Surjective (recipe c).column := by
  refine (recipe c).exhausted cyclicF1.2 local_trace ?_ ceiling.sha_eq
  exact (Nat.card_eq_one_iff_unique.mp shaF1).1

public lemma exact_size :
    Nat.card (A F1).Sha = 80 ∧ Function.Surjective (recipe c).visible := by
  let := Places.canonical H
  exact ⟨(done c).1,(done c).2.1⟩

public lemma exhaustive : (exhibit c).Exhaustive := by
  intro C
  obtain ⟨card,h⟩ := exact_size c
  let e := (Sel.equivRawSha _ C).symm.trans (Sel.toSha (A F1).toGS C).toEquiv
  refine ⟨(Nat.card_congr e).trans card, Bridge.full _ _ (recipe c).z fun x => ?_⟩
  obtain ⟨b,rfl⟩ := h x
  exact ⟨b,rfl⟩

public def cols (a : Aligned c) : Columns (exhibit c) where
  z := (Bridge.erase _).comp (recipe c).colZ
  ι := j
  commutes := a
  formula := (recipe c).colVal_apply a
  locally C b := by
    let := Places.canonical H
    apply Bridge.locally (FH F1).toGS C ((recipe c).colZ b)
    rw [← (recipe c).column_val]
    exact Subtype.property _
  boundary b := by
    let := Places.canonical H
    refine (Bridge.boundary (FH F1).toGS ((recipe c).colZ b)).trans ?_
    rw [←(recipe c).column_val]
    exact Subtype.ext_iff.symm.trans ((recipe c).column_zero cyclicF1.2 b)
  exhaustive C := by
    let := Places.canonical H
    apply Bridge.full (FH F1).toGS C (recipe c).colZ
    intro x
    obtain ⟨b,rfl⟩ := (done c).2.2 x
    exact ⟨b,((recipe c).column_val b).symm⟩
  conjugation := (recipe c).conjugate a
  simple := Binary.simple

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.result : BSDSpec.Quintic.Result := by
  have ht : BSDSpec.Quintic.h = F1.pairing R R := by
    exact Comparator.Elliptic.canonical_eq Point.W _
  obtain ⟨c,a⟩ := exists_aligned
  refine ⟨H, inferInstance, inferInstance, fieldData,F1.spec,(A F1).spec,shape,kernel,
    exhibit c,F1.spec_isAV,(A F1).spec_isAV,exhaustive c,optimal c,⟨cols c a⟩,
    F1.period,(by exact (period_iff (-4) _).mpr rfl), ?_⟩
  rw [ht]
  exact ⟨quinticOver, phase_exact⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
