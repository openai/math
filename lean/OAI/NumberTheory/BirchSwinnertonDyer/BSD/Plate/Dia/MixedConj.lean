module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgTracks

/-!
# Rationality of the Hodge filtration; geometric conjugation

API for two consequences of computing F by algebraic logarithmic
forms on any good compactification. See AlgTracks.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

/-- After conjugating coefficients, pullback along geometric conjugation
takes the Hodge filtration to the Hodge filtration. -/
theorem MH_F_conj {R : Type} [CommRing R] (D : Dia (QP R)) {r s : R →+* ℂ}
    (h : (starRingEnd ℂ).comp r = s) {i : ℤ} {x} (hx : x ∈ (D.MH s).F i) :
    (D.ptConj h).hom.B ℂ ((D.pt s).extB (starRingEnd ℂ) x) ∈ (D.MH r).F i := by
  exact D.MH_F_conj_aux h hx

/-- The Hodge filtration is defined over the de Rham form. -/
theorem MHS_F_le_span {K : Type} [Field K] (D : Dia (QP K)) (r : K →+* ℂ) (i) :
    (D.MHS r).F i ≤ Submodule.span ℂ (Set.range (D.per r) ∩ ((D.MHS r).F i : Set _)) := by
  exact D.MHS_F_le_span_aux r i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
