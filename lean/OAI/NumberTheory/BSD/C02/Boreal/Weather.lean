module
public import OAI.NumberTheory.BSD.C02.Boreal.Climate

/-!
# Full-line climate property
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Ent

variable {s : Ent.Scale} {P : Type} {ν : P → ℝ}

/-- Property-only form of `Climate` at all temperatures. -/
structure Weather (S : Stage ν) (r : Recode (frame s) S.F) (L : Temps r S.X) : Prop where
  gen : IsTemps L Set.univ
  loc (v) : IsTemps (r := r) (fun A t => S.R v (L A t)) Set.univ
  free (A t) : S.h (L A t) = 0

namespace Weather

variable {S : Stage ν} {r r' : Recode (frame s) S.F} {L : Temps r S.X}

abbrev climate (h : Weather S r L) : Climate s S Set.univ where
  r := r
  line := L
  isTemps := h.gen
  loc_isTemps := h.loc
  free A t _ := h.free A t

lemma of_climate (c : Climate s S Set.univ) : Weather S c.r c.line :=
  ⟨c.isTemps, c.loc_isTemps, fun _ _ => c.free _ (Set.mem_univ _)⟩

lemma along (h : Weather S r L) (e : r = r') {M : Temps r' S.X} (e' : L ≍ M) :
    Weather S r' M := by
  cases e
  cases e'
  exact h

end BSD.C02.Boreal.Weather
