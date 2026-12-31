module

public import OAI.NumberTheory.Langlands.FlagPoint.AlgebraBasic
public import OAI.NumberTheory.Langlands.Nested

/-! # Flag grades and ranks -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FlagPoint
open FlagShape

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {m : ℕ} {w : Fin m → ℕ}

lemma hasRank_F (x : FlagPoint R M w) (v : Fin (m+1)) :
    HasRank R (x.F v) (rem w v) :=
  x.ambient.of_quotient (x.hasRank v)

/-- Grade quotient. -/
def grade (x : FlagPoint R M w) (i : Fin m) :
    QuotientPoint R (x.F i.castSucc) (w i) :=
  ⟨(x.F i.succ).comap (x.F i.castSucc).subtype, by
    simpa [Fin.partialSum_succ] using
      (x.hasRank _).subquot (x.hasRank _) (x.step i)⟩

abbrev Gr (x : FlagPoint R M w) (i : Fin m) :=
  x.F i.castSucc ⧸ (x.grade i).kernel

lemma hasRank_of_grades (F : Fin (m+1) → Submodule R M)
    (h₀ : F 0 = ⊤) (step : ∀ i : Fin m, F i.succ ≤ F i.castSucc)
    (hr : ∀ i : Fin m, HasRank R
      (F i.castSucc ⧸ (F i.succ).comap (F i.castSucc).subtype) (w i)) :
    ∀ v, HasRank R (M ⧸ F v) (Fin.partialSum w v) := by
  intro v
  induction v using Fin.induction with
  | zero => rw [h₀, Fin.partialSum_zero]; exact hasRank_quot_top ..
  | succ i ih =>
    rw [Fin.partialSum_succ]
    exact ih.nested (hr i) (step i)

lemma eq_of_le {x y : FlagPoint R M w} (h : ∀ v, x.F v ≤ y.F v) :
    x = y := by
  refine FlagPoint.ext (funext fun v => le_antisymm (h v) ?_)
  have hi := (x.hasRank v).injective_of_surjective (y.hasRank v)
    (Submodule.factor_surjective (h v))
  intro z hz
  have hz' : (y.F v).mkQ z = 0 := by simpa
  rw [← Submodule.factor_mk (h v), ← map_zero (Submodule.factor (h v))] at hz'
  simpa using hi hz'

end OAI.NumberTheory.Langlands.FlagPoint
