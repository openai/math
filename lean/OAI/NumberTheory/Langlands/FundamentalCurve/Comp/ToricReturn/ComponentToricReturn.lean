module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Framing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes

/-!
# The toric return theorem

`fc:component:return:return` in the framing convention of
[`Framing`]. Any choice of sector assignment meeting this
criterion is allowed; and such assignments exist.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Toric OC

/--
Toric return and uniform comparison, at **any** finite level.

Given any frame at a split prime r with sector assignment s, choosing
arbitrary sector scores δ of mean zero, all different, the slot
comparison technique yields both `ReturnI` and `ReturnII`.
-/
def ToricReturn : Prop :=
  ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid] (q : LieQuotient T.K) [Fintype q.G],
  (pool q).Infinite ∧
  ∀ r ∈ pool q,
    (∃ s : B.P.Eval r → q.G, Framing q s) ∧
    ∀ s : B.P.Eval r → q.G, Framing q s →
      ∀ {E : Base} [E.Valid] {g} (d : E.Dual B g),
      (∃ v, Placement d s v) ∧
      ∀ v, Placement d s v →
        ∀ δ, Function.Injective δ → ∑ i, δ i = (0 : ℝ) →
        let S := (⟨r,v,δ⟩ : SectorRay E q.G)
        let σ := pool q \ {r}
        S.Good ∧
        ∀ {scale} (j : Realization scale E),
          ReturnI (axes j) S σ ∧ ReturnII (axes j) (brackets j) S σ ∧
          ∀ P : E.R.Bundle, P.Neutral → P.rank = 1 →
            ReturnI ((axes j).pad P) S σ ∧
            ReturnII ((axes j).pad P) ((brackets j).pad P) S σ

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
