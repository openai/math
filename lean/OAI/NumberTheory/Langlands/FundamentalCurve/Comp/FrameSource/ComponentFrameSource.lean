module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Framing

/-!
# Obtaining toric frames from finite levels
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Filter

/-- At a finite straight level, split primes in use are abundant;
and at each split prime there are frames. For any frame sector
assignment, we can make a toric frame (`Shirt`) with it. -/
class FrameSource : Prop where
  frames {E B : Base} [E.Valid] [B.Valid] [E.R.Coherent]
    {g} (d : E.Dual B g)
    (T : Tower B) [T.Valid] (q : LieQuotient T.K) [Fintype q.G] :
    Pulse (pool q) (Nat.card q.G) ∧
    (∀ᶠ p in cofinite, ∀ e, (T.motion q).h p e = 1 → p ∈ pool q) ∧
    ∀ r ∈ pool q,
      (∃ s : B.P.Eval r → q.G, Framing q s) ∧
      ∀ s : B.P.Eval r → q.G, Framing q s →
      (∃ v, Placement d s v) ∧
      ∀ v, Placement d s v →
        ∀ δ, Function.Injective δ → ∑ i, δ i = (0 : ℝ) →
        ∃ (L : ℝ) (Y : Yard E L) (u : Shirt Y q.G),
          u.Valid ∧ u.ray = ⟨r, v, δ⟩ ∧ u.split = pool q \ {r}

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
