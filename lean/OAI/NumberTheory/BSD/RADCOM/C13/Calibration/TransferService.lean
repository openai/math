module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Defs

/-!
# Transfer from marker-only slice to mixed module
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet
open scoped Quaternion

variable {T : Tower} {C : Sheet}
    [C.Tensor] [C.Rectangle]
    {d : ℕ} (M : Marks d) (ta tw : ℚ)

/-- A marker domain, above cutoffs. -/
abbrev tail : Set (HMat ℕ) :=
  mixedDom M.markers ∅ (M.tail ta tw)

/-- Cut compares on diagonal marker widths to a given cut tensored
with a fixed spectator, under a given isomorphism. -/
structure From (A : Pen T C) (S : C.Ob) (e : HMat ℕ → C.Arr)
    (X X₀ : HMat ℕ → C.Cut) : Prop where
  lex : A.LexCut X
  diag {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    let b := M.diag a w
    (e b).map (X b) = (X₀ b) * S.full


class TransferService : Prop where
  transfer {T : Tower} [T.Laws] {W : Coh} [W.Linear KB]
      {d} {M : Marks d} {ta tw} {A P : Pen T W.G} {u} {Y : Tests T W.G}
      {S : W.G.Ob} {e} {X l r X₀ l₀ r₀ : HMat ℕ → W.G.Cut}
      {ε : ℝ} {q : ℍ} :
    M.Valid → Y.Good →
    A.IsMixed M.markers u (M.tail ta tw) →
    P.IsMixed M.markers ∅ (M.tail ta tw) →
    A.IsoOn (P.tensR S) e (tail M ta tw) →
    From M ta tw A S e X X₀ → From M ta tw A S e l l₀ → From M ta tw A S e r r₀ →
    Calibrated P Y M ta tw X₀ l₀ r₀ ε q →
    Calibrated A Y M ta tw X l r ε q

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
