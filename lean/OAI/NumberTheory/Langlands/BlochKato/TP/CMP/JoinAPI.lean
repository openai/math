module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Green

/-!
# Interface: join consequences

`JoinAPI.edge` detects a formal edge cocycle by reading on one firm test
per edge; no higher firm faces are needed. The amp estimate `JoinAPI.amp`
only uses arithmetic through abstract Green hypotheses. See `JoinClosure`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function

open scoped ENNReal

class JoinAPI : Prop where
  pad (lo hi height b h : ℝ) (lt : lo < hi) (ht : 0 < height)
    (mass : b < (hi-lo)*height) (short : hi-lo < h) :
    ∃ w : Win, b < w.mass ∧ w.Short h ∧
      ∀ x, 0 < w x → lo < x ∧ x < hi ∧ w x ≤ height
  edge {R : Type} [Ring R] (X : Sys R Area) {b h} (p : X.Palm b h)
    (J : Finset ℕ) (many : 3 ≤ J.card)
    (x : X.block J) (cycle : (X.block J).d x = 0) (deg : (X.block J).p 2 x = x)
    (pad : ℕ → Win) (small : ∀ i ∈ J, (pad i).Short h)
    (mass : ∀ i ∈ J, b i < (pad i).mass)
    (tests : ∀ i ∈ J, ∀ j ∈ J, i < j → ∀ hs : Live ↑J {i,j},
      ∃ D : Fan, ∃ e : D.face = {i,j},
        (∀ z : Box, z.a i < pad i (z.t i) → z.a j < pad j (z.t j) → z ∈ D.mask) ∧
        X.res (Fan.area_le_full.mpr e.ge) (x {i,j} ⟨hs⟩) = 0) :
    x = 0
  finite {E : Point} {h : ℝ} {ι : Type} [Fintype ι] (N : Net E.R h ι)
    {P : Sys E.R Area} {L : ι → Sys E.R Area} {pay} (model : N.Model P L pay)
    {b} (pp : P.Palm b h) (lp : ∀ v, (L v).Palm b h)
    (g : N.Green b) (d : ℕ) :
    E.length (P.formal.H d) ≠ ⊤
  amp {A} (thin : Thin A) (m : ℕ → ℝ)
    (d : ℕ) (hd : 3 ≤ d) (ε : ℝ) (ep : 0 < ε) :
    ∃ H : ℝ, ∀ {E : Point} {h}, H ≤ h →
      ∀ {ι : Type} [Fintype ι] (N : Net E.R h ι)
      {P : Sys E.R Area} {L : ι → Sys E.R Area} {pay}, N.Model P L pay →
      ∀ {b}, Stock b → P.Palm b h → (∀ v, (L v).Palm b h) →
        N.Green b → N.Pressure b m A → ∀ q : ι,
        E.length (P.formal.H d ⧸ ((pay q).formal.H d).range) ≤ ENNReal.ofReal ε

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
