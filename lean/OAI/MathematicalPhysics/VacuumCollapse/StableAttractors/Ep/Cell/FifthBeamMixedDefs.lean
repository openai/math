module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotMixed

/-!
# Charge bookkeeping

Degree and complex scaling laws for squarefree coefficients of the
cell computation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
public section

open Fifth
open Far (Word Charge)

variable [Epoch]

@[expose] section

/-- Projected word carried by one harmonic. -/
def note [Cur] (c : Cell) (j : Addr) (n : ℤ) : Word :=
  (book.recipe c.vertex).proj (Far.single j n)

/-- One degree on inputs to a field computation. -/
def PureFeed (c : ℋ Cell) (slots : ℋ (Finset Addr))
    (w : ℋ Word) (u : ℋ Feed) : Prop :=
  ∀ j : ℋ Addr, Ev (j ∈ slots) → ∀ n : ℋ ℤ,
    Ev (c.note j n ≠ w) → K.Vanish (u j n)

/-- And on results. -/
def PureEntry (c : ℋ Cell) (w : ℋ Word) (z : ℋ Entry) : Prop :=
  ∀ q : ℋ Charge, Ev (q ∈ carrier.charges) →
    Ev (c.key q ≠ w) → (view c).Null (z q)

/-- Law at fixed LF for polarization in trace inputs (at zero).
Two arguments to accommodate joint variation of actual and
comparison inputs; for one-input computations we'll ignore the
second argument. -/
structure Mixes (c : ℋ Cell) (slots : ℋ (Finset Addr)) (e b : ℝ)
    (L : ℋ (Feed → Feed → Entry)) : Prop where
  degree {ι : Type} [Fintype ι]
      {w : ℋ (ι → Word)} {u v : ℋ (ι → Feed)}
      (hu : ∀ i, Fed slots e b (u i)) (hv : ∀ i, Fed slots e b (v i))
      (du : ∀ i, PureFeed c slots (w i) (u i)) (dv : ∀ i, PureFeed c slots (w i) (v i))
      (s : Finset ι) :
    PureEntry c (∑ i ∈ s, w i) (K.mix (fun t => L (∑ i, t i • u i) (∑ i, t i • v i)) s)

  scale {ι : Type} [Fintype ι]
      {u v : ℋ (ι → Feed)}
      (hu : ∀ i, Fed slots e b (u i)) (hv : ∀ i, Fed slots e b (v i))
      {z : ℋ (ι → ℂ)} (hz : ∀ i, K.Bd 0 (z i))
      (s : Finset ι) :
    (view c).EnvNull carrier
      (K.mix (fun t => L (∑ i, t i • (z i • u i)) (∑ i, t i • (z i • v i))) s -
        (∏ i ∈ s, z i) • K.mix (fun t => L (∑ i, t i • u i) (∑ i, t i • v i)) s)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
