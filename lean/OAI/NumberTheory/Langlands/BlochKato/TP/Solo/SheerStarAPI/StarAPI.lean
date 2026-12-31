module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StarAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Tie
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Cord

/-!
# Star propagation for transverse compression
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio Scale CX
open scoped Studio.Slices

/--
Supplement to `Studio.StellarAPI`: in the same propagation configuration,
if we have matched lengths and transversality also in the rectangular case,
then transversality propagates to degree two on all fans in range.

See `Star` for proof closure and `StarProof` for explanation.
-/
class SheerStarAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] : Prop where
  sheer {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
    {ι τ L : Type} [Fintype ι] [Fintype τ] [Fintype L]
    {k : Rack ι τ m} {p : Panel K} {x y : ℕ} {W : HB I} {r : HP I K}
    {u : Cord X.F τ L} {π : Cord P.F L τ}
    {s : Finset ℕ} {J : Set (HD I K)} {d : HD I K} :
      Stellar.Config k p x y W r → Steady X u → Steady P π → Firm u →
        (∀ {e}, Angle p x y W ∅ e → 1 ≤ (p.bed I).w e x →
          Sheer k u π ∅ e 1 ∧ Tie E (P.dot ∅ e 1) (X.dot ∅ e 1)) →
        Fanout p x y s J → Angle p x y W s d → Sheer k u π J d 2

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
