module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fanout
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gamma

/-!
# Star propagation principle

The goal is degree-two isographs on all stars
in range, granted degree-one isographs at the vertex with hub width
sufficiently positive (here ≥1).
Proof: `stellar` in `StarClosure.lean` gives `StellarAPI` under explicit assumptions
on the ambient K.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
  {ι τ : Type} [Fintype ι]

namespace Stellar

/-- Uniform data for propagation from the vertex case. -/
structure Config (k : Rack ι τ m) (p : Panel K) (x y : ℕ) (W : HB I)
    (r : HP I K) : Prop where
  ok : p.OK
  u : p.Use U.F
  pUse : p.Use P.F
  xUse : p.Use X.F
  ne : x ≠ y
  one : 1 ≤ W
  laid : Laid I.all W
  fee : k.r = mark x r
  cost : r.width ≪ₙ 1
  cut (A) : k.cut A = seam x y A
  pencil {A} : k.allowed A → ∃ π, Pencil π p.P A
  rect {d} : Angle p x y W ∅ d → 1 ≤ (p.bed I).w d x →
    k.Connect ∅ d 1 ∧ k.Ports ∅ d 1

end Stellar

variable (K) in
class StellarAPI : Prop where
  fire {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
    {ι τ : Type} [Fintype ι]
    {k : Rack ι τ m} {p : Panel K} {x y : ℕ} {W : HB I} {r : HP I K}
    {s : Finset ℕ} {J : Set (HD I K)} {d : HD I K} :
      Stellar.Config k p x y W r → Fanout p x y s J → Angle p x y W s d →
        k.Connect J d 2 ∧ k.Ports J d 2

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
