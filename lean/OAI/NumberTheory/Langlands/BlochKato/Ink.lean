module

public import OAI.NumberTheory.Langlands.BlochKato.Stencil
public import OAI.Analysis.Langlands.Age.Mask
public import OAI.NumberTheory.Langlands.BlochKato.Script

/-!
# Writing the pulse prescriptions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {L : Type} [Fintype L]
  {Y Z : ALab finiteKit}

namespace Script

/-- Positive translation-invariant script on an additive register. -/
structure Positive {D : Section.DivSys} (Y : ALab finiteKit) (s : Script D Y.lab) : Prop where
  nonneg : 0 ≤ s
  invariant (a b u : Y) : s (a + u) (b + u) = s a b

end Script

namespace Stencil

open Analysis.Langlands

variable (S : Stencil G L) (B : Surface G)
  {A : Lab finiteKit}

/-- A family of tones indexed by the coarse label, at relative slot `f`. -/
def relInk (f : Age G) (t : L → Tone A) : Script B.D A :=
  Script.chart (fun l => B.rel (f.mask (S.clopen l))) t

/-- Write the relative prescription. -/
def ink (p : Pulse G L Y Z) : Script B.D Y.lab :=
  S.relInk B p.age p.tone

variable {ι : Type} [Fintype ι] {Z : ι → ALab finiteKit}

/-- Combine nonnegative prescriptions by lattice supremum, with default zero. -/
def chord (p : (j : ι) → Pulse G L Y (Z j)) : Script B.D Y.lab :=
  fun a b =>
    (Finset.univ : Finset (Option ι)).sup'
      Finset.univ_nonempty fun
      | none => 0
      | some i => S.ink B (p i) a b

end Stencil

end OAI.NumberTheory.Langlands.BlochKato
