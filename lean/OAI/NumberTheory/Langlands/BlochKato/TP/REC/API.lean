module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Book
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gambit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Snip

/-!
# Reconstruction scope and hypothesis checklist

Target API for Crown Regalia. Not a proof; not needed for primary path.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] [DecidableEq J]

structure Rig (p : Panel K) (S : Finset (Place ℚ)) (M : Roll F J) (spin : F.Spin) : Prop where
  finite : ∃ v ∈ S, v ≠ Arc.archPin
  positive : p.OK
  use : p.Use F
  league : M.League S spin
  snip : F.Snip S

variable (K) in
class API : Prop where
  book {p : Panel K} {I : Batch} {E : Point} {J : Type} [Fintype J] [DecidableEq J]
      {F : Fabric E.R (HD I K)} {S : Finset (Place ℚ)} {M : Roll F J} {spin} :
    Rig p S M spin → Book E p.b S M spin

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
