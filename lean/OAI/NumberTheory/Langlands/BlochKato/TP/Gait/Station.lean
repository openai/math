module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Power
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Read
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.API

/-!
# Assay input assumptions
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio CX REC Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] [DecidableEq J]
  {F : Fabric R (HD I K)}

structure Station (p : Panel K) (d : Desk K) (M : Roll F J) (spin : F.Spin) : Prop where
  rig : Rig p d.S M spin
  valid : d.Valid
  base : p.b = d.b
  paid {x y} (ne : x ≠ y) {l k} : Drive l k → d.Paid F x y l k

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
