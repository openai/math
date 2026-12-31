module

public import OAI.NumberTheory.Langlands.MotionContact

/-!
# Absence of zero-time contact at archimedean place
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

class ArchNoZero : Prop where
  eq_zero (x : PlacePt K) {v} : x.rational = .infinite v → x.contact {z | z.1 = 1} = 0

