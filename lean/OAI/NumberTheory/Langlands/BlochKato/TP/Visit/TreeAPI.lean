module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APISun

/-!
# Tree: blindness on a width-one pair

Auxiliary problem for Archimedean visibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Studio Gait

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (r : Echo.Radar K J)

/-- On a pair of axes of width one, a solution blind on both axes is zero. -/
def Topples : Prop :=
  ∀ (y z : ℕ), y ≠ z → d.width y = 1 → d.width z = 1 →
    ∀ a ∈ ((d.orchestra B T r).auditorium {y,z}).tame,
      (∀ j, d.Blind B T y (fun k => a y k j)) →
      (∀ j, d.Blind B T z (fun k => a z k j)) →
      a = 0

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit
