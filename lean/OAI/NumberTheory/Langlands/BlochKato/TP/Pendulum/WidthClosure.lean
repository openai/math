module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Curtain.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Drive
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaClosure

/-! # Pendulum: width laws for TP solutions -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

open Studio Gait
set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J}

theorem curtain (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (B : Braid D dye) (T : TanShift D.E) :
    Curtain B T (rot.radar R S) S := by
  exact drive (fun _ pl => Capstone.X.recovery pw ch sa pl B T)
    (Width.law pw ch sa B T)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum
