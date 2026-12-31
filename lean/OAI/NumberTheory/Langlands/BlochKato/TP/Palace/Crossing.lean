module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.SwellRow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Emit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery

/-!
# Moving intertwiners across tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Scale Studio Gait Amp
open scoped TargetRingTC

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- May act by the coefficient change on a single edge comparison at zoom. -/
structure Crossing (R : Rates K) : Prop where
  carries :
    ∀ {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {d : Desk K}
      {B : Braid D dye} {T : TanShift D.E} {U : Zoom T.target}
      {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
      (I : Batch) (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
      {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
      {L : Type} [Fintype L] [DecidableEq L]
      {src : Rotor K p L} {rot : Rotor K p J},
      Charged R W ℓ S → d.Plays D S → Sailing src ℓ → Sailing rot ℓ →
      ∀ {M : Matrix J L ℝ}, (∀ z, rot.X z * M = M * src.X z) →
      ∀ {x y}, x ≠ y → ∀ {l k}, Gait.Drive l k →
      ∀ {a b u v},
        Swells U I (fun n ↦ B.cloud T (d.page x (k n))) M a u →
        Swells U I (fun n ↦ B.cloud T (d.page y (following l k n))) M b v →
        a ∈ U.ice (d.rack B T I L x k) room →
        b ∈ U.ice (d.rack B T I L y (following l k)) room →
        d.Match (bat.fleet.roll src) x y l k
          (d.emit B T U W R I x k a) (d.emit B T U W R I y _ b) →
        d.Match (bat.fleet.roll rot) x y l k
          (d.emit B T U W R I x k u) (d.emit B T U W R I y _ v)

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
