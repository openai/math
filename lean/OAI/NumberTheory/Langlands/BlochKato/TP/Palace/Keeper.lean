module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Harbor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Tiller
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Finite

/-!
# Reach keeper

The Arch solution rank bound (pre-saturation), and ferrying
the actual local Arch data into the adiabatic comparison
when the bound is met.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Scale Studio Gait Crown

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Keeper (R : Rates K) : Prop where
  pilots :
    ∀ {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
      {B : Braid D dye} {T : TanShift D.E} {U : Zoom T.target}
      {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
      {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
      {rot : Rotor K p J}
      {h : (W.aura (T.zoom U)).Sound R},
      Powered R → Charged R W ℓ S → Sailing rot ℓ →
      (window S).Nonempty →
      Visit.Apparent (D.baseline S) B T (rot.radar R S) →
      ∀ (a : Axes D.b) (f : Orb h ℓ S),
        (((D.baseline S).orchestra B T (rot.radar R S)).auditorium a.J).rank ≠ ⊤ ∧
          ∃ seat, Tiller a f rot ((D.baseline S).moor B T (rot.radar R S) a.J U) 0 seat

theorem Keeper.keeps {R : Rates K} (kp : Keeper R) :
    ∀ {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
      {B : Braid D dye} {T : TanShift D.E} {U : Zoom T.target}
      {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
      {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
      {rot : Rotor K p J}
      {h : (W.aura (T.zoom U)).Sound R},
      Powered R → Charged R W ℓ S → Sailing rot ℓ →
      (window S).Nonempty →
      Visit.Apparent (D.baseline S) B T (rot.radar R S) →
      ∀ (a : Axes D.b) (f : Orb h ℓ S),
        Harbor U
          (((D.baseline S).orchestra B T (rot.radar R S)).auditorium a.J)
          (f.gaze a rot).mass
          (Ferry a f rot ((D.baseline S).moor B T (rot.radar R S) a.J U)) := by
  intro D dye W B T U ℓ S p _ J _ _ rot h pw ch sa win av a f
  let arch := ((D.baseline S).orchestra B T (rot.radar R S)).auditorium a.J
  obtain ⟨fin, _, t⟩ := kp.pilots (U := U) pw ch sa win av a f
  have len := arch.temp_length U fin
  obtain ⟨le, bind⟩ := t.sails (arch.temp_stone U fin) (len.trans_ne fin)
  exact ⟨fin, len.ge.trans le, fun ge ↦ bind (ge.trans len.ge)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
