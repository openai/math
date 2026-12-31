module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Housing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Fee
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.BoardGoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Berth.Report

/-!
# Poster syntax
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

/- Final billing dossier. -/

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology UpperHalfPlane

abbrev Partnering (Y : Cast) :=
  ∀ f : ℝ, Floor f → Replay.Partner Y.C f

/-- A single side's closing dossier. -/
structure Poster (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (d : ℕ) (X : Cast) where
  sonar : Sonar d X.base.toDial
  house : House W X.base.toDial
  earnings : W →ₗ[ℝ] (X.O.Act → ℝ)
  chalk : Index → W →ₗ[ℝ] (X.C.Act → ℝ)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {d : ℕ} {X Y : Cast}

abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Base.berth (x : Base) : Berth :=
  ⟨x.slot, x.toDial, 𝟭 _⟩

variable [Probe.PricingAPI]

structure Poster.OK (L : Sweep.Grid) (s : Poster W L.d X) : Prop where
  bright : X.Bright
  light : X.Light L
  paid : Paid X s.earnings s.chalk
  wages (w) : s.house.fee w = s.earnings w
  fair (w) : Fair _ (s.house.fee w)
  integral : X.base.Q.IsIntegral
  report : X.base.berth.Reporting s.sonar

def Poster.Finale
    (s : Poster W d X) (last : Partnering X) : Prop :=
  ∀ f hf, let P := last f hf
    P.Rectangular ∧ P.Armed ∧ P.duo.Pairable ∧
      ∃ c > (0:ℝ), ∀ r, IsCharge r →
        r ∈ Submodule.span ℝ (Set.range (fun p : Index × W => s.chalk p.1 p.2)) →
        ∀ k > 0, (∀ V, |r V| ≤ k * (X.C.P I).mass V) →
          P.Good r (c*k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
