module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Challenge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Ink
public import OAI.NumberTheory.Langlands.ED.Code.Infinite

/-!
# Script engine: interface

From joined arithmetic boards to a spectral world. `API` takes as parameters

* ED laws
* spectral extension under a price hypothesis
* padding
* arithmetic boards
* budget recovery.

Closure file: `OAI.NumberTheory.Langlands.BlochKato.TP.Script.Closure`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands

open Registry Spec Pad Join ED

def Environment.setup {P V : Type} [AddCommGroup P] [Lattice P]
    (E : Environment P V) (b : Piers P) (h : V → ℝ) : Setup P V :=
  ⟨E, h, fun x => b.pin (Pin.log x)⟩

def API : Prop :=
  ∀ [Division] [TorsionData] [TorsionLaws] [Code.Phases] [Code.InfiniteLaws]
    {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
    [AddCommGroup V] [Module Torsion.P V]
    {R : LAND.Region} {Good : (A : Type) → [Ring A] → Prop}
    {E : Environment P V} {b : Piers P} {h : V → ℝ}
    {pin : Pin →ₗ[ℝ] P},
    Engine Good →
    (∀ c : Script.StageCat, R c.cat → ∀ X : c.cat, 0 < len c.cat X → Good (Mor X X)) →
    Formation →
    (∀ p, b.mass p = Poles.width p) →
    (∀ r, b.pin (r • Pin.H) = Poles.strip r) →
    (∀ p, b.pin p = pin p) →
    Scales h →
    E.Ready R b h →
    UpgradeTask (E.setup b h) →
    ∀ w : Widths, ∃ W : World (Chart.ofPoles P) w h,
      Engraved (E.setup b h) W ∧ Local.Billed W.B W.E pin

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
