module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Label.Pace

/-! Epoch dues *are* the marker gauge simultaneously on all dust labels. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Lander
namespace Solvent
variable {i : I} {b : Terrain l y} (z : Solvent f d r e n i b)
variable [SprintKit] (pos : 0 < S.clock.totalDim)
include z pos

lemma auction :
    ∀ᶠ j in (atmo d i).f,
      ∀ (R Y μ), TestWord f (d.tray j).kit R Y μ →
        ∀ a, Label ((d.tray j).cell Y) a →
          dues x.host (liveZoom d.tray) a B j = (r.scale j).unit μ := by
  have aligns : ∀ᶠ j in (atmo d i).f, (B.fuel S).Aligned (agendaRates x.host j) (d.tray j) :=
    (SprintKit.sprint z.bill.race pos (z.bill.climate.valid z.bill.on).s.hues).2
  filter_upwards [aligns, z.rated] with j ok rated R Y μ g a L
  have name := z.status.valid.tray_names j
  have eq := L.unit ok.sorted name g
  rw [ok.unit rfl (L.sub (name.fits g.valid))] at eq
  rw [dues, Terrain.bounty, Terrain.unit_withZoom]
  refine eq.trans ?_
  refine ((B.fuel S).regulator_unit (agendaRates x.host j) (d.tray j) μ).symm.trans ?_
  exact Finset.prod_congr rfl (fun _ h => (rated _ (g.valid (g.marked.subset h))).symm)

end Solvent
end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
