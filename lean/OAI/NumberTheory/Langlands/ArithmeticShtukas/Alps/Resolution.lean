module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Turn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Test
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingSummons.Closing
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Irrigation

/-!
# Paid resolution and reversibility

Prepare the soil as in `Arena.Radish.varietal` (`Thyme`).
Here we use the two-hedge solver:
* In a drain it gives units at the high station and equations at the
  low station. The direct motion transports sown units to low.
  Thus use stripping to turn that same motion.
* For a deck climb use the solver just at the destination station.
  Thus we can resolve the inclusion using cofinality.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory LatticeModifications Place Supply PIT Cart
open scoped Ac

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}

namespace Arena.Closing

variable {I D ι : Type} [AddCommGroup D] {U : UFrame I} {x : Rise l y I}
variable {a : Arena x t s U f D ι} {β : a.Ballot} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}
variable (h : a.Closing β L)
include h

lemma hedge_basic : a.hedge.Basic :=
  ⟨(h.basic β).guard,h.year.scenery.regionSeed⟩

lemma hedge_soil : a.hedge.Soil :=
  .mk_stocked (h.basic β).stock h.year.scenery.rolesSeed.has

end Arena.Closing

variable [JacketKit]
variable [SealLaw] [CastLaw] [CanvasLaw] [ClosingSummons] [TwinSolver]
variable {Flt : Fleet B.rates p} {μ : Mist l y t} {c : t.DayRights s l y Flt}
variable {z : Island l y} {R : Wall.Roster} {K : Wall.Shape R} {Q : Wall.Counter K f}
variable {Z : Finset ℕ} {τ : Type} {L : Legend l y Z τ}
variable {M : Maze t c.mood z L Q}
variable (sep : ∀ z, Display.Separable z t.pod)
variable (snow : Snowman c μ)
variable (pay : M.Finance c.amber.valid)
include sep snow

lemma align [CorniceKit] : Aligner μ c pay where
  climb := by
    intro _ U k _ _ _ h h' u inc sub agr co a d
    have close0 := ClosingSummons.paid sep snow pay _ h
    have close1 := ClosingSummons.paid sep snow pay _ h'
    have prod0 := (close0.polished u).toProduction
    have prod1 := (close1.polished u).toProduction
    let low := (pay.paid _ h').bill (pay.paid _ h').beta u
    have give : low.Setup → low.Setup → ∃ T, TwinTest low low T :=
      TwinSolver.solver sep snow pay _ h' h' (fun _ => le_rfl) u
    obtain ⟨T,w⟩ := give prod1.toSetup prod1.toSetup
    have green := w.greenery prod1 close1.hedge_basic close1.hedge_soil (w.sprouts prod1) False
    have like := ((CorniceKit.cornice snow sep).incl (pay.paid k h).rd (pay.paid _ h').rd k.H
      h.toStatus h'.toStatus sub agr).2
    have r := Rise.RawD.retains_of_cofinal _ _ _ h.toStatus h'.toStatus sub co like
    have hor := (inc.shelters r close0.year.scenery.rolesSeed.has
      (Grove.Green.solvent green)).resolves
    exact ⟨turn_of_resolves (trim prod0) prod1 d (DG.Graph.Rep.resolves_box _ hor), _, hor⟩
  drain := by
    intro _ U k _ _ h h' n u _ a d
    have close0 := ClosingSummons.paid sep snow pay _ h
    have close1 := ClosingSummons.paid sep snow pay _ h'
    have prod0 := (close0.polished u).toProduction
    have prod1 := (close1.polished u).toProduction
    obtain ⟨T,w⟩ :=
      TwinSolver.solver sep snow pay k h h' n u prod0.toSetup prod1.toSetup
    have narrow := (pay.paid k h).rd.sheds c.amber.valid U n
    have s := sprouts_widen (H := (pay.paid _ h').hedge) narrow (direct_walk d) w.permits
      (w.sprouts prod0)
    have green := w.greenery prod1 close1.hedge_basic close1.hedge_soil s True
    have hor := (green.strips (H := (pay.paid _ h').hedge)
      close0.hedge_basic.guard narrow).widen_resolves
    exact ⟨turn_of_resolves (trim prod0) prod1 d (DG.Graph.Rep.resolves_box _ hor), _, hor⟩

end

public theorem alignerKit_open [SealLaw] [CastLaw] [CanvasLaw] [ClosingSummons]
    [CorniceKit] [TwinSolver] : AlignerKit where
  align sep snow pay := align sep snow pay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
