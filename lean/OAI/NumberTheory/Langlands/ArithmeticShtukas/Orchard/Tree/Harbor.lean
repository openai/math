module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Stationary

/-!
# Regular near missions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree

open Filter _root_.Topology LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
variable [GenericKit.{0}] {B : Backdrop} {X : WireSys B.N}
variable {c : County g K I}

variable (t : Tree g K B X)

abbrev anchor (d : Index g K) {y} (z : Terrain (t.scope d) y) :
    Mission X (t.o d) (t.scope d) y :=
  .stationary (t.turn d) z

abbrev moored (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (w : c.Port) (h : w.d.p ∉ g.S₀) :
    Mission.Run (fun _ : I => X) (t.o ⟨w.d,h⟩) (t.scope ⟨w.d,h⟩)
      (fun _ => w.profile (t.scope ⟨w.d,h⟩)) :=
  fun i => t.anchor _ (w.terrains _ x i)

open Tender
variable [VelocityKit.{0}]

lemma anchor_tender (d : Index g K) {y} (z : Terrain (t.scope d) y) :
    (t.anchor d z).tender = t.check d z :=
  funext fun _ => funext fun _ => funext fun _ =>
    propext (Mission.tender_stationary ..)

lemma hike_moored (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (w : c.Port) (h : w.d.p ∉ g.S₀) :
    hike (t.moored x w h) = t.port x w h :=
  funext fun _ => t.anchor_tender ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree
