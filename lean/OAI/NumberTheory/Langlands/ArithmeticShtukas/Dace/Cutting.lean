module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Kite

/-!
# The roll and film on core vertices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable (a) (t : Twin)

abbrev forest := a.bow.lot t.face (joint r)
abbrev allFees (_ : Idle) := True
abbrev trunks := (forest a t).core.seeds allFees
abbrev cutting := (forest a t).take allFees
abbrev logbook := (jointDock a t).screen.key .direct

def Timber : Prop :=
  (jointDock a t).scene.Dense .direct (cutting a t)

variable {a t}

abbrev trunk (v : JointWord a t) : (trunks a t).Obj :=
  (a.bow.core v (Brine.Bark.unit a.br), 0)

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {s : Lab.Stencil ι t.face}
variable (p : Tracer a t d s)

abbrev coreFilm := ((atelier a t).film p).pre (cutting a t)
abbrev glowing (D : MintHere a) := (coreFilm p).post D.up

lemma glowing_positive (h : (atelier a t).High p) (D : MintHere a) :
    (D.metal.portrait d).Positive (glowing p D) where
  live _ := h _
  ok := (h.positive D).ok

variable (v : JointWord a t) (z : Probe.Line ℚ d)

lemma trunk_live : day (slot p z) (header v) ↔ (coreFilm p).live (trunk v) z :=
  day_iff _ (heartwood v)

abbrev sap := lot (canon a t) (slot p z) (heartwood v)

abbrev costAt := price (slot p z) (header v)

variable [CanvasLaw] {D : MintHere a} (x : DrawHere a t D)

abbrev barkFrame : Light.Frame (light p D) (glowing p D) (logbook a t) :=
  (Studio.Sightline.frame x p).fpre (cutting a t)

lemma barkFrame_iso (hv : day (slot p z) (header v)) :
    (barkFrame p x).iso (trunk v) z ((trunk_live p v z).mp hv) =
      (expose p D z).app _ ≪≫ see (v := heartwood v) (p := slot p z) x hv :=
  Studio.Sightline.frame_iso (U := atelier a t) (L := t.face.cone) (m := .direct) (Y := D) p x
    (vertex (heartwood v)) z ((trunk_live p v z).mp hv)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
