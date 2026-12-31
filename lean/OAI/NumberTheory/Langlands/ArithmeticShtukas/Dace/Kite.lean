module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide

/-!
# A lamp over one room: visits seen through a scanner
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

abbrev atelier := (book a t).studio

abbrev Tracer {ι : Type} [Fintype ι] (d : ι → ℕ) (s : Lab.Stencil ι t.face) :=
  (atelier a t).test.Pencil d s

variable {a t} {ι : Type} [Fintype ι] {d : ι → ℕ} {s : Lab.Stencil ι t.face}

variable (p : Tracer a t d s)

abbrev slot (z : Probe.Line ℚ d) : JointTest a t := p.f.obj z

variable [CanvasLaw] (D : MintHere a)

abbrev light : Light (jointDock a t).D D.metal d :=
  (atelier a t).lamp _ .direct D p

abbrev expose (z : Probe.Line ℚ d) :
    Light.trace (light p D) z ≅ view D (slot p z) :=
  (atelier a t).lampTrace _ .direct D p z

abbrev searchlight : Beam a t D.metal (ι → ℚ) :=
  ⟨fun z => Light.trace (light p D) (Probe.bundle d z)⟩

def Polished (a : Room K r) (t : Twin) : Prop :=
  ∃ b, (atelier a t).Valid t.face.cone b

omit [CanvasLaw] in
theorem polished [DayLaw] [CastLaw] (k : Rigged a t) : Polished a t := by
  obtain ⟨_, g⟩ := k
  obtain ⟨_, _, _, h⟩ := g.age
  exact ⟨_,h.prod.valid⟩

variable (h : Polished a t) {D} (m : D.Good 1)
include h m

theorem shines : Light.Shines (light p D) t.face.cone s (jointDock a t).price 1 :=
  h.choose_spec.shines _ m _

theorem good_scan [ScannerLaw] (enters : s.route.Enters (Lab.orthant ι) t.face.cone) :
    ((searchlight p D).scan atTop).Good := by
  apply ScannerLaw.good (j := light p D) m.metal
  intro z hz
  have hy := enters.maps hz
  exact ⟨_,_,(h.choose_spec.ready.complete .direct hy).direct trivial,
    (shines p h m hz hy).shows m.metal⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
