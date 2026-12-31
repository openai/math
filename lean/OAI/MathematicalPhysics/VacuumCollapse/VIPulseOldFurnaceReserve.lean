module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Filling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelCottonDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryComplete
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelCePersistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Integral

/-!
# Reading out a filling

Convert solutions of the Cartan system (reference or perturbed) stored
by news evolution to the geometric interface used for the old pulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace BlackHoleFormation.Pulse.Old

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace Furnace
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

section

open SmoothBranching.Cartan SmoothBranching.News SmoothBranching.NP.G SmoothBranching.Ultra

structure State where
  f : News
  A : Conn
  I : V 4 → V 6

/-- Output, with the fixed marking of the reference cone. -/
def State.fill (s : State) : Filling where
  g := toMetric s.A
  Ω := omegaOf s.I
  d := Alt.Cotton.sectionsW s.A s.I
  shear := dataS s.f
  f := s.f

def center (r : Rig) (k : Reference) : State := ⟨k.f, r.A0, r.I0⟩

/-- A cap solution in the fixed marking of the reference cone. -/
abbrev Sound (r : Rig) (k : Reference) (s : State) : Prop :=
  Alt.Seal r k s.f s.A s.I

variable {r : Rig} {k : Reference}

lemma sound_center [IntegralAPI] (hr : r.Good) (hk : k.Valid r) :
    Sound r k (center r k) := hr.seal hk

namespace Sound

variable {s : State} (h : Sound r k s) {z : V 4}
include h

omit h in
lemma inside_ne (hz : z ∈ inside) : z ≠ 0 :=
  fun he => hz.1.ne (he.symm ▸ origin_scri.1)

variable [GAPI] [GeometryAPI] [SurfaceAPI] [Lor.PathTheory] [Lor.LimitAPI]

lemma good : s.fill.Good r k.z where
  chart := by
    have hc := h.cap
    refine ⟨(Alt.Seal.collar _ k _ _).U, hc.toValid, fun _ hi => ?_⟩
    obtain ⟨ha, hb, hd⟩ := h.rig.interior_iff.mp hi
    exact (hc.boundary _ ha hd).resolve_left fun he => hb.1.ne he.1
  temporal := h.temporal
  face hz := ⟨h.metric_eq hz, h.derivative hz⟩
  cd_d hz hn := (h.divide hz hn).mono fun _ hz => hz.1
  divided hz hn := h.weyl_divided hz hn
  frame := ⟨_, _, h.round⟩
  smooth_shear := h.decay.shear_spec.1
  smooth_news := h.decay.1
  primitive := h.decay.shear_spec.2
  data_vac := smoothVac_dev h.cap.dev

end Sound
end

section

open SmoothBranching.Cartan SmoothBranching.Ultra SmoothBranching.NP.G SmoothBranching.NP.SE SmoothBranching.NP.WP SmoothBranching.NP.WP.Buffer

variable {r : Rig} {k : Reference}

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Batch.state (b : Batch) (a : SE.Seed r k) : State :=
  ⟨a.f, total r b.u, b.I⟩

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Batch.fill (b : Batch) (a : SE.Seed r k) := (b.state a).fill

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Stored.sound [Profile] {P : Buffer r} {a : SE.Seed r k} {b : Batch}
    (h : Stored P a b) : Sound r k (b.state a) := h.sealed

structure Drift (ε : Hy ℝ) (a : Hy (SE.Seed r k)) (a₀ : SE.Seed r k) : Prop where
  radius : Ev (a.ρ = a₀.ρ)
  pos : Ev (0 < ε)
  tiny : ε ≺ 1
  close (n : ℕ) : Ev (News.Control n 3.9 (a.f - a₀.f) ε)

end

end Furnace
end BlackHoleFormation.Pulse.Old

end
end

end OAI.MathematicalPhysics.VacuumCollapse
