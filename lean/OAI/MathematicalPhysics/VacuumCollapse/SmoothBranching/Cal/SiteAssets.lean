module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBeams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase

/-!
# Site assets

For a good site we can extract program calibration, graph geometry,
spin separation and certificate ports, in addition to winding on
the red ray. We also define `Grand`, a port condition to be used
after taking a sufficiently long period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Geometry Bichar

namespace Shell

variable (s : Shell)

/-- Red events. -/
def redPoint (t : ℝ) : V 4 := tx t (s.red t).1

/-- Physical metric, I coordinates. -/
def contractingI : Met := contracting 0 s.i

/-- Curvature-pair winding test. -/
def Winds : Prop :=
  Emitter.StationWinds (Coord.K s.contractingI ∘ s.redPoint)
    (Coord.P s.contractingI ∘ s.redPoint) s.P

@[simp] lemma rep_redPoint (n : ℕ) : (s.rep n).redPoint = s.redPoint := rfl

@[simp] lemma rep_contractingI (n : ℕ) : (s.rep n).contractingI = s.contractingI := rfl

end Shell

lemma Shell.Winds.rep {s : Shell} (h : s.Winds) {n : ℕ} (hn : 0 < n) :
    (s.rep n).Winds := by
  have hp : 0 ≤ s.P := by
    unfold Shell.P Cyl.shift
    positivity
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : s.P ≤ (s.rep n).P := by
    rw [Shell.rep_P]
    exact le_mul_of_one_le_left hp h1
  obtain ⟨a, b, hab, ht⟩ := h
  exact ⟨a, b, hab.trans (Icc_subset_Icc_right hle), ht⟩

open Filter Topology
open scoped Matrix.Norms.Elementwise

class WindLaw : Prop where
  /-- Stability with convergence at the track. -/
  stable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → Met} {g₀ : Met} {pos : ι → ℝ → V 4} {pos₀ : ℝ → V 4} {T : ℝ} :
    (∀ t, Sliced (g₀ (pos₀ t))) →
    (∀ t, TendsCAt 2 l g g₀ (pos₀ t)) →
    TendsCOn 0 l pos pos₀ univ →
    Emitter.StationWinds (Coord.K g₀ ∘ pos₀) (Coord.P g₀ ∘ pos₀) T →
    ∀ᶠ i in l, Emitter.StationWinds (Coord.K (g i) ∘ pos i) (Coord.P (g i) ∘ pos i) T
  /-- For a shell sequence it suffices to have convergence of
  agreeing (possibly different) metrics in I. -/
  via {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {s : ι → Shell} {s₀ : Shell} {g : ι → Met} :
    (∀ t, Sliced (s₀.i (s₀.redPoint t))) →
    (∀ t, TendsCAt 2 l g s₀.i (s₀.redPoint t)) →
    (∀ᶠ i in l, ∀ t, g i =ᶠ[𝓝 ((s i).redPoint t)] (s i).i) →
    TendsCOn 0 l (fun i => (s i).redPoint) s₀.redPoint univ →
    (∀ᶠ i in l, (s i).P = s₀.P) →
    s₀.Winds → ∀ᶠ i in l, (s i).Winds

/-- Base port condition. -/
structure Hits (φ : Farm) (c : Code.Circuit) (s : Shell) (p : Hb.Program) : Prop where
  bridge : ∀ i ∈ c.nodes, ∃ t, Port φ s (p.bridgePoint s.i i t)
  link : ∀ l ∈ c.links, Port φ s (p.event (.link l))

lemma Hits.rep {φ : Farm} {c : Code.Circuit} {s : Shell} {p : Hb.Program}
    (h : Hits φ c s p) (n : ℕ) :
    Hits φ c (s.rep n) p where
  bridge := by simpa only [port_rep, Shell.rep_i] using h.bridge
  link := by simpa only [port_rep] using h.link

/-- A collection of (port, light) pairs. -/
abbrev Gallery := Set (V 4 × V 3)

/-- Grand coverage with room for variations. Segments are specified
from a final state `e` with position in the I disk. Momentum scale
doesn't matter. -/
structure Grand (env : Env) (laser : Bool) (s : Site) (G : Gallery) : Prop where
  op : IsOpen G
  compact : IsCompact (closure G)
  tube {z p} : (z, p) ∈ closure G → rad (sp z) < env.farm.rho
  beam {z p} : (z, p) ∈ closure G → Beam env.farm s.shell z p
  clear {z p} : (z, p) ∈ closure G → ClearX (cap laser) s.shell z p
  segment (i) (hi : i ∈ env.circuit.nodes) {t e} :
    Hb.EndsAt s.i .unstable (s.program.bridge i) t e →
    rad e.1 ≤ Sector.R →
    ∃ u ∈ Ioo (t - s.P) t, ∃ k : ℤ, ∃ p,
      (tx u (ray s.i t e u).1 + tx (k * s.P) 0, p) ∈ G
  link : ∀ l ∈ env.circuit.links, ∃ p, (s.program.event (.link l), p) ∈ G

namespace Gallery

/-- Repeat the patches for a longer period. -/
def more (G : Gallery) (P : ℝ) (n : ℕ) : Gallery :=
  ⋃ j : Fin n, (fun zp => (zp.1 + tx ((j.val : ℝ) * P) 0, zp.2)) '' G

end Gallery

/-- Calibrations required at a site (in addition to host geometry).
In use, high regularity conditions will appear separately. -/
structure SiteMarks (env : Env) (s : Site) : Prop where
  marked : Hb.IsMarked (env.job s.P) s.i s.program
  spin : Hb.SpinOK (env.job s.P) s.i s.program
  geo : Hb.MarkedGeo env.circuit s.P Sector.R s.i
    s.shell.sheet s.shell.src s.shell.sink s.program
  crossing : Hb.ClearCrossing env.circuit s.P s.i s.shell.sheet s.program
  hits : Hits env.farm env.circuit s.shell s.program

class SiteAssets [SiteCore] [SiteData] : Prop where
  winds {env : Env} {laser : Bool} {s : Shell} : Posture env laser s → s.Winds
  marks {env : Env} {laser : Bool} {s : Site} : SiteGood env laser s → SiteMarks env s

namespace Posture
export SiteAssets (winds)
end Posture

namespace SiteGood
export SiteAssets (marks)

variable [SiteCore] [SiteData] [SiteAssets] {env : Env} {laser : Bool} {s : Site}
    (h : SiteGood env laser s)
include h

lemma winds : s.shell.Winds := h.posture.winds

lemma marked : Hb.IsMarked (env.job s.P) s.i s.program := h.marks.marked

lemma spin : Hb.SpinOK (env.job s.P) s.i s.program := h.marks.spin

lemma geo : Hb.MarkedGeo env.circuit s.P Sector.R s.i
    s.shell.sheet s.shell.src s.shell.sink s.program := h.marks.geo

lemma crossing : Hb.ClearCrossing env.circuit s.P s.i s.shell.sheet s.program :=
  h.marks.crossing

lemma hits : Hits env.farm env.circuit s.shell s.program := h.marks.hits

lemma source : s.program.source = s.shell.red 0 := h.geo.source

lemma dag : Hb.DAG env.circuit s.P Sector.R s.i s.shell.sheet s.program.bridge :=
  h.geo.dag

lemma job : (env.job s.P).Good := h.marked.job

end SiteGood

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
