module

public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.Basic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Set Filter Triple Geographic
open scoped Topology RealInnerProductSpace

variable {d : ℕ} (s : Split) (m : M) (h : ℝ) (x : RPt d) (dir : Side)

/-- Observations along arbitrarily late (or arbitrarily early) times,
at ordinary points only, in the specified split. -/
def tailFilter : Filter (Pt d) :=
  atTop.bind fun t => 𝓟 {p | p ∈ s.dom m ∧ Pass m h x (s.ord m p) (dir.time t)}

/-- Observations restricted to transverse binary apocenters. -/
def apoFilter : Filter (Pt d) :=
  tailFilter s m h x dir ⊓ 𝓟 {p | s.IsApo m p}

/-- An escaping end with given data. Includes the limiting ellipse information:
Kepler elements through ordinary points, as well as the direct apocenter readings.
Rectilinear ellipses allowed; circular excluded. -/
structure Escape (s : Split) (m : M) (h : ℝ) (x : RPt d) (dir : Side)
    (w : ℝ) (r : Rays d) : Prop where
  mass : m.Pos
  nonneg : 0 ≤ w
  bound : h - w^2 / 2 < 0
  rays : IsRays r
  noncirc : 0 < Kepler.gamma (s.k m) (h - w^2 / 2) r.2.2
  outer_radius : Tendsto (fun p => ‖p.1.1‖) (tailFilter s m h x dir) atTop
  outer_vel : Tendsto (fun p => p.2.1) (tailFilter s m h x dir) (𝓝 (dir.time w • r.1.1))
  outer_ray : Tendsto outerRay (tailFilter s m h x dir) (𝓝 r.1)
  energy : Tendsto (fun p => Kepler.energy (s.k m) p.1.2 p.2.2)
    (tailFilter s m h x dir) (𝓝 (h - w^2 / 2))
  ecc : Tendsto (fun p => Kepler.ecc (s.k m) p.1.2 p.2.2)
    (tailFilter s m h x dir) (𝓝 (-Kepler.gamma (s.k m) (h - w^2 / 2) r.2.2 • r.2.1))
  apo : (apoFilter s m h x dir).NeBot
  apo_ray : Tendsto innerRay (apoFilter s m h x dir) (𝓝 r.2)
  apo_radius : Tendsto (fun p => ‖p.1.2‖) (apoFilter s m h x dir)
    (𝓝 (Kepler.apo (s.k m) (h - w^2 / 2) r.2.2))

/-- Uniform parabolic outer radial asymptote at apocenters. E.g., take
`F` to be mapped neighborhoods in a family of trajectories. -/
def UniformPara (s : Split) (m : M) (h : ℝ) (F : Filter (RPt d)) (dir : Side) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ᶠ x in F, ∀ t : ℝ, T ≤ t →
    ∀ p : Pt d, s.IsApo m p → Pass m h x (s.ord m p) (dir.time t) →
      R ≤ (outerRad p).1 ∧
      |(outerRad p).2 * √(outerRad p).1 - dir.time (√(2 * s.kappa m))| ≤ ε

/-! ## Elementary observations -/

variable {s m h x dir}

lemma apoFilter_le_tail : apoFilter s m h x dir ≤ tailFilter s m h x dir := inf_le_left

lemma eventually_tailFilter {P : Pt d → Prop} :
    (∀ᶠ p in tailFilter s m h x dir, P p) ↔
      ∀ᶠ t in atTop, ∀ p ∈ s.dom m, Pass m h x (s.ord m p) (dir.time t) → P p := by
  simp only [tailFilter, eventually_bind, eventually_principal, mem_ofPred_eq, and_imp]

lemma eventually_apoFilter {P : Pt d → Prop} :
    (∀ᶠ p in apoFilter s m h x dir, P p) ↔
      ∀ᶠ t in atTop, ∀ p, s.IsApo m p → Pass m h x (s.ord m p) (dir.time t) → P p := by
  rw [apoFilter, eventually_inf_principal, eventually_tailFilter]
  exact ⟨fun H => H.mono fun t ht p ha hp => ht p ha.dom hp ha,
    fun H => H.mono fun t ht p _ hp ha => ht p ha hp⟩

lemma apoFilter_neBot :
    (apoFilter s m h x dir).NeBot ↔
      ∀ T : ℝ, ∃ t ≥ T, ∃ p, s.IsApo m p ∧ Pass m h x (s.ord m p) (dir.time t) := by
  rw [neBot_iff, Ne, ← eventually_false_iff_eq_bot, eventually_apoFilter,
    not_eventually, frequently_atTop]
  simp only [not_forall, exists_prop, not_false_eq_true, and_true]

namespace Escape

variable {w : ℝ} {r : Rays d} (E : Escape s m h x dir w r)
include E

lemma tail_neBot : (tailFilter s m h x dir).NeBot :=
  E.apo.mono apoFilter_le_tail

lemma exists_apo (T : ℝ) :
    ∃ t ≥ T, ∃ p, s.IsApo m p ∧ Pass m h x (s.ord m p) (dir.time t) :=
  apoFilter_neBot.mp E.apo T

lemma speed : Tendsto (fun p => ‖p.2.1‖) (tailFilter s m h x dir) (𝓝 w) := by
  have hw : ‖dir.time w‖ = w := by
    cases dir
    · exact Real.norm_of_nonneg E.nonneg
    · rw [Side.time_past, norm_neg, Real.norm_of_nonneg E.nonneg]
  have hvel := E.outer_vel.norm
  rwa [norm_smul, hw, E.rays.1.1, mul_one] at hvel

lemma apo_rays : Tendsto Triple.rays (apoFilter s m h x dir) (𝓝 r) :=
  (E.outer_ray.mono_left apoFilter_le_tail).prodMk_nhds E.apo_ray

lemma unique {w' : ℝ} {r' : Rays d} (E' : Escape s m h x dir w' r') :
    w = w' ∧ r = r' := by
  have := E.apo
  have := E.tail_neBot
  exact ⟨tendsto_nhds_unique E.speed E'.speed, tendsto_nhds_unique E.apo_rays E'.apo_rays⟩

end Escape

lemma UniformPara.mono {F G : Filter (RPt d)}
    (hF : UniformPara s m h F dir) (hGF : G ≤ F) :
    UniformPara s m h G dir := by
  intro R ε hε
  obtain ⟨T, hT⟩ := hF R ε hε
  exact ⟨T, hT.filter_mono hGF⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Set Filter Triple
open scoped Topology

variable {d : ℕ}

/-- Physical position pair in split s at a regularized point. -/
def position (s : Split) (m : M) (x : RPt d) : Q d :=
  (Split.A.change s m ((sys m d).phys x)).1

structure Remote (s : Split) (m : M) (x : RPt d) : Prop where
  far : 1 ≤ ‖(position s m x).1‖
  other : ∀ t, t ≠ s → 1 ≤ ‖(position t m x).2‖

/-- Outer radius, outer radial velocity, binary radius. -/
abbrev Probe := ℝ × ℝ × ℝ

namespace Probe

def pt (d : ℕ) (v : Probe) : Pt d :=
  ((v.1 • axis d 0, v.2.2 • axis d 0), (v.2.1 • axis d 0, 0))

def filter (d : ℕ) (s : Split) (m : M) (h w : ℝ) : Filter Probe :=
  (atTop ×ˢ 𝓝 (w, 2 * s.k m / (w^2 - 2*h))) ⊓
    𝓟 {v | 0 ≤ v.2.1 ∧ pt d v ∈ s.dom m ∧ s.H m (pt d v) = h}

end Probe

end OAI.MathematicalPhysics.NewtonianGravity.Two
