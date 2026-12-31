module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter

/-!
# The geometric setup for incoming news

A `Rig` gives the domain, coordinate systems, and reference fields used through
preparation, wave evolution and recovery from news. It lives in a single `z` chart,
threaded so the cone is straight and the domain star shaped. A second `y` chart
controls geometry and scales near spatial infinity. `z 0` is temporal increasing
to the future; in the late end it equals `late y` (even off the cone).

The reference fields originate in a quiet center and are exact through margins,
including a fixed-width collar in scale-invariant coordinates through the cone
in the late end. Instead of convexity or causal properties of a leg as hypotheses,
we give simple coordinate inequalities and temporal and radial conditions.
See the `Rig.Good` fields below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Cartan Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Stationary round marking on a late cone tail. `R` is the spatial radius
in `y`, `h R` the marked time. -/
def Stationary (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (ψ : V 3 → V 3)
    (h : ℝ → ℝ) : Prop :=
  (∃ R₀ : ℝ, 0 < R₀ ∧ 1.4 * R₀ < topTime ∧
    ∃ (z : V 4 → V 4) (w : V 4 → ℝ) (v : V 4 → V 4),
      ∀ R ∈ Ioo 0 R₀, ContDiffAt ℝ ∞ h R ∧ 0 < deriv h R ∧
        h R < 0 ∧ ∀ n ∈ News.sky,
          let p := tx (h R) n
          let t := topTime - 1.4 * R
          ContDiffAt ℝ ∞ z p ∧
          z p = tx t (t • ψ n) ∧
          w p = R⁻¹ ∧
          News.RoundAt g Ω z w v p ∧ News.ShearAt g z w v 0 p) ∧
  (∀ d R : Hy ℝ, Ev (0 < d) → d ≺ 1 → Ev (0 < R) → R ≐ 1 →
    AllJetAt .base 1 (fun x => d * h (d * x)) R ∧
      d * h (d * R) ≐ 1 ∧ d ^ 2 * deriv h (d * R) ≐ 1)

/-- Raw fields in the rig. -/
structure Rig where
  K : Set (V 4)
  S : Set (V 4)
  A0 : Conn
  I0 : V 4 → V 6
  F : V 4 → ℝ
  σ : V 3 → V 4
  wall : ℝ
  a : ℝ
  cap : ℝ
  ψ : V 3 → V 3
  flat : Fiber
  h : ℝ → ℝ
  κ : ℝ

namespace Rig
variable (r : Rig)

def b (z : V 4) : Mat 4 4 := coframe (r.A0 z)
def g0 (z : V 4) : Mat 4 4 := metric (r.A0 z)
def Ω0 (z : V 4) : ℝ := r.I0 z 0

def lor : Lor (SmoothBranching.flat 4) :=
  .ofSlice fun z => ((r.Ω0 z)⁻¹ ^ 2) • r.g0 z

/-- Cauchy data at the initial surface. -/
def data : Data := r.lor.data r.σ

/-- Chart transition y to z (explicit through the collar). This particularly
simple dependence can be arranged by choosing the threading in late scales.
On `y` past null cone, the argument to `ψ` is unit. -/
def YZ (y : V 4) : V 4 :=
  tx (late y) (late y • r.ψ ((1.4 / gap y) • sp y))

@[simp] lemma YZ_time (y : V 4) : r.YZ y 0 = late y := rfl
lemma sp_YZ (y : V 4) : sp (r.YZ y) = late y • r.ψ ((1.4 / gap y) • sp y) := sp_tx ..

/-- The y-chamber sector with a buffer factor, for margin statements. -/
def zonePlus : Set (V 4) :=
  {y | 0 < rad (sp y) ∧ -(1 + r.κ) * rad (sp y) < y 0 ∧
    y 0 < (r.a + r.κ) * rad (sp y)}

def buffer : Set (V 4) :=
  r.zonePlus ∩ {y | gap y < r.cap + r.κ}

/-- Flat model tractor with scale the standard quadratic. -/
def flatI (y : V 4) : V 6 :=
  tx (bil (eta 4) y y / 2) (tx (-1) (coframe r.flat *ᵥ y))

/-- Reference geometry and margins. -/
structure Good : Prop where
  isOpen : IsOpen r.S
  lower : scri ⊆ r.K
  upper : r.K ⊆ cone
  sub : r.K ⊆ r.S
  time_lt (z) : z ∈ r.S → z 0 < topTime
  compact (t) : t < topTime → IsCompact (r.K ∩ {z | z 0 ≤ t})
  radial (z) : z ∈ r.K → ∀ t ∈ Icc (0:ℝ) 1, t • z ∈ r.K

  regular (z) : z ∈ r.S → Cartan.Regular r.A0 ∞ z
  sliced (z) : z ∈ r.S → Sliced (r.g0 z)
  normal (z) : z ∈ r.S → Normal r.A0 z
  cd_I0 (z) : z ∈ r.S → ContDiffAt ℝ ∞ r.I0 z
  parallel (z) : z ∈ r.S → D r.A0 r.I0 z = 0
  null (z) : z ∈ r.S → pair (r.I0 z) (r.I0 z) = 0
  dense (z) : z ∈ r.S → z ∈ closure {z | r.Ω0 z ≠ 0}
  positive (z) : z ∈ r.K ∩ inside → 0 < r.Ω0 z

  g_tip : r.g0 0 = eta 4
  I_tip : ∃ c : ℝ, 0 < c ∧ r.I0 0 = c • X
  zero (z) : z ∈ scri → r.Ω0 z = 0
  dΩ (z) : z ∈ scri → z ≠ 0 → fderiv ℝ r.Ω0 z ≠ 0
  ruled (z) : z ∈ scri → bil (r.g0 z) z z = 0

  cd_F (z) : z ∈ r.S → ContDiffAt ℝ ∞ r.F z
  F_pos (z) : z ∈ scri → 0 < r.F z
  local_iff (z) : z ∈ r.K → ∀ᶠ x in 𝓝 z, x ∈ r.K ↔ x ∈ cone ∧ -r.wall ≤ r.F x
  temporal (z) : z ∈ r.K → r.F z ≤ 0 → (Cone.ofSlice (r.g0 z)).temporal
    (fun i => -pd i r.F z)
  slope (z) : z ∈ r.K → r.F z ≤ 0 → fderiv ℝ r.F z z ≤ 0

  surface : range r.σ = r.K ∩ {z | r.F z = 0}
  cd_σ : ContDiff ℝ ∞ r.σ
  embedding : Topology.IsEmbedding r.σ
  rank (x) : Function.Injective (fderiv ℝ r.σ x)

  wall_pos : 0 < r.wall
  wall_lt : r.wall < r.a
  a_lt : r.a < 0.1
  cap_pos : 0 < r.cap
  cap_lt : r.cap < topTime
  κ_pos : 0 < r.κ
  margin : r.a + r.κ < 0.1 ∧ r.cap + r.κ < topTime

  cd_YZ (y) : y ∈ r.buffer → ContDiffAt ℝ ∞ r.YZ y
  det_YZ (y) : y ∈ r.buffer → (jacmat r.YZ y).det ≠ 0
  maps_YZ : MapsTo r.YZ r.buffer r.S
  inj_YZ : InjOn r.YZ r.buffer
  cone_YZ (y) : y ∈ r.buffer → (r.YZ y ∈ cone ↔ -rad (sp y) ≤ y 0)
  scri_YZ (y) : y ∈ r.buffer → (r.YZ y ∈ scri ↔ -rad (sp y) = y 0)
  F_YZ (y) : y ∈ r.buffer → r.F (r.YZ y) = -y 0 / rad (sp y)
  K_tail : r.K ∩ {z | topTime - r.cap ≤ z 0} = r.YZ '' sector r.wall r.cap
  σ_tail : ∃ R : ℝ, ∀ x, R < rad x →
    r.σ x = r.YZ (tx 0 ((2 / rad x ^ 2) • x))

  sky : News.SkyDiffeo r.ψ
  det_ψ (n) : n ∈ News.sky → (jacmat r.ψ n).det ≠ 0
  stationary : Stationary r.g0 r.Ω0 r.ψ r.h

  flat_good : Cartan.Good r.flat
  flat_metric : metric r.flat = eta 4
  flat_dual : Cartan.Y r.flat = Y₀
  flat_boost (d : ℝ) : 0 < d → boostA d r.flat = r.flat

  /-- Estimates relative to the flat model. The positive weight used here
  allows logarithms in stationary coordinates. -/
  estimates (d : Hy ℝ) (y : Hy (V 4)) : Ev (0 < d) → d ≺ 1 →
    Ev (y ∈ r.zonePlus) → gap y ≐ 1 →
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun v =>
      boostA d (pullback r.A0 r.YZ (d • v)) - r.flat) y ∧
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun v =>
      boostI d (r.I0 (r.YZ (d • v))) - r.flatI v) y

lemma isOpen_zonePlus : IsOpen r.zonePlus :=
  have f : Continuous (fun y : V 4 => rad (sp y)) :=
    continuous_rad.comp continuous_sp
  have t : Continuous (fun y : V 4 => y 0) := continuous_apply 0
  (isOpen_lt continuous_const f).inter
    ((isOpen_lt (f.const_mul _) t).inter (isOpen_lt t (f.const_mul _)))

lemma isOpen_buffer : IsOpen r.buffer :=
  r.isOpen_zonePlus.inter (isOpen_lt continuous_gap continuous_const)

namespace Good
variable {r} (hr : r.Good)
include hr

lemma a_pos : 0 < r.a := hr.wall_pos.trans hr.wall_lt

lemma zone_subset : zone r.a ⊆ r.zonePlus := by
  intro y hy
  have h := mul_pos hr.κ_pos hy.1
  refine ⟨hy.1, lt_of_lt_of_le ?_ hy.2.1, lt_of_le_of_lt hy.2.2 ?_⟩ <;> linarith only [h]

lemma sector_subset : sector r.a r.cap ⊆ r.buffer := by
  intro y hy
  exact ⟨hr.zone_subset hy.1,
    lt_of_le_of_lt hy.2 (lt_add_of_pos_right _ hr.κ_pos)⟩

lemma sector_wall : sector r.wall r.cap ⊆ sector r.a r.cap :=
  sector_mono hr.wall_lt.le le_rfl

lemma YZ_K {y} (hy : y ∈ sector r.wall r.cap) : r.YZ y ∈ r.K :=
  (show r.YZ y ∈ r.K ∩ {z | topTime - r.cap ≤ z 0} from
    hr.K_tail.symm ▸ (mem_image_of_mem r.YZ hy)).1

lemma σ_mem (x : V 3) : r.σ x ∈ r.K ∧ r.F (r.σ x) = 0 :=
  show r.σ x ∈ r.K ∩ {z | r.F z = 0} from hr.surface ▸ mem_range_self x

lemma σ_inside (x : V 3) : r.σ x ∈ inside := by
  obtain ⟨hx, hx'⟩ := hr.σ_mem x
  have ht := hr.time_lt _ (hr.sub hx)
  exact ⟨lt_of_le_of_ne (hr.upper hx) (fun eq =>
    (hr.F_pos _ ⟨eq, ht⟩).ne' hx'), ht⟩

end Good
end Rig

/-- Rig existence at a smooth quiet center. -/
class RigAPI : Prop where
  exists_rig {d : Data} : QuietCenter d → ∃ r : Rig, r.Good ∧ r.data = d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
