module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Convergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Taking the limit of a compact iteration run

See ADS.
The construction runs in compact Cartesian coordinates; cosmological
constant in Ricci equation `-3m²`.

Here we give real step tests `Note`, `Match`, and deduce smooth convergence
and properties on the shell, including

* the bare equation;
* matching to quiet, stationary, and outer solutions;
* tail estimates, also for use in optical applications;
* the comparison to raw torus geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open Filter Set Ultra Stage
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Shell regions -/

/-- Spatial shell with some overlap at both ends. -/
def shell : Set (V 4) :=
  {p | Hall.radius p ∈ Ioo 2.7398 3.2602}

theorem isOpen_shell : IsOpen shell := by
  have hsp : Continuous (fun x : V 4 => Hall.spatialPart x) :=
    continuous_pi fun i => continuous_apply _
  exact isOpen_Ioo.preimage (continuous_rad.comp hsp)

section
variable (h : Hall ℝ)

/-- Quiet unit in depth. -/
def span : ℝ := h.ann.a * h.ann.quiet

/-- Further overlap restriction for main. -/
def clear (p : V 4) : Prop := h.lane = .main → h.floor p < 0.049

/-- Region of negative depth where we force quiet match. -/
def quiet (p : V 4) : Prop := h.level p ∈ Ioc (-0.27 * span h) 0

/-- Backing onto a lower exposure; includes the satellite overlaps. -/
def lower (p : V 4) : Prop :=
  h.R p ≤ 0.00043 ∨ h.off p ∈ Icc (-0.0995) 0.0485

/-- Ricci residual in lane coordinates. -/
def defect (g : Cloth ℝ) (p : V 4) : Mat 4 4 :=
  Coord.ricci g p - h.lam • g p
end

/-- Upper exposure. -/
def upper (p : V 4) : Prop := 3.1998 ≤ Hall.radius p

variable [Request] [Design] [Forecast]

/-- Step test across one year; `g'` the metric for the following year.
The goal at quiet depths is exact equality with the quiet reference in
the limit; no need for exact agreement at finite stages. We use threshold
`1/X` just for convergence, not to carry the iteration. -/
structure Note (a : Mark) (h : Hall ℝ) (g g' : Cloth ℝ) : Prop where
  cd : ∀ p ∈ shell, ContDiffAt ℝ ∞ g p
  symm : a.i ≠ 0 → ∀ p ∈ shell, (g p).IsSymm
  xlarge : 2 ≤ a.X
  change : ∀ p ∈ shell, jnorm (a.page.v 217) (g' - g) p ≤ due a 222
  peace : a.i ≠ 0 → ∀ p ∈ shell, |p 0| ≤ a.X → quiet h p →
    ‖g p - h.ann.gCart p‖ ≤ a.X⁻¹
  bare : a.i ≠ 0 → ∀ p ∈ shell, |p 0| ≤ a.X → clear h p →
    a.X⁻¹ ≤ h.level p → ‖defect h g p‖ ≤ a.X⁻¹

/-- Extra step test for main iteration. `b` is a stationary metric at this
stage, `u` the desired outer metric. -/
structure Match (a : Mark) (h : Hall ℝ) (g b u : Cloth ℝ) : Prop where
  low : a.i ≠ 0 → ∀ p ∈ shell, |p 0| ≤ a.X → lower h p →
    ‖g p - b p‖ ≤ √(a.X⁻¹)
  high : a.i ≠ 0 → ∀ p ∈ shell, |p 0| ≤ a.X → upper p →
    ‖g p - u p‖ ≤ √(a.X⁻¹)

variable [Block]

/-- Real hypotheses on the lane and venue. -/
structure Space (h : Hall ℝ) (v : Cloth ℝ) : Prop where
  safety : ∀ p ∈ shell, ∀ a : Mat 4 4, a.IsSymm →
    ‖a - v p‖ ≤ h.d ^ aim h.lane → Sliced a
  level : Continuous h.level
  floor : h.lane = .main → Continuous h.floor
  quiet_eq : ∀ p ∈ shell, quiet h p → defect h h.ann.gCart p = 0

/-- Properties for the finished lane. -/
structure State (h : Hall ℝ) (v g : Cloth ℝ) : Prop where
  cd : ∀ p ∈ shell, ContDiffAt ℝ ∞ g p
  sliced : ∀ p ∈ shell, Sliced (g p)
  equation : ∀ p ∈ shell, clear h p → -0.27 * span h < h.level p →
    Coord.ricci g p = h.lam • g p
  peaceful : ∀ p ∈ shell, quiet h p → g p = h.ann.gCart p
  close : ∀ p ∈ shell, jnorm (s 215) (g - v) p ≤ h.d ^ aim h.lane

/-- Extra outcome for main lane: exact matching with the final
stationary exposure `b` and outer metric `u`. -/
structure Stitch (h : Hall ℝ) (g b u : Cloth ℝ) : Prop where
  low : ∀ p ∈ shell, lower h p → g p = b p
  high : ∀ p ∈ shell, upper p → g p = u p

/-! ## Convergence and comparison -/

section
variable [Play] [UIdx]

/-- Step record through a run in a given world. -/
structure Run (l : Lane) (h : Hall ℝ) (v : Cloth ℝ) (f : ℕ → Cloth ℝ) : Prop where
  space : Space h v
  lane : h.lane = l
  scale : h.d = d
  start : f 0 = v
  note (i : ℕ) : Note (year l i) h (f i) (f (i+1))

namespace Run
variable {l : Lane} {h : Hall ℝ} {v : Cloth ℝ} {f : ℕ → Cloth ℝ}
  (r : Run l h v f) {p : V 4}

include r

theorem rapid :
    Rapid f shell (fun i => (year l i).page.v 217) (fun i => due (year l i) 221) where
  open_set := isOpen_shell
  mono := year_mono ..
  high := year_grow _ (by decide)
  small := year_due _ (by decide)
  cd i := (r.note i).cd
  change i x hx := by
    rw [year_succ]
    exact ((r.note i).change _ hx).trans <|
      due_drop (by decide) (by decide) (by decide) (r.note i).xlarge

theorem tends (hp : p ∈ shell) :
    TendsCAt ∞ atTop f (endState f) p := r.rapid.tendsCAt hp

/-- In particular the first derivative, for optical applications. -/
theorem tail (hp : p ∈ shell) (i : ℕ) :
    jnorm 1 (endState f - f i) p ≤ due (year l i) 220 :=
  (jnorm_mono ((year l i).page.pos (q := 217) (by decide))).trans <|
    (r.rapid.tail hp i).trans (due_le (by decide) (by decide) (by decide))

theorem close [Forecast.Ready] (hp : p ∈ shell) :
    jnorm (s 215) (endState f - v) p ≤ h.d ^ aim h.lane := by
  rw [← r.start, r.scale, r.lane]
  apply le_trans (jnorm_mono ?_) <| (r.rapid.tail hp 0).trans (year_initial _ (by decide))
  exact (year_base l (by decide) 0).trans <|
    ((year l 0).page.lt (by decide) (by decide) (by decide)).le

theorem sliced [Forecast.Ready] (hp : p ∈ shell) : Sliced (endState f p) := by
  apply r.space.safety _ hp _
  · have ht := r.rapid.tendsto hp
    exact tendsto_nhds_unique_of_eventuallyEq
      ((continuous_id.matrix_transpose.tendsto _).comp ht) ht
      ((eventually_gt_atTop 0).mono fun i hi =>
        (r.note i).symm (Nat.cast_ne_zero.mpr hi.ne') p hp)
  · exact (norm_le_jnorm _ (endState f - v) p).trans (r.close hp)

omit r in
theorem window (l : Lane) (t : ℝ) :
    ∀ᶠ i in atTop, (year l i).i ≠ 0 ∧ |t| ≤ (year l i).X := by
  filter_upwards [eventually_gt_atTop 0, (year_X l).eventually (eventually_ge_atTop |t|)]
    with i hi ht using ⟨Nat.cast_ne_zero.mpr hi.ne', ht⟩

theorem peaceful (hp : p ∈ shell) (hq : quiet h p) :
    endState f p = h.ann.gCart p :=
  tendsto_nhds_unique (r.rapid.tendsto hp) <| tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((window l (p 0)).mono fun i hi => (r.note i).peace hi.1 _ hp hi.2 hq)
      (year_X l).inv_tendsto_atTop

theorem stitch {b : ℕ → Cloth ℝ} {z u : Cloth ℝ}
    (ha : ∀ i, Match (year l i) h (f i) (b i) u)
    (ht : ∀ p ∈ shell, Tendsto (fun i => b i p) atTop (𝓝 (z p))) :
    Stitch h (endState f) z u := by
  have hX : Tendsto (fun i => √((year l i).X⁻¹)) atTop (𝓝 0) :=
    Real.sqrt_zero ▸ (year_X l).inv_tendsto_atTop.sqrt
  constructor
  · intro p hp hl
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((r.rapid.tendsto hp).sub (ht _ hp)) <| squeeze_zero_norm'
      ((window l (p 0)).mono fun i hi => (ha i).low hi.1 _ hp hi.2 hl) hX
  · intro p hp hu
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((r.rapid.tendsto hp).sub_const _) <| squeeze_zero_norm'
      ((window l (p 0)).mono fun i hi => (ha i).high hi.1 _ hp hi.2 hu) hX

variable [Forecast.Ready]

theorem tends_defect (hp : p ∈ shell) :
    TendsCAt ∞ atTop (fun i => defect h (f i)) (defect h (endState f)) p := by
  have hg := r.tends hp
  have hr := hg.riemannUp (k := ∞) (WithTop.coe_le_coe.mpr le_top) (r.sliced hp).det_ne
  have hc : TendsCAt ∞ atTop (fun i => Coord.ricci (f i)) (Coord.ricci (endState f)) p :=
    .pi fun a => .pi fun b => .sum (s := .univ) fun c _ =>
      (((hr.apply c).apply a).apply c).apply b
  exact hc.sub (tendsCAt_fixed.smul hg)

theorem defect_pos (hp : p ∈ shell) (hc : clear h p)
    (hl : 0 < h.level p) : defect h (endState f) p = 0 := by
  have hX := (year_X l).inv_tendsto_atTop
  refine tendsto_nhds_unique ((r.tends_defect hp).tendsto_apply tendsto_const_nhds)
    (squeeze_zero_norm' ?_ hX)
  filter_upwards [window l (p 0), hX.eventually_le_const hl] with i hi hxl
    using (r.note i).bare hi.1 _ hp hi.2 hc hxl

/-- Bare equation up to and across zero depth. -/
theorem defect_eq (hp : p ∈ shell) (hc : clear h p)
    (hl : -0.27 * span h < h.level p) :
    defect h (endState f) p = 0 := by
  by_contra he
  have hevent : ∀ᶠ y in 𝓝 p, clear h y := by
    by_cases hm : h.lane = .main
    · exact ((r.space.floor hm).continuousAt.eventually (gt_mem_nhds (hc hm))).mono fun _ hy _ => hy
    · exact .of_forall fun _ h => (hm h).elim
  have hs : ∀ᶠ y in 𝓝 p, y ∈ shell := isOpen_shell.mem_nhds hp
  have hq : ∀ᶠ y in 𝓝 p, quiet h y := by
    filter_upwards [hs, hevent, r.space.level.continuousAt.eventually (lt_mem_nhds hl),
      (r.tends_defect hp).contDiffAt.continuousAt.eventually_ne he]
      with _ hy hclear hlo hne
    exact ⟨hlo, le_of_not_gt fun hpos => hne (r.defect_pos hy hclear hpos)⟩
  have heq : endState f =ᶠ[𝓝 p] h.ann.gCart :=
    (hs.and hq).mono fun _ hy => r.peaceful hy.1 hy.2
  apply he
  rw [defect, Coord.ricci_congr heq, heq.eq_of_nhds]
  exact r.space.quiet_eq p hp hq.self_of_nhds

theorem state : State h v (endState f) where
  cd _ hp := (r.tends hp).contDiffAt
  sliced _ := r.sliced
  equation _ hp hc hl := sub_eq_zero.mp (r.defect_eq hp hc hl)
  peaceful _ := r.peaceful
  close _ := r.close

end Run
end

/-! ## Reading off metrics -/

variable [Vista] [Warden.Home]

/-- Metric read from a checkpoint; at year zero take the fixed venue
as starting metric for convergence. -/
def page (p : Input) (σ : Bus) : Cloth ℝ :=
  if p.mark.i = 0 then (letI := p.world; Vista.venue p.lane)
  else Warden.Home.bed p σ

variable [Play]

def trace (l : Lane) [UIdx] (env : Bus) (log : Log) (i : ℕ) : Cloth ℝ :=
  page (Play.input l env i) (log.state i)

variable [Script]

def path [MainEnv] [MainLog] : Hy (ℕ → Cloth ℝ) :=
  trace .main MainEnv.env MainLog.data

def pathDisk [DiskEnv] [DiskLog] (j : DiskID) : Hy (ℕ → Cloth ℝ) :=
  trace (.disk j) (DiskEnv.env j) (DiskLog.data j)

@[instance_reducible]
def makeRiver [MainEnv] [MainLog] : River := ⟨endState path⟩

@[instance_reducible]
def makeLakes [DiskEnv] [DiskLog] : Lakes := ⟨fun j => endState (pathDisk j)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Rain.makeRiver SmoothBranching.ADS.Ext.Silo.Rain.makeLakes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
