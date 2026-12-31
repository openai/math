module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# Consequences of compact-set control at macro stations

We use compactness in the classical gauges to control the smooth metric
and associated fields, obtain stable signature and other open conditions,
and work in the corresponding cylinder norms.

* `Panel`: a compact set of stations.
* Subpower bounds and stability.
* Critical stability at C⁰∩W¹⁴, via Render.
* Bridge to Render systems (`Panel.setup`).
* `StationPoint.returns`: criterion for returning to a regular station.
* Macro-scale linear response (`MacroAPI` proof).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render hiding Slow
open SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra _root_.Filter _root_.Set
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped Quick

open SmoothBranching.EAlg

/-! ## Compact station sets -/

abbrev Pair := Tensor × BlockField

structure Panel (p : ℕ) (α : ℝ) (s n : ℕ) (D : Set Pair) : Prop where
  hp : 0 < p
  hα : IsCut α
  compact : (cd n).Compact D
  seed ⦃x⦄ : x ∈ D → Seeded α p s x.1 x.2

/-- Continuity condition for mapping compact sets. -/
def MapsCompact {E F : Type} [Sub E] [Sub F]
    (q : Gauge E) (D : Set E) (p : Gauge F) (f : E → F) : Prop :=
  ∀ ⦃x : E⦄, x ∈ D → ∀ ⦃ι : Type⦄ ⦃u : ι → E⦄ ⦃l : Filter ι⦄,
    (∀ᶠ i in l, u i ∈ D) → GTends q u l x → GTends p (fun i => f (u i)) l (f x)

lemma compact_image {E F : Type} [AddCommGroup E] [Module ℝ E] [Sub F]
    {q : Gauge E} {D : Set E} {p : Gauge F} {f : E → F}
    (hq : q.Valid) (hD : q.Compact D) (hf : MapsCompact q D p f) :
    p.Compact (f '' D) :=
  Gauge.compact_image_of_limits
    (fun _ hx => (hf hx (Eventually.of_forall fun (_ : Unit) => hx)
      (GTends.const (l := ⊤) hq (hD.mem hx))).mem)
    fun u hu =>
      let ⟨_, hx, ht⟩ := hD.limit_id u hu
      ⟨_, hx, (hf hx hu ⟨hD.mem hx, ht⟩).tendsto⟩

namespace Panel

variable {p : ℕ} {α : ℝ} {s n : ℕ} {D : Set Pair} (d : Panel p α s n D) {x : Pair}
include d

lemma stable (hx : x ∈ D) : Stable x.1 :=
  stable_loops d.hp (d.seed hx).reg.echo (d.seed hx).reg.cd (d.seed hx).damped.base.good

lemma lower {k : ℕ} (hk : k ≤ n) : Panel p α s k D := by
  refine ⟨d.hp, d.hα, ?_, d.seed⟩
  rw [← image_id D]
  exact compact_image cd_valid d.compact fun _ _ _ _ _ _ h => h.lower hk

omit d in
abbrev Env (n : ℕ) := (cd_valid (E := Pair) (n := n)).Space

lemma env_compact : IsCompact {z : Env n | z.val ∈ D} :=
  (cd_valid.compact_iff.mp d.compact).2

lemma block_image :
    ∃ L : Set Block, IsCompact L ∧ (∀ z ∈ L, z.Pos) ∧
      ∀ x ∈ D, x.2 '' Cyl.X ⊆ L := by
  let A := {z : Env n | z.val ∈ D} ×ˢ band (n := 4) 0 (shift p)
  let φ (z : Env n × V 4) := z.1.val.2 z.2
  refine ⟨φ '' A, (d.env_compact.prod (isCompact_band ..)).image_of_continuousOn
    (fun z hz => ContinuousAt.continuousWithinAt ?_), ?_, ?_⟩
  · rw [ContinuousAt, nhds_prod_eq]
    exact ((GTends.space cd_valid (x := z.1) tendsto_id).snd.localC _ hz.2.1).tendsto
  · rintro _ ⟨_, hz, rfl⟩
    exact (d.seed hz.1).pos hz.2.1
  intro x hx
  rw [range_echo d.hp (d.seed hx).loop]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨(⟨x, d.compact.mem hx⟩, y), ⟨hx, hy⟩, rfl⟩

lemma base_margin :
    ∃ ε > (0 : ℝ), ∀ x ∈ D, ∀ f : Tensor,
      (∀ y ∈ Cyl.X, ‖f y - x.1 y‖ < ε) → Base f := by
  suffices h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : Env n, x.val ∈ D → ∀ f : Tensor,
      (∀ y ∈ Cyl.X, ‖f y - x.val.1 y‖ < ε) → Base f by
    have h₀ : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    obtain ⟨ε, he, h⟩ := (h₀.and h).exists
    exact ⟨ε, he, fun x hx => h ⟨x, d.compact.mem hx⟩ hx⟩
  refine d.env_compact.eventually_all fun x hx => ?_
  obtain ⟨ε, he, hf⟩ := (d.seed hx).damped.base.uniform d.hp (d.seed hx).reg.echo
    (fun _ hy => ((d.seed hx).reg.cd.contDiffAt hy).continuousAt.continuousWithinAt)
  have h : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < ε/2 :=
    (gt_mem_nhds (half_pos he)).filter_mono nhdsWithin_le_nhds
  filter_upwards [tendsto_fst.eventually h,
    (GTends.space cd_valid (x := x) tendsto_snd).fst.tendsto _ (half_pos he)] with z hz hb f h
  refine hf f (fun y hy => ?_)
  calc
    _ ≤ _ := dist_triangle _ (z.2.val.1 y) _
    _ < ε/2 + ε/2 := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub]
      exact add_lt_add_of_lt_of_le ((h y hy).trans hz) (CdBall.eval hb y)
    _ = ε := add_halves ε

lemma signature_margin :
    ∃ ε > (0 : ℝ), ∃ L : Set (Ten ℝ), IsCompact L ∧ (∀ z ∈ L, Sliced (mat z)) ∧
      ∀ x ∈ D, ∀ f : Tensor, (∀ y ∈ Cyl.X, ‖f y - x.1 y‖ ≤ ε) →
        Base f ∧ (closure (f '' Cyl.X)) ⊆ L := by
  obtain ⟨ε, he, hf⟩ := d.base_margin
  let L := {z | ∃ x ∈ D, ∃ y ∈ Cyl.X, dist z (x.1 y) ≤ ε/2}
  obtain ⟨c, hc⟩ := d.compact.bound cd_valid
  refine ⟨_, half_pos he, closure L,
    (isCompact_closedBall 0 (ε/2 + c)).closure_of_subset ?_, ?_, ?_⟩
  · rintro z ⟨x, hx, y, _, hy⟩
    exact (dist_triangle z (x.1 y) 0).trans (add_le_add hy
      ((dist_zero_right _).trans_le (CdBall.eval (hc x hx).1 y)))
  · intro z hz
    obtain ⟨_, ⟨x, hx, y, hy, h⟩, hz⟩ :=
      Metric.mem_closure_iff.mp hz (ε/2) (half_pos he)
    have ha : ‖z - x.1 y‖ < ε := by
      rw [← dist_eq_norm_sub]
      exact (dist_triangle ..).trans_lt ((add_lt_add_of_lt_of_le hz h).trans_eq (add_halves ε))
    let f : Tensor := fun u => z - x.1 y + x.1 u
    rw [show z = f y from (sub_add_cancel ..).symm]
    exact (hf x hx f fun u _ => by unfold f; rwa [add_sub_cancel_right]).good y hy
  intro x hx f h
  refine ⟨hf x hx f fun y hy => (h y hy).trans_lt (half_lt_self he), closure_mono ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨x, hx, y, hy, (dist_eq_norm_sub ..).trans_le (h y hy)⟩

end Panel

/-! ## Consequences at macro scale -/

section

variable [Zoom] {p : Hy ℕ} {α : Hy ℝ}

lemma Ground.panel {K : Hy (Set Param)} {g : Hy (Param → Tensor)}
    {B : Hy (Param → BlockField)} (h : Ground p α K g B) (n : ℕ) :
    ∃ D : Hy (Set Pair), Std 2 D ∧ Ev (Panel p α S n D) ∧
      Ev (∀ t ∈ K, (g t, B t) ∈ D) :=
  let ⟨_, hD, hs⟩ := h.station n
  ⟨_, hD, filter_all _ => ⟨¡h.hp, ¡h.hα, (¡hs).1, fun _ => (¡hs).2.1 _⟩,
    hs.mono fun e => e.2.2⟩

variable {g : Hy Tensor} {B : Hy BlockField}

namespace StationPoint

variable (h : StationPoint p α g B)
include h

lemma panel (n : ℕ) :
    ∃ D : Hy (Set Pair), Std 2 D ∧ Ev (Panel p α S n D) ∧ Ev ((g,B) ∈ D) :=
  let ⟨_, hd, hp, hx⟩ := Ground.panel h n
  ⟨_, hd, hp, hx.mono fun e => e 0 rfl⟩

lemma stable : Ev (Stable g) :=
  let ⟨_, _, hp, hx⟩ := h.panel 0
  filter_all _ => (¡hp).stable ¡hx

/-- Bounds on the image of a station under an operation continuous
on the panel at sufficiently high order. -/
lemma bounds {E : Type} [AddCommGroup E] [Module ℝ E] {q : Gauge E}
    (n : ℕ) (hq : q.Valid) (φ : Pair → E)
    (hf : ∀ p α s D, Panel p α s n D → MapsCompact (cd n) D q φ) :
    φ (g,B) ≲g[mac, q] 1 := by
  obtain ⟨D, hd, hp, hx⟩ := h.panel n
  obtain ⟨C, hC, he⟩ := (hd.map fun D C => ∀ x ∈ φ '' D, q x C).ev_exists.mp
    (hp.mono fun d => (compact_image cd_valid d.compact (hf _ _ _ _ d)).bound hq)
  exact ⟨C, filter_all _ => (¡he) _ ⟨_, ¡hx, rfl⟩, hC.level_bound⟩

lemma g_bound (n : ℕ) : g ≲g[mac, cd n] 1 :=
  h.bounds n cd_valid Prod.fst fun _ _ _ _ _ _ _ _ _ _ _ t => t.fst

lemma b_bound (n : ℕ) : B ≲g[mac, cd n] 1 :=
  h.bounds n cd_valid Prod.snd fun _ _ _ _ _ _ _ _ _ _ _ t => t.snd

lemma grav_bound (n : ℕ) : grav g ≲g[mac, cd n] 1 :=
  h.bounds (n+2) cd_valid (fun x => grav x.1)
    fun _ _ _ _ d _ hx _ _ _ _ t => t.fst.grav (d.stable hx)

lemma block_range :
    ∃ L : Hy (Set Block), Std 2 L ∧
      Ev (IsCompact L ∧ (∀ z ∈ L, z.Pos) ∧ ∀ x, x ≠ 0 → B x ∈ L) :=
  let ⟨_, hd, hp, hx⟩ := h.panel 0
  let ⟨_, hl, hr⟩ := (hd.map fun D L => IsCompact L ∧ (∀ z ∈ L, z.Pos) ∧
    ∀ x ∈ D, x.2 '' Cyl.X ⊆ L).ev_exists.mp (hp.mono fun d => d.block_image)
  ⟨_, hl, filter_all _ => ⟨(¡hr).1, (¡hr).2.1,
    fun _ hy => (¡hr).2.2 _ ¡hx ⟨_, hy, rfl⟩⟩⟩

end StationPoint

end

/-- Pointwise negligible difference at macro scale. -/
def Hugs (g f : Hy Tensor) : Prop :=
  ∀ x : Hy (V 4), ‖f x - g x‖ ≺[mac] 1

structure Signature (f : Hy Tensor) : Prop where
  base : Ev (Base f)
  stable : Ev (Stable f)
  range : ∃ L : Hy (Set (Ten ℝ)), Std 2 L ∧
    Ev (IsCompact L ∧ (∀ z ∈ L, Sliced (mat z)) ∧ f '' Cyl.X ⊆ L)

lemma Signature.mat_range {f : Hy Tensor} (hf : Signature f) :
    ∃ K : Hy (Set (Mat 4 4)), Std 2 K ∧
      Ev (IsCompact K ∧ (∀ G ∈ K, Sliced G) ∧ ∀ x, x ≠ 0 → met f x ∈ K) := by
  obtain ⟨L, hl, hr⟩ := hf.range
  refine ⟨_, hl.map (fun L => mat '' L), hr.mono fun e =>
    ⟨e.1.image mat.continuous, ?_, fun x hx => ⟨_, e.2.2 ⟨_, hx, rfl⟩, rfl⟩⟩⟩
  rintro _ ⟨_, hx, rfl⟩
  exact e.2.1 _ hx

lemma Hugs.estimate {g f : Hy Tensor} (hf : Hugs g f) {ε : Hy ℝ}
    (he : Std 2 ε) (hp : Ev (0 < ε)) : Ev (∀ x, ‖f x - g x‖ < ε) :=
  ev_forall.mpr fun x =>
    (Budget.infinitesimal_level_iff.mp (hf x) ε he hp).mono fun h => (le_abs_self _).trans_lt h

section

variable [Zoom] {p : Hy ℕ} {α : Hy ℝ} {g ref : Hy Tensor} {B : Hy BlockField}

lemma StationPoint.signature (h : StationPoint p α g B) (hf : Hugs g ref) :
    Signature ref := by
  let P (D : Set Pair) (ε : ℝ) (L : Set (Ten ℝ)) :=
    IsCompact L ∧ (∀ z ∈ L, Sliced (mat z)) ∧
      ∀ x ∈ D, ∀ f : Tensor, (∀ y ∈ Cyl.X, ‖f y - x.1 y‖ ≤ ε) →
        Base f ∧ (closure (f '' Cyl.X)) ⊆ L
  obtain ⟨D, hd, hp, hx⟩ := h.panel 0
  obtain ⟨ε, he, hP⟩ := (hd.map fun D ε => 0 < ε ∧ ∃ L, P D ε L).ev_exists.mp
    (hp.mono fun d => d.signature_margin)
  obtain ⟨L, hl, hr⟩ := (hd.map₂ he P).ev_exists.mp (hP.mono fun e => e.2)
  have hs := hf.estimate he (hP.mono fun e => e.1)
  have ht : Ev (Base ref ∧ closure (ref '' Cyl.X) ⊆ L) :=
    filter_all _ => (¡hr).2.2 _ ¡hx ref fun y _ => ((¡hs) y).le
  refine ⟨ht.mono (fun e => e.1), ?_, L, hl,
    filter_all _ => ⟨(¡hr).1, (¡hr).2.1, subset_closure.trans (¡ht).2⟩⟩
  exact filter_all _ => fun z hz => ((¡hr).2.1 z ((¡ht).2 hz)).det_ne

lemma Nearby.refl (g : Hy Tensor) : Nearby g g := by
  intro n
  exact (cd_ok.zero (p := cd n) (E := Tensor)).congr (.of_forall (sub_self _).symm)

variable [Early]

lemma Nearby.hugs (hr : Nearby g ref) : Hugs g ref := by
  obtain ⟨a, ha, hs⟩ := hr 0
  intro x
  have e : Ev (‖ref x - g x‖ ≤ a) := ha.mono fun h => CdBall.eval h x
  ugrow [e, hs, b_pos, b_small, mac_subp]

lemma Nearby.mac_bound (hr : Nearby g ref) (h : StationPoint p α g B) (n : ℕ) :
    ref ≲g[mac, cd n] 1 := by
  obtain ⟨c, hc, hs⟩ := hr n
  have hb : c ≲[mac] 1 := by ugrow [hs, b_pos, b_small]
  exact (cd_ok.add ⟨_, hc, hb⟩ (h.g_bound n)).congr (.of_forall (sub_add_cancel ..))

lemma Nearby.bound (hr : Nearby g ref) (h : StationPoint p α g B) (n : ℕ) :
    ref ≲g[subp, cd n] 1 :=
  (hr.mac_bound h n).mono mac_subp

lemma Nearby.goodMetric (hr : Nearby g ref) (h : StationPoint p α g B) :
    GoodMetric (met ref) := by
  refine ⟨fun n => ?_, (h.signature hr.hugs).mat_range⟩
  obtain ⟨a, ha, hs⟩ := hr.bound h n
  exact ⟨_, ha.mono (fun e => CdBall.clm_comp e mat), by ugrow [hs]⟩

end

/-! ## Critical stability

The rough final metric need not be macro-close in high norms.
We return with control in local cylinder `C⁰ ∩ W^{1,4}`.
-/

open MeasureTheory

/-- Critical smallness. The second bound is on the fourth power. -/
structure Critical (f : Tensor) (ε : ℝ) : Prop where
  reg : IsCd 1 f
  sup x : ‖f x‖ ≤ ε
  grad j : intGrad ringSet (recenter j f) ≤ ε

lemma ring_compact : IsCompact ringSet :=
  (isCompact_rad_le _).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ hx => hx.2)

lemma ring_ne {x : V 4} (hx : x ∈ ringSet) : x ≠ 0 := by
  rintro rfl
  have h : 1/128 ≤ rad (0 : V 4) := hx.1
  rw [rad_zero] at h
  norm_num at h

namespace Critical

variable {f g : Tensor} {a b : ℝ}

lemma mono (hf : Critical f a) (h : a ≤ b) : Critical f b :=
  ⟨hf.reg, fun x => (hf.sup x).trans h, fun j => (hf.grad j).trans h⟩

private lemma integ (hf : IsCd 1 f) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 4) ringSet volume :=
  ContinuousOn.integrableOn_compact ring_compact fun _ hx =>
    ((((hf.contDiffAt (ring_ne hx)).continuousAt_fderiv one_ne_zero).norm).pow
      4).continuousWithinAt

private lemma grad_add (hf : IsCd 1 f) (hg : IsCd 1 g) :
    intGrad ringSet (f+g) ≤ 8 * (intGrad ringSet f + intGrad ringSet g) := by
  rw [intGrad, intGrad, intGrad, ← integral_add (integ hf) (integ hg), ← integral_const_mul]
  refine setIntegral_mono_on (integ (hf.add hg)) (Integrable.const_mul
    (Integrable.add (integ hf) (integ hg)) _) ring_compact.measurableSet (fun x hx => ?_)
  rw [fderiv_add ((hf.contDiffAt (ring_ne hx)).differentiableAt one_ne_zero)
    ((hg.contDiffAt (ring_ne hx)).differentiableAt one_ne_zero),
    show (8 : ℝ) = 2 ^ (4-1 : ℕ) from by norm_num]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 4).trans
    (add_pow_le (norm_nonneg _) (norm_nonneg _) _)

lemma add (hf : Critical f a) (hg : Critical g b) : Critical (f+g) (8 * (a+b)) := by
  refine ⟨hf.reg.add hg.reg, fun x => ?_, fun j =>
    (grad_add (hf.reg.recenter j) (hg.reg.recenter j)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hf.grad j) (hg.grad j)) (by norm_num))⟩
  have h := (norm_add_le ..).trans (add_le_add (hf.sup x) (hg.sup x))
  exact h.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h) (by norm_num))

def relax (a : ℝ) := a + volume.real ringSet * (128 * a)^4

lemma of_cd (h : CdBall 1 f a) : Critical f (relax a) := by
  refine ⟨h.isCd, fun x => (h.eval x).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro j
  have hj := h.recenter j
  refine (intGrad_le ring_compact
    (fun _ hx => hj.isCd.contDiffAt (ring_ne hx)) ?_).trans
      (le_add_of_nonneg_left h.nonneg)
  intro x hx
  refine (fderiv_le_jnorm le_rfl).trans ((jnorm_le_cnorm hj.isCd (ring_ne hx)).trans ?_)
  have hm : max 1 (rad x)⁻¹ ≤ 128 :=
    max_le (by norm_num) ((inv_le_comm₀ ((by norm_num : (0 : ℝ) < 1/128).trans_le hx.1)
      (by norm_num)).mpr ((one_div _).symm.trans_le hx.1))
  rw [pow_one]
  exact (mul_le_mul_of_nonneg_left (hj.bound (ring_ne hx))
    (le_max_of_le_left zero_le_one)).trans (mul_le_mul_of_nonneg_right hm h.nonneg)

lemma exists_cd {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f : Tensor, cd 1 f δ → Critical f ε := by
  have hr' : Tendsto relax (𝓝[>] 0) (𝓝 (relax 0)) :=
    (show Continuous relax from by unfold relax; fun_prop).continuousWithinAt
  have hr : Tendsto relax (𝓝[>] 0) (𝓝 0) := by
    rwa [show relax 0 = 0 from by simp [relax]] at hr'
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨δ, hd, hr, hh⟩ := (h.and ((hr.eventually_le_const he).and
    ((eventually_le_nhds he).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨δ, hd, hh, fun _ hf => (of_cd hf).mono hr⟩

lemma margin {K : Set (V 4)} (hk : IsCompact K) (hs : K ⊆ Cyl.X) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ f g : Tensor, IsCd 1 f → IsCd 1 g → Critical (f-g) δ →
      (∫ x in K, ‖fderiv ℝ f x - fderiv ℝ g x‖ ^ 4) ≤ ε := by
  obtain ⟨s, hs'⟩ := exists_shifts_intGrad (E := Ten ℝ) hk (fun h => hs h rfl)
    (by norm_num : (0 : ℝ) < 1/128) (by norm_num : (1/128 : ℝ)*2 < 1/5)
  let δ := ε / (s.card + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, div_le_self he.le (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro f g hf hg h
  rw [← intGrad_sub hk.measurableSet (fun _ hx => hf.contDiffAt (hs hx))
    (fun _ hx => hg.contDiffAt (hs hx))]
  calc
    _ ≤ _ := hs' _ fun _ hx => h.reg.contDiffAt hx
    _ ≤ ∑ _j ∈ s, δ := Finset.sum_le_sum fun j _ => h.grad j
    _ ≤ ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (mul_div_cancel₀ _ (by positivity))

end Critical

section

variable [Cap.DZAPI] [Witness.API] {p : ℕ} {α : ℝ}

private lemma local_critical_margin (hp : 0 < p) {g : Tensor} {B : BlockField}
    (h : Cap.Reference α p g B) (has : CapTest α g) :
    ∃ ε > 0, ∀ f B', Loops p f → Loops p B' → Good f → IsCd 2 f → IsCd 1 B' →
      Critical (f-g) ε → cd 0 (B'-B) ε → CapTest α f ∧ Triker f B' := by
  obtain ⟨_, hk, hs, ε, he, hd⟩ := Cap.DZAPI.critical hp h
  obtain ⟨δ, hδ, hle, hl⟩ := Critical.margin hk hs he
  have hg1 := h.cg.of_le (by decide : (1 : ℕ∞ω) ≤ 50)
  obtain ⟨δ', hδ', hw⟩ : ∃ δ' > 0,
      ∀ f, Good f → IsCd 2 f → Critical (f-g) δ' → CapTest α f := by
    rcases has with has|has
    · obtain ⟨_, hk', hs', ε', he', hw⟩ :=
        Witness.stable has h.good (fun _ hx => h.cg.contDiffAt hx)
      obtain ⟨_, hδ', hle', hl'⟩ := Critical.margin hk' (fun _ hx => (hs' hx).1) he'
      refine ⟨_, hδ', fun f hg hf hb => .inl ?_⟩
      exact (hw _ hg (fun _ hx => hf.contDiffAt hx)
        (fun x _ => (hb.sup x).trans hle') (hl' f g (hf.of_le (by decide)) hg1 hb)).mono
          (le_add_of_nonneg_right he'.le)
    · exact ⟨_, hδ, fun _ _ _ _ => .inr has⟩
  refine ⟨_, lt_min hδ hδ', ?_⟩
  intro f B' hloop heB hg hf hb hc hB
  have hf1 := hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have ha := hc.mono (min_le_left ..)
  have hb' := hc.mono (min_le_right ..)
  exact ⟨hw _ hg hf hb',
    hd hloop heB hf1 hb (fun x _ => (ha.sup x).trans hle)
      (fun x _ => (CdBall.eval hB x).trans ((min_le_left ..).trans hle))
      (hl f g hf1 hg1 ha)⟩

lemma Panel.critical_margin {s : ℕ} {D : Set Pair} (d : Panel p α s 50 D) :
    ∃ ε > 0, ∀ x ∈ D, ∀ f, Loops p f → Good f → IsCd 2 f → Critical (f-x.1) ε →
      CapTest α f ∧ Triker f x.2 := by
  suffices h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : Panel.Env 50, x.val ∈ D →
      Loops p x.val.2 → ∀ f, Loops p f → Good f → IsCd 2 f → Critical (f-x.val.1) ε →
        CapTest α f ∧ Triker f x.val.2 by
    have h₀ : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    obtain ⟨ε, he, h⟩ := (h₀.and h).exists
    exact ⟨ε, he, fun x hx => h ⟨x, d.compact.mem hx⟩ hx
      (funext (d.seed hx).loop)⟩
  refine d.env_compact.eventually_all fun x hx => ?_
  have hs := d.seed hx
  obtain ⟨ε, he, hw⟩ := local_critical_margin d.hp (α := α)
    ⟨hs.reg.loops, funext hs.loop, regular (mem_fst (d.compact.mem hx)),
      regular (mem_snd (d.compact.mem hx)), hs.reg.good, hs.pos, hs.adapted,
      Or.inr (hs.reg.damped.of_le (by rw [coreLevel_eq, baseLevel_eq]; decide))⟩
    hs.reg.witness
  have he' : 0 < ε/16 := by positivity
  obtain ⟨δ, hd, _, hl⟩ := Critical.exists_cd he'
  have ht := GTends.space cd_valid (x := x)
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  filter_upwards [tendsto_fst.eventually ((eventually_le_nhds he').filter_mono
      nhdsWithin_le_nhds),
    (ht.fst.lower (by decide : 1 ≤ 50)).tendsto _ hd,
    (ht.snd.lower (Nat.zero_le _)).tendsto _ he] with z hz ha hb heB f hf hg hc hs
  refine hw _ _ hf heB hg hc
    ((regular (mem_snd z.2.mem)).of_le (by decide)) ?_ hb
  have h := ((hs.mono hz).add (hl _ ha)).mono (by linarith : 8 * (ε/16 + ε/16) ≤ ε)
  rwa [sub_add_sub_cancel] at h

end

lemma StationPoint.critical [Cap.DZAPI] [Witness.API] [Zoom] [Early]
    {p : Hy ℕ} {α : Hy ℝ} {g f : Hy Tensor} {B : Hy BlockField}
    (h : StationPoint p α g B) (he : Ev (Loops p f)) (hg : Ev (Good f))
    (hc : Ev (IsCd 2 f)) (hs : Ev (Critical (f-g) (b ^ (0.001 : ℝ)))) :
    Ev (CapTest α f ∧ Triker f B) := by
  obtain ⟨D, hd, hp, hx⟩ := h.panel 50
  have hP : Std 2 (fun ε => 0 < ε ∧ ∀ x ∈ D, ∀ u, Loops p u → Good u → IsCd 2 u →
      Critical (u-x.1) ε → CapTest α u ∧ Triker u x.2) := by
    ustd [hd, h.p_std, h.α_std]
  obtain ⟨ε, hε, hw⟩ := hP.ev_exists.mp (hp.mono fun d => d.critical_margin)
  have h₁ : b ^ (0.001 : ℝ) ≺[mac] 1 := by ugrow [b_pos, b_small, mac_subp]
  have h₂ := Budget.infinitesimal_level_iff.mp h₁ ε hε (hw.mono fun e => e.1)
  exact filter_all _ => (¡hw).2 _ ¡hx _ ¡he ¡hg ¡hc
    ((¡hs).mono ((le_abs_self _).trans (¡h₂).le))

/-! ## Render bridge -/

namespace RenderQuick

@[reducible] scoped instance (priority := 1002) : AddCommGroup Ctrl := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ Ctrl := by infer_instance
@[reducible] scoped instance (priority := 1002) : Dilate Ctrl := by infer_instance
@[reducible] scoped instance (priority := 1002) : AddCommGroup Data := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ Data := by infer_instance
@[reducible] scoped instance (priority := 1002) : Dilate Data := by infer_instance
end RenderQuick

open scoped RenderQuick

/-- Data associated to a vacuum station. -/
def furnish (x : Pair) : Data := ((x.1, 0), grav x.1, x.2)

def present (v : Pack) : Ctrl := ((v.1, 0), v.2)
def strip (w : Ctrl) : Pack := (w.1.1, w.2)

section

variable {α : ℝ} {p n : ℕ} {z : Circle}

lemma lin_strip (g : Tensor) (B : BlockField) (w : Ctrl) :
    lin B (whole B g) (strip w) = linOp (furnish (g,B)) w := by
  simp only [lin, linOp, whole, furnish, strip, driver, stressLin_vac]
  rw [add_sub_right_comm]

lemma furnish_loops {g : Tensor} {B : BlockField} (hg : Loops p g) (hb : Loops p B) :
    Loops p (furnish (g,B)) :=
  (hg.prod Loops.zero).prod ((grav_loops hg).prod hb)

lemma strip_loops {w : Ctrl} (h : Loops p w) : Loops p (strip w) :=
  h.fst.fst.prod h.snd

lemma strip_twist {w : Fin 2 → Ctrl} (h : LoopTwist p z w) :
    LoopTwist p z (fun i => strip (w i)) :=
  h.fst.fst.prod h.snd

lemma present_twist {v : Fin 2 → Pack} (h : LoopTwist p z v) :
    LoopTwist p z (fun i => present (v i)) :=
  (h.fst.prod LoopTwist.zero).prod h.snd

lemma present_ball {v : Pack} {r : ℝ} (h : cd n v r) (hc : Cap α v.2.1) :
    ctrlC (vacMode α) n (present v) r :=
  ⟨seedC_vac.mpr h.1, ⟨hc, h.2.1⟩, h.2.2⟩

lemma strip_ball {w : Ctrl} {r : ℝ} (h : ctrlC (vacMode α) n w r) :
    cd n (strip w) r ∧ Cap α (strip w).2.1 :=
  ⟨⟨h.1.1, h.2.1.2, h.2.2⟩, h.2.1.1⟩

lemma forceC_vac {f : Force} {r : ℝ} :
    forceC (vacMode α) n f r ↔ cd n f r ∧ Cap α f.2 :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

lemma GTends.seed {ι : Type} {l : Filter ι} {g : Tensor} {g' : ι → Tensor}
    (hg : GTends (cd n) g' l g) :
    GTends (seedC (vacMode α) n) (fun i => (g' i, 0)) l (g, 0) :=
  ⟨mem_seedC_vac.mpr hg.mem, fun _ he =>
    (hg.tendsto _ he).mono fun i h => by
      rw [Prod.mk_sub_mk, sub_self]
      exact seedC_vac.mpr h⟩

lemma GTends.capGauge {ι : Type} {l : Filter ι}
    {E : Type} [AddCommGroup E] {q : Gauge (V 4 → E)}
    {f : V 4 → E} {u : ι → V 4 → E}
    (h : GTends q u l f) (hc : Cap α f) (he : ∀ᶠ i in l, Cap α (u i)) :
    GTends (capG α q) u l f :=
  ⟨⟨_, hc, h.mem.choose_spec⟩, fun _ hε =>
    (he.and (h.tendsto _ hε)).mono fun _ e => ⟨e.1.sub hc, e.2⟩⟩

lemma GTends.station {ι : Type} {l : Filter ι} {x : Pair} {x' : ι → Pair}
    (hx : GTends (cd (n+2)) x' l x) (hs : Stable x.1)
    (hc : Vac α x.1) (he : ∀ᶠ i in l, Vac α (x' i).1) :
    GTends (dataC (vacMode α) n) (fun i => furnish (x' i)) l (furnish x) := by
  have h := hx.lower (Nat.le_add_right n _)
  exact h.fst.seed.prod seedC_solid.valid ((capG_valid cd_valid).prod cd_valid)
    (((hx.fst.grav hs).capGauge hc he).prod (capG_valid cd_valid) cd_valid h.snd)

lemma furnish_mem {x : Pair} (hx : (cd (n+2)).mem x) (hs : Stable x.1)
    (hc : Vac α x.1) :
    (dataC (vacMode α) n).mem (furnish x) :=
  ((cd_const hx).station hs hc (Eventually.of_forall fun _ => hc)).mem

lemma furnish_baseline {x : Pair}
    (hα : IsCut α) (hp : 0 < p)
    (hx : (cd (4 * baseLevel + 2)).mem x) (hg : Loops p x.1)
    (hb : Loops p x.2) (hpos : x.2.Pos)
    (hs : Stable x.1) (hc : Vac α x.1) (hd : Damping.Damped coreLevel x.1) :
    Baseline (vacMode α) p (furnish x) :=
  ⟨hα, hp, furnish_loops hg hb, furnish_mem hx hs hc, stressOp_vac _, hd,
    fun h => Bool.noConfusion h, hpos⟩

end

namespace Panel

variable {p : ℕ} {α : ℝ} {s n : ℕ} {D : Set Pair}
  (d : Panel p α s n D)
include d

lemma data_compact {k : ℕ} (hk : k + 2 ≤ n) :
    (dataC (vacMode α) k).Compact (furnish '' D) :=
  compact_image cd_valid d.compact fun _ hx _ _ _ he h =>
    (h.lower hk).station (d.stable hx) (d.seed hx).reg.vac (he.mono fun _ e => (d.seed e).reg.vac)

lemma dense [BridgeAPI] (hn : 4 * baseLevel + 2 ≤ n)
    {x : Pair} (hx : x ∈ D) :
    JointDense (vacMode α) p (furnish x) :=
  let h := d.seed hx
  BridgeAPI.jointDense
    (furnish_baseline d.hα d.hp ((d.lower hn).compact.mem hx)
      h.reg.loops (funext h.loop) h.pos (d.stable hx) h.reg.vac h.reg.damped)
    h.reg.witness h.adapted h.reg.toSeed.intrinsic.physicalDense

end Panel

/-- Level requirements for invoking the macro linear solver.
We take `k` above Render's lower threshold. -/
structure Load (s k : ℕ) : Prop where
  high : 4 * baseLevel + 2 ≤ k
  rate : 1.0001 / (s : ℝ) ≤ 1 / (↑(k + 5 : ℕ) + 0.5)

lemma Panel.setup [BridgeAPI] {p : ℕ} {α : ℝ} {s k : ℕ} {D : Set Pair}
    (d : Panel p α s (3000+k+2) D) (hk : Load s k) :
    Setup (vacMode α) p k (furnish '' D) := by
  have h := hk.high
  refine ⟨d.hα, d.hp, ?_, d.data_compact ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ h
    rw [densityLevel_eq', baseLevel_eq]
    decide
  · change 3000 + baseLevel + 2 ≤ _
    omega
  · rintro _ ⟨_, hx, rfl⟩
    exact furnish_loops (d.seed hx).reg.loops (funext (d.seed hx).loop)
  · rintro _ ⟨_, hx, rfl⟩
    exact (d.seed hx).pos
  · rintro _ ⟨_, hx, rfl⟩
    exact (d.seed hx).damped.damped hk.rate
  · exact fun _ _ h => Bool.noConfusion h
  · rintro _ ⟨_, hx, rfl⟩
    exact d.dense (by omega) hx

lemma rate_fits [Zoom] [Early] (k : ℕ) :
    Ev (1.0001 / (S : ℝ) ≤ 1 / ((k : ℝ) + 0.5)) := by
  have h : 0 < (k : ℝ) + 0.5 := by positivity
  ugrow [h, S_tick]

lemma load_fits [Zoom] [Early] {k : ℕ} (hk : 4 * baseLevel + 2 ≤ k) :
    Ev (Load S k) :=
  (rate_fits _).mono fun e => ⟨hk, e⟩

/-! ## Internal smooth fields -/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [CdScale E]
  [AddCommGroup F] [Module ℝ F] [CdScale F]

/-- Through all orders (not just standard orders).
We use this for some test spaces. -/
def Polished (x : E) : Prop :=
  ∀ n, (cd n).mem x

namespace Polished

variable {x y : E} {v : F} {w : E × F} {z : Fin 2 → E}

protected lemma zero : Polished (0 : E) := fun _ => cd_valid.zero_mem
protected lemma add (hx : Polished x) (hy : Polished y) : Polished (x+y) :=
  fun n => cd_valid.add_mem (hx n) (hy n)
protected lemma neg (hx : Polished x) : Polished (-x) :=
  fun n => cd_valid.neg_mem (hx n)
protected lemma sub (hx : Polished x) (hy : Polished y) : Polished (x-y) :=
  fun n => cd_valid.sub_mem (hx n) (hy n)
protected lemma smul (hx : Polished x) (a : ℝ) : Polished (a • x) :=
  fun n => cd_valid.smul_mem _ (hx n)

lemma prod (hx : Polished x) (hv : Polished v) : Polished (x,v) :=
  fun n => cd_mem_prod.mpr ⟨hx n, hv n⟩
lemma fst (hw : Polished w) : Polished w.1 := fun n => mem_fst (hw n)
lemma snd (hw : Polished w) : Polished w.2 := fun n => mem_snd (hw n)

lemma two (hz : ∀ i, Polished (z i)) : Polished z :=
  fun n => cd_mem_two.mpr fun i => hz i n
lemma sheet (hz : Polished z) (i : Fin 2) : Polished (z i) :=
  fun n => cd_mem_two.mp (hz n) i

end Polished

lemma Slick.of_polished {x : Hy E} (hx : Ev (Polished x)) : Slick x :=
  fun n => hx.mono fun e => e n

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℕ} {z : Circle}

lemma Polished.smooth {f : V 4 → E} (hf : Polished f) : IsCd ∞ f :=
  ⟨(regular (hf 0)).at_zero, fun hx =>
    contDiffAt_infty.mpr fun n => (regular (hf n)).contDiffAt hx⟩

lemma polished_of_twists {u : Fin 2 → V 4 → E} (hp : 0 < p) (ht : Twists p z u)
    (hc : ∀ i, IsCd ∞ (u i)) : Polished u :=
  fun _ => cd_mem_two.mpr <| ht.cd_mem hp (fun i => (hc i).of_le (WithTop.coe_le_coe.mpr le_top))

end

lemma Polished.canAdd {x : Pack} (h : Polished x) : CanAdd x :=
  CanAdd.of_mem (h 2)

/-- Twisted smooth targets for linear pressure or linear solve. -/
structure TestForce (p : ℕ) (α : ℝ) (z : Circle) (f : Fin 2 → Force) : Prop where
  tw : LoopTwist p z f
  polish : Polished f
  cap i : Cap α (f i).2

/-- Twisted smooth variations. -/
structure TestPack (p : ℕ) (α : ℝ) (z : Circle) (v : Fin 2 → Pack) : Prop where
  tw : LoopTwist p z v
  polish : Polished v
  cap i : Cap α (v i).2.1

namespace TestForce

variable {p : ℕ} {α : ℝ} {z : Circle} {x y : Fin 2 → Force}

protected lemma zero : TestForce p α z 0 := ⟨.zero, .zero, fun _ => Cap.zero⟩

protected lemma add (h : TestForce p α z x) (g : TestForce p α z y) :
    TestForce p α z (x+y) :=
  ⟨h.tw.add g.tw, h.polish.add g.polish, fun i => (h.cap i).add (g.cap i)⟩

protected lemma sub (h : TestForce p α z x) (g : TestForce p α z y) :
    TestForce p α z (x-y) :=
  ⟨h.tw.sub g.tw, h.polish.sub g.polish, fun i => (h.cap i).sub (g.cap i)⟩

protected lemma neg (h : TestForce p α z x) :
    TestForce p α z (-x) :=
  ⟨h.tw.neg, h.polish.neg, fun i => (h.cap i).neg⟩

protected lemma smul (h : TestForce p α z x) (a : ℝ) :
    TestForce p α z (a • x) :=
  ⟨h.tw.smul _, h.polish.smul _, fun i => (h.cap i).smul _⟩

end TestForce

namespace TestPack

variable {p : ℕ} {α : ℝ} {z : Circle} {x y : Fin 2 → Pack}

protected lemma zero : TestPack p α z 0 := ⟨.zero, .zero, fun _ => Cap.zero⟩

protected lemma add (h : TestPack p α z x) (g : TestPack p α z y) :
    TestPack p α z (x+y) :=
  ⟨h.tw.add g.tw, h.polish.add g.polish, fun i => (h.cap i).add (g.cap i)⟩

protected lemma sub (h : TestPack p α z x) (g : TestPack p α z y) :
    TestPack p α z (x-y) :=
  ⟨h.tw.sub g.tw, h.polish.sub g.polish, fun i => (h.cap i).sub (g.cap i)⟩

protected lemma neg (h : TestPack p α z x) :
    TestPack p α z (-x) :=
  ⟨h.tw.neg, h.polish.neg, fun i => (h.cap i).neg⟩

protected lemma smul (h : TestPack p α z x) (a : ℝ) :
    TestPack p α z (a • x) :=
  ⟨h.tw.smul _, h.polish.smul _, fun i => (h.cap i).smul _⟩

end TestPack

/-! ## Final return criterion -/

def Reachable (p : ℕ) (α : ℝ) (B : BlockField) (x : Pack) (n : ℕ) : Prop :=
  ∀ (z : Circle) (f : Fin 2 → Force), TestForce p α z f → ∀ ε > 0,
    ∃ v : Fin 2 → Pack, TestPack p α z v ∧ ∀ i, cd n (lin B x (v i) - f i) ε

section

variable {p : ℕ} {α : ℝ} {B : BlockField} {x : Pack} {g : Tensor}

lemma Reachable.lower {n k : ℕ} (h : Reachable p α B x n) (hk : k ≤ n) :
    Reachable p α B x k :=
  fun _ _ hf _ he =>
    let ⟨_, hv, he⟩ := h _ _ hf _ he
    ⟨_, hv, fun i => cd_lower hk (he i)⟩

lemma Reachable.joint (h : Reachable p α B (whole B g) (200 + baseLevel)) (hc : Vac α g) :
    JointDense (vacMode α) p (furnish (g,B)) := by
  intro z f ht hm ε he
  have hf : TestForce p α z f :=
    ⟨ht, Polished.two fun i n => ⟨_, (forceC_vac.mp (hm i n).choose_spec).1⟩,
      fun i => (forceC_vac.mp (hm i 0).choose_spec).2⟩
  obtain ⟨v, hv, he⟩ := h z f hf ε he
  refine ⟨_, present_twist hv.tw,
    fun i n => ⟨_, present_ball (hv.polish.sheet i n).choose_spec (hv.cap i)⟩, ?_⟩
  intro i
  rw [← lin_strip]
  have ha := lin_cap (x := whole B g) (B := B) (α := α) (v := v i) hc (hv.cap i)
  exact forceC_vac.mpr ⟨he i, ha.sub (hf.cap i)⟩

lemma Reachable.reg [UpgradeAPI]
    (h : Reachable p α B (whole B g) (200 + baseLevel))
    (hα : IsCut α) (hp : 0 < p)
    (hx : (cd coreLevel).mem (g,B)) (hg : Loops p g)
    (hb : Loops p B) (hpos : B.Pos)
    (hs : Stable g) (hc : Vac α g) (hd : Damping.Damped coreLevel g)
    (ht : Triker g B) (hw : CapTest α g) :
    Render.Reg α p g := by
  have hk : 4 * baseLevel + 2 ≤ coreLevel := by
    rw [coreLevel_eq, baseLevel_eq]; decide
  have ha := furnish_baseline (x := (g,B)) hα hp ⟨_, cd_lower hk hx.choose_spec⟩
    hg hb hpos hs hc hd
  exact ⟨hα, hp, congrFun hg, regular (mem_fst hx), hd, hc, hw,
    (intrinsicSeed_vac (c := vacMode α) hp).mp
      (UpgradeAPI.intrinsic ha (h.joint hc) ht)⟩

lemma attained [Gravity.API]
    (hs : Stable x.1) (hg : Good x.1)
    (hx : (cd 4).mem x) (hb : (cd 4).mem B)
    (ht : Triker x.1 B) (hz : res B x = 0) :
    x = whole B x.1 := by
  let u := gaugeC B x.1 - x.2.2
  have he : grav x.1 + gaugeZ B u = x.2.1 := sub_eq_zero.mp (congrArg Prod.fst hz)
  have hd : divert x.1 x.2.1 = 0 := congrArg Prod.snd hz
  have ha := (cd_const hx).lower (by decide : 3 ≤ 4)
  have hu : u = 0 := by
    refine ht (((cd_const hb).gaugeC (cd_const hx).fst).sub cd_valid ha.snd.snd).mem ?_
    rw [show gaugeZ B u = x.2.1 - grav x.1 by rw [← he, add_sub_cancel_left],
      (divert_linear _).sub (ha.snd.fst.isCd.of_le (by decide)) (ha.fst.grav hs).isCd,
      hd, Gravity.API.bianchi hg ha.fst.isCd, sub_self]
  rw [hu, (gaugeZ_linear B).zero, add_zero] at he
  exact Prod.ext rfl (Prod.ext he.symm (sub_eq_zero.mp hu).symm)

end

lemma StationPoint.returns [Gravity.API] [UpgradeAPI] [Cap.DZAPI] [Witness.API]
    [Zoom] [Early] {p : Hy ℕ} {α : Hy ℝ} {g : Hy Tensor} {B : Hy BlockField}
    (h : StationPoint p α g B)
    {x : Hy Pack} (hx : Slick x) (hl : Ev (Loops p x)) (hc : Ev (Cap α x.2.1))
    (hd : Ev (Damping.Ma (1.0001 / (S : ℝ)) x.1))
    (hs : Ev (Critical (x.1 - g) (b ^ (0.001 : ℝ))))
    (hz : Ev (res B x = 0))
    (hr : Ev (Reachable p α B x (200 + baseLevel))) :
    Ev (Returns p α S b g B x) := by
  have he : Ev (Loops p x.1) := hl.mono fun e => e.fst
  have hu := h.critical he (hd.mono fun e => e.base.good) (hx.fst.isCd 2) hs
  exact filter_all _ =>
    have ha : Stable x.1 := stable_loops ¡h.hp (congrFun ¡he) ¡(hx.fst.isCd 2)
      (¡hd).base.good
    have hw := attained ha (¡hd).base.good ¡(hx 4) ¡(h.b_slick 4) (¡hu).2 ¡hz
    have hv : Cap α (grav x.1) :=
      (show x.2.1 = grav x.1 from congrArg (fun y => y.2.1) hw) ▸ ¡hc
    have hr' : Reachable p α B (whole B x.1) (200 + baseLevel) :=
      (congrArg (fun y => Reachable p α B y (200 + baseLevel)) hw).mp ¡hr
    ⟨¡hz, hw,
      hr'.reg ¡h.hα ¡h.hp
        (cd_mem_prod.mpr ⟨¡(hx.fst coreLevel), ¡(h.b_slick coreLevel)⟩)
        ¡he (funext (¡h.seeded).loop) (¡h.seeded).pos ha hv
        ((¡hd).damped ¡(rate_fits coreLevel)) (¡hu).2 (¡hu).1,
      ¡hd, (¡hs).sup, (¡hs).grad⟩

/-!
## Macro-scale linear response

Linear solve at the regular macro station. We use Render (Ma2).
The same solver will serve in two regimes:

* **Smooth data** with bounds in all through-standard classical gauges.
* **Regular data** controlled in `H` spaces with width weights,
  the sources already starting at positive regularity in the first row.
  Here we need simultaneous estimates, and the conversion at half
  orders from cylinder `H` to uniformly local Sobolev.

Families of either kind pass through the solver continuously.
We also use the solver to lift tests in all twists.

We arrange for one solver across the levels by first overspilling the
compact station set, keeping its level of standardness.
-/

/-! ### Finite solver -/

namespace MacroSolve

def half (n : ℕ) : ℝ := 1/2 + n

/-- Solver estimates are supplied simultaneously at a range of half levels. -/
def levels (k : ℕ) : Finset ℝ := (Finset.range k).image half

/-- Uniformly local Sobolev response gauges. -/
def src (n : ℕ) : Gauge Force :=
  (hLoc (half n)).prod (hLoc (half n - 1))

def dst (n : ℕ) : Gauge Pack :=
  (hLoc (half n + 1)).prod ((hLoc (half n)).prod (hLoc (half n + 1)))

abbrev Resolve := Pair → Force → Pack

def Can (α : ℝ) (k : ℕ) (f : Force) : Prop :=
  Cap α f.2 ∧ (cd k).mem f

/-- Resolving in one compact panel at height `k`. -/
structure Resolves (p : ℕ) (α : ℝ) (k : ℕ) (D : Set Pair)
    (C : ℝ) (F : Resolve) : Prop where
  zero x : F x 0 = 0
  solves ⦃x⦄ : x ∈ D → ∀ ⦃f⦄, Can α k f →
    Cap α (F x f).2.1 ∧ lin x.2 (whole x.2 x.1) (F x f) = f
  echo ⦃x⦄ : x ∈ D → ∀ ⦃f⦄, Can α k f → Loops p f → Loops p (F x f)
  twist ⦃x⦄ : x ∈ D → ∀ ⦃z : Circle⦄ ⦃f : Fin 2 → Force⦄,
    (∀ i, Can α k (f i)) → LoopTwist p z f → LoopTwist p z (fun i => F x (f i))
  bound ⦃x⦄ : x ∈ D → ∀ ⦃f⦄, Can α k f → ∀ n < k, ∀ r, src n f r →
    dst n (F x f) (C * r)
  cont ⦃ι : Type⦄ ⦃l : Filter ι⦄ ⦃x⦄ ⦃x' : ι → Pair⦄ ⦃f⦄ ⦃u : ι → Force⦄ :
    x ∈ D → (∀ᶠ i in l, x' i ∈ D) →
    Cap α f.2 → (∀ᶠ i in l, Cap α (u i).2) →
    GTends (cd (3000+k+2)) x' l x → GTends (cd k) u l f →
    ∀ n, 1000 + n ≤ k → GTends (cd n) (fun i => F (x' i) (u i)) l (F x f)

lemma levels_mem {k : ℕ} : ∀ s ∈ levels k, s ∈ Icc (1/2 : ℝ) (k : ℝ) := by
  intro s hs
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
  have h : (n : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_range.mp hn)
  unfold half
  exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), by linarith⟩

section

variable [BridgeAPI] [SpaceHAPI] [LinearAPI]
  {p k s : ℕ} {α : ℝ} {D : Set Pair}

lemma resolves (d : Panel p α s (3000+k+2) D) (hk : Load s k) :
    ∃ C F, Resolves p α k D C F := by
  obtain ⟨L, h⟩ := LinearAPI.solver (hs := d.setup hk) rfl
    (d.data_compact le_rfl) (levels k) levels_mem
  obtain ⟨C, _, hC⟩ := h.bound
  let F (x) (f) := strip (L (furnish x) f)
  have hD {x} (hx : x ∈ D) : furnish x ∈ furnish '' D := mem_image_of_mem _ hx
  have hb : (5 : ℝ) ≤ k := by
    exact_mod_cast (show 5 ≤ k from (show 5 ≤ 4 * baseLevel + 2 from by
      rw [baseLevel_eq]; decide).trans hk.high)
  have hdr := drop_forceC_H (c := vacMode α) hb (k := k) le_rfl
  have hm {f} (hf : Can α k f) : (forceH (vacMode α) k).mem f :=
    hdr.mem ⟨_, forceC_vac.mpr ⟨hf.2.choose_spec, hf.1⟩⟩
  refine ⟨C, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold F
    rw [map_zero]
    rfl
  · intro x hx f hf
    exact ⟨(h.mem (hD hx) (hm hf)).choose_spec.2.1.1,
      (lin_strip ..).trans (h.solves (hD hx) (hm hf))⟩
  · exact fun _ hx _ hf he => strip_loops (h.loops (hD hx) (hm hf) he)
  · exact fun _ hx _ _ hf ht => strip_twist (h.twist (hD hx) (fun i => hm (hf i)) ht)
  · intro x hx f hf n hn r hr
    have hh := hC (hD hx) (hm hf) (s := half n)
      (.inr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
      (r := r) ⟨hr.1, hf.1, hr.2⟩
    exact ⟨hh.1.1, hh.2.1.2, hh.2.2⟩
  intro ι l x x' f u hx he hc hu ht hf n hn
  have hh := hm ⟨hc, hf.mem⟩
  constructor
  · obtain ⟨_, hv⟩ := (drop_ctrlH_C (show (n : ℝ) + 4 ≤ k by
        exact_mod_cast (show n + 4 ≤ k by omega)) (fun _ => by omega)).mem
      (h.mem (hD hx) hh)
    exact ⟨_, (strip_ball hv).1⟩
  have h₁ := ht.station (d.stable hx) (d.seed hx).reg.vac
    (he.mono fun _ hz => (d.seed hz).reg.vac)
  have h₂ := hdr.tendsto (f := u) (x := f) (l := l) (fun _ hε =>
    ((hf.tendsto _ hε).and hu).mono fun _ a => forceC_vac.mpr ⟨a.1, a.2.sub hc⟩)
  intro ε he'
  obtain ⟨δ, hd, hc⟩ := h.continuous (hD hx) hh n hn ε he'
  filter_upwards [he, h₁.tendsto δ hd, h₂ δ hd] with i hi h₁ h₂
  exact (strip_ball (hc (hD hi) h₁ h₂)).1

end

/-! ### Overspill and through-standard-order solves -/

/-- Overspill the level request with a level-2 standard witness. -/
lemma overspill_panel {E : Type} (P : Hy (ℕ × E → Prop))
    (h : ∀ n : ℕ, ∃ x : Hy E, Std 2 x ∧ Ev (P (n, x))) :
    ∃ n : Hy ℕ, Std 2 n ∧ ¬ Std 0 n ∧ ∃ x : Hy E, Std 2 x ∧ Ev (P (n, x)) := by
  have ha (n : Hy ℕ) (hn : Std 0 n) : Ev (∃ x, condition 2 P (n, x)) := by
    obtain ⟨m, hm⟩ := std_zero_iff.mp hn
    obtain ⟨x, hx, hp⟩ := h m
    have e := (condition_iff (hx.map (fun x => (m, x)))).mpr hp
    filter_upwards [hm, e] with i hi he
    exact ⟨x, by rwa [hi]⟩
  obtain ⟨n, hn, hg, hp⟩ := std_overspill (fun n => ∃ x, condition 2 P (n, x)) ha
  have hn₂ : Std 2 n := hn.mono (by decide)
  have hs : Std 2 (fun x => condition 2 P (n, x)) :=
    std_condition.map₂ hn₂ (fun q n x => q (n, x))
  obtain ⟨x, hx, he⟩ := hs.ev_exists.mp hp
  exact ⟨n, hn₂, hg, x, hx, (condition_iff (hn₂.map₂ hx Prod.mk)).mp he⟩

/-- Same estimate passes from source to variation at all half levels,
with a standard-at-level-2 cost. -/
def Estimates (f : Hy Force) (v : Hy Pack) : Prop :=
  ∀ n : ℕ, ∃ C : Hy ℝ, Std 2 C ∧ Ev (∀ a, src n f a → dst n v (C * a))

lemma vm_estimates {p k : Hy ℕ} {α C : Hy ℝ} {D : Hy (Set Pair)} {F : Hy Resolve}
    (hk : ¬ Std 0 k) (hc : Std 2 C) (h : Ev (Resolves p α k D C F))
    {x : Hy Pair} {f : Hy Force} (hx : Ev (x ∈ D)) (hf : Ev (Can α k f)) :
    Estimates f (F x f) :=
  fun n => ⟨C, hc, filter_all _ =>
    (¡h).bound ¡hx ¡hf n ¡(not_std_iff.mp hk n (.const n))⟩

section

variable [BridgeAPI] [SpaceHAPI] [LinearAPI]
  [Zoom] [Early] {p : Hy ℕ} {α : Hy ℝ}

lemma high_solver {K : Hy (Set Param)} {g : Hy (Param → Tensor)}
    {B : Hy (Param → BlockField)} (h : Ground p α K g B)
    (P : Hy (ℕ → Prop)) (hP : ∀ n : ℕ, Ev (P n)) :
    ∃ k : Hy ℕ, ¬ Std 0 k ∧ Ev (P k) ∧
      ∃ (D : Hy (Set Pair)) (C : Hy ℝ) (F : Hy Resolve), Std 2 C ∧
        Ev (Resolves p α k D C F) ∧ Ev (∀ t ∈ K, (g t, B t) ∈ D) := by
  let Q : Hy (ℕ × Set Pair → Prop) := fun (n,D) =>
    Panel p α S (3000+n+2) D ∧ P n ∧
    1.0001 / (S : ℝ) ≤ 1 / (↑(n+5 : ℕ) + 0.5) ∧ ∀ t ∈ K, (g t, B t) ∈ D
  obtain ⟨k, hk, hi, D, hd, he⟩ := overspill_panel Q (fun n =>
    let ⟨_, hd, hp, hx⟩ := h.panel (3000+n+2)
    ⟨_, hd, filter_all _ => ⟨¡hp, ¡(hP n), ¡(rate_fits (n+5)), ¡hx⟩⟩)
  have hs : Std 2 (fun C => ∃ F, Resolves p α k D C F) := by
    ustd [hk, hd, h.p_std, h.α_std]
  obtain ⟨C, hc, hr⟩ := hs.ev_exists.mp
    (filter_all _ => resolves (¡he).1
      ⟨(¡(not_std_iff.mp hi _ (.const (4 * baseLevel + 2)))).le, (¡he).2.2.1⟩)
  obtain ⟨F, hf⟩ := ev_exists.mp hr
  exact ⟨k, hi, he.mono (fun e => e.2.1), D, C, F, hc, hf, he.mono fun e => e.2.2.2⟩

lemma resolve_family {K : Hy (Set Param)} {g : Hy (Param → Tensor)}
    {B : Hy (Param → BlockField)} (h : Ground p α K g B)
    {f : Hy (Param → Force)} (hf : Source p α K f) :
    ∃ v : Hy (Param → Pack), Response p α K g B f v ∧
      (∀ t : Hy Param, Ev (t ∈ K) → Estimates (f t) (v t)) := by
  let x : Hy (Param → Pair) := fun t => (g t, B t)
  obtain ⟨k, hi, hp, D, C, F, hc, hr, hx⟩ :=
    high_solver h (fun k => GCont (cd (3000+k+2)) K x ∧ GCont (cd k) K f)
      (fun n => ev_and.mpr ⟨(h.g_cont.prod h.b_cont) _, hf.cont n⟩)
  have ha : Ev (∀ t ∈ K, Can α k (f t)) :=
    filter_all _ => fun t ht => ⟨(¡hf.cap) t ht, ((¡hp).2 t ht).mem⟩
  have hz : Ev (∀ t ∈ K, Cap α (F (x t) (f t)).2.1 ∧
      lin (B t) (whole (B t) (g t)) (F (x t) (f t)) = f t) :=
    filter_all _ => fun t ht => (¡hr).solves ((¡hx) t ht) ((¡ha) t ht)
  refine ⟨(fun t => F (x t) (f t)), ⟨?_, ?_,
    hz.mono (fun e t ht => (e t ht).1), hz.mono (fun e t ht => (e t ht).2), ?_⟩, ?_⟩
  · intro n
    filter_upwards [hp, hx, hr, hf.cap, not_std_iff.mp hi _ (.const (1000+n))]
      with _ hp hx hr he hk
    intro t ht
    have hK : ∀ᶠ t in 𝓝[K] t, t ∈ K := self_mem_nhdsWithin
    exact hr.cont (hx t ht) (hK.mono hx) (he t ht) (hK.mono he)
      (hp.1 t ht) (hp.2 t ht) n hk.le
  · exact filter_all _ => fun t ht =>
      (¡hr).echo ((¡hx) t ht) ((¡ha) t ht) ((¡hf.loops) t ht)
  · exact hr.mono fun e t _ hz => (congrArg (F (x t)) hz).trans (e.zero _)
  · exact fun t ht => vm_estimates hi hc hr
      (filter_all _ => (¡hx) t ¡ht) (filter_all _ => (¡ha) t ¡ht)

lemma resolve_twist {g : Hy Tensor} {B : Hy BlockField} (h : StationPoint p α g B)
    {z : Hy Circle} {f : Hy (Fin 2 → Force)} (ht : Ev (LoopTwist p z f))
    (hc : Ev (∀ i, Cap α (f i).2)) (hf : Slick f) :
    ∃ v : Hy (Fin 2 → Pack), Ev (LoopTwist p z v) ∧ Ev (∀ i, Cap α (v i).2.1) ∧
      Ev (∀ i, lin B (whole B g) (v i) = f i) ∧ (∀ i : Fin 2, Estimates (f i) (v i)) := by
  obtain ⟨k, hi, hp, D, C, F, hC, hr, hx⟩ :=
    high_solver h (fun k => (cd k).mem f) hf
  have ha : Ev (∀ i, Can α k (f i)) :=
    filter_all _ => fun i => ⟨(¡hc) i, cd_mem_two.mp ¡hp i⟩
  have hd := hx.mono fun e => e 0 rfl
  have hz : Ev (∀ i, Cap α (F (g,B) (f i)).2.1 ∧
      lin B (whole B g) (F (g,B) (f i)) = f i) :=
    filter_all _ => fun i => (¡hr).solves ¡hd ((¡ha) i)
  exact ⟨_, filter_all _ => (¡hr).twist ¡hd ¡ha ¡ht,
    hz.mono (fun e i => (e i).1), hz.mono (fun e i => (e i).2),
    fun i => vm_estimates hi hC hr hd (ha.mono fun e => e i)⟩

end

/-! ### Through the regular levels -/

lemma Estimates.bound {f : Hy Force} {v : Hy Pack} (h : Estimates f v) {B : Budget}
    (hb : mac ≤ B) {σ : Hy ℝ} {n : ℕ} (hf : f ≲g[B, src n] σ) :
    v ≲g[B, dst n] σ := by
  obtain ⟨a, ha, hs⟩ := hf
  obtain ⟨C, hc, he⟩ := h n
  exact ⟨_, filter_all _ => (¡he) a ¡ha, by ugrow [hc.level_bound.mono hb, hs]⟩

lemma Estimates.smooth [SpaceHAPI] {f : Hy Force} {v : Hy Pack} (h : Estimates f v)
    {B : Budget} (hb : mac ≤ B) {σ : Hy ℝ} (hf : ∀ n : ℕ, f ≲g[B, cd n] σ)
    (n : ℕ) : v ≲g[B, cd n] σ := by
  have h₁ : Drop (cd (n+7)) (src (n+6)) := by
    refine (drop_cd_hLoc ?_ ?_).prod (drop_cd_hLoc ?_ ?_) <;>
      unfold half <;> push_cast <;> linarith
  have h₂ : Drop (dst (n+6)) (cd n) := by
    refine (drop_hLoc_cd ?_).prod ((drop_hLoc_cd ?_).prod (drop_hLoc_cd ?_)) <;>
      unfold half <;> push_cast <;> linarith
  exact h₂.gbound (h.bound hb (h₁.gbound (hf _)))

/-- Additional local Sobolev interface used to transfer estimates.
We need the embedding at the *same* real order; allowing an extra
width weight absorbs dyadic accumulation. -/
class EndpointAPI : Prop where
  valid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} : (hLoc (n := 4) (E := E) s).Valid
  h_loc [Zoom] [Depth] [Early] [Slow] [Deep]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} {u : Hy (V 4 → E)} {A : Hy ℝ}
    (h : u ≲g[poly, H s (tw r 1)] A) : u ≲g[poly, hLoc s] A

section
open scoped SmoothBranching.Ultra.Auction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma loc_ok [EndpointAPI] {s : Hy ℝ} :
    EvValid (hLoc (n := 4) (E := E) s) :=
  .of_forall EndpointAPI.valid

variable [Zoom] [Depth] [Early] [Slow]
  {u : Hy (V 4 → E)} {σ : Hy ℝ} {s : ℝ}

lemma pass_higher [Deep] [EndpointAPI]
    (h : ∀ n : ℕ, u ≲g[poly, H s (tw r n)] σ) (n : ℕ) :
    u ≲g[poly, hLoc (s+n)] r ^ (-(n:ℝ)) * σ := by
  let c : Hy ℝ := r ^ (-(n:ℝ))
  refine EndpointAPI.h_loc <| h_two (a := c) (b := c) (h (n+1)) (h (n+1))
    (Budget.Bound.refl _) (Budget.Bound.refl _) (fun k hk => ?_)
  unfold tw tau c
  aprice [r_pos,hk]

lemma return_width [CylAPI]
    (h : ∀ n : ℕ, u ≲g[poly, hLoc (s+n)] r ^ (-(n:ℝ)) * σ) (n : ℕ) :
    u ≲g[poly, H s (tw r n)] σ := by
  have hk : SpaceKit poly E := CylAPI.spaces subp_poly
  refine h_two (a := 1) (b := r ^ (n:ℝ)) (hk.loc_h (h 0)) (hk.loc_h (h n))
    (by simp; exact Budget.Bound.refl _) (by ugrow [r_pos]) (fun k hk => ?_)
  simp only [tw, tau, Nat.cast_zero, add_zero, Pi.one_apply]
  aprice [r_pos,hk]

end

lemma Estimates.regular [Zoom] [Depth] [Early] [Slow] [Deep] [EndpointAPI] [CylAPI]
    {f : Hy Force} {v : Hy Pack} (h : Estimates f v) {σ : Hy ℝ}
    (hf : ∀ n : ℕ, f ≲g[poly, regForce (tw r n)] σ) (n : ℕ) :
    v ≲g[poly, regControl (tw r n)] σ := by
  have he (m) := regForce_iff.mp (hf m)
  have hg (m : ℕ) : f ≲g[poly, src m] r ^ (-(m:ℝ)) * σ := by
    refine (loc_ok.prod_iff loc_ok).mpr
      ⟨pass_higher (fun j => (he j).1) m, ?_⟩
    rw [show half m - 1 = -1/2 + m by unfold half; ring]
    exact pass_higher (fun j => (he j).2) m
  have hv (m) :=
    (loc_ok.prod_iff (prod_ok loc_ok loc_ok)).mp <|
      h.bound (mac_subp.trans subp_poly) (hg m)
  have hu (m) := (loc_ok.prod_iff loc_ok).mp (hv m).2
  have e (m : ℕ) : 3/2 + m = half m + 1 := by unfold half; ring
  refine regControl_iff.mpr
    ⟨return_width ?_ n, return_width (fun j => (hu j).1) n, return_width ?_ n⟩
  · intro m; rw [e]; exact (hv m).1
  · intro m; rw [e]; exact (hu m).2

/-! ### Assembly -/

theorem solves [BridgeAPI] [SpaceHAPI] [LinearAPI] [EndpointAPI] [CylAPI] :
    MacroAPI where
  smooth h _ hf hb := by
    obtain ⟨_, hv, h⟩ := resolve_family h hf
    exact ⟨_, hv, fun t ht => (h t ht).smooth mac_subp (hb t ht)⟩
  regular h _ hf hb := by
    obtain ⟨_, hv, h⟩ := resolve_family h hf
    exact ⟨_, hv, fun t ht => (h t ht).regular (hb t ht)⟩
  twisted h _ _ ht hc hb := by
    obtain ⟨_, ht, hc, he, h⟩ := resolve_twist h ht hc (fun n => (hb n).mem)
    exact ⟨_, ht, hc, he, fun n => cd_two_iff.mpr fun i =>
      (h i).smooth mac_subp (fun k => cd_two_iff.mp (hb k) i) n⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Solve.MacroSolve.solves

end MacroSolve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve
