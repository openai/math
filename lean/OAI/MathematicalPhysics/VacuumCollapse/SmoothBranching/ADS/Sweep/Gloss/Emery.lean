module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gloss.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossView
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify

/-!
# Polishing through PEC

We smooth wall and temporal gauges near a compact set for the stability
argument of Gloss (ADf). In doing so we track the wall marking too.
The gauges must obey laws exactly for the new PEC problem. And to ensure
compatibility we also want an **exact** Nick trace along the edge, coming
from prescribed (varying) data.

Compared with smoothing the PEC fields themselves, this is easy. Nick
data can be smoothed and projected algebraically, shadow data follow
by tangential differentiation. For the time connection we correct the
wall discrepancy by extending on a collar. No PDE or Einstein
constraints are involved in this step.

We also prepare initial data. Near the rim we have Boots providing
compatible data — we can transfer compatibility despite changing
gauge, using recoloring. In the interior we also allow general
constrained data. Both can be patched: the interior PEC data are
given by the same canonical slice recipe.

Then solve by Stability, justify Full by Propagation and recover
the marked solution. We adjust the scale once more here, because it
is important in applications that the polish converge even in the
original gauge. And because of the smoothing, we have propagation
of smoothness; where unconstrained PEC evolution is smooth, the
recovery works to that order. We conclude Gloss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gloss

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan CEFE Sweep.Gauge CEFE.Gauge _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

section
open Ultra.NearJet.Extensions

abbrev ball := Drum.unit

variable {n m : ℕ}

/-! ## Smoothing on neighborhoods -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {f g : E → F} {f' g' : Hy (E → F)}

/-- Smooth approximation, at one point. -/
structure Buff (n : ℕ) (f : E → F) (f' : Hy (E → F)) (x : E) : Prop where
  tends : TendsCAt n uf @f' f x
  sheen {y : Hy E} : Near (𝓝 x) y → Ev (SmoothNear f' y)

namespace Buff

lemma limit (hf : Buff n f f' x) (h : f =ᶠ[𝓝 x] g) : Buff n g f' x :=
  ⟨hf.tends.congr (.of_forall fun _ => rfl) h, hf.sheen⟩

lemma of_le (hf : Buff n f f' x) (hm : m ≤ n) : Buff m f f' x :=
  ⟨hf.tends.of_le (by exact_mod_cast hm), hf.sheen⟩

lemma self (h : SmoothNear f x) : Buff n f f x :=
  ⟨(h.cd.of_le (cast_le_infty n)).tendsCAt, fun hy => hy.ev h.eventually⟩

@[elab_without_expected_type]
lemma pipe {g : F → G} {g' : Hy (F → G)}
    (hf : Buff n f f' x) (hg : Buff n g g' (f x)) :
    Buff n (fun y => g (f y)) (fun y => g' (f' y)) x :=
  ⟨hf.tends.andThen hg.tends, fun hy =>
    ((hf.sheen hy).and (hg.sheen (hf.tends.near hy))).mono fun h => h.2.comp h.1⟩

lemma prodMk {g : E → G} {g' : Hy (E → G)} (hf : Buff n f f' x) (hg : Buff n g g' x) :
    Buff n (fun y => (f y, g y)) (fun y => (f' y, g' y)) x :=
  ⟨hf.tends.prodMk hg.tends, fun hy =>
    ((hf.sheen hy).and (hg.sheen hy)).mono fun h => h.1.prodMk h.2⟩

lemma add (hf : Buff n f f' x) (hg : Buff n g g' x) :
    Buff n (fun y => f y + g y) (fun y => f' y + g' y) x :=
  ⟨hf.tends.add hg.tends, fun hy =>
    ((hf.sheen hy).and (hg.sheen hy)).mono fun h => h.1.add h.2⟩

lemma sub (hf : Buff n f f' x) (hg : Buff n g g' x) :
    Buff n (fun y => f y - g y) (fun y => f' y - g' y) x :=
  ⟨hf.tends.sub hg.tends, fun hy =>
    ((hf.sheen hy).and (hg.sheen hy)).mono fun h => h.1.sub h.2⟩

lemma parts {f : V 4 → F} {f' : Hy (V 4 → F)} {p}
    (h : Buff (n+1) f f' p) : Buff n (parts f) (parts f') p where
  tends := .of_nearJet fun _ hx => .pi hx (fun i => (h.tends.nearJet hx).pd i le_rfl)
  sheen hx := (h.sheen hx).mono fun h => SmoothNear.pi_iff.mpr h.pd

/-- Localizing an additive correction by a cutoff. -/
lemma mask {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (hf : x ∈ tsupport b → Buff n (fun _ => 0) f' x) :
    Buff n (fun _ => 0) (fun y => b y • f' y) x := by
  by_cases h : x ∈ tsupport b
  · have hg := ((Buff.self (SmoothNear.of_contDiff hb)).prodMk (hf h)).pipe
      (.self (SmoothNear.of_contDiff (contDiff_fst.smul contDiff_snd)))
    exact hg.limit (.of_forall fun y => smul_zero (b y))
  have hz := notMem_tsupport_iff_eventuallyEq.mp h
  constructor
  · exact contDiffAt_const.tendsCAt.congr
      ((tendsto_snd.eventually hz).mono fun _ h => by rw [h, Pi.zero_apply, zero_smul]) .rfl
  · intro y hy
    exact (hy.ev hz.eventuallyEq_nhds).mono fun h =>
      (SmoothNear.const (0:F)).congr (h.mono fun _ hz => by dsimp only; rw [hz, Pi.zero_apply, zero_smul])

end Buff

private lemma cutoff {L : Set (V 4)} (c : IsClosed L)
    {P : V 4 → Prop} (h : ∀ p ∈ L, ∀ᶠ q in 𝓝 p, P q) :
    ∃ b : V 4 → ℝ, ContDiff ℝ ∞ b ∧ (∀ p ∈ L, b =ᶠ[𝓝 p] 1) ∧ ∀ p ∈ tsupport b, P p := by
  obtain ⟨b, hb, _, he, hs⟩ := (flat 4).exists_cutoff (t := {q | P q}) c
    (fun p hp => mem_interior_iff_mem_nhds.mpr (h p hp))
  exact ⟨_, (cd_iff_contDiff (flat _) line).mp (hb.cd reg_flat le_rfl), he, @hs⟩

/-- Smooth approximation on a neighborhood, unchanged if already smooth. -/
theorem soften [CompleteSpace F] {L : Set (V 4)} (c : IsClosed L)
    {f : V 4 → F} (h : ∀ p ∈ L, ContDiffAt ℝ n f p) :
    ∃ f' : Hy (V 4 → F),
      (∀ p ∈ L, ∀ᶠ q in 𝓝 p, Buff n f f' q) ∧
      ((∀ p ∈ L, SmoothNear f p) → Ev (f' = f)) := by
  by_cases hs : ∀ p ∈ L, SmoothNear f p
  · exact ⟨f, fun p hp => (hs p hp).eventually.mono fun _ => Buff.self, fun _ => .of_forall rfl⟩
  obtain ⟨b, hb, he, hu⟩ := cutoff c (fun p hp => (h p hp).eventually (by simp))
  let g := fun p => b p • f p
  have cg : ContDiff ℝ n g := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport b
    · exact (hb.contDiffAt.of_le (cast_le_infty n)).smul (hu p hp)
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hp).mono fun q h => by
      dsimp only [g]; rw [h, Pi.zero_apply, zero_smul]
  obtain ⟨u, cu, tu, _⟩ := PDE.smoothApprox (n := n) cg
  obtain ⟨k, hk⟩ := exists_near (atTop : Filter ℕ)
  refine ⟨u k, fun p hp => ?_, fun h => (hs h).elim⟩
  filter_upwards [(he p hp).eventuallyEq_nhds] with q h
  exact ⟨((tu q trivial).reindex hk.tendsto).congr (.of_forall fun _ => rfl)
    (h.mono fun p h => by dsimp only [g]; rw [h, Pi.one_apply, one_smul]),
    fun _ => Ev.of_forall (.of_contDiff (cu _))⟩

end

/-! ## Surface data

These are used only on the wall, testing jets always on the
extension by retraction. Here we fix the edge values and project
to exact Nick data as well.
-/

abbrev Canvas := V 4 × Mat 6 6

def paint (B : Plate) (p : V 4) : Canvas := (B.z p, B.H p)

abbrev surface (B : Plate) := paint B ∘ ball.retract

abbrev Genuine (v : Canvas) := Nick v.1 v.2

/-- Project both tag and Nick. Here the drum wall in V 4 is
itself the mark cylinder in those coordinates. -/
def restore (v : Canvas) : Canvas :=
  (ball.retract v.1, nickFix (ball.retract v.1, v.2))

variable {p : V 4} {K : Set (V 4)} {B : Plate} {B' : Hy Plate}

lemma wall_range : p ∈ ball.wall ↔ p ∈ range cylMap :=
  tall_wall.trans mem_range_cylMap.symm

lemma smooth_retract (hp : p ∈ ball.wall) : SmoothNear ball.retract p :=
  (Drum.eventually_depth_wall hp).mono fun _ => Drum.contDiffAt_retract'

section
variable [RetractorAPI]

lemma restore_eq {v : Canvas} (h : Genuine v) : restore v = v := by
  rw [restore, Drum.retract_eq (wall_range.mpr h.cyl), retractor.fixed h]

lemma near_restore {v : Canvas} (h : Genuine v) :
    SmoothNear restore v ∧ ∀ᶠ w in 𝓝 v, Genuine (restore w) := by
  have hv := wall_range.mpr h.cyl
  have hr := (smooth_retract hv).comp (SmoothNear.of_contDiff (E := Canvas) contDiff_fst)
  have hg := hr.prodMk (SmoothNear.of_contDiff contDiff_snd)
  have ht := retractor.near h
  constructor
  · apply hr.prodMk
    refine SmoothNear.comp (g := nickFix) ?_ hg
    simpa only [SmoothNear, Drum.retract_eq hv] using ht.mono (fun _ h => h.1)
  · have t : Tendsto (fun w : Canvas => (ball.retract w.1, w.2)) (𝓝 v) (𝓝 (v.1,v.2)) := by
      simpa only [Drum.retract_eq hv] using hg.continuousAt.tendsto
    filter_upwards [t.eventually ht, ((Drum.tendsto_retract hv).comp
      continuous_fst.continuousAt).eventually eventually_mem_nhdsWithin]
      with w h hw using h.2 (wall_range.mp hw)

end

/-- Improvement at a wall point of surface data (given directly by σ). -/
structure Clear (n : ℕ) (B : Plate) (σ : Hy (V 4 → Canvas)) (p : V 4) : Prop where
  buff : Buff n (surface B) (σ ∘ ball.retract) p
  nick {q : Hy (V 4)} : Near (𝓝 p) q → Ev (∀ᶠ y in 𝓝 q, Genuine (σ y))

lemma clear_restore [RetractorAPI] (hp : p ∈ ball.wall)
    {k} (hv : B.Valid ball k p)
    {σ : Hy (V 4 → Canvas)} (h : Buff n (surface B) σ p) :
    Clear n B (fun q => restore (σ q)) p := by
  have hi : ∀ᶠ q in 𝓝 p, Genuine (surface B q) :=
    (Drum.tendsto_retract hp).eventually (hv.nick hp)
  obtain ⟨hs, hn⟩ := near_restore hi.self_of_nhds
  constructor
  · have g : Buff n (surface B) (fun q => restore (σ q)) (ball.retract p) := by
      rw [Drum.retract_eq hp]
      exact (h.pipe (.self hs)).limit (hi.mono fun _ => restore_eq)
    refine ((Buff.self (smooth_retract hp)).pipe g).limit ?_
    exact ((Drum.tendsto_retract hp).eventually eventually_mem_nhdsWithin).mono
      (fun _ h => congrArg (paint B) (Drum.retract_eq h))
  · intro q hq
    exact (((h.tends.near hq).ev hn.eventually_nhds).and (h.sheen hq)).mono
      fun h => h.2.continuousAt.eventually (p := fun v => Genuine (restore v)) h.1

/-- Time-zero foot. -/
def ankle (p : V 4) : V 4 := tx 0 (sp p)

lemma smooth_ankle : SmoothNear ankle p :=
  .of_contDiff (contDiff_const.tx contDiff_sp)

lemma ankle_wall (hp : p ∈ ball.wall) : ankle p ∈ ball.wall :=
  Drum.tx_mem_wall.mpr (Drum.mem_wall.mp hp)

/-- Edge data with fixed tagging, converging with derivatives. -/
structure Trim (n : ℕ) (B : Plate) (J : Hy Plate) : Prop where
  cuff : Ev (∀ x ∈ ball.rim,
    Genuine (paint J (tx 0 x)) ∧ J.z (tx 0 x) = B.z (tx 0 x))
  change : ∀ p ∈ ball.wall, Buff n (surface B ∘ ankle) (surface J ∘ ankle) p

variable {J : Hy Plate}

/-- Exact agreements in painting the surface. -/
structure Lines (K : Set (V 4)) (B : Plate) (J : Hy Plate)
    (σ : Hy (V 4 → Canvas)) : Prop where
  hem : Ev (∀ x ∈ ball.rim, σ (tx 0 x) = paint J (tx 0 x))
  fixed : (∀ p ∈ K, B.Valid ball ∞ p) → (∀ p ∈ ball.wall, B.z p ∈ ball.wall) →
    Ev (∀ p ∈ ball.wall, (σ p).1 = B.z p)

/-- K includes the full rim. -/
def Border (K : Set (V 4)) : Prop :=
  ∀ x ∈ ball.rim, tx 0 x ∈ K

private def adjust (J : Plate) (g : V 4 → Canvas) (p : V 4) : Canvas :=
  g p + (surface J (ankle p) - g (ankle p))

private lemma blend [RetractorAPI]
    (c : IsClosed K) (full : Border K)
    (hv : ∀ p ∈ K, B.Valid ball n p) (h : Trim n B J) :
    ∃ σ, Lines K B J σ ∧
      ∀ p ∈ K ∩ ball.wall, ∀ᶠ q in 𝓝[ball.wall] p,
        B.Valid ball n q → Clear n B σ q := by
  obtain ⟨g, buff, hold⟩ := soften (c.inter ball.isClosed_wall) (f := surface B)
    (fun p hp => ((hv _ hp.1).reg_z hp.2).self_of_nhds.prodMk
      (((hv _ hp.1).reg_H hp.2).self_of_nhds))
  refine ⟨fun p => restore (adjust J g p), ⟨?_, ?_⟩, ?_⟩
  · refine h.cuff.mono fun h x hx => ?_
    rw [adjust, ankle, sp_tx, add_sub_cancel, surface, Function.comp_apply,
      Drum.retract_eq (Drum.tx_mem_wall.mpr hx), restore_eq (h x hx).1]
  · intro hs hz
    have keep := hold (fun p hp => SmoothNear.prodMk ((hs _ hp.1).reg_z hp.2)
      ((hs _ hp.1).reg_H hp.2))
    refine (keep.and h.cuff).mono fun h p hp => ?_
    change ball.retract ((g p).1 + ((surface J (ankle p)).1 - (g (ankle p)).1)) = _
    rw [h.1]
    simp only [surface, Function.comp_apply, Drum.retract_eq hp,
      Drum.retract_eq (ankle_wall hp), paint,
      show J.z (ankle p) = B.z (ankle p) from (h.2 _ (Drum.mem_wall.mp hp)).2,
      sub_self, add_zero, Drum.retract_eq (hz _ hp)]
  · intro p hp
    filter_upwards [eventually_mem_nhdsWithin,
      (buff p hp).filter_mono nhdsWithin_le_nhds] with q hq hg hv
    apply clear_restore hq hv
    have ha := (buff (ankle q) ⟨full _ (Drum.mem_wall.mp hq), ankle_wall hq⟩).self_of_nhds
    exact (hg.add ((h.change q hq).sub ((Buff.self smooth_ankle).pipe ha))).limit
      (.of_forall fun _ => by simp)

/-! ## Correcting the time connection -/

variable {σ : Hy (V 4 → Canvas)}

lemma Clear.tint (h : Clear n B σ p) :
    Buff n (B.z ∘ ball.retract) (fun p => (σ (ball.retract p)).1) p :=
  h.buff.pipe (.self (.of_contDiff contDiff_fst))

lemma Clear.halo (h : Clear n B σ p) :
    Buff n (B.H ∘ ball.retract) (fun p => (σ (ball.retract p)).2) p :=
  h.buff.pipe (.self (.of_contDiff contDiff_snd))

lemma Clear.shadow_buff [PlateAPI] (h : Clear (n+1) B σ p) :
    Buff n (shadow ball B.H) (shadow ball (fun p => (σ p).2)) p :=
  ((h.halo.of_le n.le_succ).prodMk h.halo.parts).pipe
    (.self (.of_contDiff (cd_shadowMap _)))

def discrepancy (σ : V 4 → Canvas) (f : V 4 → TAlg) (p : V 4) : TAlg :=
  (shadow ball (fun p => (σ p).2) p).A 0 - f p

lemma Clear.bias [PlateAPI] {f : Hy (V 4 → TAlg)}
    (h : Clear (n+1) B σ p) (hf : Buff n B.a f p) :
    Buff n (discrepancy (paint B) B.a) (discrepancy σ f) p :=
  (h.shadow_buff.pipe (.self (.of_contDiff ((contDiff_apply _ _ 0).comp contDiff_snd)))).sub hf

private lemma collar [PlateAPI] {f : Hy (V 4 → TAlg)} {k}
    (hp : p ∈ ball.wall)
    (hv : ∀ᶠ q in 𝓝[ball.wall] p, B.Valid ball k q)
    (hs : ∀ᶠ q in 𝓝[ball.wall] p, Clear (n+1) B σ q)
    (hf : ∀ᶠ q in 𝓝 p, Buff n B.a f q) :
    ∀ᶠ q in 𝓝 p, Buff n (fun _ => 0) (discrepancy σ f ∘ ball.retract) q := by
  have t := Drum.tendsto_retract hp
  have z : discrepancy (paint B) B.a ∘ ball.retract =ᶠ[𝓝 p] fun _ => 0 :=
    (t.eventually (hv.and eventually_mem_nhdsWithin)).mono
      fun _ h => sub_eq_zero.mpr (h.1.sync h.2)
  filter_upwards [t.eventually hs, t.eventually (hf.filter_mono nhdsWithin_le_nhds),
    z.eventuallyEq_nhds, (smooth_retract hp).eventually] with q h hf z hr
  exact ((Buff.self hr).pipe (h.bias hf)).limit z

def retouch (b : V 4 → ℝ) (σ : V 4 → Canvas) (f : V 4 → TAlg) : Plate where
  z p := (σ p).1
  H p := (σ p).2
  a p := f p + b p • discrepancy σ f (ball.retract p)

/-- Regular perturbation of a gauge. -/
structure Gleam (n : ℕ) (B : Plate) (B' : Hy Plate) (p : V 4) : Prop where
  time : Buff n B.a B'.a p
  clear : p ∈ ball.wall → Clear (n+1) B (paint B') p
  valid {q : Hy (V 4)} : Near (𝓝 p) q → Ev (B'.Valid ball ∞ q)

lemma gleam_retouch {b : V 4 → ℝ} {f : Hy (V 4 → TAlg)}
    (ht : Buff n B.a (retouch b σ f).a p)
    (hc : p ∈ ball.wall → Clear (n+1) B σ p ∧ b =ᶠ[𝓝 p] 1) :
    Gleam n B (retouch b σ f) p := by
  refine ⟨ht, fun hp => (hc hp).1, fun {q} hq => ?_⟩
  by_cases hp : p ∈ ball.wall
  · obtain ⟨h, hb⟩ := hc hp
    apply (Ev.and (ht.sheen hq) ((h.tint.sheen hq).and
      ((h.halo.sheen hq).and ((h.nick hq).and (hq.ev hb))))).mono
    rintro i ⟨a,z,v,good,he⟩
    refine ⟨a, fun _ => z, fun _ => v, fun _ => good.filter_mono nhdsWithin_le_nhds, fun hp => ?_⟩
    simp only [retouch, Drum.retract_eq hp, he, Pi.one_apply, one_smul, discrepancy,
      add_sub_cancel]
  · have ev : Ev (q ∉ ball.wall) := hq.ev (ball.isClosed_wall.isOpen_compl.eventually_mem hp)
    exact ((ht.sheen hq).and ev).mono fun h => ⟨h.1, fun hw => (h.2 hw).elim,
      fun hw => (h.2 hw).elim, fun hw => (h.2 hw).elim, fun hw => (h.2 hw).elim⟩

lemma closed_lift {X : Type} [TopologicalSpace X] {x : X} {W : Set X}
    (c : IsClosed W) {P : X → Prop} (h : x ∈ W → ∀ᶠ y in 𝓝[W] x, P y) :
    ∀ᶠ y in 𝓝 x, y ∈ W → P y := by
  by_cases hx : x ∈ W
  · exact eventually_nhdsWithin_iff.mp (h hx)
  · exact (c.isOpen_compl.eventually_mem hx).mono fun _ h hw => (h hw).elim

/-- Smooth the gauge, holding given edge data. -/
theorem gleaming [PlateAPI] [RetractorAPI]
    (c : IsClosed K) (sub : K ⊆ ball.tube) (full : Border K)
    (hv : ∀ p ∈ K, ∀ᶠ q in 𝓝[ball.tube] p, B.Valid ball (n+1 : ℕ) q)
    (h : Trim (n+1) B J) :
    ∃ B' : Hy Plate, Lines K B J (paint B') ∧
      ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Gleam n B B' q := by
  have hv₁ (p) (hp : p ∈ K) := (hv p hp).self_of_nhdsWithin (sub hp)
  obtain ⟨σ, lines, hs⟩ := blend c full hv₁ h
  obtain ⟨f, hf, _⟩ := soften c (n := n)
    (fun p hp => ((hv₁ p hp).reg.self_of_nhds.of_le (by simp)))
  have hv₂ (p) (hp : p ∈ K) :=
    (hv p hp).filter_mono (nhdsWithin_mono _ ball.wall_subset_tube)
  have cl p (hp : p ∈ K ∩ ball.wall) :=
    (hv₂ p hp.1).mp (hs p hp)
  obtain ⟨b, cb, eb, bb⟩ := cutoff (c.inter ball.isClosed_wall)
    (fun p hp => collar hp.2 (hv₂ p hp.1) (cl p hp) (hf p hp.1))
  refine ⟨retouch b σ f, lines, fun p hp => ?_⟩
  have hc : ∀ᶠ q in 𝓝 p, q ∈ ball.wall → Clear (n+1) B σ q ∧ b =ᶠ[𝓝 q] 1 :=
    closed_lift ball.isClosed_wall (fun hw => (cl p ⟨hp,hw⟩).and
      (((eb p ⟨hp,hw⟩).eventuallyEq_nhds).filter_mono nhdsWithin_le_nhds))
  filter_upwards [hf p hp, hc] with q hf hc
  apply gleam_retouch _ hc
  exact (hf.add (Buff.mask cb (bb q))).limit (.of_forall fun _ => add_zero _)

/-! ## Edge compatibility for the actual perturbation

On the edge, the Nick data of the base gauge (from displaying W)
coincide with those from the Boot S. This uses the rigidity lemma,
since the tag agrees and the physical data agree towards each point of
the edge. Now the Nick data from the perturbed Boots converge with
derivatives by stability of this same rigidity, using their jet
bounds and fixed tagging. This provides exactly the data for smoothing
as above, preserving the **perturbed** Boot Nicks on the edge.
-/

variable {W S : Wall (flat 4)} {S' : Hy (Wall (flat 4))}
variable {x : V 3} {U : Set (V 4)} {k : ℕ∞ω}

lemma project_ankle : ball.retract (ankle p) = rimPoint (sp p) := by
  rw [ankle, Drum.retract_tx]; rfl

lemma near_project_ankle (hp : p ∈ ball.wall) :
    ∀ᶠ q in 𝓝 p, ∃ x ∈ ball.rim, ball.retract (ankle q) = tx 0 x := by
  have t := (Drum.tendsto_retract (ankle_wall hp)).comp smooth_ankle.continuousAt
  filter_upwards [t.eventually eventually_mem_nhdsWithin] with q h
  rw [Function.comp_apply, project_ankle] at h
  exact ⟨_, Drum.tx_mem_wall.mp h, project_ankle⟩

lemma valid_edge [DisplayAPI] (b : Boot S) (hx : x ∈ ball.rim) :
    (plate S).Valid ball ∞ (tx 0 x) := by
  obtain ⟨_,sub,h⟩ := b
  exact ((display_smooth h).sat _ (sub (base_sheet (ball.rim_subset_base hx)))).valid

lemma cuff_smooth [DisplayAPI] (hp : p ∈ ball.wall) :
    ∀ᶠ q in 𝓝 p, ∀ S : Wall (flat 4), Boot S → SmoothNear (surface (plate S) ∘ ankle) q := by
  have s := (smooth_retract (ankle_wall hp)).comp smooth_ankle
  filter_upwards [s.eventually, (near_project_ankle hp).eventually_nhds] with q s h S b
  have a : SmoothNear (surface (plate S)) (ball.retract (ankle q)) := by
    obtain ⟨x,hx,e⟩ := h.self_of_nhds
    have v := valid_edge b hx
    have w := (Drum.tx_mem_wall (t := 0)).mpr hx
    rw [e]
    exact SmoothNear.prodMk (v.reg_z w) (v.reg_H w)
  exact (a.comp (f := fun y => ball.retract (ankle y)) s).congr (h.mono fun _ ⟨_,hx,e⟩ => congrArg (paint (plate S))
    (Drum.retract_eq (e.symm ▸ Drum.tx_mem_wall.mpr hx)))

lemma cuff_change [DisplayAPI] [EdgeMoves] (c : Step (n+5) S S')
    (hp : p ∈ ball.wall) :
    Buff n (surface (plate S) ∘ ankle) (surface (plate S') ∘ ankle) p := by
  have a := cuff_smooth hp
  refine ⟨?_, fun hq => ((hq.ev a).and c.boot).mono fun h => h.1 _ h.2⟩
  refine TendsCAt.prodMk ?_ ?_
  · have b := (a.self_of_nhds S c.base).cd.fst
    refine ((b.of_le (cast_le_infty n)).tendsCAt).congr ?_ (.of_forall fun _ => rfl)
    filter_upwards [tendsto_snd.eventually (near_project_ankle hp),
      tendsto_fst.eventually c.edge] with v h e
    obtain ⟨x,hx,r⟩ := h
    simp only [Function.comp_apply, surface, r, paint]
    exact tag_edge_eq e.symm hx
  · simp only [project_ankle]
    exact contDiff_sp.contDiffAt.tendsCAt.andThen (EdgeMoves.rim_moves c (Drum.mem_wall.mp hp))

lemma not_inside (h : x ∈ ball.rim) : x ∉ interior disk := by
  rw [← tall_base, ball.interior_base]
  exact fun hx => hx.2 h

/-- Agreement with Boot at a foot. -/
def Shod (W S : Wall (flat 4)) (S' : Hy (Wall (flat 4))) (d : Hy Data) (x : V 3) : Prop :=
  ∃ O ∈ 𝓝 x, EqOn S.floorData W.floorData (O ∩ interior disk) ∧
    Ev (EqOn S'.floorData d (O ∩ interior disk))

variable {d : Hy Data}

lemma Shod.floor (h : Shod W S S' d x) :
    S.floorData =ᶠ[𝓝[interior disk] x] W.floorData := by
  obtain ⟨O,ho,he,_⟩ := h
  exact mem_of_superset (inter_mem_nhdsWithin _ ho) fun _ h => he ⟨h.2,h.1⟩

lemma painted [DisplayAPI] [EdgeAPI]
    (w : Display W k U) (b : Boot S) (e : S.edgeMap = W.edgeMap)
    (hx : x ∈ ball.rim) (p : tx 0 x ∈ U)
    (h : S.floorData =ᶠ[𝓝[interior disk] x] W.floorData) :
    paint (plate S) (tx 0 x) = paint (plate W) (tx 0 x) := by
  obtain ⟨_,sub,s⟩ := b
  have y := sub (base_sheet (ball.rim_subset_base hx))
  have a := display_smooth s
  have z := (EdgeAPI.edge a.toFired w.toFired y p (a.foot_eq w y p h)
    (eventually_mem_nhdsWithin.mono fun _ => tag_edge_eq e))
  unfold MatchEdge at z
  exact Prod.ext (z.self_of_nhdsWithin hx).1 (z.self_of_nhdsWithin hx).2

theorem trimming [DisplayAPI] [EdgeAPI] [EdgeMoves]
    (w : Display W k U) (c : Step (n+5) S S') (e : S.edgeMap = W.edgeMap)
    (full : Border K) (sub : K ⊆ U) (data : GlossData m W K d S S') :
    Trim n (plate W) (plate S') where
  cuff := by
    refine (c.boot.and c.edge).mono fun h x hx => ?_
    have w := (Drum.tx_mem_wall (t := 0)).mpr hx
    exact ⟨((valid_edge h.1 hx).nick w).self_of_nhdsWithin w,
      tag_edge_eq (h.2.trans e) hx⟩
  change p hp := by
    apply (cuff_change c hp).limit
    filter_upwards [near_project_ankle hp] with q h
    obtain ⟨x,hx,r⟩ := h
    have shod : Shod W S S' d x :=
      (data x (full x hx)).resolve_right (fun h => not_inside hx h.1)
    simp only [surface, Function.comp_apply, r]
    exact painted w c.base e hx (sub (full x hx)) shod.floor

/-! ## Initial data, spatial

In the interior we lift canonically. At the rim (and extending through
it) we use displayed Boot data. At a foot with Boot control, the result
is simply given by the displayed Boot as a germ. Convergence need only
be on the disk (all jets through its edge).
-/

variable {y : Hy (V 3)}

open Classical in
def sole (S : Wall (flat 4)) (d : Data) (x : V 3) : RawSp :=
  if x ∈ interior disk then footLift d x else footRaw S x

lemma sole_in (h : x ∈ interior disk) (S : Wall (flat 4)) (d : Data) :
    sole S d =ᶠ[𝓝 x] footLift d :=
  (isOpen_interior.eventually_mem h).mono fun _ hy => ite_eq_left hy

/-- Pointwise requirements on the spatial data besides regularity. -/
structure Fit (S : Wall (flat 4)) (d : Data) (x : V 3) : Prop where
  eqn : ExactSp (sole S d) 1 x 0
  read : x ∈ interior disk → selector (sole S d) x = d x
  rim : x ∈ ball.rim → sole S d =ᶠ[𝓝 x] footRaw S
  smooth : (x ∈ interior disk → SmoothNear d x) → SmoothNear (sole S d) x

lemma boot_sheet {x : V 3} (hx : x ∈ disk) : tx 0 x ∈ sheet := ⟨_, hx, rfl⟩

lemma sole_boot [DisplayAPI] [InitialAPI] [SurfaceAPI] [SecondAPI]
    (b : Boot S) (hx : x ∈ disk) {d : Data}
    (e : S.floorData =ᶠ[𝓝[interior disk] x] d) :
    Fit S d x ∧ sole S d =ᶠ[𝓝 x] footRaw S := by
  obtain ⟨U,sub,h⟩ := b
  have s := display_smooth h
  have he : sole S d =ᶠ[𝓝 x] footRaw S := by
    filter_upwards [eventually_nhdsWithin_iff.mp (eventually_eventually_nhdsWithin.mpr e)] with y h
    unfold sole; split_ifs with hy
    · rw [s.foot y hy (sub (boot_sheet (interior_subset hy)))]
      exact spLift_congr .rfl (by
        simpa only [isOpen_interior.nhdsWithin_eq hy] using EventuallyEq.symm (h hy))
    · rfl
  have hp := sub (boot_sheet hx)
  have sat := s.sat _ hp
  refine ⟨⟨(sat.exact_eq.cut (sat.reg.self_of_nhds.differentiableAt (by decide))).congr he.symm,
    ?_, fun _ => he, ?_⟩, he⟩
  · intro hi
    have hm := h.inner hi hp
    exact (selector_congr he).trans (((s.floor hm).symm.trans (s.gauge.floor h.toBasic hm)).trans
      (e.eq_of_nhdsWithin hi))
  · intro _
    have v : SmoothNear (glass S) _ := sat.reg
    exact ((v.comp (f := tx 0) (.of_contDiff (contDiff_const.tx contDiff_id))).post
      cd_foot_slot).congr he.symm

lemma skin_cd : ContDiff ℝ k (defZ ∘ (tx 0 : V 3 → V 4)) :=
  (Wall.gloss_defZ _).comp (contDiff_const.tx contDiff_id)

lemma skin_ne (hx : x ∈ interior disk) : defZ (tx 0 x) ≠ 0 :=
  (defZ_pos.mpr (by simpa)).ne'

lemma sole_inner [InitialAPI] [AdapterAPI] {d : Data}
    (hx : x ∈ interior disk)
    (hd : ContDiffAt ℝ 4 d x)
    (h : ∀ᶠ y in 𝓝 x, d.VacAtΛ (-3) y) :
    Fit S d x := by
  have a := spLift_spec skin_cd.contDiffAt (skin_ne hx)
    ⟨hd, h.mono fun _ h => h.toValidAt⟩
  have e := sole_in hx S d
  refine ⟨(a.1 h.self_of_nhds).congr e.symm, fun _ => (selector_congr e).trans a.2.1,
    fun hr => (not_inside hr hx).elim, ?_⟩
  intro hs
  apply SmoothNear.congr _ e.symm
  filter_upwards [hs hx, isOpen_interior.mem_nhds hx, h] with y hd hy hv
  exact cd_spLift le_rfl skin_cd.contDiffAt (skin_ne hy) hd hv.pos

private lemma sole_step {u} {v : Hy (V 3 → RawSp)}
    (h : TendsJet n (uf ×ˢ 𝓝[disk] x) (fun z => @v z.1) Prod.snd u x)
    (hy : Near (𝓝[disk] x) y) :
    NearJet n v u y x :=
  ⟨hy.of_within, h.reindex hy.index_pair.tendsto⟩

lemma aligned_disk {f : Hy (V 3 → RawSp)} {g g' : V 3 → RawSp}
    (a : NearJet n f g y x) (hx : x ∈ disk)
    (h : ContDiffAt ℝ n g' x)
    (he : g =ᶠ[𝓝[disk] x] g') : NearJet n f g' y x := by
  refine ⟨a.point, h, a.cd, fun j hj => ?_⟩
  have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  rw [← iter_congr_rel (tall_base ▸ ball.uniqueDiffOn_base) hx
    (a.cd₀.of_le hj') (h.of_le hj') he]
  exact a.iter j hj

/-- Both routes for foot perturbation, as in GlossData. -/
def Granted (n : ℕ) (W S : Wall (flat 4)) (S' : Hy (Wall (flat 4))) (d : Hy Data)
    (x : V 3) : Prop :=
  Shod W S S' d x ∨
    (x ∈ interior disk ∧
      (∀ᶠ y in 𝓝 x, TendsCAt n uf @d W.floorData y) ∧
      ∃ O ∈ 𝓝 x, Ev (∀ y ∈ O, d.VacAtΛ (-3) y))

lemma Granted.eventually (g : Granted n W S S' d x) :
    ∀ᶠ y in 𝓝 x, Granted n W S S' d y := by
  rcases g with ⟨O,h,f⟩ | ⟨hx,v,O,h,f⟩
  · exact (eventually_eventually_nhds.mpr h).mono fun _ h => .inl ⟨O,h,f⟩
  · filter_upwards [isOpen_interior.mem_nhds hx, v.eventually_nhds,
      eventually_eventually_nhds.mpr h] with _ hx v h using .inr ⟨hx,v,O,h,f⟩

lemma Granted.spatial [DisplayAPI] [InitialAPI] [AdapterAPI] [SurfaceAPI] [SecondAPI] [PaneAPI]
    (g : Granted m W S S' d x)
    (w : Display W k U) (hk : (n : ℕ∞ω) ≤ k) (c : Step (n+4) S S') (hm : n+4 ≤ m)
    (hx : tx 0 x ∈ U) (hy : Near (𝓝[disk] x) y) :
    NearJet n (sole S' d) (footRaw W) y x ∧ Ev (Fit S' d y) := by
  have xd := floor_mem w.tube hx
  have yn := hy.of_within
  rcases g with g | ⟨hi,u,O,oh,vo⟩
  · obtain ⟨_,sub,s⟩ := c.base
    have e := (display_smooth s).foot_eq w (sub (boot_sheet xd)) hx g.floor
    obtain ⟨O,oh,_,he⟩ := g
    have a : Ev (Fit S' d y ∧ sole S' d =ᶠ[𝓝 y] footRaw S') := by
      apply (c.boot.and (hy.mem_of_within.and
        ((yn.ev (eventually_eventually_nhds.mpr oh)).and he))).mono
      rintro i ⟨b,d,o,h⟩
      exact sole_boot b d (eventually_nhdsWithin_iff.mpr
        (mem_of_superset o fun _ ho hi => h ⟨ho,hi⟩))
    have j := aligned_disk (sole_step (n := n) (v := footRaw S') (c.near le_rfl xd) hy)
      xd ((w.cd_foot hx).of_le hk) e
    exact ⟨j.congr (a.mono fun h => h.2.symm) .rfl, a.mono fun h => h.1⟩
  · have t := u.self_of_nhds.nearJet yn
    have hp := (w.paneW.floor_vac hi hx).pos
    have j : NearJet n (footLift d) (footLift W.floorData) y x :=
      ⟨yn, tendsJet_spLift (skin_cd.contDiffAt.nearJet yn).tendsJet (skin_ne hi)
        (t.of_le (by omega)).tendsJet hp⟩
    have yi := yn.mem (isOpen_interior.mem_nhds hi)
    have hm' : (4:ℕ∞ω) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
    refine ⟨j.congr (yi.mono fun h => (sole_in h _ _).symm) ?_, ?_⟩
    · filter_upwards [isOpen_interior.mem_nhds hi,
        eventually_nhdsWithin_iff.mp (near_floor_mem w.tube hx)] with z hi h
      exact (w.foot z hi (h (interior_subset hi))).symm
    · exact (yi.and (t.cd.and (vo.and (yn.ev (eventually_eventually_nhds.mpr oh))))).mono
        fun h => sole_inner h.1 (h.2.1.of_le hm') (mem_of_superset h.2.2.2 (fun z => h.2.2.1 z))

/-! ## Initial data for PEC -/

abbrev problem (B : Plate) := B.problem ball

def toe (S : Wall (flat 4)) (d : Data) := stateOf ∘ sole S d

/-- PEC data. The reading says that if the spatial variables are kept
near an interior foot then the data selector there gives d.
Smoothness where needed for WP and smooth improvement. -/
structure Cobble (B : Plate) (d : Data) (b : V 3 → State) (x : V 3) : Prop where
  cd : ContDiffAt ℝ 1 b x
  initial : (problem B).Initial b 1 x
  read : x ∈ interior disk → selector (spatialOf ∘ b) x = d x
  smooth : (x ∈ interior disk → SmoothNear d x) → SmoothNear b x
  corner : x ∈ ball.rim → (problem B).Corner ball b x

lemma Cobble.rim {d : Data} {b} (h : Cobble B d b x) (hx : x ∈ ball.rim) :
    SmoothNear b x ∧ (problem B).Corner ball b x :=
  ⟨h.smooth (fun hi => (not_inside hx hi).elim), h.corner hx⟩

section
variable [PlateAPI]
variable [DisplayAPI] [RecolorAPI]

private lemma corner_foot {d : Data} (s : Boot S)
    (hx : x ∈ ball.rim)
    (e : sole S d =ᶠ[𝓝 x] footRaw S)
    (v : ∀ᶠ p in 𝓝 (tx 0 x), B.Valid ball ∞ p)
    (hem : ∀ y ∈ ball.rim, paint B (tx 0 y) = paint (plate S) (tx 0 y))
    (t : Thread ((toe S d x).cof (B.a (tx 0 x))) 0)
    (smooth : SmoothNear (toe S d) x) :
    (problem B).Corner ball (toe S d) x := by
  obtain ⟨_,sub,s⟩ := s
  obtain ⟨_,u,_,hy,h,_,_,agree⟩ :=
    (display_smooth s).replate (sub (base_sheet (ball.rim_subset_base hx)))
      (v.filter_mono nhdsWithin_le_nhds) (by
        rw [← show toe S d x = writeState (glass S) (tx 0 x)
          from congrArg stateOf e.eq_of_nhds]
        exact t)
      (eventually_mem_nhdsWithin.mono fun y hy =>
        ⟨congrArg Prod.fst (hem y hy), congrArg Prod.snd (hem y hy)⟩)
  have a := h.sat _ hy
  refine Problem.corner_of_sol hx
    ((eventually_mem_set.mpr (h.rel.mem _ hy)).mono fun _ => h.sol)
    (reg_writeState a.reg a.thread.toTimeFrame).self_of_nhds a.valid.reg.self_of_nhds
    (nice_problem a.valid) smooth.cd ?_
  rw [tall_base]
  exact (agree.trans (e.symm.filter_mono nhdsWithin_le_nhds)).fun_comp stateOf

lemma Fit.toe_works [StateAPI] {d : Data} (h : Fit S d x) (s : Boot S)
    (v : ∀ᶠ p in 𝓝 (tx 0 x), B.Valid ball ∞ p)
    (hem : ∀ y ∈ ball.rim, paint B (tx 0 y) = paint (plate S) (tx 0 y))
    (t : Thread ((toe S d x).cof (B.a (tx 0 x))) 0)
    (cd : ContDiffAt ℝ 1 (sole S d) x) : Cobble B d (toe S d) x := by
  have tf : TimeFrame ((stateOf (sole S d x)).cof (B.a (tx 0 x))) := t.toTimeFrame
  have r : SmoothNear stateOf (sole S d x) :=
    (eventually_cof_stateOf tf).mono fun _ => cd_stateOf ∞
  refine ⟨(cd_stateOf _ tf).comp x cd, initial_stateOf h.eqn cd.continuousAt tf rfl,
    fun hi => (selector_congr ?_).trans (h.read hi),
    fun hs => r.comp (h.smooth hs), fun hx => ?_⟩
  · exact (cd.continuousAt.eventually (eventually_cof_stateOf tf)).mono fun _ h =>
      spatialOf_stateOf h
  · exact corner_foot s hx (h.rim hx) v hem t (r.comp
      (h.smooth (fun hi => (not_inside hx hi).elim)))

end

/-! ## Completed preparations

We collect the new gauge and PEC data, ready for application
of compact-sweep stability by PEC.
-/

abbrev reference (W : Wall (flat 4)) := writeState (glass W)

structure PrepAt (n : ℕ) (W : Wall (flat 4)) (d : Hy Data) (B' : Hy Plate)
    (b : Hy (V 3 → State)) (p : V 4) : Prop where
  gleam : Gleam n (plate W) B' p
  foot (x : V 3) (hx : tx 0 x = p) (y : Hy (V 3)) (hy : Near (𝓝[ball.base] x) y) :
    NearJet n b (reference W ∘ tx 0) y x ∧ Ev (Cobble B' d b y)

structure Prepared (n : ℕ) (W : Wall (flat 4)) (K U : Set (V 4))
    (d : Hy Data) (B' : Hy Plate) (b : Hy (V 3 → State)) : Prop where
  base : Display W (n+1 : ℕ) U
  sub : K ⊆ U
  ready : ∀ᶠ p in ball.hood K, PrepAt n W d B' b p
  tag : Ev (∀ x ∈ ball.rim, B'.z (tx 0 x) = (plate W).z (tx 0 x))
  fixed : W.Pane ∞ U → Ev (∀ p ∈ ball.wall, B'.z p = (plate W).z p)

lemma granted_near (data : GlossData m W K d S S') (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, ∀ x, tx 0 x = q → Granted m W S S' d x := by
  by_cases e : p 0 = 0
  · have h : Granted m W S S' d (sp p) := data _ (by rw [← e, tx_sp]; exact hp)
    filter_upwards [continuous_sp.continuousAt.eventually h.eventually] with q h
    rintro x rfl
    rwa [sp_tx] at h
  · filter_upwards [(continuous_apply _).continuousAt.eventually_ne e] with q h
    rintro x rfl
    exact (h rfl).elim

variable [DisplayAPI] [InitialAPI] [AdapterAPI] [SurfaceAPI] [SecondAPI]
variable [PaneAPI] [PlateAPI] [StateAPI] [RecolorAPI]

private lemma toe_prep
    (low : 3 ≤ n) (high : n + 10 ≤ m)
    (w : Display W (n+1 : ℕ) U) (hp : p ∈ U)
    (c : Step m S S')
    (l : Lines K (plate W) (plate S') (paint B'))
    (g : Gleam n (plate W) B' p)
    (a : ∀ x, tx 0 x = p → Granted m W S S' d x) :
    PrepAt n W d B' (toe S' d) p where
  gleam := g
  foot x hx y hy := by
    subst p
    rw [tall_base] at hy
    obtain ⟨j,f⟩ := (a x rfl).spatial (n := n) w (by simp)
      (c.of_le (by omega)) (by omega) hp hy
    have tn : Near (𝓝 (tx 0 x)) (tx 0 y) :=
      hy.of_within.map_nhds (continuousAt_const.tx continuousAt_id)
    have r := g.time.tends.near tn
    have t : Thread ((stateOf (footRaw W x)).cof ((plate W).a (tx 0 x))) 0 :=
      write_thread (w.sat _ hp)
    refine ⟨j.post (cd_stateOf _ t.toTimeFrame), ?_⟩
    have ht : Robust ((toe S' d y).cof (B'.a (tx 0 y))) :=
      ⟨_,t,(j.near.prodMk r).map_nhds ((cd_cof_stateOf 0).continuous.continuousAt)⟩
    have v : Ev (∀ᶠ q in 𝓝 (tx 0 y), B'.Valid ball ∞ q) := by
      simpa only [nhdsWithin_univ] using near_germ (s := univ) tn (B'.Valid ball ∞)
        (fun _ h => g.valid h.of_within)
    apply (f.and (c.boot.and (v.and (l.hem.and (ht.thread.and j.cd))))).mono
    rintro _ ⟨f,s,v,h,t,cd⟩
    exact f.toe_works s v h t (cd.of_le (by exact_mod_cast (by omega : 1 ≤ n)))

theorem prepare [RetractorAPI] [EdgeAPI] [EdgeMoves]
    (low : 3 ≤ n) (high : n + 10 ≤ m)
    (w : W.Pane m U) (s : K ⊆ U) (closed : IsClosed K) (full : Border K)
    (c : Step m S S') (e : S.edgeMap = W.edgeMap)
    (data : GlossData m W K d S S') :
    ∃ B' b, Prepared n W K U d B' b := by
  have lo : (3 : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast (low.trans n.le_succ)
  have a : Display W (n+1 : ℕ) U :=
    display (w.downgrade (LE.le.trans (by decide) (lo.trans le_self_add))
      (by exact_mod_cast high)) lo
  have hv := fun p hp => (eventually_mem_set.mpr (a.rel.mem p (s hp))).mono
    fun q hq => (a.sat q hq).valid
  have t := trimming (n := n+1) a (c.of_le (by omega)) e full s data
  obtain ⟨B',l,g⟩ := gleaming closed (s.trans a.rel.subset) full hv t
  refine ⟨B', toe S' d, a,s, ?_, ?_, ?_⟩
  · apply Drum.mem_hood.mpr
    intro p hp
    filter_upwards [a.rel.mem _ (s hp),
      ((g p hp).and (granted_near data hp)).filter_mono nhdsWithin_le_nhds] with q h z
    exact toe_prep low high a h c l z.1 z.2
  · exact (l.hem.and t.cuff).mono fun h x hx =>
      (congrArg Prod.fst (h.1 x hx)).trans (h.2 x hx).2
  · exact fun h => l.fixed (fun p hp => ((display_smooth h).sat p (s hp)).valid)
      (fun _ _ => wall_range.mpr ⟨_,rfl⟩)

end

open Wall

/-! ## Stability -/

variable {n q k : ℕ} {p : V 4} {W : Wall (flat 4)} {K U : Set (V 4)}
  {d : Hy Data} {B : Hy Plate} {b : Hy (V 3 → State)}

lemma PrepAt.perturb [PlateAPI] (h : PrepAt n W d B b p)
    (w : Display W (n+1 : ℕ) U) (hp : p ∈ U) :
    PerturbAt ball n (problem (plate W)) (reference W) (problem B) b p where
  cd := ((reg_writeState (w.sat _ hp).reg (w.sat _ hp).thread.toTimeFrame).self_of_nhds.of_le
    (by exact_mod_cast n.le_succ))
  thread := (w.sol hp).thread
  eqn := (w.sol hp).eqn
  bc := (w.sol hp).bc
  nice _ hx := (h.gleam.valid hx.of_within).mono nice_problem
  corner x ex y hy := by
    subst p
    have ny : Near (𝓝[ball.base] x) y :=
      hy.tendsto.mono_right (nhdsWithin_mono _ ball.rim_subset_base)
    have v := h.gleam.valid (ny.map (ball.tendsto_tx 0 x)).of_within
    exact (v.and ((h.foot x rfl y ny).2.and (hy.ev eventually_mem_nhdsWithin))).mono fun h =>
      ⟨h.1.reg, h.2.1.rim h.2.2⟩
  c := .const _
  α := .const _
  a _ hx := h.gleam.time.tends.nearJet hx.of_within
  shadow _ hx := by
    have w := ball.isClosed_wall.mem_of_tendsto hx.of_within (hx.ev eventually_mem_nhdsWithin)
    exact (h.gleam.clear w).shadow_buff.tends.nearJet hx.of_within
  force _ hx _ _ ht := .fixed (hx.of_within.prodMk ht)
  bottom x ex y hy := (h.foot x ex y hy).1

/-- Derivative requirements from here on: k at delivery, q for the solution.
Need q ≥ price 0 for smooth recovery. -/
structure Orders (k q : ℕ) : Prop where
  low : (2 : ℕ∞ω) ≤ k
  high : (k : ℕ∞ω) + 1 ≤ q
  recover : price 0 ≤ q

lemma enough_price (q : ℕ) : (q : ℕ∞ω) ≤ price q :=
  Nat.cast_le.mpr (by unfold price; omega)

/-- Stage after solving, before recovering the Wall.
Also carrying β for the final change of gauge. -/
structure Run (k q : ℕ) (W : Wall (flat 4)) (K U : Set (V 4)) (d : Hy Data)
    (B : Hy Plate) (b : Hy (V 3 → State))
    (u : Hy (V 4 → State)) (O : Set (V 4)) (β : Hy (V 4 → ℝ)) : Prop
    extends Prepared (price q) W K U d B b where
  orders : Orders k q
  drained : Drained ball W.h K
  done : Perturbed ball q K O (reference W) (problem B) b u
  buff : ∀ p ∈ K, Buff k W.weightZ β p
  unchanged : W.Pane ∞ U → Ev (β = W.weightZ)

lemma Prepared.ratio (h : Prepared n W K U d B b) (hp : p ∈ U) :
    Ratio n W.weightZ W.Ω p :=
  Pane.ratio (by simpa only [Nat.cast_add, Nat.cast_one] using h.base.paneW) hp

lemma Prepared.run [PlateAPI] [Stability] (h : Prepared (price q) W K U d B b)
    (r : Orders k q) (drai : Drained ball W.h K) :
    ∃ u O β, Run k q W K U d B b u O β := by
  have hu : U ∈ ball.hood K := Drum.mem_hood.mpr fun p hp => h.base.rel.mem p (h.sub hp)
  obtain ⟨O,u,hu⟩ := Stability.finite drai.compact drai.sub
    ((h.ready.and (eventually_mem_set.mpr hu)).mono fun _ g => g.1.perturb h.base g.2)
  obtain ⟨β,buff,fixed⟩ := soften (n := k) drai.compact.isClosed
    (fun _ hp => (h.ratio (h.sub hp)).cd.of_le
      (le_self_add.trans (r.high.trans (enough_price q))))
  exact ⟨u,O,β,h,r,drai,hu,fun p hp => (buff p hp).self_of_nhds,
    fun g => fixed (fun _ hp => (Pane.ratio (k := ∞) g (h.sub hp)).reg)⟩

/-! ## Propagation -/

abbrev star (B : Plate) (u : V 4 → State) :=
  B.marked ((problem B).raw u)

lemma star_ref_metric :
    (star (plate W) (reference W)).h.mat = (reflector W).h.mat := by
  funext p
  exact congrArg (pull (eta 4)) (stateOf_spatial_cof (glass W p))

lemma star_symm (B : Plate) (u : V 4 → State) (p : V 4) :
    ((star B u).h.mat p).IsSymm := (isSymm_eta _).pull _

variable {O : Set (V 4)} {u : Hy (V 4 → State)} {β : Hy (V 4 → ℝ)}

namespace Run

variable (h : Run k q W K U d B b u O β)
include h

lemma prep (hp : p ∈ K) : PrepAt (price q) W d B b p :=
  (eventually_mem_set.mpr ((Drum.mem_hood.mp h.ready) p hp)).self_of_nhdsWithin (h.drained.sub hp)

lemma tends (hp : p ∈ K) : TendsCAt q uf @u (reference W) p :=
  h.done.tends p ⟨h.done.sub hp, h.drained.sub hp⟩

lemma star_metric (hp : p ∈ K) :
    TendsCAt q uf (fun i => (star (@B i) (@u i)).h.mat) (reflector W).h.mat p := by
  rw [← star_ref_metric]
  exact .of_nearJet fun _ hx =>
    Problem.nearJet_metric (P := problem (plate W)) (R := problem B)
      ((h.tends hp).nearJet hx)
      (((h.prep hp).gleam.time.tends.of_le (enough_price q)).nearJet hx)

lemma star_omega (hp : p ∈ K) :
    TendsCAt q uf (fun i => (star (@B i) (@u i)).Ω) defZ p :=
  .of_nearJet fun _ hx =>
    ((Problem.nearJet_raw (P := problem (plate W)) (R := problem B)
      ((h.tends hp).nearJet hx)
      (((h.prep hp).gleam.time.tends.of_le (enough_price q)).nearJet hx)
      (.const _)).post (cd_rawIΩ contDiffAt_id)).congr (.of_forall .rfl)
        ((h.base.ambient p (h.sub hp)).mono fun _ h => h.2)

lemma tracks : Sweep.Tracks ball W.h K ((problem B).metric u) where
  bound x hx := by
    obtain ⟨_,hp,hx⟩ := hx.near
    have one : 1 ≤ q := le_trans (by decide) h.orders.recover
    have j := ((h.star_metric hp).nearJet hx).of_le one
    obtain ⟨C,-,hc⟩ := j.jnorm.bounded
    exact ⟨j.cd, Budget.bound_base.mpr (bound_one_iff.mpr ⟨C,hc.mono fun h => h.le⟩)⟩
  symm _ _ := .of_forall (star_symm ..)
  limit p hp := by
    have t : Tall ((reflector W).h.cone p) :=
      tall_of_thread (h.base.sat _ (h.sub hp)).thread
    refine ⟨_,(h.star_metric hp).near (.const _),t.upright,?_⟩
    rw [← t.cone_eq]
    obtain ⟨a,ha,-,e⟩ := h.base.gauge.scale p (h.sub hp)
    rw [e]
    exact fun _ => (Cone.scale_causal _ (by positivity)).mp

variable {x : Hy (V 4)}

lemma valid (hx : ball.Halo K x) : Ev (B.Valid ball ∞ x) := by
  obtain ⟨_,hp,hx⟩ := hx.near
  exact (h.prep hp).gleam.valid hx

lemma reg (hx : ball.Halo K x) : Ev (Gauge.RegNear q u x) := by
  obtain ⟨_,hp,hx⟩ := hx.near
  exact ((h.tends hp).nearJet hx).cd.mono fun c => c.eventually (by simp)

lemma cobble {y : Hy (V 3)} (hy : ball.Halo K (tx 0 y)) :
    Ev (Cobble B d b y) := by
  obtain ⟨x,hp,hy⟩ := hy.slice
  exact ((h.prep hp).foot x rfl y hy).2

variable [Propagation]

lemma propagated : ∀ x : Hy (V 4), ball.Halo K x → Ev ((problem B).Full u 1 x) :=
  Propagation.full_hy (b := b) (.of_forall rfl) (.of_forall one_ne_zero)
    h.drained.toEmpty (h.base.paneW.plumb h.sub) h.tracks
    (fun x hx => (h.done.sol_at x hx).and (.of_forall rfl))
    (fun y hy => ((h.cobble hy).and (h.done.bottom_at y hy)).mono fun h => ⟨h.1.cd,h.2,h.1.initial⟩)
    (by intro x hx; obtain ⟨_,hp,-⟩ := hx.near; cases hp)

variable [PlateAPI]

lemma star_zero (hp : p ∈ K) (hx : Near (𝓝 p) x) :
    Ev (defZ x = 0 → (star B u).Ω x = 0) := by
  apply ev_imp.mpr; intro hz
  have m := hz.mono tall_wall.mpr
  have g : ball.Halo K x := ⟨m.mono fun h => ball.wall_subset_tube h, p,hp,hx⟩
  exact ((h.valid g).and ((h.reg g).and
    ((h.done.sol_at x g).and ((h.propagated x g).and m)))).mono fun h =>
      zero_on_wall (sat_of_full (h.1.of_le (cast_le_infty q)) h.2.1 h.2.2.1 h.2.2.2.1) h.2.2.2.2

/-- The weight extends regularly and is nearly 1 even right through the wall,
since we have ambient convergence and the propagated full equations and BC. -/
lemma star_weight (hp : p ∈ K) :
    TendsCAt k uf (fun i => (star (@B i) (@u i)).weightZ) (fun _ => 1) p := by
  rw [← ratioZ_defZ]
  exact (gloss_defZ _).contDiffAt.tendsCAt.quot ((h.star_omega hp).of_le h.orders.high)
    (cast_le_infty k) deriv_defZ
    ((eventually_prod_near (fun x => defZ x = 0 → (star B u).Ω x = 0)).mpr
      fun _ => h.star_zero hp) (.of_forall fun _ => id)

lemma star_pos (hx : ball.Halo K x) :
    Ev (0 < defZ x → 0 < (star B u).Ω x) := by
  obtain ⟨_,hp,hx⟩ := hx.near
  exact (((h.star_weight hp).near hx).ev (lt_mem_nhds one_pos)).mono fun h hz =>
    (mul_pos h hz).trans_eq (ratioZ_mul (fun e => (hz.ne' e).elim)).symm

end Run

/-! ## Finishing in the desired gauges

Use smoothed β to return to (close to) the original defining function.
Keep the original marking outside the wall. -/

def oil (W : Wall (flat 4)) (β : V 4 → ℝ) (p : V 4) :=
  W.Ω p + (β p - W.weightZ p) * defZ p

open scoped Classical in
def sign (W : Wall (flat 4)) (B : Plate) (p : V 4) : cyl :=
  if p ∈ ball.wall then Function.invFun cylMap (B.z p) else W.mark p

def result (W : Wall (flat 4)) (B : Plate) (u : V 4 → State) (β : V 4 → ℝ) :=
  (star B u).refinish β (oil W β) (sign W B)

section
variable {B : Plate}

lemma sign_wall (hp : p ∈ ball.wall) :
    sign W B p = Function.invFun cylMap (B.z p) := ite_eq_left hp

lemma sign_eq (h : p ∈ ball.wall → B.z p = (plate W).z p) :
    sign W B p = W.mark p := by
  by_cases hp : p ∈ ball.wall
  · rw [sign_wall hp, h hp, plate_z, tag, Drum.retract_eq hp]
    exact Function.leftInverse_invFun injective_cylMap _
  exact ite_eq_right hp

lemma link_oil (e : W.Ω p = W.weightZ p * defZ p) (β) :
    oil W β p = β p * defZ p := by
  rw [oil, e, sub_mul]
  abel

end

namespace Run

variable (h : Run k q W K U d B b u O β)
include h

lemma omega (hp : p ∈ K) :
    TendsCAt k uf (fun i => (result W (@B i) (@u i) (@β i)).Ω) W.Ω p := by
  have e := (h.ratio (h.sub hp)).link
  exact ((h.buff p hp).tends.mul (gloss_defZ _).contDiffAt.tendsCAt).congr
    ((tendsto_snd.eventually e).mono fun _ e => (link_oil e _).symm) e.symm

lemma oil_ratio {x : Hy (V 4)} (hx : ball.Halo K x) :
    Ev (Ratio ∞ β (oil W β) x) := by
  obtain ⟨p,hp,hx⟩ := hx.near
  have r := h.ratio (h.sub hp)
  have pos := ((h.buff p hp).tends.near hx).ev (lt_mem_nhds r.pos)
  exact (((h.buff p hp).sheen hx).and (pos.and (hx.ev r.link.eventuallyEq_nhds))).mono fun h =>
    ⟨h.1,h.2.1,h.2.2.mono fun _ e => link_oil e _⟩

lemma metric [PlateAPI] [Propagation] (hp : p ∈ K) :
    TendsCAt k uf (fun i => (result W (@B i) (@u i) (@β i)).h.mat) W.h.mat p := by
  refine ((((h.buff p hp).tends.div (h.star_weight hp) one_ne_zero).pow 2).smul
    ((h.star_metric hp).of_le (le_self_add.trans h.orders.high))).congr (.of_forall fun _ => rfl) ?_
  filter_upwards [(h.ratio (h.sub hp)).pos_near, h.base.ambient p (h.sub hp)]
    with x hx he
  change (W.weightZ x / 1)^2 • (glass W x).metric = _
  rw [he.1]
  change _ • ((1 / W.weightZ x)^2 • W.h.mat x) = _
  rw [smul_smul, ← mul_pow, div_one, one_div, mul_inv_cancel₀ hx.ne', one_pow, one_smul]

lemma edge : Ev ((result W B u β).edgeMap = W.edgeMap) :=
  h.tag.mono fun t => funext fun x => sign_eq fun _ => t _ (tall_rim.mpr x.property)

lemma rigid (w : W.Pane ∞ U) :
    Ev ((result W B u β).mark = W.mark ∧ (result W B u β).Ω = W.Ω) :=
  ((h.fixed w).and (h.unchanged w)).mono fun h =>
    ⟨funext fun _ => sign_eq (h.1 _), funext fun x => by
      change oil _ _ _ = _; rw [oil,h.2,sub_self,zero_mul,add_zero]⟩

lemma tint (hp : p ∈ K ∩ ball.wall) :
    TendsCAt k uf (fun i => label ball (result W (@B i) (@u i) (@β i))) (label ball W) p := by
  have c := (h.prep hp.1).gleam.clear hp.2
  have tr := Drum.tendsto_retract hp.2
  refine (c.tint.tends.of_le ((le_self_add.trans h.orders.high).trans
    ((enough_price q).trans (by exact_mod_cast Nat.le_succ (price q))))).congr ?_ ?_
  · refine (eventually_prod_near
      (fun x => B.z (ball.retract x) = cylMap (sign W B (ball.retract x)))).mpr fun x hx => ?_
    have ty := hx.map tr
    apply ((c.nick ty.of_within).and (ty.ev eventually_mem_nhdsWithin)).mono
    intro i g
    rw [sign_wall g.2]
    exact (Function.invFun_eq g.1.self_of_nhds.cyl).symm
  · filter_upwards [tr.eventually eventually_mem_nhdsWithin] with x hx
    rw [Function.comp_apply, plate_z, tag, Drum.retract_eq hx]; rfl

end Run

/-! ## Recovery on an actual domain

Once positivity and marking injectivity are known.
This includes smooth improvement: the appropriate drainage
hypothesis transfers to PEC thanks to the gauge-change lemma.
-/

structure Test (q : ℕ) (W : Wall (flat 4)) (d : Data) (B : Plate)
    (b : V 3 → State) (u : V 4 → State) (β : V 4 → ℝ) (p : V 4) : Prop where
  sol : (problem B).Sol ball u p
  full : (problem B).Full u 1 p
  reg : Gauge.RegNear q u p
  valid : B.Valid ball ∞ p
  pos : 0 < defZ p → 0 < (star B u).Ω p
  oil : Ratio ∞ β (oil W β) p
  bottom : ∀ x, tx 0 x = p → u p = b x ∧ Cobble B d b x

structure Ready (k q : ℕ) (W : Wall (flat 4)) (d : Data) (B : Plate)
    (b : V 3 → State) (u : V 4 → State) (β : V 4 → ℝ) (D : Set (V 4)) : Prop where
  orders : Orders k q
  test : ∀ p ∈ D, Test q W d B b u β p
  rel : RelOpen D ball.tube
  inj : InjOn (sign W B) (D ∩ ball.wall)
  clean : Clean ball.tube u

variable {D : Set (V 4)}

namespace Ready

variable {d : Data} {B : Plate} {b : V 3 → State} {u : V 4 → State} {β : V 4 → ℝ}
variable (h : Ready k q W d B b u β D)
include h

lemma restrict (sub : U ⊆ D) (rel : RelOpen U ball.tube) : Ready k q W d B b u β U :=
  ⟨h.orders, fun p hp => h.test p (sub hp), rel,
    h.inj.mono (inter_subset_inter sub (Subset.rfl (s := ball.wall))), h.clean⟩

lemma feet (x) (hx : tx 0 x ∈ D) : u (tx 0 x) = b x ∧ Cobble B d b x :=
  (h.test _ hx).bottom x rfl

variable [PlateAPI] [PaneAPI]

lemma finished {j : ℕ∞ω} (lo : 2 ≤ j) (hi : j + 1 ≤ ∞)
    (r : ∀ p ∈ D, Gauge.RegNear (j+1) u p) :
    Fired B ((problem B).raw u) (j+1) D ∧ (star B u).Pane j D ∧
    (star B u).GaugeChange (result W B u β) j D := by
  have t : RelOpen D ADS.tube := tall_tube ▸ h.rel
  have f : Fired B ((problem B).raw u) (j+1) D :=
    ⟨add_le_add_left lo 1, hi, t, fun p hp =>
      sat_of_full ((h.test p hp).valid.of_le hi) (r p hp) (h.test p hp).sol (h.test p hp).full,
      fun p hp => (h.test p (interior_subset hp)).pos ((inner_defZ t).mp hp).2⟩
  have face : (star B u).face D = D ∩ ball.wall := lamp_face f.marked.toBasic t
  have e : EqOn (sign W B) (star B u).mark ((star B u).face D) :=
    fun _ hp => sign_wall (face ▸ hp).2
  have inj := h.inj
  rw [← face] at inj
  have g := f.pane (inj.congr e)
  exact ⟨f, g.downgrade lo le_self_add,
    g.refinish_gauge (fun p hp => (h.test p hp).oil.of_le (le_self_add.trans hi)) e⟩

lemma smooth [CurvatureAPI] (r : ∀ p ∈ D, SmoothNear u p) :
    (result W B u β).Pane ∞ D := by
  obtain ⟨-,w,g⟩ := h.finished (j := ∞) (by decide) le_rfl r
  exact g.pane w

variable [Propagation]

omit [PaneAPI] in
lemma rise (sub : K ⊆ D) (drained : Drained ball ((problem B).lor u) K)
    (bottom : ∀ x ∈ interior disk, tx 0 x ∈ K → SmoothNear d x) :
    ∀ p ∈ K, SmoothNear u p := by
  have m := fun p hp => (eventually_mem_set.mpr (h.rel.mem p (sub hp))).mono h.test
  apply Propagation.smooth (b := b) rfl drained h.clean
  · exact fun p hp => (m p hp).mono fun _ a =>
      ⟨a.sol,a.reg.self_of_nhds.of_le (Nat.cast_le.mpr h.orders.recover)⟩
  · exact fun p hp => (m p hp).mono fun _ a => ⟨nice_problem a.valid,a.valid.reg⟩
  · exact fun x hx => ⟨(h.feet x (sub hx)).2.smooth (fun i => bottom x i hx),
      ((ball.tendsto_tx 0 x).eventually (m _ hx)).mono fun _ a => (a.bottom _ rfl).1⟩
  · intro x hx
    filter_upwards [((ball.tendsto_tx 0 x).eventually (m _ hx)).filter_mono
      (nhdsWithin_mono _ ball.rim_subset_base), eventually_mem_nhdsWithin] with y a hy
    exact (a.bottom y rfl).2.corner hy

lemma polish [StateAPI] [CurvatureAPI] [InitialAPI] [SurfaceAPI] [SecondAPI] :
    Polish k d (result W B u β) D := by
  obtain ⟨f,w,g⟩ := h.finished h.orders.low (h.orders.high.trans (cast_le_infty q))
    (fun p hp => (h.test p hp).reg.of_le h.orders.high)
  refine ⟨g.pane w,fun x hx hd => ?_, ?_⟩
  · have hi := w.inner hx hd
    refine (g.floor w.toBasic hi).trans
      ((f.floor hi).trans ((selector_congr ?_).trans ((h.feet x hd).2.read hx)))
    filter_upwards [(continuousAt_const.tx continuousAt_id).eventually
      (isOpen_interior.eventually_mem hi)] with y hy
    exact (raw_spatial ..).trans (congrArg spatialOf (h.feet y (interior_subset hy)).1)
  · intro L sub drained bottom
    have s := h.rise sub ((g.pane_back w.toBasic).drained w.tube sub drained) bottom
    obtain ⟨U,r,m,t⟩ := collect (sub.trans h.rel.subset)
      (fun p hp => (eventually_mem_set.mpr (h.rel.mem p (sub hp))).and
        ((s p hp).eventually.filter_mono nhdsWithin_le_nhds))
    have d : U ⊆ D := fun p hp => (t p hp).1
    exact ⟨U,m,d,(h.restrict d r).smooth (fun p hp => (t p hp).2)⟩

end Ready

/-! ## Choice of domain and conclusion -/

/-- A common ambient neighborhood of metric regularity. -/
lemma regular_basis (base : W.Pane k D) (sub : K ⊆ D) (hc : IsCompact K)
    (g : Hy (V 4 → Mat 4 4)) (hs : Ev (∀ x, (g x).IsSymm))
    (t : ∀ p ∈ K, TendsCAt k uf @g W.h.mat p) :
    ∃ O, K ⊆ O ∧ W.h.Regular k O ∧ Ev ((Lor.ofSlice g).Regular k O) := by
  have := cg_nhdsSet hc
  have h : ∀ x : Hy (V 4), Near (𝓝ˢ K) x → Ev (ContDiffAt ℝ k g x ∧ Sliced (g x)) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := (near_set_iff hc x).mp hx
    have j := (t p hp).nearJet hx
    exact j.cd.and (j.near.tendsto.eventually_sliced (base.tall (sub hp)).sliced (hs.mono fun h => h x))
  obtain ⟨L,m,h⟩ := exists_set_of_near (fun x => ContDiffAt ℝ k g x ∧ Sliced (g x)) h
  obtain ⟨R,r,reg⟩ := base.regularNear
  have o := reg.isOpen.inter (isOpen_interior (s := L))
  refine ⟨R ∩ interior L,fun p hp => ⟨r (sub hp),mem_interior_iff_mem_nhds.mpr
      (mem_nhdsSet_iff_forall.mp m p hp)⟩, reg.mono o inter_subset_left, ?_⟩
  exact h.mono fun h => Lor.regular_ofSlice (fun x hx => (h x (interior_subset hx.2)).2) o
    (fun x hx => (h x (interior_subset hx.2)).1.contDiffWithinAt)

namespace Run

variable (h : Run k q W K U d B b u O β)
include h

lemma basis [PaneAPI] : W.Pane k U :=
  h.base.paneW.downgrade h.orders.low (le_self_add.trans (h.orders.high.trans
    ((enough_price q).trans (Nat.cast_le.mpr (Nat.le_succ _)))))

lemma view (base : W.Pane k D) (sub : K ⊆ D) :
    ViewChange ball k uf W (fun i => result W (@B i) (@u i) (@β i)) K D :=
  ⟨h.drained.compact,sub,tall_tube.symm ▸ base.tube, base.toGood, fun _ => h.tint⟩

lemma fine (s : Ev (∀ x ∈ interior disk, SmoothNear d x)) :
    Fine ball K (problem B) b :=
  ⟨fun _ hx => (h.valid hx).mono fun h => h.reg,
    fun _ hy => ((h.cobble hy).and s).mono fun h => h.1.smooth (h.2 _)⟩

variable [Propagation] [PlateAPI]

lemma test (x : Hy (V 4)) (hx : ball.Halo K x) : Ev (Test q W d B b u β x) := by
  have foot : Ev (∀ y, tx 0 y = x → u x = b y ∧ Cobble B d b y) := by
    apply ev_forall.mpr; intro y
    apply ev_imp.mpr; intro e
    have hy : ball.Halo K (tx 0 y) := hx.congr (e.mono Eq.symm)
    exact (e.and ((h.done.bottom_at y hy).and (h.cobble hy))).mono fun h =>
      ⟨(congrArg u h.1.symm).trans h.2.1,h.2.2⟩
  apply (((h.done.sol_at x hx).and ((h.propagated x hx).and (h.reg hx))).and
    ((h.valid hx).and ((h.star_pos hx).and ((h.oil_ratio hx).and foot)))).mono
  rintro i ⟨⟨a,b,c⟩,d,e,f,g⟩
  exact ⟨a,b,c,d,e,f,g⟩

variable [PaneAPI]

lemma domain :
    ∃ D, K ⊆ D ∧ D ⊆ U ∧ D ⊆ O ∧ W.Pane k D ∧ Ev (Ready k q W d B b u β D) := by
  obtain ⟨X,o,m,i⟩ := (h.view h.basis h.sub).mark_inj
  obtain ⟨L,n,t⟩ := Drum.halo_box h.drained.compact (Test q W d B b u β) h.test
  obtain ⟨D,r,s,a⟩ := collect h.drained.sub
    (P := fun x => x ∈ U ∧ x ∈ O ∧ x ∈ X ∧ x ∈ L)
    (fun p hp => inter_mem (h.base.rel.mem p (h.sub hp)) (inter_mem
      (nhdsWithin_le_nhds (h.done.isOpen.mem_nhds (h.done.sub hp)))
      (inter_mem (nhdsWithin_le_nhds (o.mem_nhds (m hp))) (Drum.mem_hood.mp n p hp))))
  have sub : D ⊆ U := fun p hp => (a p hp).1
  refine ⟨D,s,sub,fun p hp => (a p hp).2.1,h.basis.restrict sub (tall_tube ▸ r),?_⟩
  have sx : D ⊆ X := fun p hp => (a p hp).2.2.1
  have inj : Ev (InjOn (sign W B) (X ∩ ball.wall)) := i
  exact (t.and (inj.and h.done.clean)).mono fun g =>
    ⟨h.orders,fun p hp => g.1 p (a p hp).2.2.2,r,g.2.1.mono (inter_subset_inter sx Subset.rfl),g.2.2⟩

end Run

structure Yield (k : ℕ) (W : Wall (flat 4)) (K U : Set (V 4)) (d : Hy Data)
    (D : Set (V 4)) (R : Hy (Wall (flat 4))) : Prop where
  polish : Polished k W K d R D
  sub : D ⊆ U
  fixed : W.Pane ∞ U → Ev (R.mark = W.mark ∧ R.Ω = W.Ω ∧ R.h = Lor.ofSlice R.h.mat)
  smooth : Ev (∀ x ∈ interior disk, SmoothNear d x) → Ev (R.Pane ∞ D)

variable [PaneAPI] [PlateAPI] [StateAPI] [CurvatureAPI]
  [InitialAPI] [SurfaceAPI] [SecondAPI] [Propagation]

lemma Run.yields (h : Run k q W K U d B b u O β) :
    ∃ D R, Yield k W K U d D R := by
  obtain ⟨D,s,a,z,w,r⟩ := h.domain
  have pol : Ev (Polish k d (result W B u β) D) := r.mono fun t => t.polish
  have g := pol.mono fun t => t.pane.toGood
  have v := h.view w s
  refine ⟨D,result W B u β, ⟨s,w,pol,h.edge,?_,fun _ => h.metric,fun _ => h.omega,
      v.domain g,v.param g,fun {_} hp {x} hx hf => v.mark (x := @x) g hp hx hf⟩, a,
    fun base => (h.rigid base).mono fun t => ⟨t.1,t.2,rfl⟩, fun f =>
      (r.and (h.done.smooth (h.fine f))).mono fun t => t.1.smooth (fun p hp => t.2 p (z hp))⟩
  exact regular_basis w s h.drained.compact (result W B u β).h.mat
    (.of_forall fun _ => (star_symm ..).smul _) (fun _ => h.metric)

variable [AdapterAPI] [DisplayAPI] [RecolorAPI] [EdgeAPI] [EdgeMoves] [RetractorAPI] [Stability]
variable {S : Wall (flat 4)} {S' : Hy (Wall (flat 4))}

lemma achieve {l : ℕ} (low : 2 ≤ k) (high : k ≤ l + 2)
    (w : W.Pane (glossPrice l) U) (s : K ⊆ U) (h : Drained ball W.h K) (f : Border K)
    (c : Step (glossPrice l) S S') (e : S.edgeMap = W.edgeMap)
    (data : GlossData (glossPrice l) W K d S S') :
    ∃ D R, Yield k W K U d D R := by
  let q := k + price 0
  have r : Orders k q := ⟨by exact_mod_cast low,
    by exact_mod_cast (Nat.add_le_add_left (by decide : 1 ≤ price 0) k), Nat.le_add_left ..⟩
  obtain ⟨_,_,p⟩ := prepare (n := price q) (by unfold price; omega)
    (by unfold q price glossPrice; omega) w s h.compact.isClosed f c e data
  obtain ⟨_,_,_,p⟩ := p.run r h
  exact p.yields

lemma achieve_smooth
    (w : W.Pane ∞ U) (s : K ⊆ U) (h : Drained ball W.h K) (r : sheet ⊆ K)
    (c : Step (glossPrice k) S S') (e : S.edgeMap = W.edgeMap)
    (data : S.data (tx 0) = W.data (tx 0)) :
    ∃ D O, ∃ R : Hy (Wall (flat 4)),
      K ⊆ D ∧ D ⊆ U ∧ K ⊆ O ∧ W.h.Regular k O ∧
      Ev (R.Pane ∞ D ∧ R.data (tx 0) = S'.data (tx 0) ∧ R.mark = W.mark ∧ R.Ω = W.Ω ∧
          R.h = Lor.ofSlice R.h.mat ∧ R.h.Regular k O) ∧
      ∀ p ∈ K, TendsCAt k uf (fun i => (@R i).h.mat) W.h.mat p := by
  have f : Border K := fun _ hx => r (base_sheet (ball.rim_subset_base hx))
  obtain ⟨D,R,y⟩ := achieve (Nat.le_add_left 2 k) le_rfl
    (w.downgrade (by exact_mod_cast (by unfold glossPrice; omega : 2 ≤ glossPrice k)) (cast_le_infty _))
    s h f c e (d := S'.floorData)
    (fun _ _ => Or.inl ⟨univ,univ_mem,(tall_data_floor.mp data).mono inter_subset_right,
      .of_forall fun _ => rfl⟩)
  obtain ⟨O,o,g,g'⟩ := y.polish.regular
  have lo : (k : ℕ∞ω) ≤ (k + 2 : ℕ) := Nat.cast_le.mpr (Nat.le_add_right ..)
  refine ⟨D,O,R,y.polish.sub,y.sub,o,g.of_le lo,?_,fun p hp => (y.polish.metric p hp).of_le lo⟩
  have sm : Ev (∀ x ∈ interior disk, SmoothNear S'.floorData x) := by
    apply c.boot.mono
    rintro i ⟨_,sub,pane⟩ x hx
    exact (isOpen_interior.eventually_mem hx).mono fun _ hx =>
      pane.floor_cd le_rfl hx (sub (boot_sheet (interior_subset hx)))
  apply ((y.smooth sm).and (y.polish.polish.and ((y.fixed w).and g'))).mono
  rintro i ⟨a,b,⟨m,v,t⟩,z⟩
  exact ⟨a,tall_data_floor.mpr (fun _ hx =>
      b.data _ hx (y.polish.sub (r (boot_sheet (interior_subset hx))))),m,v,t,z.of_le lo⟩

lemma achieve_rep {a g : Rep} {b : Hy Rep}
    (w : g.wall.Pane ∞ U) (s : K ⊆ U) (h : Drained ball g.wall.h K) (r : sheet ⊆ K)
    (c : Step (glossPrice k) a.wall (Rep.wall b)) (d : a.data = g.data) :
    ∃ D, ∃ g' : Hy Rep, K ⊆ D ∧ D ⊆ U ∧
      Ev ((Rep.wall g').Pane ∞ D ∧ Rep.data g' = Rep.data b) ∧
      ∀ p ∈ K, TendsCAt k uf @g' g p := by
  obtain ⟨_,_,R,m,v,-,-,p,t⟩ := achieve_smooth w s h r c rfl d
  refine ⟨_,R.h.mat,m,v,?_,t⟩
  apply p.mono
  rintro i ⟨p,d,f,v,z,-⟩
  have e : R = Rep.wall R.h.mat := Wall.ext z v f
  rw [Rep.data, ← e]
  exact ⟨p,d⟩

theorem makeGloss : Gloss where
  polish hk _ _ _ w s h f _ _ c e _ d := by
    obtain ⟨_,_,y⟩ := achieve hk (Nat.le_add_right ..) w s h
      (fun x hx => f ⟨x,tall_rim.mp hx⟩) (.change c) e d
    exact ⟨_,_,y.sub,y.polish⟩
  perturb w s h r _ _ _ c e d := by
    obtain ⟨_,_,_,m,a,o,g,p,t⟩ := achieve_smooth w s h r (.change c) e d
    refine ⟨_,_,_,m,a,o,g,?_,t⟩
    apply p.mono
    rintro i ⟨a,d,m,v,-,z⟩
    exact ⟨a,d,m,v,z⟩
  perturb_rep w s h r _ ga d k b gb c :=
    achieve_rep w s h r (.change (BootChange.rep (b := b) (n := glossPrice k) ga gb c)) d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gloss.makeGloss

theorem makeFoot : FootAPI where
  realize {a b} ha hb near k := by
    have h : Step (glossPrice k) a.wall (Rep.wall b) :=
      ⟨ha.pane, hb.mono fun h => h.pane, .of_forall rfl, fun _ _ hx => near _ _ hx⟩
    obtain ⟨_,s,w⟩ := ha.pane
    obtain ⟨_,c,t,-,p,m⟩ := achieve_rep (b := b) w s sheet_drain Subset.rfl h rfl
    refine ⟨c,p.mono fun h => ⟨h.1.germ t,h.2⟩,?_⟩
    have e : Ev (∃ x ∈ sheet, jnorm k (c-a) x = Rep.size (c-a) k) := by
      apply p.mono
      intro i hi
      have cd (x) (hx : x ∈ sheet) : ContDiffAt ℝ k (c-a) x :=
        ((Boot.cd_mat (hi.1.germ t).pane hx).sub (Boot.cd_mat ha.pane hx)).of_le (gloss_nat_inf k)
      obtain ⟨x,hx,max⟩ := isCompact_sheet.exists_isMaxOn sheet_nonempty
        (fun x hx => (cd x hx).continuousAt_jnorm.continuousWithinAt)
      exact ⟨x,hx,(rep_size_lower cd hx).antisymm
        (Real.iSup_le (fun y => Real.iSup_le (fun hy => max hy) (jnorm_nonneg ..)) (jnorm_nonneg ..))⟩
    obtain ⟨x,hx⟩ := ev_exists.mp e
    obtain ⟨z,hz,n⟩ := isCompact_sheet.exists_near hx.left
    exact ((m z hz).nearJet n).jnorm_sub.congr hx.right

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gloss.makeFoot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gloss
