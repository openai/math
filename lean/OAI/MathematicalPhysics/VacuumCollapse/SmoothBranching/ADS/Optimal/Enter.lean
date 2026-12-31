module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIStart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Topology.Instances.ENat

/-!
# Long evolution: entering with a raw solution

Begin with a solution given for a sufficiently long *fixed* standard
time interval, smoothly small against empty. Produce a gauged seed
to which the long-time argument applies. Here we exploit the gauge
solver on compact families near zero: compactness of low-controlled
changes and uniqueness at zero give stability (and hence solvability).

To produce a solution literally agreeing on an early slab, temporarily
cut off the gauge parameter; no inversion or uniqueness of raw
solutions is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Enter

set_option autoImplicit false

noncomputable section

section
open scoped RealArith
open Set Filter Action Action.Map Action.Adapter CEFE
open scoped Topology ContDiff FastInstances FastInstances.Normed NoPump

-- Empty background: any period works.

local instance : RM.Period := ⟨1, le_rfl⟩

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## A continuous low norm -/

abbrev slab (a b : ℝ) := iSlab (Icc a b)

lemma compact_slab (a b) : IsCompact (slab a b) :=
  isCompact_Icc.prod
    (isClosed_le continuous_const (show Continuous S3.z from
      (continuous_apply _).comp continuous_subtype_val)).isCompact

/-- Supremum through five derivatives on a slab with variable top, for
tracking gauge regularity up to time 400. -/
def marker (t : ℝ) (v : ESU → E) :=
  (frameWords 5).sup' ⟨[], mem_frameWords.mpr (Nat.zero_le _)⟩ fun w =>
    sSup ((fun p : ESU => ‖Ederivs w v (min p.1 t, p.2)‖) '' slab 0 400)

lemma continuous_marker {t : X → ℝ} (ht : Continuous t) {v : X → ESU → E}
    (hv : Joint univ v) : Continuous fun x => marker (t x) (v x) := by
  unfold marker
  refine Continuous.finset_sup'_apply _ fun w _ => (compact_slab ..).continuous_sSup ?_
  exact ((continuousOn_univ.mp (hv.word w)).comp (continuous_fst.prodMk
    ((continuous_snd.fst.min (ht.comp continuous_fst)).prodMk continuous_snd.snd))).norm

abbrev horizon := Set.Icc (0 : ℝ) 400

variable {t : ℝ} {u v : ESU → E}

lemma marker_of_low {b} (h : DSup 5 v (through t) b) : marker t v ≤ b := by
  have ne : (slab 0 400).Nonempty :=
    ⟨(0, 1), ⟨le_rfl, by norm_num⟩, show (0 : ℝ) ≤ 1 from zero_le_one⟩
  unfold marker
  erw [Finset.sup'_le_iff]
  refine fun w hw => csSup_le (ne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h w (mem_frameWords.mp hw) _ ⟨min_le_right p.1 t, hp.2⟩

lemma low_congr [SplitAPI] {b} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v)
    (e : EqOn u v (through t)) (h : DSup 5 u (through t) b) :
    DSup 5 v (through t) b := by
  intro w hw p hp
  rw [← through_word hu hv e w hp]
  exact h w hw p hp

lemma low_of_flat [SplitAPI] (hv : Cm ESU ∞ v) (e : EqOn v 0 (through t)) :
    DSup 5 v (through t) 0 :=
  low_congr (u := 0) cm_const hv e.symm fun _ _ _ _ => by simp [Ederivs, frDs_zero]

lemma low_of_marker [SplitAPI] (ht : t ∈ horizon) (hv : Cm ESU ∞ v)
    (e : EqOn v 0 (through 0)) {b} (hb : 0 ≤ b) (h : marker t v ≤ b) :
    DSup 5 v (through t) b := by
  intro w hw p hp
  rcases le_total p.1 0 with hm | hm
  · exact (low_of_flat hv e w hw p ⟨hm, hp.2⟩).trans hb
  erw [marker, Finset.sup'_le_iff] at h
  apply le_trans _ (h w (mem_frameWords.mpr hw))
  refine le_csSup ?_ ⟨p, ⟨⟨hm, le_trans hp.1 ht.2⟩, hp.2⟩, ?_⟩
  · exact (compact_slab ..).bddAbove_image (((hv.Ederivs w).continuous.comp
      ((continuous_fst.min continuous_const).prodMk continuous_snd)).norm.continuousOn)
  · simp [min_eq_left (show p.1 ≤ t from hp.1)]

lemma fits_horizon (ht : t ∈ horizon) : t ∈ Ico 0 420 :=
  ⟨ht.1, ht.2.trans_lt (by norm_num)⟩

/-! ## Stability on compact families -/

section
variable [Kinematics]

structure Gap (b : ℝ) : Prop where
  pos : 0 < b
  one : b ≤ 1
  room : b + b ≤ radius
  step (s : TAlg) (hs : ‖s‖ ≤ b) : (Adapter.step s).1 ∈ Ioo (-(1/4)) (1/4)

lemma gap [ChangeAPI] : ∃ b, Gap b := by
  have hc := smooth_step_time.continuous.continuousAt (x := 0)
  obtain ⟨b, hb, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.eventually (Ioo_mem_nhds (a := -(1/4)) (b := 1/4)
      (by norm_num [step_zero]) (by norm_num [step_zero])))
  refine ⟨min (min b (radius/2)) 1, lt_min (lt_min hb (half_pos radius_pos)) one_pos,
    min_le_right .., ?_, fun s hs => h ?_⟩
  · rarith [(min_le_left (min b (radius/2)) 1).trans (min_le_right ..)]
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hs.trans ((min_le_left ..).trans (min_le_left ..))

variable {b : ℝ} {y : Path}

lemma Gap.regular [SplitAPI] (h : Gap b) (ht : t ∈ horizon)
    (c : Map.Change t y.s y.c) (m : marker t y ≤ b) :
    Regular 420 t y.s y.c b b := by
  have l := low_of_marker ht c.joint_cm c.joint_zero h.pos.le m
  have s (p) (hp : p ∈ through t) : ‖y.s p‖ ≤ b :=
    le_trans (le_max_left _ ‖y.c p‖) (l [] (Nat.zero_le _) p hp)
  refine ⟨fun p hp => (s p hp).trans (le_sub_iff_add_le.mpr h.room), fun p hp => ?_,
    fun w hw p hp => ?_⟩
  · change (Adapter.step (y.s p)).1 + p.1 ≤ _
    rarith [(h.step _ (s p hp)).2, show p.1 ≤ t from hp.1, ht.2, h.one]
  · have e : Ederivs w y p = (Ederivs w y.s p, Ederivs w y.c p) :=
      ESU.isDFrame.frDs_prodMk w ((c.cm p).of_le (WithTop.coe_le_coe.mpr le_top))
        ((c.cm_c p).of_le (WithTop.coe_le_coe.mpr le_top))
    have d := l w hw p hp
    rw [e] at d
    exact max_le_iff.mp d

variable [RM.Primitive]

open Classical in
def chooseGauge (f : Script) : Path :=
  if f = 0 then 0
  else if h : ∃ y : Path, Solution 420 f 400 y.s y.c then h.choose else 0

lemma chooseGauge_zero : chooseGauge 0 = 0 := by simp [chooseGauge]

variable [CompactSpace X] [T2Space X]
  [ChangeAPI] [RawAPI] [SplitAPI] [Recovery] [RM.LocalPWAPI] [HalfTheory]
  [EdgeAPI] [StabilizerAPI]

lemma stable (g : Gap b) (bg : Ambient)
    {f : X → Script} (src : ∀ x, Source 420 (f x))
    (j : Joint (rangeTop (fun _ => 420)) f)
    {x₀ : X} (h₀ : f x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀, Controlled 420 b b (f x) 400 (chooseGauge (f x)) := by
  -- Compact family of gauges at intermediate times respecting margins.
  let τ (q : X × horizon) := q.2.val
  have cτ : Continuous τ := continuous_subtype_val.comp continuous_snd
  obtain ⟨Y, _, _, p, w, a⟩ := solution_atlas bg (fun q : X × horizon => src q.1)
    (j.pull continuous_fst (fun _ hp => hp)) cτ (fun q => fits_horizon q.2.property) g.pos b

  let bad := {z | b/2 ≤ marker (τ (p z)) (w z)}
  have c : IsClosed bad :=
    isClosed_le continuous_const (continuous_marker (cτ.comp a.base) a.joint)
  have n : x₀ ∉ (Prod.fst ∘ p) '' bad := by
    rintro ⟨z, hz, e⟩
    have zero : f (p z).1 = pump := (congrArg f e).trans h₀
    have sol := (a.valid z).1
    have ht := fits_horizon (p z).2.property
    have eqn := solution_unique bg (src _) ht sol (z := 0)
      (initial bg (src _) ht (fun _ _ => congrFun zero _))
    exact (half_pos g.pos).not_ge (le_trans hz (marker_of_low
      (low_of_flat sol.toChange.joint_cm eqn)))

  filter_upwards [(c.isCompact.image a.base.fst).isClosed.isOpen_compl.mem_nhds n] with x hx
  -- No solution can reach the threshold.
  have reg (t) (ht : t ∈ horizon) (y : Path) (sy : Solution 420 (f x) t y.s y.c) :
      Regular 420 t y.s y.c b b := by
    refine g.regular ht sy.toChange ?_
    by_contra! over
    have cm := sy.toChange.joint_cm
    have m : marker 0 y ≤ 0 := marker_of_low (low_of_flat cm sy.toChange.joint_zero)
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc ht.1
      (continuous_marker continuous_id' (Along.fixed cm)).continuousOn ⟨m.trans g.pos.le, over.le⟩
    change marker r y = b at e
    have rt : r ∈ horizon := ⟨hr.1, hr.2.trans ht.2⟩
    have sr := sy.mono hr.2
    obtain ⟨z, pz, eqn⟩ := a.represents (a := (x, ⟨r, rt⟩))
      ⟨sr, g.regular rt sr.toChange e.le⟩
    have wz : marker r (w z) < b/2 := by
      by_contra! h
      exact hx ⟨z, show b/2 ≤ _ by rw [pz]; exact h, congrArg Prod.fst pz⟩
    have cw := (a.valid z).1.toChange
    exact (half_lt_self g.pos).not_ge (e.ge.trans (marker_of_low
      (low_congr cw.joint_cm cm eqn.symm
        (low_of_marker rt cw.joint_cm cw.joint_zero (half_pos g.pos).le wz.le))))

  have ht : 400 ∈ horizon := ⟨by norm_num, le_rfl⟩
  refine (fun hy => ⟨hy, reg 400 ht _ hy⟩) ?_
  unfold chooseGauge
  split
  next h => exact initial bg (src x) (fits_horizon ht) (fun _ _ => congrFun h _)
  split
  next h => exact h.choose_spec
  next h =>
    exact (h (complete_solution bg (src x) (fits_horizon ht).2 ⟨le_rfl, ht.1⟩
      ⟨0, initial bg (src x) ⟨le_rfl, by norm_num⟩ (src x).before⟩ g.pos reg)).elim

end

/-! ## The gauge source

Raw solution on [1/5, 450]. Taper linearly in raw fields, from empty
through time 1/4 to no modification from 1/2. Then split with c = 0.
-/

abbrev Short := Live (1/5) 450

def on (p : ESU) := Real.smoothTransition (4 * p.1 - 1)

def taper (g : Reel) (p : ESU) := still p + on p • (g p - still p)

def script (g : Reel) := resplit 0 (taper g)

section
variable {g : Reel} {p : ESU}

lemma cm_on : Cm ESU ∞ on :=
  ((cm_const.mul ESU.cm_fst).sub cm_const).postcomp Real.smoothTransition.contDiff

lemma taper_dark (hp : p.1 ≤ 1/4) : taper g p = still p := by
  rw [taper, on, Real.smoothTransition.zero_of_nonpos (by rarith [hp]), zero_smul, add_zero]

lemma taper_clear (hp : 1/2 ≤ p.1) : taper g p = g p := by
  rw [taper, on, Real.smoothTransition.one_of_one_le (by rarith [hp]), one_smul, add_sub_cancel]

lemma fixes_smul [StabilizerAPI] {s} (hs : Fixes p s) (r : ℝ) : Fixes p (r • s) := by
  have h := StabilizerAPI.projectAlg_act p (r • s)
  rwa [(StabilizerAPI.projectAlg_lin p).map_smul, StabilizerAPI.projectAlg_eq hs] at h

lemma wall_smul [EdgeAPI] {v} (hv : RawEdge p v) (r : ℝ) : RawEdge p (r • v) := by
  refine ⟨?_, EdgeAPI.traceTwo_smul r hv.trace⟩
  change pull₁ (tangent p) (r • v.A) = 0
  rw [← smul_zero r, ← hv.vanishes]
  funext i
  simp only [pull₁, push, Pi.smul_apply, sum4, smul_add, smul_comm r]

lemma ambient [StillAPI] : Ambient :=
  ⟨cm_const, background_zero.good, background_zero.c_zero⟩

lemma cm_still [StillAPI] [RawAPI] : Cm ESU ∞ still := by
  rw [← toRaw_zero]
  exact cm_toRaw cm_const

lemma cm_taper [StillAPI] [RawAPI] (hg : Cm ESU ∞ g) : Cm ESU ∞ (taper g) :=
  cm_still.add (cm_on.smul (hg.sub cm_still))

lemma good_taper [StabilizerAPI] (hg : Short g) (hp : p ∈ through 420) :
    RawGood p (taper g p) := by
  rcases le_total p.1 (1/4) with h|h
  · rw [taper_dark h]
    refine ⟨rfl, fun i => ?_⟩
    change Fixes p ((ESU.A₀ - ESU.A₀) i)
    rw [sub_self]
    exact fixes_zero _
  · have good := hg.good p ⟨⟨by rarith [h], le_trans hp.1 (by norm_num)⟩, hp.2⟩
    refine ⟨?_, fun i => ?_⟩
    · change ESU.I₀ p + on p • ((g p).I - ESU.I₀ p) = _
      rw [good.infEq, sub_self, smul_zero, add_zero]
    · change Fixes p ((ESU.A₀ + on p • diff (g p) - ESU.A₀) i)
      rw [add_sub_cancel_left]
      exact fixes_smul (good.fixes i) _

lemma wall_taper [SplitAPI] [EdgeAPI] (hg : Short g)
    (hp : p.1 ≤ 420) (hz : ESU.z p = 0) :
    RawEdge p (taper g p - still p) := by
  rcases le_total p.1 (1/4) with h|h
  · rw [taper_dark h, sub_self]
    exact rawEdge_zero p
  · rw [taper, add_sub_cancel_left]
    exact wall_smul (hg.wall p ⟨by rarith [h], by rarith [hp]⟩ hz) _

lemma err_eq {h} (e : g p = h p)
    (eI : Ed (fun x => (g x).I) p = Ed (fun x => (h x).I) p)
    (eA : Ed (fun x => (g x).A) p = Ed (fun x => (h x).A) p)
    (er : Ed (fun x => (g x).r) p = Ed (fun x => (h x).r) p) :
    rawError g p = rawError h p := by
  rw [rawError, rawError, e, eI]
  change unsplit _ _ (Expr.ed₁ ((g p).A, Ed (fun x => (g x).A) p))
    (Expr.ed₂ ((g p).r, Ed (fun x => (g x).r) p)) = _
  rw [e, eA, er]
  rfl

lemma Ed_germ (e : u =ᶠ[𝓝 p] v) : Ed u p = Ed v p :=
  funext fun _ => frD_congr _ _ e

lemma err_germ {h} (e : g =ᶠ[𝓝 p] h) : rawError g p = rawError h p :=
  err_eq e.self_of_nhds (Ed_germ (e.fun_comp Raw.I)) (Ed_germ (e.fun_comp Raw.A))
    (Ed_germ (e.fun_comp Raw.r))

variable [SplitAPI]

lemma raw_script [StabilizerAPI] (hg : Short g) (hp : p ∈ through 420) :
    toRaw (script g) p = taper g p :=
  toRaw_resplit (good_taper hg hp).infEq _

variable [StillAPI]

lemma actual_script [RawAPI] [StabilizerAPI] (hg : Short g)
    (hp : p ∈ through 420) (ht : 1/2 < p.1) : Action.residual (script g) p = 0 := by
  have e : taper g =ᶠ[𝓝 p] g :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ h => taper_clear h.le
  have hp' := closure_mono (interior_mono
    (show through 420 ⊆ {x | (taper g x).I = ESU.I₀ x} from
      fun _ h => (good_taper hg h).infEq)) (slab_thick 420 hp)
  refine (phaseError_resplit (c := 0) (cm_const p)
    ((cm_taper hg.smooth p).of_le (by decide)) hp' 0).trans ?_
  rw [Pi.zero_apply, toPhaseError_zero_potential, err_germ e]
  exact hg.actual p ⟨⟨by rarith [ht], le_trans hp.1 (by norm_num)⟩, hp.2⟩

lemma script_rest (e : taper g p = still p) : script g p = 0 := by
  rw [script, resplit, e, ← toRaw_zero]
  exact resplit_toRaw (background_zero.good p)

lemma script_still : script still = 0 :=
  funext fun _ => script_rest (by simp [taper])

lemma script_dark (hp : p ∈ through 0) : script g p = 0 :=
  script_rest (taper_dark (le_trans hp.1 (by norm_num)))

lemma book_script [RawAPI] [StabilizerAPI] [EdgeAPI] (hg : Short g) :
    Book (420+1) 420 (script g) := by
  have good (p) (hp : p ∈ through 420) : (script g p).Good p :=
    good_resplitAt (good_taper hg hp) _ _
  refine ⟨cm_resplit cm_const (cm_taper hg.smooth), fun _ h => script_dark h, good,
    fun p ht hz => ?_, fun p hp => (by norm_num : ¬(420:ℝ)+1 ≤ 420) (hp.1.1.trans hp.1.2) |>.elim⟩
  have hp := wall_mem ht hz
  change Edge p (script g p - (0 : Script) p)
  rw [edge_iff hz (good p hp) background_zero.c_zero (EdgeAPI.traceOne_zero p)
    (trace_highDiff (c := 0) (cm_const p) (fun x _ _ => EdgeAPI.traceOne_zero x) ht hz),
    toRaw_zero, raw_script hg hp]
  exact wall_taper hg ht hz

end

/-! ## Gauge sources in families -/

abbrev Window (a b : ℝ) (v : X → ESU → E) :=
  Joint {p | p.2 ∈ slab a b} v

abbrev Top (t : ℝ) (v : X → ESU → E) :=
  Joint (rangeTop (fun _ => t)) v

lemma joint_taper [StillAPI] [RawAPI] {G : X → Reel} (h : Window (1/5) 450 G) :
    Top 420 (taper ∘ G) := by
  have j : Window (1/5) 450 (taper ∘ G) :=
    (Along.fixed cm_still).add (((Along.fixed cm_on).prod (h.sub (Along.fixed cm_still))).comp
      (contDiff_fst.smul contDiff_snd))
  refine ⟨j.cm, fun w _ p hp => ?_⟩
  have c := continuous_snd.fst.continuousAt (x := p)
  rcases lt_or_ge (1/5) p.2.1 with lt | ge
  · have incl (q : X × ESU) (hq : q.2 ∈ through 420) (ht : 1/5 < q.2.1) :
        q.2 ∈ slab (1/5) 450 := ⟨⟨ht.le, le_trans hq.1 (by norm_num)⟩, hq.2⟩
    exact (j.word w p (incl p hp lt)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_eventually.mpr ((c.eventually (lt_mem_nhds lt)).mono
        fun q hq h' => incl q h' hq))
  · apply ContinuousAt.continuousWithinAt
    refine ((cm_still.Ederivs w).continuous.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [c.eventually (gt_mem_nhds (ge.trans_lt (by norm_num : (1:ℝ)/5 < 1/4)))]
      with q hq
    symm
    exact frDs_congr _ _ ((continuous_fst.continuousAt.eventually (gt_mem_nhds hq)).mono
      fun _ hr => taper_dark hr.le)

lemma joint_script [StillAPI] [RawAPI] [SplitAPI] {G : X → Reel} (h : Window (1/5) 450 G) :
    Top 420 (script ∘ G) := by
  have c : Top 420 (fun _ : X => (0 : ESU → Frm LorAlg)) := Along.fixed cm_const
  exact (c.prod (c.high_diff.prod (joint_taper h))).comp smooth_resplitAt

section
open scoped VacuumCollapse.Extensions.Matrix
variable [CompactSpace X] [T2Space X]

lemma uniform {a b} {Y : Type} [TopologicalSpace Y] {f : X × ESU → Y}
    (c : ContinuousOn f {p | p.2 ∈ slab a b}) {s} (hs : IsOpen s) {x₀}
    (h : ∀ p ∈ slab a b, f (x₀, p) ∈ s) :
    ∀ᶠ x in 𝓝 x₀, ∀ p ∈ slab a b, f (x, p) ∈ s := by
  let g (q : X × slab a b) := f (q.1, q.2)
  have cg : Continuous g :=
    c.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun q => q.2.property)
  have := isCompact_iff_compactSpace.mp (compact_slab a b)
  have closed := ((hs.isClosed_compl.preimage cg).isCompact.image continuous_fst).isClosed
  refine mem_of_superset (closed.isOpen_compl.mem_nhds ?_) ?_
  · rintro ⟨⟨x, p⟩, hp, rfl⟩
    exact hp (h p p.property)
  · intro x hx p hp
    by_contra h'
    exact hx ⟨(x, ⟨p, hp⟩), h', rfl⟩

variable [PairingAPI] [StillAPI] [SplitAPI] [StabilizerAPI] [RawAPI] [EdgeAPI]

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

lemma sources {G : X → Reel} (h : Window (1/5) 450 G) (l : ∀ x, Short (G x))
    {x₀ : X} (z : G x₀ = still) :
    ∀ᶠ x in 𝓝 x₀, Source 420 (script (G x)) := by
  have d : (0 : Phase).solder.det ≠ 0 := by
    rw [PairingAPI.solder_eq, show (0 : Phase).a = 0 from rfl, PairingAPI.legPart_lin.map_zero,
      add_zero, Matrix.det_one]
    exact one_ne_zero
  have c : ContinuousOn (fun p => (script (G p.1) p.2).solder.det)
      {p : X × ESU | p.2 ∈ slab 0 420} :=
    PairingAPI.solder_smooth.continuous.matrix_det.comp_continuousOn
      ((joint_script h).value.mono (fun _ hp => ⟨hp.1.2, hp.2⟩))

  refine (uniform c (isOpen_ne_fun continuous_id continuous_const) (x₀ := x₀)
    (fun p _ => show (script (G x₀) p).solder.det ≠ 0 by rw [z, script_still]; exact d)).mono
    (fun x hx => ⟨book_script (l x), fun p hp => ?_⟩)
  rcases le_total p.1 0 with le | le
  · rw [script_dark ⟨le, hp.2⟩]
    exact d
  · exact hx _ ⟨⟨le, hp.1⟩, hp.2⟩

end

/-! ## Seed and overlap

Use the same construction twice. Once with the actual solution of
the retarded gauge equation. Once cutting its displacement to zero
at early times, so that the result will coincide with the initial
raw solution. Both give solutions of the physical equations through
the slab by covariance.
-/

def dial (p : ESU) := Real.smoothTransition (p.1 - 4)

def cut (y : Path) := pair (fun p => dial p • y.s p) y.c

lemma cm_dial : Cm ESU ∞ dial :=
  (ESU.cm_fst.sub cm_const).postcomp Real.smoothTransition.contDiff

lemma joint_cut {K} {Y : X → Path} (h : Joint K Y) :
    Joint K (cut ∘ Y) :=
  (((Along.fixed cm_dial).prod h.fst).comp (contDiff_fst.smul contDiff_snd)).prod h.snd

lemma cut_zero : cut 0 = 0 :=
  funext fun _ => Prod.ext (smul_zero _) rfl

structure Small (b : ℝ) (y : Path) : Prop extends Map.Change 400 y.s y.c where
  low : ∀ p ∈ through 400, ‖y.s p‖ ≤ b

section
variable {b : ℝ} {y : Path} {g : Reel} {p : ESU}

lemma cut_dark (hp : p.1 ≤ 4) : (cut y).s p = 0 := by
  change dial p • _ = _
  rw [dial, Real.smoothTransition.zero_of_nonpos (by rarith [hp]), zero_smul]

lemma cut_clear (hp : 5 ≤ p.1) : (cut y).s p = y.s p := by
  change dial p • _ = _
  rw [dial, Real.smoothTransition.one_of_one_le (by rarith [hp]), one_smul]

lemma Small.shorter [StabilizerAPI] (h : Small b y) : Small b (cut y) where
  cm := cm_dial.smul h.cm
  cm_c := h.cm_c
  zero := fun _ hp => cut_dark (le_trans hp.1 (by norm_num))
  zero_c := h.zero_c
  fixes := fun _ hp => fixes_smul (h.fixes _ hp) _
  trace := h.trace
  wall p hp hz := by
    change dial p • y.s p = 0
    rw [h.wall _ hp hz, smul_zero]
  low p hp := by
    change ‖dial p • y.s p‖ ≤ _
    rw [norm_smul, dial, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      (h.low _ hp)

variable [Kinematics]

lemma Small.ready (r : Gap b) (h : Small b y) : Input 420 400 y := by
  refine ⟨h.toChange, fun p hp => ?_, fun p hp => ?_⟩
  · rarith [h.low _ hp, r.pos, r.room]
  · change (Adapter.step (y.s p)).1 + p.1 < _
    rarith [(r.step _ (h.low _ hp)).2, show p.1 ≤ 400 from hp.1]

def produce (g : Reel) (y : Path) := gauging y.s y.c (script g)

lemma produce_clear (hp : 10 < p.1) : produce g (cut y) p = produce g y p := by
  have ea : (cut y).s =ᶠ[𝓝 p] y.s :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds hp)).mono
      (fun _ h => cut_clear (le_trans (by norm_num) h.le))
  unfold produce gauging resplit changeRaw moved connDiff₀
  rw [Ed_germ ea, ea.self_of_nhds]
  rfl

variable [ChangeAPI] [SplitAPI] [StabilizerAPI]

lemma produce_agrees (l : Short g) (h : Small b y) (hp : p ∈ slab 1 3) :
    toRaw (produce g (cut y)) p = g p := by
  have k := h.shorter
  have p4 : p ∈ through 4 := ⟨hp.1.2.trans (by norm_num), hp.2⟩
  have z := connDiff₀_zero_on k.cm (slab_thick 4) (fun _ h => cut_dark h.1) p4
  rw [produce, toRaw_gauging (k.fixes _ (through_mono (by norm_num) p4)),
    changeRaw, moved, z, cut_dark p4.1, via_zero, Pi.zero_apply, warp_zero,
    raw_script l (through_mono (by norm_num) p4), taper_clear (le_trans (by norm_num) hp.1.1)]

variable [StillAPI]

omit [StabilizerAPI] in
lemma produce_still : produce still 0 = 0 := by
  rw [produce, script_still]
  exact funext fun p => gauging_id cm_const cm_const cm_const (by simp)
    (fun _ _ => rfl) (fun _ _ => rfl) (mem_univ p) (background_zero.good p)

variable [RawAPI]

lemma produce_book (r : Gap b) (l : Short g) (src : Source 420 (script g)) (h : Small b y) :
    Book 1 400 (produce g y) := by
  have i := h.ready r
  refine (Case.mk ambient src ⟨by norm_num, by norm_num⟩ i).book ?_
  intro p hp
  have hp' : p ∈ through 400 := ⟨hp.1.2, hp.2⟩
  refine actual_script l (i.mem hp') ?_
  change 1/2 < (Adapter.step (y.s p)).1 + p.1
  rarith [(r.step _ (h.low _ hp')).1, hp.1.1]

end

lemma raw_eq {f g : Script} {p} (e : f p = g p)
    (de : Ed (fun x => (f x).c) p = Ed (fun x => (g x).c) p) :
    toRaw f p = toRaw g p := by
  change (toSplit f p).raw (Expr.ed₁ ((f p).c, Ed (fun x => (f x).c) p)) = _
  rw [toSplit, e, de]
  rfl

lemma raw_through [SplitAPI] {f g : Script} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (e : EqOn f g (through t)) : EqOn (toRaw f) (toRaw g) (through t) :=
  fun _ hp => raw_eq (e hp) (funext fun i =>
    through_der (cm_phase_c hf) (cm_phase_c hg)
      (fun _ h => congrArg Phase.c (e h)) i hp)

variable [RM.Primitive]

/-- A seed together with an overlap solution. -/
structure Ticket (g : Reel) (s : Script) (w : Reel) : Prop where
  seed : Seed s
  live : Live 1 400 w
  agrees : EqOn w g (slab 1 3)
  late {p : ESU} (hp : 10 < p.1) : w p = toRaw s p

section
variable [Kinematics]

omit [RM.Primitive] in
lemma raw_clear (y : Path) (g : Reel) {p : ESU} (hp : 10 < p.1) :
    toRaw (produce g (cut y)) p = toRaw (produce g y) p := by
  have c (v : Path) : (fun x => (produce g v x).c) = v.c := rfl
  refine raw_eq (produce_clear hp) ?_
  rw [c, c]
  rfl

def handle (g : Reel) := chooseGauge (script g)
def start (g : Reel) := produce g (handle g)
def overlap (g : Reel) := toRaw (produce g (cut (handle g)))

variable [SplitAPI] [ChangeAPI] [StillAPI]

omit [ChangeAPI] in
lemma handle_still : handle still = 0 := by rw [handle, script_still, chooseGauge_zero]
lemma start_still : start still = 0 := by rw [start, handle_still, produce_still]
lemma overlap_still : overlap still = still := by
  rw [overlap, handle_still, cut_zero, produce_still, toRaw_zero]

variable [StabilizerAPI] [RawAPI] {b : ℝ}

lemma ticket {g} (r : Gap b) (l : Short g) (src : Source 420 (script g))
    (h : Small b (handle g)) (sol : Solution 420 (script g) 400 (handle g).s (handle g).c) :
    Ticket g (start g) (overlap g) :=
  ⟨⟨produce_book r l src h, sol.gauged⟩, live_of_book (produce_book r l src h.shorter),
    fun _ hp => produce_agrees l h hp, fun hp => raw_clear (handle g) g hp⟩

end

/-! ## Smallness and success in compact families -/

section
variable [CompactSpace X] [T2Space X]

omit [RM.Primitive] in
lemma shrink {P Q : X → Prop} {x₀ : X} (p : ∀ᶠ x in 𝓝 x₀, P x)
    (h : ∀ (S : Set X) [CompactSpace S] (b : x₀ ∈ S),
      (∀ x : S, P x) → ∀ᶠ x : S in 𝓝 ⟨x₀, b⟩, Q x) :
    ∀ᶠ x in 𝓝 x₀, Q x := by
  obtain ⟨S, n, c, s⟩ := exists_mem_nhds_isClosed_subset p
  have := isCompact_iff_compactSpace.mp c.isCompact
  rw [← nhdsWithin_eq_nhds.mpr n]
  exact (eventually_nhds_subtype_iff ..).mp (h S (mem_of_mem_nhds n) (fun x => s x.property))

abbrev Word := List (Fin 4)

def Test (w : Word) (δ : ℝ) (f : ESU → E) :=
  ∀ p ∈ slab 0 400, ‖Ederivs w f p‖ < δ

omit [RM.Primitive] in
lemma test (w : Word) {δ : ℝ} (hd : 0 < δ) {f : X → ESU → E}
    (h : Top 400 f) {x₀} (z : f x₀ = 0) : ∀ᶠ x in 𝓝 x₀, Test w δ (f x) :=
  uniform ((h.word w).mono (fun _ hp => ⟨hp.1.2, hp.2⟩)).norm
    isOpen_Iio (fun p _ => show ‖Ederivs w (f x₀) p‖ < δ by simp [z, Ederivs, frDs_zero, hd])

variable [Kinematics]

def Launches (w : Word) (δ : ℝ) (g : Reel) :=
  Ticket g (start g) (overlap g) ∧ Test w δ (start g) ∧ Test w δ (overlap g - still)

variable [StillAPI] [PairingAPI] [SplitAPI] [RawAPI] [ChangeAPI]
  [EdgeAPI] [StabilizerAPI] [Recovery] [RM.LocalPWAPI] [HalfTheory]
  {G : X → Reel} {x₀ : X} {b δ : ℝ}

omit [PairingAPI] in
lemma launch_family (r : Gap b) (l : ∀ x, Short (G x)) (z : G x₀ = still)
    (src : ∀ x, Source 420 (script (G x))) (j : Top 420 (script ∘ G))
    (gauge : ∀ x, Controlled 420 b b (script (G x)) 400 (handle (G x)))
    (w : Word) (hd : 0 < δ) :
    ∀ᶠ x in 𝓝 x₀, Launches w δ (G x) := by
  have sm (x) : Small b (handle (G x)) :=
    ⟨(gauge x).1.toChange, fun p hp => ((gauge x).2.low [] (Nat.zero_le _) p hp).1⟩
  have c : Top 400 (handle ∘ G) :=
    solution_family ambient src j ⟨by norm_num, by norm_num⟩ r.pos gauge
  have js : Top 400 (start ∘ G) :=
    c.gauging_joint j (fun x => (sm x).ready r)
  have jo : Top 400 (overlap ∘ G) :=
    ((joint_cut c).gauging_joint j (fun x => (sm x).shorter.ready r)).to_raw
  have jo' : Top 400 (fun x => overlap (G x) - still) := jo.sub (Along.fixed cm_still)

  have e : (start ∘ G) x₀ = 0 := by simp [z, start_still]
  have e' : overlap (G x₀) - still = 0 := by rw [z, overlap_still, sub_self]
  exact ((test w hd js e).and (test w hd jo' e')).mono fun x hx =>
    ⟨ticket r (l x) (src x) (sm x) (gauge x).1, hx⟩

lemma near_launch (h : Window (1/5) 450 G) (l : ∀ x, Short (G x)) (z : G x₀ = still)
    (w : Word) (hd : 0 < δ) :
    ∀ᶠ x in 𝓝 x₀, Launches w δ (G x) := by
  obtain ⟨b, r⟩ := gap
  have src := sources h l z
  have j := joint_script h
  have e : script (G x₀) = 0 := by rw [z, script_still]
  have gauge : ∀ᶠ x in 𝓝 x₀, Controlled 420 b b (script (G x)) 400 (handle (G x)) :=
    shrink src (fun S _ b₀ s =>
      stable (f := fun x : S => script (G x.val)) (x₀ := ⟨x₀, b₀⟩) r ambient s
        (j.pull continuous_subtype_val (fun _ hp => hp)) e)
  exact shrink (src.and gauge) (fun S _ b₀ s =>
    launch_family (G := fun x : S => G x.val) (x₀ := ⟨x₀, b₀⟩)
      r (fun x => l x.val) z (fun x => (s x).1)
      (j.pull continuous_subtype_val (fun _ hp => hp)) (fun x => (s x).2) w hd)

end

/-! ## Transfer to infinitesimal data -/

section
omit [RM.Primitive]

lemma short_still [StillAPI] [EdgeAPI] : Short still := by
  rw [← toRaw_zero]
  exact live_of_book ⟨cm_const, fun _ _ => rfl, fun p _ => background_zero.good p,
    fun p _ _ => by change Edge p (0 - 0); rw [sub_self]; exact EdgeAPI.edge_zero p,
    fun p _ => congrFun residual_zero p⟩

def rate (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

lemma window_seq {a b : ℝ} {f : ℕ∞ → ESU → E}
    (cm : ∀ i, Cm ESU ∞ (f i)) (z : f ⊤ = 0)
    (d : ∀ n : ℕ, DSup n (f n) (slab a b) (rate n)) :
    Window a b f := by
  refine ⟨cm, fun w _ => ?_⟩
  rintro ⟨i, p⟩ _
  by_cases h : i ≠ ⊤
  · have e : ∀ᶠ q in 𝓝 ((i, p) : ℕ∞ × ESU), q.1 = i :=
      (continuous_fst.tendsto (i, p)).eventually
        (show ∀ᶠ y in 𝓝 i, y = i by rw [ENat.nhds_eq_pure h]; exact rfl)
    exact ((((cm i).Ederivs w).continuous.comp continuous_snd).continuousAt.congr
      (e.mono (fun q h => by simp [h]))).continuousWithinAt
  · obtain rfl := not_not.mp h
    apply Metric.tendsto_nhds.mpr
    intro ε hε

    have eqn : ∀ q, Ederivs w (f ⊤) q = 0 := by simp [z, Ederivs, frDs_zero]
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop w.length).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)))
    filter_upwards [self_mem_nhdsWithin, (continuous_fst.continuousWithinAt.eventually
      (lt_mem_nhds (ENat.natCast_lt_top N)))] with ⟨j, q⟩ hq hj
    rw [eqn, dist_zero_right]
    cases j with
    | top => simpa only [eqn, norm_zero]
    | coe n =>
      obtain ⟨hn, he⟩ := hN n (ENat.natCast_lt_natCast.mp hj).le
      exact (d n w hn _ hq).trans_lt he

end

lemma launch [Kinematics] [StillAPI] [PairingAPI] [SplitAPI] [RawAPI] [ChangeAPI]
    [EdgeAPI] [StabilizerAPI] [Recovery] [RM.LocalPWAPI] [HalfTheory]
    (w : Word) {δ : ℝ} (hd : 0 < δ) :
    ∃ n, ∀ g, Short g → DSup n (g - still) (slab (1/5) 450) (rate n) → Launches w δ g := by
  by_contra! h
  choose g l d bad using h
  let G : ℕ∞ → Reel := ENat.recTopCoe still g
  have live (i) : Short (G i) := by
    cases i with
    | top => exact short_still
    | coe n => exact l n
  have j : Window (1/5) 450 G := by
    have f : Window (1/5) 450 (G - fun _ => still) :=
      window_seq (fun i => (live i).smooth.sub cm_still) (sub_self still) d
    simpa using f.add (Along.fixed cm_still)
  obtain ⟨n, hn⟩ := (ENat.tendsto_natCast_nhds_top.eventually
    (near_launch j live (x₀ := ⊤) rfl w hd)).exists
  exact bad n hn

open Ultra

omit [RM.Primitive] in
lemma tiny_iff {n : ℕ} {a b : Hy ℝ} {f : Hy (ESU → E)} :
    TinyJets n a b f ↔ ∀ ε : ℝ, 0 < ε → Ev (DSup n f (slab a b) ε) := by
  constructor
  · intro h ε he
    have single (w : Word) (hw : w.length ≤ n) : Ev (∀ p ∈ slab a b, ‖Ederivs w f p‖ ≤ ε) :=
      ev_forall.mpr fun p => ev_imp.mpr fun hp => by simpa using (h w hw p hp).little he

    have j : Ev (∀ w ∈ frameWords n, ∀ p ∈ slab a b, ‖Ederivs w f p‖ ≤ ε) :=
      (Finset.eventually_all _).mpr fun w hw => single w (mem_frameWords.mp hw)
    filter_upwards [j] with i hi using fun w hw => hi w (mem_frameWords.mpr hw)
  · intro h w hw p hp
    refine little_one_iff.mp fun ε he => ?_
    filter_upwards [h ε he, hp] with i hi hp
    simpa using hi w hw p hp

lemma enter [Kinematics] [StillAPI] [PairingAPI] [SplitAPI] [RawAPI] [ChangeAPI]
    [EdgeAPI] [StabilizerAPI] [Recovery] [RM.LocalPWAPI] [HalfTheory]
    {g : Hy Reel} (l : Ev (Short g))
    (near : ∀ j, TinyJets j (1/5) 450 (g - still)) :
    ∃ (s : Hy Script) (w : Hy Reel), Ev (Ticket g s w) ∧ Bud s ∧
      ∀ j, TinyJets j 0 400 (w - still) := by
  have succeeds (v : Word) (ε : ℝ) (he : 0 < ε) : Ev (Launches v ε g) := by
    obtain ⟨n, d⟩ := launch v he
    filter_upwards [l, tiny_iff.mp (near n) (rate n) (by unfold rate; positivity)]
      with i hi hi' using d _ hi hi'
  refine ⟨start g, overlap g, ?_, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [succeeds [] 1 one_pos] with i hi using hi.1
  · filter_upwards [succeeds [] 1 one_pos] with i hi using hi.1.seed
  · exact fun _ v _ p hp => little_one_iff.mp fun ε he => by
      filter_upwards [succeeds v ε he, hp] with i hi hp
      simpa using (hi.2.1 p hp).le
  · exact fun _ v _ p hp => little_one_iff.mp fun ε he => by
      filter_upwards [succeeds v ε he, hp] with i hi hp
      simpa using (hi.2.2 p hp).le

/-! ## Patching the extension -/

def patch (s : Script) (w : Reel) (f : Script) := toRaw f - toRaw s + w

omit [RM.Primitive] in
lemma Ed_through [SplitAPI] (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v)
    (e : EqOn u v (through t)) : EqOn (Ed u) (Ed v) (through t) :=
  fun _ hp => funext (fun i => through_der hu hv e i hp)

omit [RM.Primitive] in
lemma err_through [SplitAPI] {g h : Reel} (hg : Cm ESU ∞ g) (hh : Cm ESU ∞ h)
    (e : EqOn g h (through t)) : EqOn (rawError g) (rawError h) (through t) :=
  fun _ hp => err_eq (e hp)
    (Ed_through hg.fst hh.fst (fun _ h => congrArg Raw.I (e h)) hp)
    (Ed_through hg.snd.fst hh.snd.fst (fun _ h => congrArg Raw.A (e h)) hp)
    (Ed_through hg.snd.snd hh.snd.snd (fun _ h => congrArg Raw.r (e h)) hp)

namespace Ticket
variable {g w : Reel} {s f : Script} (h : Ticket g s w)
include h

lemma germ {p : ESU} (hp : 10 < p.1) :
    patch s w f =ᶠ[𝓝 p] toRaw f := by
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  change toRaw f q - toRaw s q + w q = _
  rw [h.late hq, sub_add_cancel]

lemma slice_eq {x} (hx : 10 < x) :
    slice x (weyl (patch s w f)) = slice x (weyl (toRaw f)) := by
  unfold slice
  congr 1
  exact funext fun _ => congrArg Raw.r (h.germ hx).self_of_nhds

variable [SplitAPI] (a : Through s t f)
include a

lemma early : EqOn (patch s w f) w (through 400) := by
  intro p hp
  change toRaw f p - _ + _ = _
  rw [raw_through a.smooth h.seed.smooth a.agrees hp, sub_self, zero_add]

lemma agree : EqOn (patch s w f) g (slab 1 3) :=
  fun _ hp => (h.early a ⟨hp.1.2.trans (by norm_num), hp.2⟩).trans (h.agrees hp)

variable [StillAPI]

lemma patched : Live 1 t (patch s w f) := by
  have l := live_of_book a.toBook
  have cm : Cm ESU ∞ (patch s w f) :=
    (l.smooth.sub (live_of_book h.seed.toBook).smooth).add h.live.smooth
  have late {p : ESU} (hp : 400 < p.1) : patch s w f =ᶠ[𝓝 p] toRaw f :=
    h.germ (by rarith [hp])
  refine ⟨cm, fun p hp => ?_, fun p hp => ?_, fun p hp hz => ?_⟩
  · rcases le_or_gt p.1 400 with b|b
    · rw [h.early a ⟨b, hp.2⟩]
      exact h.live.good p ⟨⟨hp.1.1, b⟩, hp.2⟩
    · rw [(late b).self_of_nhds]
      exact l.good p hp
  · rcases le_or_gt p.1 400 with b|b
    · rw [err_through cm h.live.smooth (h.early a) ⟨b, hp.2⟩]
      exact h.live.actual p ⟨⟨hp.1.1, b⟩, hp.2⟩
    · rw [err_germ (late b)]
      exact l.actual p hp

  · rcases le_or_gt p.1 400 with b|b
    · rw [h.early a (wall_mem b hz)]
      exact h.live.wall p ⟨hp.1, b⟩ hz
    · rw [(late b).self_of_nhds]
      exact l.wall p hp hz

lemma low [RawAPI] {k : ℕ} {ε : ℝ}
    (l : DSup k (w - still) (slab 0 400) ε)
    (r : DSup k (toRaw f - still) (slab 0 t) ε) :
    DSup k (patch s w f - still) (slab 1 t) ε := by
  intro v hv p hp
  have ht := zero_le_one.trans hp.1.1
  rcases le_or_gt p.1 400 with b|b
  · have e : EqOn (patch s w f - still) (w - still) (through 400) :=
      fun _ hq => congrArg₂ (· - ·) (h.early a hq) rfl
    rw [through_word (u := patch s w f - still) (v := w - still)
      ((h.patched a).smooth.sub cm_still) (h.live.smooth.sub cm_still) e v ⟨b, hp.2⟩]
    exact l v hv p ⟨⟨ht, b⟩, hp.2⟩
  · have e : Ederivs v (patch s w f - still) p = Ederivs v (toRaw f - still) p :=
      frDs_congr _ _ ((h.germ (by rarith [b])).sub (EventuallyEq.refl ..))
    rw [e]
    exact r v hv p ⟨⟨ht, hp.1.2⟩, hp.2⟩

end Ticket

lemma transport [SplitAPI] [StillAPI] [RawAPI] {θ k}
    {g w : Hy Reel} {s f : Hy Script} {E T ε x : Hy ℝ}
    (h : Ev (Ticket g s w)) (l : TinyJets k 0 400 (w - still))
    (b : Branch θ k s E f T ε x) :
    Passage θ k g E (patch s w f) T ε x := by
  have hx : Ev (10 < (x : ℝ)) := by
    filter_upwards [b.fits] with i hi using lt_of_lt_of_le (by norm_num) hi.1
  refine ⟨?_, ?_, tiny_iff.mpr (fun d hd => ?_), b.eps_pos, b.eps_tiny, b.x_big, b.fits,
    fun v hv p hp => ?_, fun d => b.duration ?_⟩
  · filter_upwards [h, b.through] with i hi a using hi.patched a
  · filter_upwards [h, b.through] with i hi a using hi.agree a
  · filter_upwards [h, b.through, tiny_iff.mp l d hd, tiny_iff.mp b.tiny d hd]
      with i hi a hl hr using hi.low a hl hr

  · have e : Ev (patch s w f =ᶠ[𝓝 (p : ESU)] toRaw f) := by
      filter_upwards [h, hx, hp] with i hi hx hp using hi.germ (hx.trans_le hp.1.1)
    obtain ⟨a, c⟩ := b.price v hv p hp
    refine ⟨.trans (.of_ev_eq ?_) a, .trans (.of_ev_eq ?_) c⟩
    · filter_upwards [e] with i hi
      exact congrArg norm (frDs_congr _ _ (hi.fun_comp Raw.r))
    · filter_upwards [e] with i hi
      exact congrArg norm (frDs_congr _ _ (hi.fun_comp Adapter.diff))
  · refine .trans (.of_ev_eq ?_) d
    filter_upwards [h, hx] with i hi hx
    rw [hi.slice_eq hx]

public theorem enterAPI [Kinematics] [StillAPI] [PairingAPI] [SplitAPI] [RawAPI]
    [ChangeAPI] [EdgeAPI] [StabilizerAPI] [Recovery] [RM.LocalPWAPI] [HalfTheory]
    [AxisAPI] : StartAPI where
  grow hθ k _ l near _ pos tiny := by
    obtain ⟨s, w, h, bud, hw⟩ := enter l near
    obtain ⟨f, T, ε, x, b⟩ := AxisAPI.grow hθ k bud pos tiny
    exact ⟨_, _, _, _, transport h (hw k) b⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Enter.enterAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Enter
