module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Omega
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural

/-!
# Threading the diamond

Cf. PRS VI.A. Our diamond here has open-chart
physical metric. Time is temporal outside singularities. For regular
members we prove the Cauchy and endpoint properties directly in
the unbent chart.

1. Causality on a regular cap: following a causal curve in the bulk
   inward, we end up in the bulk; outward (from positive cylinder
   time), we end up in the closed cap. Use two barriers to prevent
   an inward endpoint on infinity (including the far end).
2. Cauchy and endpoints for a two-sided diamond, given suitable
   identification of each closed half-space with the bulk of a cap
   and suitable time functions (`End`).
3. Pull the physical metrics from both sides into this form,
   using the cylinder gauge. Check the seam and local core conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Weave

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open CapWing Coord
open Lor hiding pullback

/-! ## Causality on a regular cap -/

variable {p : V 4}

section
variable {g : V 4 → Mat 4 4} {f : V 4 → ℝ}

lemma test (hf : ContDiffAt ℝ ∞ f p)
    (h : ∀ v, (Cone.ofSlice (g p)).causal v → 0 ≤ fderiv ℝ f p v) :
    (ofSlice g).WTimeAt f p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (hf.of_le (by simp)), fun v hv => ?_⟩
  rw [jac_mulVec]
  exact h v hv

lemma temporal (hs : Sliced (g p)) : (ofSlice g).TemporalAt (fun q => q 0) p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (t_cd.contDiffAt.of_le (by simp)),
    fun v hv hn => ?_⟩
  rw [jac_mulVec]
  exact (t_fd p v).symm ▸ hs.causal_pos hv hn

end

-- Near any nonvertex face point, use the barrier -Ω exp(-C t).
-- Its causal sign follows just from the scale norm identity.

lemma face_ineq {l : NP.Leg} (h : l.Equations ∞ p) (hn : 0 < l.N p 0) {C : ℝ}
    (hs : l.s p ≤ C * l.N p 0) (hp : 0 ≤ l.Ω p)
    {v} (hv : (Cone.ofSlice (l.g p)).causal v) :
    fderiv ℝ l.Ω p v ≤ C * l.Ω p * v 0 := by
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hv0 := h.sliced.causal_pos hv hne
  have e (u) : bil (l.g p) (l.N p) u = fderiv ℝ l.Ω p u := by
    rw [NP.Leg.N, gradUp, h.sliced.bil_raise_left, fderiv_apply_eq_sum_pd, dotProduct_comm]
    rfl
  -- The difference of vectors normalized to equal time is spatial.
  let d := (l.N p 0) • v - (v 0) • l.N p
  have hd : 0 ≤ bil (l.g p) d d := by
    rcases eq_or_ne d 0 with hh | hh
    · simp [hh, bil]
    · exact (h.sliced.bil_pos (by simp [d, mul_comm]) hh).le
  simp only [d, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right] at hd
  rw [h.sliced.bil_comm v (l.N p), e, e, h.norm] at hd
  by_contra! h'
  rarith [hd, hs * hp * sq_nonneg (v 0),
    sq_nonneg (l.N p 0) * (h.sliced.causal_iff.mp hv).1, h' * hn * hv0]

variable {w : CapWing} {R : ℝ}

/-- Barrier for curves approaching the face at their initial end. -/
lemma barrier (hb : w.Backup R) (hp : p ∈ w.face R) (hne : p ≠ w.v) :
    ∃ f : V 4 → ℝ, ContinuousAt f p ∧ f p = 0 ∧
    ∀ᶠ q in 𝓝 p, q ∈ w.bulk R → f q < 0 ∧ (ofSlice w.c.g).WTimeAt f q := by
  obtain ⟨_, _, _, _, e, eg, l, hl, eK, ev, eg', e'⟩ := hb.backup
  have eo := e'.trans e
  have hp' : p ∈ l.face := ⟨eK.symm ▸ hp.1, by rw [eo]; exact hp.2⟩
  have hn := hl.outflow p hp' (ev.symm ▸ hne)
  have eq := hl.equations p hp'.1
  obtain ⟨C, hC⟩ := exists_gt (l.s p / l.N p 0)
  have hN := t_cd.continuous.continuousAt.comp eq.self_of_nhds.cdN.continuousAt
  have hS := eq.self_of_nhds.cds.continuousAt.eventually_lt
    (continuousAt_const.mul hN) ((div_lt_iff₀ hn).mp hC)
  refine ⟨fun q => -l.Ω q * Real.exp (-C * q 0), eq.self_of_nhds.cdΩ.continuousAt.neg.mul
    ((continuousAt_const.mul t_cd.continuous.continuousAt).rexp), by simp [eo, hp.2], ?_⟩
  filter_upwards [eq, eg p hp, hN.eventually (lt_mem_nhds hn), hS] with q he eg hN hS
  intro hq
  have hpos : 0 < l.Ω q := eo.symm ▸ hq.2
  refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) (Real.exp_pos _), test
    (he.cdΩ.neg.mul ((contDiffAt_const.mul t_cd.contDiffAt).exp)) ?_⟩
  rw [← eg, ← eg']
  intro v hv
  have hd := (((he.cdΩ.differentiableAt (by simp)).hasFDerivAt.neg).mul
    (((t_cd.differentiable (by simp) q).hasFDerivAt.const_mul (-C)).exp))
  apply le_trans _ (le_of_eq (DFunLike.congr_fun hd.fderiv.symm v))
  simp [t_fd]
  rarith [face_ineq he hN hS.le hpos.le hv * Real.exp_pos (-(C * q 0))]

structure ClearCap (w : CapWing) (R : ℝ) : Prop where
  sound : w.Sound R
  backup : w.Backup R
  vac {p : V 4} : p ∈ w.area R → w.c.Vacuum ∞ p

namespace ClearCap
variable (h : ClearCap w R)
include h

lemma sliced (hp : p ∈ w.area R) : Sliced (w.c.g p) := (h.vac hp).sliced.self_of_nhds

section
open Static
variable [Static.API] [Quiet.EdgeAPI]

/-- Second barrier: on the wedge the optical label y of the double-null
chart, positive in the bulk, is *nonincreasing* causally, ruling out escape
to spatial infinity at the inward end. Indeed, in double-null coordinates,
dy > 0 would imply dt > 0 by the outward slicing, so a spacelike vector. -/
lemma optical (hp : p ∈ w.bulk R) (hw : p ∈ wedge R) :
    let Y := Far.y ∘ bend 1 R
    0 < Y p ∧ Y p ≤ 3 / rad (sp p) ∧ (ofSlice w.c.g).WTimeAt (-Y) p := by
  have hr : 0 < R := by rarith [h.sound.radius]
  have hi := bulk_clear h.sound hp hw
  have hz := hi.zone
  have hy := Far.contDiffAt_y (k := ∞) hz.sp_ne
  have hb := API.bend_cd R hi.outer
  refine ⟨?_, ?_, test (hy.comp p hb).neg (fun v hv => ?_)⟩
  · rw [Function.comp_apply, y_bend R hi.outer]
    exact div_pos hi.pos hi.outer.rad_pos
  · rw [Function.comp_apply, y_bend R hi.outer]
    exact div_le_div_of_nonneg_right (by rarith [hi.zone.2.2]) hi.outer.rad_pos.le
  have hs := (h.sliced hp.1).causal_iff.mp hv
  let u := jacmat (bend 1 R) p *ᵥ v
  have hu : bil (Static.h 1 (bend 1 R p)) u u ≤ 0 := by
    have hg := hs.1
    rw [(h.sound.edge hw).self_of_nhds.1, Quiet.edge] at hg
    simp only [Quiet.edgeMetric, pullback, smul_bil, bil_pull] at hg
    exact le_of_not_gt fun e => hg.not_gt
      (mul_pos (sq_pos_of_pos (Quiet.EdgeAPI.edgeWeight_pos hr _)) e)
  have hd := hb.differentiableAt (by simp)
  obtain ⟨a, ha, e⟩ := API.d_bend hz.outer hr hi.pos.le (by
    rw [sp_bend, bend_zero]; rarith [hw.2.1])
  have hu' : jacmat (bend 1 R) (bend 1 R p) *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, ← jacmat_comp
      ((API.bend_cd R hz.outer).differentiableAt (by simp)) hd,
      show bend 1 R ∘ bend 1 R = id from funext (bend_bend 1 R), jacmat_id, Matrix.one_mulVec]
  have he : 0 ≤ jacmat (bend 1 R) (bend 1 R p) 0 ⬝ᵥ u := hs.2.trans_eq (congrFun hu' 0).symm
  rw [e, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at he
  rw [fderiv_neg, fderiv_comp p (hy.differentiableAt (by simp)) hd,
    neg_apply, neg_nonneg, ContinuousLinearMap.comp_apply,
    ← jacmat_mulVec, Far.fderiv_y]
  change Far.dy _ ⬝ᵥ u ≤ 0
  by_contra! hy'
  have ht : 0 < Far.dt (bend 1 R p) ⬝ᵥ u :=
    pos_of_mul_pos_right ((mul_pos hz.outer.rad_pos hy').trans_le (sub_nonneg.mp he)) ha.le
  rw [hz.zoneFacts.bil_h] at hu
  exact hu.not_gt (add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (by rarith [hz.zoneFacts.lap_lower]) hz.outer.rad_pos)
      (add_pos (mul_pos ht hy') (mul_pos hy' ht)))
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))

lemma inward_compact {u} (hu : (ofSlice w.c.g).CausalOn u univ)
    (hm : ∀ t, u t ∈ w.bulk R) :
    ∃ M, ∃ᶠ t in atBot, rad (sp (u t)) ≤ M := by
  by_cases hf : ∃ᶠ t in atBot, u t ∈ w.K
  · obtain ⟨M, hM⟩ := h.sound.shape.compact.bddAbove_image
      (continuous_rad.comp continuous_sp).continuousOn
    exact ⟨M, hf.mono fun _ ht => hM ⟨_, ht, rfl⟩⟩
  obtain ⟨T, hT⟩ := eventually_atBot.1 (not_frequently.mp hf)
  let Y := Far.y ∘ bend 1 R
  have hw {t} (ht : t ≤ T) := Or.resolve_left (hm t).1 (hT t ht)
  have ho {t} (ht : t ≤ T) := h.optical (hm t) (hw ht)
  use 3 / Y (u T)
  apply Eventually.frequently
  filter_upwards [eventually_le_atBot T] with t ht
  have he := hu.test_le (-Y) ht (subset_univ _) (fun _ hs => (ho hs.2).2.2)
  exact (le_div_comm₀ (outer_of_le h.sound.radius (hw ht).1).rad_pos
    (ho le_rfl).1).mpr ((neg_le_neg_iff.mp he).trans (ho ht).2.1)

end

lemma compact (M) : IsCompact (w.area R ∩ {p | rad (sp p) ≤ M}) := by
  obtain ⟨_, _, _, _, _, _, l, hl, he, _⟩ := h.backup.backup
  exact he ▸ hl.compact M

lemma time : (ofSlice w.c.g).TemporalOn (fun q => q 0) (w.area R) :=
  fun _ hp => temporal (h.sliced hp)

variable [LimitAPI]

lemma strong : (ofSlice w.c.g).StronglyCausal (w.area R) := by
  have hc : ContinuousOn w.c.g (w.area R) :=
    fun _ hp => (h.vac hp).cd_g.continuousAt.continuousWithinAt
  exact h.time.stronglyCausal (goodOn_flat.mpr
    ⟨fun _ hp => (h.sliced hp).good, hc.cone_ofSlice (fun _ => h.sliced)⟩)

/-- A causal curve in the bulk must approach a limit in the bulk
at its initial end. -/
lemma inward [Static.API] [Quiet.EdgeAPI] {u} (hu : (ofSlice w.c.g).CausalOn u univ)
    (hm : ∀ t, u t ∈ w.bulk R) :
    ∃ p ∈ w.bulk R, Tendsto u atBot (𝓝 p) := by
  obtain ⟨M, hf⟩ := h.inward_compact hu hm
  rw [← lowerEnd_univ] at hf
  obtain ⟨p, ⟨hp, _⟩, ht⟩ := h.strong.tendsto_lower hu ordConnected_univ
    (fun t _ => (hm t).1) (h.compact M) inter_subset_left (hf.mono fun t hr => ⟨(hm t).1, hr⟩)
  rw [lowerEnd_univ] at ht
  have hle : p 0 ≤ u 0 0 := by
    apply le_of_tendsto (t_cd.continuous.continuousAt.tendsto.comp ht)
    filter_upwards [eventually_le_atBot 0] with _ hs
    exact hu.test_le (fun q => q 0) hs (subset_univ _) fun t _ => (h.time _ (hm t).1).wTimeAt
  have hl := hle.trans_lt (h.sound.last (hm 0).1 (bulk_nv h.sound (hm 0)))
  refine ⟨p, ⟨hp, (h.sound.Ω_nonneg hp).lt_of_ne' fun e => ?_⟩, ht⟩
  obtain ⟨f, hc, hf, htest⟩ := barrier h.backup ⟨hp, e⟩ (fun h => hl.ne (congrFun h 0))
  obtain ⟨T, hT⟩ := eventually_atBot.mp (ht.eventually htest)
  apply (hT T le_rfl (hm T)).1.not_ge
  rw [← hf]
  apply le_of_tendsto (hc.tendsto.comp ht)
  filter_upwards [eventually_le_atBot T] with _ hs
  exact hu.test_le f hs (subset_univ _) fun t ht => (hT t ht.2 (hm t)).2

/-- Limit at final end, from positive temporal height in a clock
small on the tail. -/
lemma outward {u T} (hu : (ofSlice w.c.g).CausalOn u (Ici T))
    (hm : MapsTo u (Ici T) (w.area R))
    {τ} (ht : (ofSlice w.c.g).TemporalOn τ (w.area R))
    (hT : 0 < τ (u T))
    (hs : ∀ ε > 0, ∃ M, ∀ p ∈ w.area R, M ≤ rad (sp p) → τ p < ε) :
    ∃ p ∈ w.area R, Tendsto u atTop (𝓝 p) := by
  obtain ⟨M, hM⟩ := hs _ hT
  obtain ⟨p, hp, ht⟩ := h.strong.tendsto_upper hu ordConnected_Ici hm (h.compact M)
    inter_subset_left (by
      rw [upperEnd_Ici]
      apply Eventually.frequently
      filter_upwards [eventually_ge_atTop T] with t ht'
      have hle := hu.test_le τ ht' (fun _ h => h.1) (fun _ h => (ht _ (hm h.1)).wTimeAt)
      exact ⟨hm ht', le_of_not_gt fun h => (hM _ (hm ht') h.le).not_ge hle⟩)
  rw [upperEnd_Ici] at ht
  exact ⟨p, hp.1, ht⟩

end ClearCap

/-! ## Gluing across a Cauchy surface -/

-- Work in the common chart but reverse time for the past wing.

def time (b : Bool) (p : V 4) := orient b p 0

def out (b : Bool) (g : Lor (flat 4)) := if b then g else g.reverse

lemma time_true : time true = (fun p => p 0) := by
  ext; simp [time, orient_true]

/-- Conditions for applying the causal arguments to a closed half
of the physical chart; φ maps it to the bulk. -/
structure End (w : CapWing) (R : ℝ) (b : Bool) (g : Lor (flat 4)) (φ : V 4 → V 4) : Prop where
  cap : ClearCap w R
  temporal : (out b g).TemporalOn (time b) univ
  map (q) : 0 ≤ time b q → φ q ∈ w.bulk R
  cd (q) : 0 ≤ time b q → ContDiffAt ℝ ∞ φ q
  cone (q) : 0 ≤ time b q → ∀ v, (out b g).causal q v →
    (ofSlice w.c.g).causal (φ q) (fderiv ℝ φ q v)
  lift {u : ℝ → V 4} {l} : (∀ᶠ t in l, 0 ≤ time b (u t)) → ∀ p' ∈ w.bulk R,
    Tendsto (φ ∘ u) l (𝓝 p') → ∃ q, Tendsto u l (𝓝 q)
  clock : ∃ τ, (ofSlice w.c.g).TemporalOn τ (w.area R) ∧
    (∀ q, 0 < time b q → 0 < τ (φ q)) ∧
    ∀ ε > 0, ∃ M, ∀ q ∈ w.area R, M ≤ rad (sp q) → τ q < ε

section
variable [PathTheory]
variable {g : Lor (flat 4)} {u : ℝ → V 4}

namespace End

variable {b : Bool} {φ : V 4 → V 4} (h : End w R b g φ)
include h

lemma path (hu : (out b g).Line univ u) {I : Set ℝ} (ht : ∀ t ∈ I, 0 ≤ time b (u t)) :
    (ofSlice w.c.g).CausalOn (φ ∘ u) I := by
  refine (hu.causalOn.mono (subset_univ I)).map (fun _ hi =>
    cdAt_flat_iff.mpr ((h.cd _ (ht _ hi)).of_le (by simp))) ?_
  intro t hi v
  rw [jac_flat_mulVec]
  exact h.cone _ (ht _ hi) v

variable [LimitAPI]

lemma enters [Static.API] [Quiet.EdgeAPI] (hu : (out b g).Line univ u) :
    ∃ t, time b (u t) < 0 := by
  by_contra! ht
  obtain ⟨q, hq, hlim⟩ := h.cap.inward (h.path hu (fun t _ => ht t))
    (fun t => h.map _ (ht t))
  obtain ⟨p, hp⟩ := h.lift (.of_forall ht) q hq hlim
  exact hu.past p (mem_univ _) hp

lemma ends (hu : (out b g).Line univ u) (hh : ∃ t, 0 < time b (u t)) :
    (∀ᶠ t in atTop, 0 < time b (u t)) ∧
    ∃ q ∈ w.face R, Tendsto (φ ∘ u) atTop (𝓝 q) := by
  obtain ⟨T, hT⟩ := hh
  have ht t (hi : t ∈ Ici T) := hT.trans_le ((hu.causal hi).temporal_le h.temporal)
  obtain ⟨τ, ht', hp, hs⟩ := h.clock
  obtain ⟨q, hq, hlim⟩ := h.cap.outward (h.path hu (fun t hi => (ht t hi).le))
    (fun _ hi => (h.map _ (ht _ hi).le).1) ht' (hp _ hT) hs
  have he : ∀ᶠ t in atTop, 0 < time b (u t) := (eventually_ge_atTop T).mono ht
  refine ⟨he, q, ⟨hq, ?_⟩, hlim⟩
  by_contra hne
  obtain ⟨p, hp⟩ := h.lift (he.mono (fun _ h => h.le)) q
    ⟨hq, (h.cap.sound.Ω_nonneg hq).lt_of_ne' hne⟩ hlim
  exact hu.future p (mem_univ _) hp

end End

variable [LimitAPI] [Static.API] [Quiet.EdgeAPI] {wing : Bool → CapWing}
  {φ : Bool → V 4 → V 4} (h : ∀ b, End (wing b) R b g (φ b))
include h

lemma crosses (hu : g.Line univ u) :
    (∃ t, u t 0 < 0) ∧ (∃ t, 0 < u t 0) := by
  constructor
  · simpa [time_true] using (h true).enters hu
  · obtain ⟨t, ht⟩ := (h false).enters hu.reverse
    exact ⟨-t, by simpa [time, orient, sign] using ht⟩

lemma reaches (hu : g.Line univ u) (b) :
    let l := if b = true then (atTop : Filter ℝ) else atBot
    (∀ᶠ t in l, 0 < time b (u t)) ∧ ∃ q ∈ (wing b).face R, Tendsto (φ b ∘ u) l (𝓝 q) := by
  cases b
  · obtain ⟨s, hs⟩ := (crosses h hu).1
    obtain ⟨ht, q, hq, hlim⟩ := (h false).ends hu.reverse
      ⟨-s, by simpa [time, orient, sign]⟩
    refine ⟨?_, q, hq, ?_⟩
    · simpa using tendsto_neg_atBot_atTop.eventually ht
    · simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop
  · exact (h true).ends hu (by simpa [time_true] using (crosses h hu).2)

lemma cauchy (hg : g.GoodOn univ) : g.Cauchy univ (range (tx 0)) := by
  have ht : g.TemporalOn (fun q : V 4 => q 0) univ := by
    simpa [out, time_true] using (h true).temporal
  refine ⟨subset_univ _, ?_, ?_⟩
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ x h₁ h₂
    by_contra he
    simpa using (h₁.temporal_lt hg ht he).trans_le (h₂.temporal_le ht)
  · intro v hv
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := crosses h hv
    obtain ⟨r, _, e⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ t)
      (t_cd.continuous.comp hv.continuous).continuousOn ⟨hs.le, ht.le⟩
    exact ⟨r, sp (v r), by rw [← e]; exact tx_sp _⟩

end

/-! ## Reading seam data -/

/-- Preserving a spatial slice with the correct side implies
positivity of the time-time entry, to use naturality of induced data. -/
lemma time_deriv {f : V 4 → V 4} {y : V 3} (hf : DifferentiableAt ℝ f (tx 0 y))
    (hd : (jacmat f (tx 0 y)).det ≠ 0) (he : f ∘ tx 0 =ᶠ[𝓝 y] tx 0)
    (h : ∀ᶠ q in 𝓝 (tx 0 y), 0 ≤ q 0 → 0 ≤ f q 0) :
    0 < jacmat f (tx 0 y) 0 0 := by
  have hs := sliceJac (ψ := id) hf he
  rw [hs.det] at hd
  have hu : HasDerivAt (fun t => tx t y) (Pi.single 0 1) 0 := by
    rw [show (Pi.single 0 1 : V 4) = tx 1 0 by ext i; cases i using Fin.cases <;> simp]
    exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  have hd' := hf.hasFDerivAt.comp_hasDerivAt 0 hu
  apply lt_of_le_of_ne' _ (left_ne_zero_of_mul hd)
  apply ge_of_tendsto ((hasDerivAt_pi.mp hd' 0).tendsto_slope_zero.mono_left
    (nhdsGT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hu.continuousAt.eventually h)] with t ht h
  have he' : f (tx 0 y) = tx 0 y := he.eq_of_nhds
  rw [zero_add, Function.comp_apply, Function.comp_apply, he', tx_zero, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (h ht.le)

variable {X : Type} [TopologicalSpace X] {a : Car X} {r : Raw X} {x : X}

/-- Read induced data on the common horizontal slice, in coordinates
ψ from a closed half-space into the cap. -/
lemma seam_data [Static.API] [Quiet.EdgeAPI] [SecondAPI]
    (ha : Prepared a r) {y : V 3} (hy : y ≠ 0 ∨ x ∈ r.regular)
    {ψ : V 4 → V 4} (hψ : ∀ᶠ q in 𝓝 (tx 0 y), ContDiffAt ℝ ∞ ψ q)
    (hd : (jacmat ψ (tx 0 y)).det ≠ 0)
    (hb : ψ ∘ tx 0 = base a.R)
    (hm : ∀ q, 0 ≤ q 0 → ψ q ∈ (a.cap true x).area a.R) :
    sliceData (pullback ψ (a.cap true x).c.physical) 0 y = a.data x y := by
  have hs := ha.sound true x
  have hp := hs.base_mem y
  have hc := hψ.self_of_nhds
  have hda := hc.differentiableAt (by simp)
  have he : ψ (tx 0 y) = base a.R y := congrFun hb y
  rcases le_total (rad y) a.R with h | h
  · -- Interior: seam flat in both coordinates.
    have h' : rad y < 2 * a.R := by rarith [hs.radius, h]
    have eg : ψ ∘ tx 0 =ᶠ[𝓝 y] tx 0 := by rw [hb]; exact base_flat_germ hs.radius h'
    have hu := (ha.solution hp (hy.imp_left (base_ne _))).self_of_nhds
    rw [base_flat hs.radius h'.le] at hu
    rw [sliceData_pullback (hu.metric.of_le (by simp)) hu.sliced (hc.of_le (by decide)) eg
      (time_deriv hda hd eg ?_)]
    · exact ha.inner true x y h hy
    · have hi := (continuous_rad.comp continuous_sp).continuousAt.comp hc.continuousAt
      filter_upwards [hi.eventually (gt_mem_nhds (by simpa [he, sp_base] using h'))]
        with q (hq : _ < 2 * a.R) ht
      simpa [depth, height_zero hs.radius hq.le] using hs.depth_nonneg (hm q ht)
  · -- Exterior: compose into isotropic coordinates, again flat seam.
    have ho := outer_of_le hs.radius h
    have hi : Clear a.R (ψ (tx 0 y)) := he.symm ▸ clear_base hs.radius ho
    have hg : (a.cap true x).c.physical =ᶠ[𝓝 (ψ (tx 0 y))]
        pullback (isoChart a.R) (Static.iso 1) := by
      rw [he]; exact bulk_iso hs hp (base_wedge hs.radius h)
    have hgg := pull_germ hc.continuousAt hg
    let f := isoChart a.R ∘ ψ
    have hg' : pullback ψ (a.cap true x).c.physical =ᶠ[𝓝 (tx 0 y)] pullback f (Static.iso 1) := by
      filter_upwards [hgg, hψ, hc.continuousAt.eventually hi.eventually] with q h hψ hi
      exact h.trans (pullback_comp (hi.cd.differentiableAt (by simp))
        (hψ.differentiableAt (by simp)) _).symm
    have cf : ContDiffAt ℝ ∞ f (tx 0 y) := hi.cd.comp _ hc
    have df : (jacmat f (tx 0 y)).det ≠ 0 := by
      rw [jacmat_comp (hi.cd.differentiableAt (by simp)) hda, Matrix.det_mul]
      exact mul_ne_zero hi.det hd
    have eg : f ∘ tx 0 =ᶠ[𝓝 y] tx 0 := by
      rw [Function.comp_assoc, hb]
      exact iso_base_germ hs.radius ho
    have iso := hi.isoFacts
    rw [he, iso_base hs.radius ho] at iso
    rw [sliceData_congr hg', sliceData_pullback (iso.metric.of_le (by simp)) iso.sliced
      (cf.of_le (by decide)) eg (time_deriv (cf.differentiableAt (by simp)) df eg ?_)]
    · rw [ha.ready.static x y h]
      simpa using iso.sliceData
    · filter_upwards [hc.continuousAt.eventually hi.eventually] with q hi ht
      have hd := hs.depth_nonneg (hm q ht)
      exact hd.trans (hi.depth_le hs.radius hd)

lemma development [SecondAPI] [SurfaceAPI]
    {g : V 4 → Mat 4 4} (hs : ∀ q, Solution g q)
    (hc : (ofSlice g).GoodOn univ → (ofSlice g).Cauchy univ (range (tx 0))) :
    (ofSlice g).Dev univ (tx 0) ∧ (sliceData g 0).SmoothVac := by
  have hvac : (sliceData g 0).SmoothVac :=
    ⟨contDiff_iff_contDiffAt.mpr fun y => contDiffAt_sliceData
      ((hs _).metric.of_le (by simp)) (hs _).sliced,
     fun y => vacAt_sliceData ((hs _).metric.of_le (by decide)) (hs _).sliced (hs _).ricci⟩
  have ht : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) := contDiff_const.tx contDiff_id
  have hr := regular_of_solution isOpen_univ (fun q _ => hs q)
  refine ⟨{
    toVacuum := ⟨⟨hr, fun q _ => ?_⟩, isConnected_univ⟩
    cauchy := hc hr.toGoodOn
    cd := ?_
    embedding := Function.LeftInverse.isEmbedding (sp_tx _) continuous_sp ht.continuous
    spacelike := ?_
  }, hvac⟩
  · rw [Mfd.ricci_flat]; exact (hs q).ricci
  · exact cdOn_flat_iff.mpr ht.contDiffOn
  · have e : (ofSlice g).data (tx 0) = sliceData g 0 :=
      funext fun _ => (sliceData_eq_induced (hs _).sliced).symm
    rw [e]; exact fun y => (hvac.vac y).toValidAt.1

/-! ## Changes of slicing -/

open Gauge

lemma solution_congr {g g'} (hg : Solution g p) (e : g' =ᶠ[𝓝 p] g) : Solution g' p :=
  ⟨hg.metric.congr e, e.eq_of_nhds.symm ▸ hg.sliced, (ricci_congr e).trans hg.ricci⟩

lemma solution_pull [CurvatureAPI] {g} {f : V 4 → V 4}
    (hg : Solution g (f p)) (hf : ContDiffAt ℝ ∞ f p)
    (hd : (jacmat f p).det ≠ 0) (hs : Sliced (pullback f g p)) :
    Solution (pullback f g) p := by
  refine ⟨hg.metric.pullback (hf.of_le (by simp)) hd, hs, ?_⟩
  rw [(hg.metric.of_le (by decide)).ricci_pullback (hf.of_le (by decide)) hd, pullback,
    hg.ricci, zero_pull]

/-- Slicing and orientation after a coordinate pullback. -/
def Adapted (g A : Mat 4 4) : Prop :=
  Sliced (pull g A) ∧ (Cone.ofSlice g).pull A = Cone.ofSlice (pull g A)

lemma Adapted.scale {g A} (h : Adapted g A) {r : ℝ} (hr : 0 < r) : Adapted (r • g) A := by
  rw [Adapted, smul_pull, Cone.ofSlice_smul hr, Cone.ofSlice_smul hr, Cone.pull_scale,
    h.2]
  exact ⟨h.1.smul hr, rfl⟩

lemma Adapted.openChart {g A} (h : Adapted g A) {F} (hf : OpenChart F) (p) :
    Adapted g (A * jacmat F p) := by
  obtain ⟨τ, e, hd⟩ := hf.time
  have ht v : (jacmat F p *ᵥ v) 0 = v 0 * deriv τ (p 0) := by
    rw [jacmat_mulVec]
    calc
      _ = fderiv ℝ (fun p => F p 0) p v := by
        rw [fderiv_apply (hf.smooth.differentiable (by simp) p)]; rfl
      _ = _ := ?_
    rw [show (fun p => F p 0) = τ ∘ (fun p => p 0) from funext e,
      ((differentiableAt_of_deriv_ne_zero (hd (p 0)).ne').hasDerivAt.hasFDerivAt.comp p
        (t_cd.differentiable (by simp) p).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, t_fd]
    rfl
  rw [Adapted, pull_mul, Cone.pull_mul, h.2]
  exact ⟨h.1.pull_of_zero (hf.det p) (fun v hv => by rw [ht, hv, zero_mul]),
    (Cone.ofSlice_pull _ (fun v => by rw [ht, mul_pos_iff_of_pos_right (hd _)])).symm⟩

lemma out_temporal [PathTheory] {g : V 4 → Mat 4 4} (hs : ∀ q, Sliced (g q)) (b) :
    (out b (ofSlice g)).TemporalOn (time b) univ := by
  have ht : (ofSlice g).TemporalOn (fun q => q 0) univ := fun q _ => temporal (hs q)
  cases b
  · rw [show time false = -(fun q => q 0) by ext; simp [time, orient, sign]]
    exact ht.reverse
  · rw [time_true]
    exact ht

lemma out_pair {g : V 4 → Mat 4 4} (hs : Sliced (g p)) {b v}
    (hv : (out b (ofSlice g)).causal p v) : bil (g p) v v ≤ 0 ∧ 0 ≤ orient b v 0 := by
  cases b
  · simpa [orient, sign, bil_neg_neg] using
      hs.causal_iff.mp (((ofSlice g).reverse_causal p v).mp hv)
  · rw [orient_true]; exact hs.causal_iff.mp hv

/-! ## Weaving in the cylinder gauge -/

structure Reel (a : Car X) (r : Raw X) (L I : Charts X) (F : V 4 → V 4) : Prop where
  prep : Prepared a r
  roll : Roll a L I F

namespace Reel

variable {L I : Charts X} {F : V 4 → V 4} (h : Reel a r L I F) {b : Bool}

-- Bundle parameters for field notation here.
-- On the half-space.

def psi (_ : Reel a r L I F) (b : Bool) (x : X) := I b x ∘ F

def shift (b : Bool) (x : X) := pullback (h.psi b x) (a.cap b x).c.physical

-- Now signed coordinates.

def phi (b : Bool) (x : X) := h.psi b x ∘ orient b

def signed (b : Bool) (x : X) := pullback (orient b) (h.shift b x)

-- Glue by sides to give the full physical metric.

def g (x : X) (q : V 4) := h.signed (side q) x q

def thread : Thread X := ⟨h.g, h.psi⟩

lemma smooth (b x) (hp : 0 ≤ p 0) : Through (h.psi b) x p :=
  (Through.const (.of_forall fun _ => h.roll.chart.smooth.contDiffAt)).andThen
    (h.roll.smooth b x _ (h.roll.chart.half.mpr hp))

lemma da (b x) (hp : 0 ≤ p 0) : DifferentiableAt ℝ (h.psi b x) p :=
  (h.smooth b x hp).cd.differentiableAt (by simp)

lemma jac (b x) (hp : 0 ≤ p 0) :
    jacmat (h.psi b x) p = jacmat (I b x) (F p) * jacmat F p :=
  jacmat_comp ((h.roll.smooth b x _ (h.roll.chart.half.mpr hp)).cd.differentiableAt (by simp))
    (h.roll.chart.smooth.differentiable (by simp) p)

lemma det (b x) (hp : 0 ≤ p 0) : (jacmat (h.psi b x) p).det ≠ 0 := by
  rw [h.jac b x hp, Matrix.det_mul]
  exact mul_ne_zero (h.roll.det b x _ (h.roll.chart.half.mpr hp)) (h.roll.chart.det p)

lemma right (b x) (hp : 0 ≤ p 0) : L b x (h.psi b x p) = F p :=
  h.roll.right_eq b x (h.roll.chart.half.mpr hp)

lemma mem (b x) (hp : 0 ≤ p 0) : h.psi b x p ∈ (a.cap b x).bulk a.R := by
  have hF := h.roll.chart.half.mpr hp
  have ha := h.roll.area b x hF
  have ho := h.roll.chart.mem p
  rw [openD, mem_ofPred, abs_of_nonneg hF.1] at ho
  exact ⟨ha, ((h.prep.sound b x).Ω_nonneg ha).lt_of_ne'
    ((h.roll.fits b x hF).2.not.mp ho.ne)⟩

lemma ne (b x) (hp : 0 ≤ p 0) (hn : p ≠ 0) : h.psi b x p ≠ 0 :=
  h.roll.not_zero b x (h.roll.chart.half.mpr hp) (h.roll.chart.eq_zero_iff.not.mpr hn)

/-- Physical-cylinder coordinates identify *the closed physical half*,
right through the seam. -/
lemma bij (b x) : BijOn (h.psi b x) {p | 0 ≤ p 0} ((a.cap b x).bulk a.R) := by
  refine ⟨fun _ => h.mem b x, ?_, ?_⟩
  · intro p hp q hq e
    apply h.roll.chart.bij.injOn trivial trivial
    rw [← h.right b x hp, ← h.right b x hq, e]
  · intro p hp
    have hf := h.roll.full b x p hp.1
    have ho : L b x p ∈ openD := by
      rw [openD, mem_ofPred, abs_of_nonneg hf.1.1]
      exact hf.1.2.1.lt_of_ne (hf.2.not.mpr hp.2.ne')
    obtain ⟨q, _, e⟩ := h.roll.chart.bij.surjOn ho
    refine ⟨q, h.roll.chart.half.mp (e.symm ▸ hf.1), ?_⟩
    rw [psi, Function.comp_apply, e, h.roll.left_eq b x hp.1]

lemma seam (b x y) : h.psi b x (tx 0 y) = base a.R y := by
  rw [psi, Function.comp_apply, ← h.roll.seam b x y]
  exact h.roll.left_eq b x ((h.prep.sound b x).base_mem y).1

lemma adapted_cap (b) (hp : 0 ≤ p 0) (hn : p ≠ 0 ∨ x ∈ r.regular) :
    Adapted ((a.cap b x).c.g (h.psi b x p)) (jacmat (h.psi b x) p) := by
  have hm := h.mem b x hp
  have hv := h.prep.vacuum hm.1 (hn.imp_left (h.ne b x hp))
  rw [h.jac b x hp]
  exact Adapted.openChart (h.roll.sliced b x (h.roll.chart.half.mpr hp)
    hv.self_of_nhds.sliced.self_of_nhds) h.roll.chart p

lemma adapted (b) (hp : 0 ≤ p 0) (hn : p ≠ 0 ∨ x ∈ r.regular) :
    Adapted ((a.cap b x).c.physical (h.psi b x p)) (jacmat (h.psi b x) p) :=
  (h.adapted_cap b hp hn).scale (pow_pos (inv_pos.mpr (h.mem b x hp).2) 2)

lemma shift_solution [CurvatureAPI] (b) (hp : 0 ≤ p 0) (hn : p ≠ 0 ∨ x ∈ r.regular) :
    Solution (h.shift b x) p :=
  solution_pull (h.prep.solution (h.mem b x hp) (hn.imp_left (h.ne b x hp))).self_of_nhds
    (h.smooth b x hp).cd (h.det b x hp) (h.adapted b hp hn).1

/-! ### Matching signed germs -/

lemma signed_true (x) : h.signed true x = h.shift true x := by
  rw [signed, orient_true, pullback_id]

lemma signed_pull (x) (hp : 0 ≤ orient b p 0) :
    h.signed b x =ᶠ[𝓝 p] pullback (h.phi b x) (a.cap b x).c.physical := by
  filter_upwards [(orient_da b p).continuousAt.eventually (h.smooth b x hp).slice]
    with q hψ
  exact (pullback_comp (hψ.differentiableAt (by simp)) (orient_da b q) _).symm

/-- Away from the core, agreement through some neighborhood, via Sync.
No uniformity needed. -/
lemma match_seam (x) {y} (hy : y ≠ 0) :
    h.signed true x =ᶠ[𝓝 (tx 0 y)] h.signed false x := by
  obtain ⟨f, cf, ef, hf⟩ := h.roll.sketch.flip x y hy
  have ht : 0 ≤ tx 0 y 0 := le_rfl
  have hψ := h.smooth true x ht
  have ct := hψ.cd.continuousAt.tendsto
  rw [h.seam] at ct
  have cft := cf.tendsto.comp ct
  rw [ef] at cft
  -- The maps differ precisely by the isometry: compose
  -- L₋ ∘ f = orient ∘ L₊
  -- on the right by ψ₊ (giving orient ∘ F on RHS), on the left by I₋.
  have e : h.phi false x =ᶠ[𝓝 (tx 0 y)] f ∘ h.psi true x := by
    filter_upwards [ct.eventually hf,
      (tendsto_const_nhds.prodMk_nhds h.roll.chart.smooth.continuous.continuousAt).eventually
        (h.roll.right true x _ (h.roll.chart.half.mpr ht)),
      (tendsto_const_nhds.prodMk_nhds cft).eventually
        (h.roll.left false x _ ((h.prep.sound false x).base_mem y).1)]
      with q hf er el
    change L true x (h.psi true x q) = F q at er
    rw [phi, Function.comp_apply, psi, Function.comp_apply, h.roll.chart.orient, ← er, ← hf.2.2]
    exact el
  rw [h.signed_true]
  refine EventuallyEq.trans ?_ (h.signed_pull x (by rw [orient_tx0]; exact ht)).symm
  refine EventuallyEq.trans ?_ (pullback_congr e _).symm
  filter_upwards [ct.eventually hf, hψ.slice] with q hf hψ
  rw [pullback_comp hf.1 (hψ.differentiableAt (by simp))]
  exact pull_eq hf.2.1

variable [CompactSpace X]

lemma core (b) : ∀ᶠ p in 𝓝 0, ∀ x, h.psi b x p = stamp a.m true p := by
  have he : ∀ᶠ p in 𝓝 (0 : V 4), ∀ x ∈ univ, I b x (L b x p) = p :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (continuous_swap.continuousAt (x := ((0 : V 4), x))).eventually
        (h.roll.left b x _ (zero_bulk (h.prep.sound b x)).1)
  have ht : Tendsto (stamp a.m true) (𝓝 0) (𝓝 0) := by
    simpa [stamp_origin] using (stamp_da a.m true 0).continuousAt.tendsto
  filter_upwards [ht.eventually he, ht.eventually (h.roll.sketch.core b), h.roll.chart.near]
    with p he e eF x
  specialize he x trivial
  rw [e, inv_stamp h.prep.ready.mass] at he
  rwa [psi, Function.comp_apply, eF]

/-- Uniform agreement near the origin, including the irregular case
punctured. -/
lemma near (b) : ∀ᶠ p in 𝓝 0, ∀ x, p ≠ 0 ∨ x ∈ r.regular →
    h.signed b x p = r.g x (a.m • p) := by
  have ht : Tendsto (orient b) (𝓝 0) (𝓝 0) := by
    simpa [orient_origin] using (orient_da b 0).continuousAt.tendsto
  have e : stamp a.m true ∘ orient b = stamp a.m b := by ext; simp [stamp, orient, sign]
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (h.core b)), h.prep.zoom b]
    with p he ez x hn
  have he' : h.psi b x =ᶠ[𝓝 (orient b p)] stamp a.m true := he.mono fun _ h => h x
  rw [← ez x hn, ← e, pullback_comp (stamp_da ..) (orient_da ..)]
  exact pull_eq (pullback_congr he' _).eq_of_nhds

lemma germ (hp : 0 ≤ orient b p 0) (hn : p ≠ 0 ∨ x ∈ r.regular) :
    h.g x =ᶠ[𝓝 p] h.signed b x := by
  refine side_germ (g := fun b => h.signed b x) (fun ht => ?_) hp
  have e : p = tx 0 (sp p) := by rw [← ht, tx_sp]
  rcases eq_or_ne (sp p) 0 with hy | hy
  · rw [hy, tx_zero_zero] at e
    have hx := hn.resolve_left (not_not.mpr e)
    rw [e]
    filter_upwards [h.near true, h.near false] with q ht hf
    rw [ht x (.inr hx), hf x (.inr hx)]
  · rw [e]; exact h.match_seam x hy

lemma wing (b) (hp : 0 ≤ p 0) (hn : p ≠ 0 ∨ x ∈ r.regular) :
    pullback (orient b) (h.g x) =ᶠ[𝓝 p] h.shift b x := by
  have hp' : 0 ≤ orient b (orient b p) 0 := by rwa [orient_twice]
  have e := h.germ hp' (hn.imp_left (orient_eq_iff b).not.mpr)
  simpa only [signed, orient_pull_twice] using pull_germ (orient_da b p).continuousAt e

-- Agreement at seam germs is enough, even with no uniform widths!

lemma through (hn : p ≠ 0) : Through h.g x p := by
  apply stitch (g := h.signed)
  · intro b hp
    have hne := h.ne b x hp ((orient_eq_iff b).not.mpr hn)
    exact (Through.const (.of_forall fun _ => (orient_cd b).contDiffAt)).pull
      ((h.smooth b x hp).pull (h.prep.physical (h.mem b x hp) hne))
  · filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hn)] with
      _ hn b hp using h.germ hp (.inl hn)

lemma shows (b x) : (a.cap b x).Shows a.R (pullback (orient b) (h.g x)) (h.psi b x) where
  bijOn := h.bij b x
  base := h.seam b x
  smooth p hp := by
    have hc := h.smooth b x hp
    exact hc.slice.and ((hc.cd.jacmat (r := ∞) (by simp)).continuousAt.matrix_det.eventually
      (eventually_ne_nhds (h.det b x hp)))
  pull _ hp hn := h.wing b hp (.inl hn)
  cone p hp hn := by
    rw [(h.wing b hp (.inl hn)).eq_of_nhds]
    exact (h.adapted b hp (.inl hn)).2

lemma solution [CurvatureAPI] (hn : p ≠ 0 ∨ x ∈ r.regular) : Solution (h.g x) p := by
  have hp := side_ok p
  have hs := h.shift_solution (side p) hp (hn.imp_left (orient_eq_iff _).not.mpr)
  exact solution_congr (solution_pull hs (orient_cd _).contDiffAt (orient_det _ _)
    (orient_sliced _ hs.sliced)) (h.germ hp hn)

/-! ### Regular ends -/

section
omit [CompactSpace X]
include h

lemma clear (b) (hx : x ∈ r.regular) : ClearCap (a.cap b x) a.R :=
  ⟨h.prep.sound b x, h.prep.ready.backup b x,
    fun hp => (h.prep.vacuum hp (.inr hx)).self_of_nhds⟩

lemma clock (b) (hx : x ∈ r.regular) :
    (ofSlice (a.cap b x).c.g).TemporalOn (fun p => L b x p 0) ((a.cap b x).area a.R) := by
  intro p hp
  have hc := (h.roll.sketch.smooth b x p hp).cd
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
    ((t_cd.contDiffAt.comp p hc).of_le (by simp)), fun v hv hn => ?_⟩
  rw [jac_mulVec, fderiv_apply (hc.differentiableAt (by simp))]
  exact h.roll.sketch.temporal b x p hp ((h.clear b hx).sliced hp) v hv hn

lemma positive (x) (hp : 0 < orient b p 0) : 0 < L b x (h.phi b x p) 0 := by
  have hp' : ¬ 0 ≤ orient false (orient b p) 0 := by
    rw [orient, tx_zero]; simpa [sign] using hp
  rw [← h.roll.chart.nonneg, h.roll.chart.orient, orient, tx_zero] at hp'
  rw [phi, Function.comp_apply, h.right b x hp.le]
  simpa [sign] using hp'

-- Inverse continuity for the physical parametrization.

lemma lift {u : ℝ → V 4} {l} (hu : ∀ᶠ t in l, 0 ≤ orient b (u t) 0)
    (hp : p ∈ (a.cap b x).bulk a.R) (ht : Tendsto (h.phi b x ∘ u) l (𝓝 p)) :
    ∃ q, Tendsto u l (𝓝 q) := by
  obtain ⟨q, hq, rfl⟩ := (h.bij b x).surjOn hp
  have ht' := (h.roll.sketch.smooth b x _ hp.1).cd.continuousAt.tendsto.comp ht
  rw [h.right b x hq] at ht'
  have hi : Function.Injective F := fun _ _ => h.roll.chart.bij.injOn trivial trivial
  have ht'' : Tendsto (orient b ∘ u) l (𝓝 q) := by
    rw [← comap_map (f := 𝓝 q) hi, h.roll.chart.map, tendsto_comap_iff]
    exact ht'.congr' (hu.mono fun _ ht => h.right b x ht)
  exact ⟨orient b q, ((orient_da b q).continuousAt.tendsto.comp ht'').congr'
    (.of_forall fun _ => orient_twice _ _)⟩

end

variable [CurvatureAPI]

lemma cone (hx : x ∈ r.regular) (hp : 0 ≤ orient b p 0) {v}
    (hv : (out b (ofSlice (h.g x))).causal p v) :
    (ofSlice (a.cap b x).c.g).causal (h.phi b x p) (fderiv ℝ (h.phi b x) p v) := by
  have hv' := out_pair (h.solution (.inr hx)).sliced hv
  rw [(h.germ hp (.inr hx)).eq_of_nhds, signed, pullback, bil_pull, jacmat_mulVec,
    orient_fderiv] at hv'
  have ha := h.adapted b hp (.inr hx)
  have hc := ha.1.causal_iff.mpr hv'
  rw [← ha.2, Cone.pull_causal _ (h.det b x hp), jacmat_mulVec] at hc
  have hr := pow_pos (inv_pos.mpr (h.mem b x hp).2) 2
  rw [Cartan.Cap.physical, Cone.ofSlice_smul hr, Cone.scale_causal _ hr] at hc
  rw [phi, fderiv_comp p (h.da b x hp) (orient_da b p), ContinuousLinearMap.comp_apply,
    orient_fderiv]
  exact hc

lemma ends [PathTheory] (hx : x ∈ r.regular) (b) :
    End (a.cap b x) a.R b (ofSlice (h.g x)) (h.phi b x) where
  cap := h.clear b hx
  temporal := out_temporal (fun _ => (h.solution (.inr hx)).sliced) b
  map _ hp := h.mem b x hp
  cd p hp := (h.smooth b x hp).cd.comp p (orient_cd b).contDiffAt
  cone _ hp _ := h.cone hx hp
  lift hu _ := h.lift hu
  clock := ⟨_, h.clock b hx, fun _ => h.positive x, fun ε hε => by
    obtain ⟨M, hM⟩ := h.roll.sketch.small ε hε
    exact ⟨M, fun _ hp hr => (hM b x _ hp hr).1⟩⟩

/-! ### Assembling -/

variable [Static.API] [Quiet.EdgeAPI]

lemma arrives [PathTheory] [LimitAPI] (b) (hx : x ∈ r.regular) :
    (a.cap b x).Arrives a.R b (h.g x) (h.psi b x) where
  vacuum := h.prep.vacuum (zero_bulk (h.prep.sound b x)).1 (.inr hx)
  pull := h.wing b le_rfl (.inr hx)
  endpt _ hu := reaches (h.ends hx) hu b

variable [SecondAPI] [SurfaceAPI]

lemma data {y} (hy : y ≠ 0 ∨ x ∈ r.regular) :
    sliceData (h.g x) 0 y = a.data x y ∧
      (ofSlice (h.g x)).data (tx 0) y = a.data x y := by
  have hn : tx 0 y ≠ 0 ∨ x ∈ r.regular :=
    hy.imp_left fun h e => h (by simpa using congrArg sp e)
  have hp : 0 ≤ tx 0 y 0 := le_rfl
  have e := h.wing true hp hn
  rw [orient_true, pullback_id] at e
  have eq := (sliceData_eq_induced (h.solution hn).sliced).symm
  refine (fun h => ⟨h, eq.trans h⟩) ((sliceData_congr e).trans ?_)
  exact seam_data h.prep hy (h.smooth true x hp).slice (h.det true x hp)
    (funext (h.seam true x)) fun _ hp => (h.mem true x hp).1

variable [PathTheory] [LimitAPI]

lemma dev (hx : x ∈ r.regular) : (ofSlice (h.g x)).Dev univ (tx 0) ∧ (a.data x).SmoothVac := by
  rw [show a.data x = sliceData (h.g x) 0 from funext fun _ => (h.data (.inr hx)).1.symm]
  exact development (fun _ => h.solution (.inr hx)) (cauchy (h.ends hx))

lemma ready : h.thread.Ready a r where
  shows := h.shows
  psiThrough b x _ := h.smooth b x
  arrives b _ := h.arrives b
  sliced _ _ hn := (h.solution hn).sliced
  smooth _ _ hn := (h.solution hn).metric.contDiffAt
  ricci _ _ hn := (h.solution hn).ricci
  tends _ _ hn := (h.through hn).tends
  near := (eventually_all.mpr h.near).mono fun p e => e (side p)
  data _ _ hy := (h.data hy).2
  dev _ hx := (h.dev hx).1
  vac _ hx := (h.dev hx).2

end Reel

public theorem makeWeaveAPI [CurvatureAPI] [Static.API] [Quiet.EdgeAPI]
    [SecondAPI] [SurfaceAPI] [PathTheory] [LimitAPI] : WeaveAPI where
  build _ ha hu := ⟨_, (Reel.mk ha hu).ready, fun _ _ => rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Cabinet.Weave.makeWeaveAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Weave
