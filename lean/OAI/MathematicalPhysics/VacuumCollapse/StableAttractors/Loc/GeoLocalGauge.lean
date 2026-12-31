module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCrossDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Footprint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.LinearPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Support
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Harmonic gauges and footprint uniqueness

Preparations for `Local`.

* Exact footprint tool: `nets`.
* Solve for harmonic coordinates: `solve_moving`, `solve_along`.
* Put the metric in harmonic gauge: `moving`, `along` (see the
  section "Change to harmonic coordinates").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology
open Extensions

/-!
## Some neighborhood arguments for moving slices
-/

section

/-- Patching germs given along any set (here indexed by an arbitrary type).
At each center the local representative must agree as germ with each nearby
one. Then all prescribed germs are realized by one function. -/
lemma patch_germs {α β ι : Type} [TopologicalSpace α]
    [SecondCountableTopology α] [RegularSpace α] [Nonempty β]
    (p : ι → α) (f : ι → α → β)
    (h : ∀ i, ∀ᶠ x in 𝓝 (p i), ∀ j, p j = x → f i =ᶠ[𝓝 x] f j) :
    ∃ g, ∀ i, g =ᶠ[𝓝 (p i)] f i := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨Classical.ofNonempty, isEmptyElim⟩
  choose K nh closed good using fun i => exists_mem_nhds_isClosed_subset (h i)
  obtain ⟨T, ct, eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun i => interior (K i)) (fun _ => isOpen_interior)
  have cover i : ∃ j ∈ T, K j ∈ 𝓝 (p i) := by
    have hm : p i ∈ ⋃ j ∈ T, interior (K j) := by
      rw [eq]
      exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (nh i)⟩
    simpa only [mem_iUnion, mem_interior_iff_mem_nhds, exists_prop] using hm
  have ne : T.Nonempty := (cover Classical.ofNonempty).imp fun _ => And.left
  obtain ⟨j, hj⟩ := ct.exists_surjective ne
  -- Patch greedily, first closed-set membership wins.
  let g (x : α) :=
    if h : ∃ n, x ∈ K (j n) then f (j (Nat.find h)) x else Classical.ofNonempty
  refine ⟨g, fun i => ?_⟩
  obtain ⟨k, hk, hk'⟩ := cover i
  obtain ⟨n, hn⟩ := hj ⟨k, hk⟩
  have mem : K (j n) ∈ 𝓝 (p i) := hn.symm ▸ hk'
  have e : ∀ᶠ x in 𝓝 (p i), ∀ m ∈ Iic n, x ∈ K (j m) → f (j m) x = f i x := by
    rw [eventually_all_finite (finite_Iic n)]
    intro m _
    by_cases h : p i ∈ K (j m)
    · exact (good _ h i rfl).mono fun _ h _ => h
    · exact ((closed _).isOpen_compl.eventually_mem h).mono fun _ h hx => (h hx).elim
  filter_upwards [mem, e] with x hx he
  have h : ∃ m, x ∈ K (j m) := ⟨n, hx⟩
  dsimp [g]
  rw [dite_eq_left h]
  exact he _ (Nat.find_min' h hx) (Nat.find_spec h)

/-- Preservation of the two sides in varying C¹ coordinates. -/
theorem sides {f : ℝ → X 4 → X 4} {p : X 4} {s : ℝ → ℝ}
    (hs0 : Tendsto s (𝓝 (p 0)) (𝓝 (p 0)))
    (h : ∀ᶠ z in 𝓝 (p 0, p),
      DifferentiableAt ℝ (f z.1) z.2 ∧ 0 < pd 0 (f z.1) z.2 0 ∧
        (z.2 0 = s z.1 → f z.1 z.2 0 = s z.1)) :
    ∀ᶠ z in 𝓝 (p 0, p),
      (s z.1 ≤ f z.1 z.2 0 ↔ s z.1 ≤ z.2 0) ∧ (f z.1 z.2 0 ≤ s z.1 ↔ z.2 0 ≤ s z.1) := by
  have ht : Tendsto (fun w : (ℝ × X 4) × ℝ => (w.1.1, X.cons w.2 w.1.2.tail))
      (𝓝 ((p 0, p), p 0)) (𝓝 (p 0, p)) := by
    have c : Continuous (fun w : (ℝ × X 4) × ℝ => (w.1.1, X.cons w.2 w.1.2.tail)) :=
      continuous_fst.fst.prodMk (continuous_snd.xcons continuous_fst.snd.xtail)
    simpa only [X.cons_tail] using c.tendsto ((p 0, p), p 0)
  have H := ht.eventually h
  rw [nhds_prod_eq] at H
  obtain ⟨S, hS, T, hT, hs⟩ := mem_prod_iff.mp H
  obtain ⟨a, b, hp, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  have hi := isOpen_Ioo.mem_nhds hp
  filter_upwards [hS, (hs0.comp (continuous_fst.continuousAt (x := (p 0, p)))) hi,
    ((continuous_apply 0).comp continuous_snd).continuousAt hi]
    with z hz (h1 : s z.1 ∈ Ioo a b) (h2 : z.2 0 ∈ Ioo a b)
  let F (t : ℝ) := f z.1 (X.cons t z.2.tail) 0
  have der (t) (ht : t ∈ Ioo a b) :
      HasDerivAt F (pd 0 (f z.1) (X.cons t z.2.tail) 0) t :=
    hasDerivAt_pi.mp (hs (a := (z, t)) ⟨hz, sub ht⟩).1.along_time 0
  have mono : StrictMonoOn F (Ioo a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo a b)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hs (a := (z, t)) ⟨hz, sub (interior_subset ht)⟩).2.1)
  have e : F (s z.1) = s z.1 := (hs (a := (z, s z.1)) ⟨hz, sub h1⟩).2.2 (by simp)
  have e' : F (z.2 0) = f z.1 z.2 0 := by simp [F]
  simpa only [e, e'] using And.intro (mono.le_iff_le h1 h2) (mono.le_iff_le h2 h1)

end

/-!
## Exact causal footprints in a small spacetime box
-/

section

open Wave Wave.Energy

abbrev cut (S : Set (X 4)) (a : ℝ) := S ∩ slab (Ici a)

/-- A net catches an exact footprint for the specified endpoint, in any
(open) neighborhood of its past, down to the indicated slice. -/
structure Net (S : Set (X 4)) (g : Field4) (a : ℝ) (x : X 4) : Prop where
  open_set : IsOpen S
  reg : (ST.coord S g).Regular 1
  mem : x ∈ S
  time : a ≤ x 0
  catches (P : X 4 → Prop)
    (near : ∀ y, (ST.coord S g).LeIn (cut S a) y x → ∀ᶠ z in 𝓝 y, a ≤ z 0 → P z) :
    ∃ b K U, x 0 < b ∧ Footprint S g a b K U (wpOf ∘ g) ∧
      NoExit S g K U x ∧ ∀ z ∈ U, P z

variable {S : Set (X 4)} {g : Field4} {a : ℝ} {x : X 4}

theorem Net.zero (h : Net S g a x)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : X 4 → E}
    (P : X 4 → Prop)
    (near : ∀ y, (ST.coord S g).LeIn (cut S a) y x → ∀ᶠ z in 𝓝 y, a ≤ z 0 → P z)
    (quiet : Quiet (wpOf ∘ g) u v {z | P z})
    (floor : ∀ z, P z → z 0 = a → u z = 0 ∧ v z = 0) :
    ∀ᶠ z in 𝓝 x, a ≤ z 0 → u z = 0 := by
  obtain ⟨b, K, U, hxb, hp, hn, hu⟩ := h.catches P near
  have ev := hp.zero (quiet.mono fun z => hu z) (fun z hz => floor z (hu z hz)) hn
  filter_upwards [eventually_nhdsWithin_iff.mp ev,
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hxb)] with z hz hzb hza
  exact congrFun (hz ⟨hza, hzb.le⟩) none

lemma regular_coord {k : ℕ∞} (hs : IsOpen S) (hg : ∀ x ∈ S, TemporalAt k g x) :
    (ST.coord S g).Regular k :=
  ST.regular_coord_temporal (thick_of_isOpen hs) hg

private lemma net_of_bound (hs : IsOpen S)
    (ht : ∀ x ∈ S, TemporalAt 1 g x)
    {M : ℝ} (hm : 0 < M)
    (bd : ∀ x ∈ S, ∀ v, Future (g x) dtCov v → ‖v‖ ≤ M * v 0)
    (hx : a ≤ x 0)
    {r : ℝ} (hr : M * (x 0 - a) < r)
    (hball : Metric.closedBall x r ⊆ S) :
    Net S g a x := by
  have hR := regular_coord hs ht
  have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg hm.le (sub_nonneg.mpr hx)) hr
  have hxb := Metric.mem_closedBall_self (x := x) hr0.le
  refine ⟨hs, hR, hball hxb, hx, ?_⟩
  intro P near
  obtain ⟨b, hb⟩ := exists_gt (x 0)
  let D := slab (Icc a b)
  let K := Metric.closedBall x r ∩ D
  let V := Metric.ball x r ∩ interior {z | a ≤ z 0 → P z}
  let U := V ∩ D
  have hsK : K ⊆ S := fun _ hz => hball hz.1
  have hKU : U ⊆ K := fun _ hz => ⟨Metric.ball_subset_closedBall hz.1.1, hz.2⟩
  have hv : IsOpen V := Metric.isOpen_ball.inter isOpen_interior
  have hc : IsClosed D := isClosed_Icc.preimage (continuous_apply 0)
  refine ⟨b, K, U, hb,
    ⟨hR, (isCompact_closedBall ..).inter_right hc, hsK, hKU, inter_subset_right,
      fun _ hz => inter_mem (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hz.1)) self_mem_nhdsWithin,
      fun z hz _ => (ht z (hsK (hKU hz))).temporal.wpOf_future.mp⟩,
    ⟨⟨hxb, hx, hb.le⟩, ?_⟩, fun z hz => interior_subset hz.1.2 hz.2.1⟩
  intro y hy
  refine ⟨⟨?_, mem_interior_iff_mem_nhds.mpr
    (near y (hy.mono fun _ h => ⟨hsK h, h.2.1⟩))⟩, hy.left_mem.2⟩
  let f : X 4 →L[ℝ] ℝ := M • ContinuousLinearMap.proj 0
  have dm := hy.dist_le_coord hR (fun _ _ => contDiffAt_id)
    (fun _ _ => f.contDiff.contDiffAt) fun z hz v hv => by
      rw [fderiv_id, f.fderiv]
      exact bd z (hsK hz) v hv
  change dist y x ≤ M * x 0 - M * y 0 at dm
  rw [← mul_sub] at dm
  exact dm.trans_lt ((mul_le_mul_of_nonneg_left
    (sub_le_sub_left hy.left_mem.2.1 _) hm.le).trans_lt hr)

/-- Local existence of nets, uniformly as the metric and slice vary.
`P` allows arbitrary additional localization. By continuity pick
a fixed ball and cone speed bound M; then take time depth ≪ radius / M,
so no escape sideways. -/
theorem nets {α : Type} [TopologicalSpace α] {b : α} {p : X 4} {g : α → Field4}
    {s : α → ℝ} (cs : Continuous s) (hs : s b = p 0)
    (hc : ContinuousAt (Function.uncurry g) (b, p))
    (P : α → X 4 → Prop)
    (h : ∀ᶠ z in 𝓝 (b, p), TemporalAt 1 (g z.1) z.2 ∧ P z.1 z.2) :
    ∀ᶠ z in 𝓝 (b, p), s z.1 ≤ z.2 0 →
      ∃ S, Net S (g z.1) (s z.1) z.2 ∧ ∀ y ∈ S, P z.1 y := by
  have hc' := h.self_of_nhds.1.temporal.temporalSize_cont.comp
    (f := Function.uncurry g) (x := (b, p)) hc
  obtain ⟨B, hB⟩ := exists_gt (temporalSize (g b p))
  obtain ⟨M, hM, hbd⟩ := temporal_norm_le 3 B
  obtain ⟨u, hu, S, hS, hprop⟩ := mem_nhds_prod_iff.mp (h.and (hc'.eventually (gt_mem_nhds hB)))
  obtain ⟨r, hr, hS'⟩ := Metric.mem_nhds_iff.mp hS
  have c : Continuous fun z : α × X 4 => M * (z.2 0 - s z.1) :=
    continuous_const.mul (((continuous_apply 0).comp continuous_snd).sub (cs.comp continuous_fst))
  have sm : M * (p 0 - s b) < r / 2 := by rw [hs, sub_self, mul_zero]; exact half_pos hr
  filter_upwards [continuous_fst.continuousAt hu,
    continuous_snd.continuousAt (Metric.ball_mem_nhds p (half_pos hr)),
    c.continuousAt.eventually (gt_mem_nhds sm)] with ⟨a, x⟩ ha hx sm hx0
  replace hprop (y) (hy : y ∈ Metric.ball p r) := hprop (a := (a, y)) ⟨ha, hS' hy⟩
  change dist x p < r/2 at hx
  refine ⟨_, net_of_bound Metric.isOpen_ball (fun y hy => (hprop y hy).1.1) hM
    (fun y hy => hbd _ (hprop y hy).1.1.temporal (hprop y hy).2.le)
    hx0 sm (Metric.closedBall_subset_ball' ?_), fun y hy => (hprop y hy).1.2⟩
  exact (add_lt_add_right hx _).trans_eq (add_halves _)

theorem Net.map (h : Net S g a x)
    {T : Set (X 4)} {g' : Field4} (ht : (ST.coord T g').Regular 1)
    (f : X 4 → X 4)
    (hf : ∀ z ∈ S, f z ∈ T ∧ CAt 1 f z ∧ Iso g g' f z)
    {y : X 4} (hy : (ST.coord S g).LeIn (cut S a) y x) :
    (ST.coord T g').Le (f y) (f x) := by
  apply hy.map_le h.reg ht
  intro z hz
  obtain ⟨hz', hr, hi⟩ := hf z hz.1
  have e : (ST.coord S g).diff (ST.coord T g').toAtlas f z = jac f z :=
    (Atlas.diff_euclid hz.1 hz').trans (eJac_of_cAt (thick_of_isOpen h.open_set) hz.1 hr)
  refine ⟨?_, e.symm ▸ hi.det, ?_⟩
  · refine (Atlas.mapAt_to_euclid h.reg.good hz.1).mpr
      ⟨?_, (Atlas.funcAt_euclid hz.1).mpr (.of_cAt hr (by decide))⟩
    exact mem_of_superset self_mem_nhdsWithin fun w hw => (hf w hw).1
  · intro v hv
    rw [e]
    exact (hi.future v).mpr hv

end

/-!
## Scalar wave operator and canonical harmonic coordinates
-/

section

open Wave Wave.Energy

variable {k : ℕ∞} {g g' : Field4} {x : X 4} {t : ℝ} {Y Y' : X 4 → X 4}

lemma wp_good {g : Mat 4} (hg : Temporal g) : (wpOf g).Good :=
  hg.wpOf_good

private lemma wp_reg (hg : TemporalAt k g x) :
    CAt k (wpOf ∘ g) x ∧ (wpOf (g x)).Good :=
  ⟨(hg.temporal.cAt_wpOf.lower le_top).comp x hg.metricAt.reg, hg.temporal.wpOf_good⟩

lemma scalar_reg (hg : TemporalAt (k+1) g x) : CAt k (scalar g) x := by
  have c := hg.metricAt.reg.lower (l := k) le_self_add
  refine (wp_reg (hg.of_le le_self_add)).1.prodMk ?_
  simp only [CAt.pi_iff]
  rintro (_|i) a b
  · exact .const _
  dsimp only
  by_cases e : a = b
  · simp only [ite_eq_left e]
    have i00 := CAt.pi_iff.mp (CAt.pi_iff.mp (c.matInv hg.metricAt.det) 0) 0
    exact (i00.inv hg.temporal.inv_zero_neg.ne).mul
      (c.trace hg.metricAt.det (CAt.pi_iff.mp (christ_reg hg.metricAt.reg hg.metricAt.det) i))
  · simp only [ite_eq_right e]
    exact .const _

lemma launch_reg (hg : TemporalAt k g x) : CAt k (launch g) x :=
  ((hg.temporal.lapse_reg.lower le_top).comp x hg.metricAt.reg).xcons
    ((hg.temporal.shift_reg.lower le_top).comp x hg.metricAt.reg)

lemma scalar_congr (h : g =ᶠ[𝓝 x] g') : scalar g x = scalar g' x := by
  simp only [scalar, h.self_of_nhds, christ_congr h]

namespace Solve

variable (h : Solve k g t Y x)
include h

lemma reg20 : CAt 20 Y x := h.reg.lower (h.high.trans le_self_add)
lemma reg2 : CAt 2 Y x := h.reg20.lower (by decide)
lemma reg1 : CAt 1 Y x := h.reg20.lower (by decide)
lemma diff : DifferentiableAt ℝ Y x := h.reg1.differentiableAt (by decide)

lemma temp20 : TemporalAt 20 g x := h.temp.of_le (h.high.trans le_self_add)
lemma temp2 : TemporalAt 2 g x := h.temp20.of_le (by decide)
lemma temp1 : TemporalAt 1 g x := h.temp20.of_le (by decide)
lemma temporal : Temporal (g x) := h.temp.temporal

lemma congr (hy : Y' =ᶠ[𝓝 x] Y) (hg : g' =ᶠ[𝓝 x] g) : Solve k g' t Y' x := by
  refine ⟨h.high, h.temp.congr hg, h.reg.congr_of_eventuallyEq hy, ?_, ?_⟩
  · rw [pds_congr _ hy, scalar_congr hg, Coeff.acc_congr _ hy]; exact h.wave
  · unfold launch
    rw [hy.self_of_nhds, pd_congr 0 hy, hg.self_of_nhds]; exact h.init

lemma sub (h' : Solve k g t Y' x) :
    pds [0, 0] (Y - Y') x = (scalar g x).acc (Y - Y') x := by
  rw [Coeff.acc_sub _ h.reg2 h'.reg2, ← h.wave, ← h'.wave]
  exact pds_sub [0, 0] h.reg2 h'.reg2

lemma floor (h' : Solve k g t Y' x) (hx : x 0 = t) :
    (Y - Y') x = 0 ∧ pd 0 (Y - Y') x = 0 := by
  constructor
  · rw [Pi.sub_apply, (h.init hx).1, (h'.init hx).1, sub_self]
  · refine (pd_sub 0 h.diff h'.diff).trans ?_
    rw [(h.init hx).2, (h'.init hx).2, sub_self]

omit h in
lemma quiet {s : Set (X 4)}
    (h : ∀ x ∈ s, Solve k g t Y x)
    (h' : ∀ x ∈ s, Solve k g t Y' x) :
    Quiet (wpOf ∘ g) (Y - Y') (pd 0 (Y - Y')) s :=
  Quiet.of_linear (A := scalar g)
    ⟨fun x hx => (wp_reg (h x hx).temp1).1, fun x hx => (wp_reg (h x hx).temp1).2⟩
    (fun x hx => (scalar_reg (k := 1) (h x hx).temp2).continuousAt.snd.continuousWithinAt)
    (fun x hx => (h x hx).reg2.sub (h' x hx).reg2)
    (fun x hx => (h x hx).sub (h' x hx))

end Solve

lemma smooth_cons (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (X.cons t : X 3 → X 4) :=
  contDiff_const.xcons contDiff_id

lemma tendsto_cons (hx : x 0 = t) :
    Tendsto (X.cons t) (𝓝 x.tail) (𝓝 x) := by
  subst t
  simpa only [X.cons_tail] using! (smooth_cons (n := 1) (x 0)).continuous.tendsto x.tail

lemma quiet_initial
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : X 4 → E} {p : X 4 → WP}
    {I : Set ℝ} (hi : I.OrdConnected) (hx : x 0 ∈ I)
    (P : X 4 → Prop)
    (near : ∀ᶠ y in 𝓝 x, y 0 ∈ I → P y)
    (quiet : Quiet p u v {y | P y})
    (floor : ∀ y, P y → y 0 = x 0 → u y = 0 ∧ v y = 0) :
    ∀ᶠ y in 𝓝 x, y 0 ∈ I → u y = 0 := by
  have n : {y | P y} ∈ 𝓝[slab I] x := eventually_nhdsWithin_iff.mpr near
  have z := quiet.initial hi hx n <| ((tendsto_cons rfl).eventually near).mono
    fun y hy => floor _ (hy (by rw [X.cons_zero]; exact hx)) (X.cons_zero ..)
  exact (eventually_nhdsWithin_iff.mp z).mono fun _ hy hi => congrFun (hy hi) none

lemma solve_unique (hx : x 0 = t)
    (h : ∀ᶠ z in 𝓝 x, Solve k g t Y z ∧ Solve k g t Y' z) : Y =ᶠ[𝓝 x] Y' := by
  subst t
  have m := quiet_initial ordConnected_univ (mem_univ (x 0))
    (fun z => Solve k g (x 0) Y z ∧ Solve k g (x 0) Y' z)
    (h.mono fun _ hy _ => hy)
    (Solve.quiet (fun _ hy => hy.1) (fun _ hy => hy.2))
    (fun _ hy => hy.1.floor hy.2)
  exact m.mono fun z hz => sub_eq_zero.mp (hz (mem_univ _))

def rank (N : ℕ) : ℕ∞ := ↑(N-15 : ℕ)

/-- Solve for coordinates, uniformly as the slice moves. -/
theorem solve_moving {N : ℕ} (hN : 35 ≤ N) (hg : TemporalAt N g x) :
    ∃ Y : ℝ → X 4 → X 4, Joint 1 Y (x 0) x ∧
      ∀ᶠ z in 𝓝 (x 0, x), Solve (rank N) g z.1 (Y z.1) z.2 := by
  let n := N - 1
  have hn : (n : ℕ∞) + 1 ≤ N := by unfold n; norm_cast; omega
  obtain ⟨D, oD, hD, I, oI, hI, Y, hj, hy⟩ :=
    linear_family n (by unfold n; omega) (scalar_reg (hg.of_le hn))
      (hg.eventually_temporal.mono fun _ h => h.wpOf_good) contDiffAt_id
      (launch_reg (hg.of_le (le_trans le_self_add hn)))
  have hi : 20 ≤ rank N := by unfold rank; norm_cast; omega
  have hr : rank N + 1 ≤ (↑(n-5 : ℕ) : ℕ∞) := by unfold rank n; norm_cast; omega
  have low : rank N + 1 ≤ N := hr.trans (by unfold n; norm_cast; omega)
  have near := (oI.prod oD).eventually_mem (x := (x 0, x)) ⟨hI, hD⟩
  have solve : ∀ᶠ z in 𝓝 (x 0, x), Solve (rank N) g z.1 (Y z.1) z.2 := by
    filter_upwards [near, continuous_snd.continuousAt.eventually (hg.eventually (by simp))]
      with z hz hg
    obtain ⟨reg, wave, init⟩ := hy z.1 hz.1
    exact ⟨hi, hg.of_le low, (reg _ hz.2).lower hr, wave _ hz.2, init _ hz.2⟩
  refine ⟨Y, (joint_succ_iff (k := 0)).mpr
    ⟨joint_zero_iff.mpr ?_, solve.mono fun _ h => h.diff, joint_zero_iff.mpr ?_⟩, solve⟩
  · filter_upwards [near] with z hz
    exact continuousAt_pi.mp (hj.continuousAt ((oI.prod oD).mem_nhds hz)) none
  · filter_upwards [near] with z hz
    refine continuousAt_clm_apply.mpr fun v => ?_
    simp only [Function.uncurry, fderiv_eq_sum]
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul ?_
    have := continuousAt_pi.mp (hj.continuousAt ((oI.prod oD).mem_nhds hz)) (some i)
    revert this
    cases i using Fin.cases <;> exact id

/-- Single coordinates along the slice (patching solution germs). -/
theorem solve_along (g : Field4) (t : ℝ) {N : ℕ} (hN : 35 ≤ N) :
    ∃ Y, ∀ x : X 4, x 0 = t → TemporalAt N g x →
       ∀ᶠ z in 𝓝 x, Solve (rank N) g t Y z := by
  let D := {x : X 4 | x 0 = t ∧ TemporalAt N g x}
  have germs (i : D) : ∃ Y, ∀ᶠ z in 𝓝 (i : X 4), Solve (rank N) g t Y z := by
    obtain ⟨Y, -, h⟩ := solve_moving hN i.2.2
    rw [i.2.1] at h
    exact ⟨Y t, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h⟩
  choose Y hY using germs
  obtain ⟨W, hW⟩ := patch_germs Subtype.val Y (fun i =>
    (eventually_eventually_nhds.mpr (hY i)).mono (by
      rintro _ h j rfl
      exact solve_unique j.2.1 (h.and (hY j))))
  refine ⟨W, fun x hx hg => ?_⟩
  let i : D := ⟨x, hx, hg⟩
  exact ((hY i).and (eventually_eventually_nhds.mpr (hW i))).mono fun _ h =>
    h.1.congr h.2 (EventuallyEq.refl ..)

-- Geometric form of the equation.

private lemma lower_eq (a : Fin 4) :
    (scalar g x).lower (jet Y (pd 0 Y) x) a =
      ((g x).inv 0 0)⁻¹ * ∑ i, (g x).trace (christ g x i) * pd i Y x a := by
  simp [Coeff.lower, Coeff.low, scalar, jet_pd, mul_assoc, Finset.mul_sum]

lemma Solve.box_zero (h : Solve k g t Y x) (a : Fin 4) :
    box g (fun z => Y z a) x = 0 := by
  have we : pd 0 (pd 0 Y) x =
      (wpOf (g x)).acc Y x + (scalar g x).lower (jet Y (pd 0 Y) x) := h.wave
  have e := WP.acc_eq_trace (wpOf (g x)) h.reg2
  rw [we, add_sub_cancel_left, h.temporal.ell_wpOf] at e
  have s := congrFun e a
  rw [lower_eq] at s
  have Hess (i j) : pd i (pd j (fun z => Y z a)) x = pd i (pd j Y) x a :=
    pds_apply [i, j] h.reg2 a
  simp only [box, Mat.trace, hess, Hess, pd_apply _ h.diff, mul_sub,
    Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  refine mul_left_cancel₀ (inv_ne_zero h.temporal.inv_zero_neg.ne) ?_
  refine Eq.trans ?_ (s.symm.trans ?_)
  · simp [mul_assoc, Finset.mul_sum]
  · congr 1
    simp only [Mat.trace, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

private lemma box_proj (a : Fin 4) :
    box g (fun z => z a) x = -(g x).trace (christ g x a) := by
  have e (i : Fin 4) : pd i (fun z : X 4 => z a) = fun _ => if a = i then 1 else 0 := by
    funext z
    refine (pd_apply (x := z) (f := id) i differentiableAt_id a).trans ?_
    refine (congrFun (pd_id (x := z) i) a).trans ?_
    exact Pi.single_apply _ _ _
  simp [box, Mat.trace, hess, e]

lemma Solve.trace_zero (h : Solve k g t Y x)
    (hg' : MetricAt 1 g' (Y x))
    (he : ∀ᶠ z in 𝓝 x, Iso g g' Y z)
    (a : Fin 4) :
    (g' (Y x)).trace (christ g' (Y x) a) = 0 := by
  rw [← neg_eq_zero, ← box_proj, ← h.box_zero a]
  have c : CAt 2 (fun z : X 4 => z a) (Y x) :=
    (contDiff_apply ℝ ℝ a).contDiffAt
  rw [← box_pull hg' c h.reg2 he.self_of_nhds.det]
  exact box_congr (he.mono fun _ h => h.pull) .rfl

end

/-!
## Change to harmonic coordinates

We solve linear wave equations on g with canonical data at t,
producing a change of coordinates Y, with inverse F.
In the new coordinates the metric H is in harmonic gauge,
hence solves the reduced Einstein equations wherever g is Einstein.
The coordinate change preserves each side of the slice and fixes the
slice. Its differential is prescribed so that the new lapse and shift
on the slice are 1 and 0, and the second fundamental form of course
doesn't change.

* `moving`: uniform construction near the base point, as t varies.
* `along`: single choice valid along the slice.

Both use `lift_moving` (inverse function theorem for a family;
define F intrinsically as a nearest preimage to get compatible inverses).
The pointwise algebra of the change is checked with `Link`.
-/

section

open ER

variable {k : ℕ∞} {g : Field4} {t : ℝ} {A : Harm} {p : X 4}

section initial

variable {Y : X 4 → X 4} (h : ∀ᶠ z in 𝓝 p, Solve k g t Y z) (hp : p 0 = t)
include h hp

private lemma initial_mv (v : X 4) :
    (jac Y p).mv v =
      X.cons ((g p).lapse * v 0) (v.tail + v 0 • (g p).shift) := by
  have e : Y ∘ X.cons t =ᶠ[𝓝 p.tail] X.cons t :=
    ((tendsto_cons hp).eventually h).mono fun y hy => (hy.init (X.cons_zero ..)).1
  have eq : X.cons t p.tail = p := hp ▸ X.cons_tail p
  have ej := jac_congr e
  rw [jac_comp (eq.symm ▸ h.self_of_nhds.diff)
      ((smooth_cons t).differentiable (n := 1) (by decide) _), eq] at ej
  have tail := congrArg (fun m => m.mv v.tail) ej
  rw [Mat.mm_mv, jac_cons_mv] at tail
  have time : (jac Y p).mv (axis (X 4) 0) = X.cons (g p).lapse (g p).shift := by
    rw [jac_mv]
    exact (h.self_of_nhds.init hp).2
  have ve : v = X.cons 0 v.tail + v 0 • axis (X 4) 0 := by
    rw [← X.cons_one_zero, ← X.cons_smul, ← X.cons_add, smul_zero, add_zero,
      mul_one, zero_add, X.cons_tail]
  conv_lhs => arg 2; rw [ve]
  rw [Mat.mv_add, tail, Mat.mv_smul, time, ← X.cons_smul, ← X.cons_add,
    zero_add, mul_comm (v 0)]

private lemma initial_pull :
    g p = (Mat.adm 1 0 (g p).slice).pull (jac Y p) := by
  apply Mat.ext_bil
  intro v w
  rw [Mat.pull_bil, Mat.bil_adm, initial_mv h hp v, initial_mv h hp w,
    h.self_of_nhds.temporal.bil]
  simp only [X.cons_zero, X.tail_cons, smul_zero, add_zero]
  ring

private lemma initial_det : (jac Y p).det ≠ 0 := by
  intro e
  apply h.self_of_nhds.temp.metricAt.det
  rw [initial_pull h hp, Mat.det_pull, e, sq, zero_mul, mul_zero]

private lemma initial_normal :
    (jac Y p).mv (g p).normal = axis (X 4) 0 := by
  have ht := h.self_of_nhds.temporal
  rw [← X.cons_one_zero, initial_mv h hp, ht.normal_tail, ht.normal_zero,
    mul_inv_cancel₀ ht.lapse_pos.ne', neg_smul, neg_add_cancel]

private lemma initial_time :
    IsTime (g p) dtCov ((jac Y p).tp.mv dtCov) := by
  have ht := h.self_of_nhds.temporal
  apply ht.isTime_iff.mpr
  intro v hv hne
  rw [dotProduct_comm, Mat.dot_tp_mv, dtCov_dot, initial_mv h hp, X.cons_zero]
  exact mul_pos ht.lapse_pos (ht.coord_pos hv hne)

end initial

lemma invertible_of_det {Y : X 4 → X 4} (hd : (jac Y p).det ≠ 0) :
    (fderiv ℝ Y p).IsInvertible := by
  rw [← jac_clm]
  exact ⟨(jac Y p).equiv hd, rfl⟩

lemma inverse_reg {Y F : X 4 → X 4}
    (hr : CAt k Y p) (hk : 1 ≤ k) (hd : (jac Y p).det ≠ 0)
    (h : F ∘ Y =ᶠ[𝓝 p] id) :
    CAt k F (Y p) := by
  obtain ⟨L, e⟩ := invertible_of_det hd
  have h0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  have dy : HasFDerivAt Y (L : _ →L[ℝ] _) p := by rw [e]; exact (hr.diff hk).hasFDerivAt
  have inv := (hr.hasStrictFDerivAt' dy h0).localInverse_unique h
  exact (hr.to_localInverse dy h0).congr_of_eventuallyEq inv

structure Link (k : ℕ∞) (g : Field4) (t : ℝ) (A : Harm) (p : X 4) : Prop where
  solve : Solve k g t A.Y p
  det : (jac A.Y p).det ≠ 0
  stamp : A.w = pack ∘ pullMetric A.F g
  inv : A.F ∘ A.Y =ᶠ[𝓝 p] id
  time : IsTime (g p) dtCov ((jac A.Y p).tp.mv dtCov)
  side : t ≤ A.Y p 0 ↔ t ≤ p 0
  strict : t < A.Y p 0 ↔ t < p 0

namespace Link
variable (h : Link k g t A p)
include h

private lemma reg : CAt (k+1) A.F (A.Y p) :=
  inverse_reg h.solve.reg le_add_self h.det h.inv

private lemma inverse : A.F (A.Y p) = p := h.inv.self_of_nhds

private lemma jac_F : jac A.F (A.Y p) = (jac A.Y p).inv := by
  refine (Mat.inv_eq_left_inv ?_).symm
  rw [← jac_comp (h.reg.diff le_add_self) h.solve.diff, jac_congr h.inv, jac_id]

private lemma old : TemporalAt (k+1) g (A.F (A.Y p)) := by
  rw [h.inverse]
  exact h.solve.temp

private lemma pullback : pullMetric A.F g =ᶠ[𝓝 (A.Y p)] A.H := by
  filter_upwards [h.reg.continuousAt.eventually h.old.metricAt.symm] with z hz
  unfold Harm.H tensor
  rw [h.stamp]
  exact (unpack_pack_eq (hz.pull _)).symm

private lemma H_eq : A.H (A.Y p) = (g p).pull ((jac A.Y p).inv) := by
  rw [← h.pullback.self_of_nhds, pullMetric, h.inverse, h.jac_F]

private lemma pullback_Y : pullMetric A.Y A.H p = g p := by
  rw [pullMetric, h.H_eq, Mat.inv_pull_cancel _ h.det]

private lemma det_F : (jac A.F (A.Y p)).det ≠ 0 := by
  rw [h.jac_F, Mat.det_inv]
  exact inv_ne_zero h.det

private lemma temporal : Temporal (A.H (A.Y p)) := by
  have := (h.solve.temporal.oriented h.time).pull h.det_F
  rw [h.jac_F, ← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv h.det, Mat.tp_one, Mat.one_mv] at this
  rw [h.H_eq]
  exact this

private lemma temp : TemporalAt k A.H (A.Y p) := by
  refine .of_symm ?_ h.temporal
    (Eventually.of_forall fun z => unpack_swap _)
  exact (((h.old.metricAt.reg.chain h.reg).lower le_self_add).pull (jac_reg h.reg))
    |>.congr_of_eventuallyEq h.pullback.symm

private lemma left : Left k g t A p := by
  refine ⟨h.solve, h.inverse, h.side, h.strict, ⟨h.pullback_Y, h.det, fun v => ?_⟩⟩
  have e := h.pullback_Y
  rw [pullMetric] at e
  rw [← future_pull, e]
  exact (h.solve.temporal.future_iff h.time).symm

private lemma iso : Iso A.H g A.F (A.Y p) := by
  refine ⟨h.pullback.self_of_nhds, h.det_F, fun v => ?_⟩
  rw [h.inverse, h.jac_F, ← h.left.iso.future, Mat.mv_inv_mv h.det]

private lemma vacuum {Λ : ℝ}
    (hv : Einstein Λ g (A.F (A.Y p))) : Einstein Λ A.H (A.Y p) := by
  have hr : (20 : ℕ∞) ≤ k+1 := h.solve.high.trans le_self_add
  unfold Einstein at hv ⊢
  rw [← ric_congr h.pullback, ric_pull (h.old.metricAt.lower ((by decide : (2 : ℕ∞) ≤ 20).trans hr))
    (h.reg.lower (le_trans (by decide) hr)) h.det_F, hv, Mat.smul_pull,
    ← h.pullback.self_of_nhds]
  rfl

private lemma floor (e : A.Y p 0 = t) : p 0 = t :=
  le_antisymm (le_of_not_gt fun h' => (h.strict.mpr h').ne' e)
    (h.side.mp (le_of_eq e.symm))

private lemma fixed (e : A.Y p 0 = t) : A.Y p = p :=
  (h.solve.init (h.floor e)).1

end Link

/-- Induced data are unchanged in coordinates preserving the
parametrized slice. -/
lemma data_of_iso {h : Field4} {Y : X 4 → X 4} {x : X 3}
    (hg : Temporal (g (X.cons t x)))
    (hh : TemporalAt 1 h (X.cons t x))
    (hr : CAt 2 Y (X.cons t x))
    (hi : ∀ᶠ z in 𝓝 (X.cons t x), Iso g h Y z)
    (he : Y ∘ X.cons t =ᶠ[𝓝 x] X.cons t) : data h t x = data g t x := by
  have e : Y (X.cons t x) = X.cons t x := he.self_of_nhds
  rw [← induced_cons hg, ← induced_cons hh.temporal]
  refine (induced_congr he.symm (EventuallyEq.refl ..) rfl).trans ?_
  refine induced_postcomp hr (smooth_cons t).contDiffAt
    (by rw [e]; exact hh.metricAt)
    hg (by rw [e]; exact hh.temporal) (hi.mono fun _ hz => hz.pull)
    (fun v => (hi.self_of_nhds.future v).mpr) (pullMetric_cons_pos hg)

private lemma right (near : ∀ᶠ z in 𝓝 p, Link k g t A z) :
    Right k g t A (A.Y p) := by
  have h := near.self_of_nhds
  have ht := h.temp.of_le (show 1 ≤ k from le_trans (by decide) h.solve.high)
  have sol := near.mono fun _ hz => hz.solve
  have iso := near.mono fun _ hz => hz.left.iso
  refine ⟨h.solve.high, h.reg.lower le_self_add,
    by rw [h.inverse, h.side], by rw [h.inverse, h.strict], by rw [h.inverse],
    h.iso, h.old.of_le le_self_add, h.temp, h.solve.trace_zero ht.metricAt iso,
    h.vacuum, fun e => h.inverse.trans (h.fixed e).symm, ?_, ?_, ?_⟩
  · intro e
    conv_rhs => rw [h.fixed e]
    unfold pd
    rw [← jac_mv, h.jac_F, ← initial_normal sol (h.floor e), Mat.inv_mv_mv h.det]
  · intro e
    conv_rhs => rw [h.fixed e]
    apply Mat.pull_injective h.det
    exact h.pullback_Y.trans (initial_pull sol (h.floor e))
  · intro e
    rw [h.fixed e]
    have ep : X.cons t p.tail = p := h.floor e ▸ X.cons_tail p
    refine data_of_iso (Y := A.Y) (by rw [ep]; exact h.solve.temporal)
      (by rw [ep, ← h.fixed e]; exact ht)
      (by rw [ep]; exact h.solve.reg2) (by rwa [ep]) ?_
    exact ((tendsto_cons (h.floor e)).eventually sol).mono fun _ hz =>
      (hz.init (X.cons_zero ..)).1

/-! ### Construction -/

/-- A single choice of the local inverse near all regular fixed
points of `Y`: choose the nearest preimage if any exists as a minimizer. -/
def restore (Y : X 4 → X 4) (q : X 4) : X 4 :=
  Classical.epsilon fun p => Y p = q ∧ ∀ z, Y z = q → dist p q ≤ dist z q

private lemma restore_eq {Y : X 4 → X 4} {q : X 4} (e : Y p = q)
    (h : ∀ z, Y z = q → dist z q ≤ dist p q → z = p) :
    restore Y q = p := by
  have hx : ∃ p, Y p = q ∧ ∀ z, Y z = q → dist p q ≤ dist z q := by
    refine ⟨p, e, fun z hz => le_of_not_gt fun hl => ?_⟩
    rw [h z hz hl.le] at hl
    exact lt_irrefl _ hl
  have he := Classical.epsilon_spec hx
  exact h _ he.1 (he.2 p e)

private lemma restore_joint {Y : ℝ → X 4 → X 4} (hj : Joint 1 Y t p)
    (he : Y t p = p) (hd : (jac (Y t) p).det ≠ 0) :
    Joint 1 (fun s => restore (Y s)) t p ∧
      (∀ᶠ z in 𝓝 (t, p), restore (Y z.1) (Y z.1 z.2) = z.2) ∧
      (∀ᶠ z in 𝓝 (t, p), Y z.1 (restore (Y z.1) z.2) = z.2) := by
  obtain ⟨G, hG, hL, hR⟩ := hj.inverse le_rfl (invertible_of_det hd)
  rw [he] at hG hR
  have e : G t p = p := by simpa only [he] using hL.self_of_nhds
  have re : ∀ᶠ z in 𝓝 (t, p), restore (Y z.1) z.2 = G z.1 z.2 := by
    obtain ⟨U, hu, V, hv, h⟩ := mem_nhds_prod_iff.mp hL
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hv
    have c : ContinuousAt (fun z => dist (G z.1 z.2) z.2 + dist z.2 p) (t, p) :=
      (hG.continuousAt.dist continuous_snd.continuousAt).add
        (continuous_snd.continuousAt.dist continuousAt_const)
    have lt : dist (G t p) p + dist p p < r := by simpa [e] using hr
    filter_upwards [hR, continuous_fst.continuousAt hu,
      c.eventually (gt_mem_nhds lt)] with ⟨a, x⟩ hx ha lt
    apply restore_eq hx
    intro z hz zz
    have zd : dist z p < r :=
      (dist_triangle z x p).trans_lt ((add_le_add_left zz _).trans_lt lt)
    exact (h (a := (a, z)) ⟨ha, hball zd⟩).symm.trans (congrArg _ hz)
  refine ⟨hG.congr re, ?_, ?_⟩
  · have c : Tendsto (fun z => (z.1, Y z.1 z.2)) (𝓝 (t, p)) (𝓝 (t, p)) := by
      simpa only [Function.uncurry_apply_pair, he] using!
        continuous_fst.continuousAt.tendsto.prodMk_nhds hj.continuousAt
    exact ((c.eventually re).and hL).mono fun _ h => h.1.trans h.2
  filter_upwards [re, hR] with z ez hz
  rwa [ez]

def lift (g : Field4) (Y : X 4 → X 4) : Harm :=
  ⟨Y, restore Y, pack ∘ pullMetric (restore Y) g⟩

/-- A family (parameter r) of harmonic gauges working near p, launched
on slices at time s(r) (fixed or moving). Continuity here is what
we'll need to operate on uniform neighborhoods. -/
structure Moving (k : ℕ∞) (g : Field4) (s : ℝ → ℝ) (A : ℝ → Harm)
    (p : X 4) : Prop where
  good : ∀ᶠ z in 𝓝 (p 0, p), GoodAt k g (s z.1) (A z.1) z.2
  left : Tendsto (fun z => (A z.1).Y z.2) (𝓝 (p 0, p)) (𝓝 p)
  right : Tendsto (fun z => (A z.1).F z.2) (𝓝 (p 0, p)) (𝓝 p)
  cont : ContinuousAt (fun z => (A z.1).H z.2) (p 0, p)

lemma localize {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {t : α} {p : β} {P : α × β → Prop} (h : ∀ᶠ z in 𝓝 (t, p), P z) :
    ∀ᶠ z in 𝓝 (t, p), ∀ᶠ q in 𝓝 z.2, P (z.1, q) :=
  (eventually_eventually_nhds.mpr h).mono fun _ hz =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

private lemma jac_cont {Y : ℝ → X 4 → X 4} (h : Joint 1 Y t p) :
    ContinuousAt (fun z => jac (Y z.1) z.2) (t, p) := by
  have c := Mat.clmEquiv.symm.continuous.continuousAt.comp
    (h.fderiv (j := 0) (by decide)).continuousAt
  exact c

private lemma lift_moving {s : ℝ → ℝ} {Y : ℝ → X 4 → X 4}
    (hs : ContinuousAt s (p 0)) (se : p 0 = s (p 0)) (hj : Joint 1 Y (p 0) p)
    (h : ∀ᶠ z in 𝓝 (p 0, p), Solve k g (s z.1) (Y z.1) z.2) :
    Moving k g s (fun r => lift g (Y r)) p := by
  have hp : ∀ᶠ z in 𝓝 p, Solve k g (s (p 0)) (Y (p 0)) z :=
    (localize h).self_of_nhds
  have h0 := hp.self_of_nhds
  have hc := h0.temp.metricAt.reg.continuousAt
  have ey := (h0.init se).1
  let F (r) := restore (Y r)
  obtain ⟨jf, el, er⟩ := restore_joint hj ey (initial_det hp se)
  have ef : F (p 0) p = p := by simpa only [ey] using el.self_of_nhds
  have cy := hj.continuousAt.tendsto
  have cf := jf.continuousAt.tendsto
  rw [Function.uncurry_apply_pair, ey] at cy
  rw [Function.uncurry_apply_pair, show restore (Y (p 0)) p = p from ef] at cf
  have cdt : ContinuousAt (fun z => pd 0 (Y z.1) z.2 0) (p 0, p) :=
    (continuous_apply 0).continuousAt.comp
      ((hj.fderiv (j := 0) (by decide)).continuousAt.clm_apply continuousAt_const)
  have pos : 0 < pd 0 (Y (p 0)) p 0 := by
    rw [(h0.init se).2, launch, X.cons_zero]
    exact h0.temporal.lapse_pos
  have st := hs.tendsto
  rw [← se] at st
  have side := sides st ((h.and (cdt.eventually (lt_mem_nhds pos))).mono
    fun _ hz => ⟨hz.1.diff, hz.2, fun e => (congrFun (hz.1.init e).1 _).trans e⟩)
  have j0 : CAt 1 id (jac (Y (p 0)) p) := contDiffAt_id
  have cj := jac_cont hj
  have cd := j0.det.continuousAt.tendsto.comp cj
  have ct := (j0.tp.mv (.const dtCov)).continuousAt.tendsto.comp cj
  have bt := ((hc.tendsto.comp (continuous_snd.continuousAt
    (x := (p 0, p)))).prodMk_nhds (tendsto_const_nhds.prodMk_nhds ct)).eventually
      (initial_time hp se).eventually
  have link : ∀ᶠ z in 𝓝 (p 0, p), Link k g (s z.1) (lift g (Y z.1)) z.2 := by
    filter_upwards [h, localize el, side, cd.eventually (eventually_ne_nhds (initial_det hp se)),
      bt]
      with z hz hl hs hd ht
    exact ⟨hz, hd, rfl, hl, ht, hs.1, not_le.symm.trans (hs.2.not.trans not_le)⟩
  refine ⟨?_, cy, cf, ?_⟩
  · filter_upwards [link, er, (continuous_fst.continuousAt.tendsto.prodMk_nhds cf).eventually
      (localize link)] with ⟨a, x⟩ hl e hl'
    exact ⟨hl.left,
      (show (lift g (Y a)).Y (restore (Y a) x) = x from e) ▸ right hl'⟩
  · have cp : Continuous (fun z : Mat 4 × Mat 4 => z.1.pull z.2) :=
      continuous_iff_continuousAt.mpr fun z =>
        (CAt.pull (k := 1) contDiffAt_fst contDiffAt_snd).continuousAt
    have cgp : ContinuousAt (fun z => g (F z.1 z.2)) (p 0, p) := by
      rw [ContinuousAt, ef]
      exact hc.tendsto.comp cf
    have h := ((continuous_unpack.comp continuous_pack).comp cp).continuousAt.comp
      (cgp.prodMk (jac_cont jf))
    simp only [Harm.H, tensor, lift, Function.comp_apply, pullMetric]
    simp only [Function.comp_def, F] at h
    exact h

/-- Harmonic gauge, varying the slice near p. -/
theorem moving {N : ℕ} (hN : 35 ≤ N) (hg : TemporalAt N g p) :
    ∃ A, Moving (rank N) g id A p := by
  obtain ⟨Y, hj, h⟩ := solve_moving hN hg
  exact ⟨_, lift_moving continuousAt_id rfl hj h⟩

/-- A single harmonic gauge working along a fixed slice at all
regular-temporal points there. -/
theorem along {N : ℕ} (hN : 35 ≤ N) (g : Field4) (t : ℝ) :
    ∃ A, ∀ p : X 4, p 0 = t → TemporalAt N g p →
      ∀ᶠ z in 𝓝 p, GoodAt (rank N) g t A z := by
  obtain ⟨Y, h⟩ := solve_along g t hN
  refine ⟨lift g Y, fun p pt hg => ?_⟩
  have hp := h p pt hg
  have m := lift_moving continuousAt_const pt
    (joint_const_param hp.self_of_nhds.reg1)
    ((continuous_snd.continuousAt (x := (p 0, p))).eventually hp)
  exact (localize m.good).self_of_nhds

/-! ### Consequences -/

lemma GoodAt.left (h : GoodAt k g t A p) : Left k g t A p := h.1
lemma GoodAt.right (h : GoodAt k g t A p) : Right k g t A p := h.2

lemma Left.fixed (h : Left k g t A p) (e : p 0 = t) : A.Y p = p :=
  (h.init e).1

namespace Right
variable (h : Right k g t A p)
include h

lemma reg20 : CAt 20 A.F p := h.reg.lower h.high
lemma reg2 : CAt 2 A.F p := h.reg20.lower (by decide)
lemma reg1 : CAt 1 A.F p := h.reg20.lower (by decide)
lemma diff : DifferentiableAt ℝ A.F p := h.reg1.diff le_rfl
lemma temp20 : TemporalAt 20 A.H p := h.temp.of_le h.high
lemma temp1 : TemporalAt 1 A.H p := h.temp20.of_le (by decide)
lemma temporal : Temporal (A.H p) := h.temp.temporal
lemma orig (e : p 0 = t) : TemporalAt k g p := h.fixed e ▸ h.old

lemma wave20 : CAt 20 A.w p := cAt_tensor_iff.mp h.temp20.metricAt.reg
lemma wave2 : CAt 2 A.w p := h.wave20.lower (by decide)

omit h in
lemma slice_data {x : X 3} (h : Right k g t A (X.cons t x)) :
    data A.H t x = data g t x := by
  simpa only [X.tail_cons] using h.data_eq (X.cons_zero ..)

end Right

variable {g' h : Field4}

lemma Iso.congr {h' : Field4} {f : X 4 → X 4}
    (i : Iso g h f p) (eg : g' p = g p) (eh : h' (f p) = h (f p)) : Iso g' h' f p :=
  ⟨by rw [pullMetric, eg, eh]; exact i.pull, i.det, fun v => by rw [eg, eh]; exact i.future v⟩

lemma Iso.trans {f f' : X 4 → X 4} (i : Iso g h f p) (j : Iso h g' f' (f p))
    (d : DifferentiableAt ℝ f p) (d' : DifferentiableAt ℝ f' (f p)) :
    Iso g g' (f' ∘ f) p where
  pull := by
    rw [pullMetric, jac_comp d' d, Mat.pull_mm, Function.comp_apply,
      ← pullMetric, j.pull]
    exact i.pull
  det := by rw [jac_comp d' d, Mat.det_mm]; exact mul_ne_zero j.det i.det
  future v := by rw [jac_comp d' d, Mat.mm_mv, Function.comp_apply, j.future, i.future]

lemma Left.trans {B : Harm} (l : Left k g t A p)
    (r : Right k g' t B (A.Y p)) (e : A.H (A.Y p) = B.H (A.Y p)) :
    Iso g g' (B.F ∘ A.Y) p :=
  l.iso.trans (r.iso.congr e rfl) l.diff r.diff

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
