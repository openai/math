module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Margins, retarded regions, and pointwise estimates

For tube continuation.

* We have room in the geometry hypotheses, e.g. we can take
  uniform spacelike margins for the background and they will
  hold also under small perturbations of the coframe.
  `port`, `sail`, `Sound`.
* `Earlier` is the ordering for *narrow* retarded operations;
  `Start` regions include the `shadow` (backward narrow cone)
  as well as sectors such as the `known` region. Derivatives are
  unique on each. The sectors enjoy additional protection since
  the side levels remain spacelike.
* `past`: Intermediate region for matching the expansion to
  the prescribed history. `badge` is a cutoff one over this
  region, zero off `buffered`, with good derivative bounds.
* Background fields **tame** with respect to high derivative cost
  have `SeasonAt` jets at the relevant scale. This property
  survives composition and (assuming uniform nondegeneracy)
  inversion, e.g. for ray charts.
* `blanket`: helper for operations on compact ranges; the
  result is globally smooth.
* `polish`: upgrade pointwise gains in size through *all*
  derivatives at the right rates, by cone interpolation in zoom
  coordinates. `Spot.polish` for a simple case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Toll.Tactic DecArith FilterAll RealArith Ultra.Grow
open Ultra CEFE _root_.Filter Topology
open scoped Matrix _root_.ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

/-! ## Uniform margins -/

lemma uniform_within {A X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X]
    {p : X → Prop} (hp : IsOpen {x | p x})
    (s : Hy (Set A)) (f : Hy (A → X))
    (h : ∀ x : Hy A, Ev (x ∈ s) → Within p (f x)) :
    ∃ t : Set X, IsCompact t ∧ (∀ x ∈ t, p x) ∧ Ev (∀ x ∈ s, f x ∈ t) := by
  let : LocallyCompactSpace (Subtype p) := hp.locallyCompactSpace
  let : SecondCountableTopology (Subtype p) :=
    inferInstanceAs (SecondCountableTopology ↥({x | p x} : Set X))
  let K := CompactExhaustion.choice (Subtype p)
  obtain ⟨n, hn⟩ := uniformize (fun n x => x ∈ s → f x ∈ Subtype.val '' K n)
    (.of_forall fun _ _ _ hm hi hx => Set.image_mono (K.subset hm) (hi hx)) (by
      intro x
      by_cases hx : Ev (x ∈ s)
      · obtain ⟨t, ht, hp, he⟩ := h x hx
        have hc : IsCompact ((Subtype.val : Subtype p → X) ⁻¹' t) := by
          apply IsEmbedding.subtypeVal.isCompact_iff.mpr
          rw [Set.image_preimage_eq_of_subset
            (show t ⊆ Set.range _ from fun _ hi => ⟨⟨_, hp _ hi⟩, rfl⟩)]
          exact ht
        obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hc
        exact ⟨n, he.mono fun hi _ => ⟨⟨_, hp _ hi⟩, hn hi, rfl⟩⟩
      · exact ⟨0, ev_imp.mpr fun hi => (hx hi).elim⟩)
  exact ⟨_, (K.isCompact n).image continuous_subtype_val,
    by rintro _ ⟨y,_,rfl⟩; exact y.property, hn⟩

abbrev Mtx := Mat 4 4

lemma open_timelike : IsOpen {x | timelike x} := by
  have h (i : Fin 4) := (continuous_apply i (A := fun _ => ℝ)).mul
    (continuous_apply i)
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt ((h 0).neg.add (((h 1).add (h 2)).add (h 3))) continuous_const)

private lemma contInv {m : Mtx} (h : m.det ≠ 0) :
    ContinuousAt (fun a => a⁻¹) m := by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ h

lemma join_eq_tx (t : ℝ) (x : V 3) : CEFE.join t x = tx t x := by
  funext i
  fin_cases i <;> rfl

private lemma threadOpen : IsOpen {x : Mtx × V 3 | Thread x.1 x.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x (h : Thread x.1 x.2)
  have h0 := continuous_fst.matrix_det.continuousAt.eventually_ne (x := x) h.det
  have ch : Continuous (fun m : Mtx => m 0) := continuous_apply _
  have c : ContinuousAt (fun p => p.1⁻¹ 0) x :=
    ch.continuousAt.comp ((contInv h.det).comp continuousAt_fst)
  have t : Continuous (fun p : Mtx × V 3 => p.1 *ᵥ CEFE.join 1 p.2) := by
    simp only [join_eq_tx]
    exact continuous_fst.matrix_mulVec (continuous_const.tx continuous_snd)
  filter_upwards [h0, c (open_timelike.mem_nhds h.dt),
    t.continuousAt (x := x) (open_timelike.mem_nhds h.time)]
    with _ hd ht hv using ⟨⟨hd,ht⟩,hv⟩

lemma uniform_margin {A X : Type} [MetricSpace X] [ProperSpace X]
    {p : X → Prop} (hp : IsOpen {x | p x})
    (s : Hy (Set A)) (f : Hy (A → X))
    (h : ∀ x : Hy A, Ev (x ∈ s) → Within p (f x)) :
    ∃ δ > 0, ∃ t : Set X, IsCompact t ∧ (∀ x ∈ t, p x) ∧
      Ev (∀ x ∈ s, ∀ y, dist y (f x) ≤ δ → y ∈ t) := by
  obtain ⟨t,hc,ht,he⟩ := uniform_within hp s f h
  obtain ⟨δ,hδ,h⟩ := hc.exists_cthickening_subset_open hp (fun _ => ht _)
  exact ⟨_,hδ,_,hc.cthickening,fun _ hx => h hx, he.mono fun he x hx y hd =>
    Metric.mem_cthickening_of_dist_le _ _ _ _ (he x hx) hd⟩

private def Facing (z : Mtx × V 4) : Prop :=
  z.1.det ≠ 0 ∧ timelike (z.2 ᵥ* z.1⁻¹)

private lemma facingOpen : IsOpen {x | Facing x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x (h : Facing x)
  have h0 := continuous_fst.matrix_det.continuousAt.eventually_ne (x := x) h.1
  have c : ContinuousAt (fun p => p.2 ᵥ* p.1⁻¹) x :=
    (continuous_fst.matrix_vecMul continuous_snd).continuousAt.comp
      (continuousAt_snd.prodMk ((contInv h.1).comp continuousAt_fst))
  exact inter_mem h0 (c (open_timelike.mem_nhds h.2))

variable [Setup]

private lemma withinFacing [Ready] [Pick] (x : Hy (V 4))
    (hx : Ev (x ∈ slab ∧ side x ∈ Set.Icc 0 5)) :
    Within Facing (frame x, parts side x) := by
  obtain ⟨s, hs, hm, he⟩ := given.frameMargin x (ev_and.mp hx).1
  obtain ⟨t, ht, hv, he'⟩ := given.sideMargin x hx
  let f (p : Mtx × V 4) := (p.1, p.2 ᵥ* p.1)
  have c : Continuous f :=
    continuous_fst.prodMk (continuous_snd.matrix_vecMul continuous_fst)
  refine ⟨_, (hs.prod ht).image c, ?_, ?_⟩
  · rintro _ ⟨⟨m,v⟩,hp,rfl⟩
    have hd := (hm m hp.1).det
    refine ⟨hd,?_⟩
    change timelike (v ᵥ* m ᵥ* m⁻¹)
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.vecMul_one]
    exact hv v hp.2
  · filter_upwards [he,he'] with _ hm' hv'
    refine ⟨(frame x,sideNormal x), ⟨hm',hv'⟩, Prod.ext rfl ?_⟩
    change (parts side x ᵥ* (frame x)⁻¹) ᵥ* frame x = parts side x
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (hm _ hm').det), Matrix.vecMul_one]

/-- Compact range for spacetime coframes and common small margin. -/
structure Port where
  range : Set Mtx
  compact : IsCompact range
  width : ℝ
  pos : 0 < width
  le : width ≤ 0.0005
  thread (m : Mtx) (v : V 3) : m ∈ range → ‖v‖ ≤ width → Thread m v

structure Protected [UIdx] [Load] (p : Port) : Prop where
  inside (x : V 4) (m : Mtx) : x ∈ slab → dist m (frame x) ≤ p.width → m ∈ p.range
  guards (x : V 4) (m : Mtx) : x ∈ slab → dist m (frame x) ≤ p.width →
    side x ∈ Set.Icc 0 5 → timelike (parts side x ᵥ* m⁻¹)

private lemma port_exists : ∃ p : Port, ∀ [Ready] [Pick], Ev (Protected p) := by
  by_cases hr : Ready
  case neg =>
    exact ⟨⟨∅, isCompact_empty, 0.0005, by darith, le_rfl, fun _ _ h => h.elim⟩,
      fun [h : Ready] => (hr h).elim⟩
  -- One arbitrary hyperparameter *and* point at a time.
  obtain ⟨δ, hp, s, hs, hm, hInside⟩ := uniform_margin
    (p := fun m => Thread m 0)
    (threadOpen.preimage (continuous_id.prodMk continuous_const))
    (Set.univ ×ˢ slab)
    (fun z => vary frame z.1 z.2) (fun z hz => by
      let : Pick := ⟨z.1⟩
      exact given.frameMargin z.2 (hz.mono fun hi => hi.2))
  obtain ⟨ε,hε,hs'⟩ := (hs.prod (isCompact_singleton (x := (0 : V 3))))
    |>.exists_cthickening_subset_open threadOpen
      (by rintro ⟨_,_⟩ ⟨hm',rfl⟩; exact hm _ hm')
  obtain ⟨d,hd,t,_,ht,hFacing⟩ := uniform_margin facingOpen
    {z : Par × V 4 | z.2 ∈ slab ∧ vary side z.1 z.2 ∈ Set.Icc 0 5}
    (fun z => (vary frame z.1 z.2, parts (vary side z.1) z.2))
    (fun z hz => by let : Pick := ⟨z.1⟩; exact withinFacing z.2 hz)
  let ρ := min (min δ d) (min ε 0.0005)
  have hρ : 0 < ρ := lt_min (lt_min hp hd) (lt_min hε (by darith))
  have hthread (m : Mtx) (v : V 3) (h : m ∈ s) (hv : ‖v‖ ≤ ρ) : Thread m v :=
    hs' (Metric.mem_cthickening_of_dist_le (m,v) (m,0) _ _ ⟨h,rfl⟩ (by
      rw [Prod.dist_eq]
      exact max_le (by simpa only [dist_self] using hε.le)
        (by simpa only [dist_zero_right] using
          (hv.trans ((min_le_right ..).trans (min_le_left ..)) : ‖v‖ ≤ ε))))
  let p : Port := ⟨s,hs,ρ,hρ,(min_le_right ..).trans (min_le_right ..),hthread⟩
  refine ⟨p,?_⟩
  intro _ _
  have hle : p.width ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have hl : p.width ≤ d := (min_le_left ..).trans (min_le_right ..)
  filter_upwards [hInside,hFacing] with _ hi hf
  constructor
  · exact fun x m hx he => hi (param,x) ⟨trivial,hx⟩ m (he.trans hle)
  · intro x m hx he hx'
    have hd' : dist (m,parts side x) (frame x,parts side x) ≤ d := by
      rw [Prod.dist_eq]
      exact max_le (he.trans hl) (by simpa only [dist_self] using hd.le)
    exact (ht _ (hf (param,x) ⟨hx,hx'⟩ (m,parts side x) hd')).2

/-- Fix margins once for the whole proof. -/
@[no_expose] def port : Port := port_exists.choose

/-- A small positive cone speed for use in strictly retarded operations. -/
def sail : ℝ := port.width

lemma sail_pos : 0 < sail := port.pos

lemma sail_le : sail ≤ 0.0005 := port.le

/-- Standing internal hypotheses including uniform margins. -/
structure Sound [UIdx] [Load] : Prop extends Loaded, Protected port

lemma sound [Ready] [Pick] : Ev Sound :=
  have hp : Ev (Protected port) := port_exists.choose_spec
  filter_all _ => ⟨¡loaded, ¡hp⟩

lemma rackSound [Ready] : Ev (Rack ∧ ∀ p, vary Sound p) :=
  rack.and (all_pick sound)

lemma port_vertical {m : Mtx} (h : m ∈ port.range) : Thread m 0 :=
  port.thread _ _ h (by rw [norm_zero]; exact port.pos.le)

lemma Sound.mem [UIdx] [Load] (h : Sound) {x : V 4} (hx : x ∈ slab) :
    frame x ∈ port.range :=
  h.inside x _ hx (by rw [dist_self]; exact port.pos.le)

/-! ## Growth of side on forward rays -/

omit [Setup] in
lemma dot_pos {u v : V 4} (hu : timelike u) (hv : timelike v) :
    0 < u ⬝ᵥ v := by
  have h {x : V 4} (hx : timelike x) : (∑ i, CEFE.tail x i ^ 2) < x 0 ^ 2 := by
    simp only [sq, Fin.sum_univ_three]
    change CEFE.dot (CEFE.tail x) (CEFE.tail x) < _
    simpa only [add_zero] using neg_add_lt_iff_lt_add.mp hx.2
  have he : (∑ i, CEFE.tail u i * CEFE.tail v i) ^ 2 < (u 0 * v 0)^2 := by
    rw [mul_pow]
    exact lt_of_le_of_lt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      (mul_lt_mul_of_nonneg_of_pos (h hu) (h hv).le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_pos hv.1 _))
  rw [sq_lt_sq, abs_of_pos (mul_pos hu.1 hv.1)] at he
  rw [dotProduct, Fin.sum_univ_succ]
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp he).1

lemma Sound.forward [UIdx] [Load] (h : Sound) {x : V 4}
    (hx : x ∈ slab) (hd : side x ∈ Set.Icc 0 5) {v : V 3} (hv : ‖v‖ ≤ sail) :
    0 < fderiv ℝ side x (tx 1 v) := by
  have ht := port.thread _ v (h.mem hx) hv
  have hp := dot_pos (h.facing x hx hd) ht.time
  rw [sideNormal, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.det), Matrix.vecMul_one,
    join_eq_tx, dotProduct_comm] at hp
  rw [fderiv_apply_eq_sum_pd]
  exact hp

omit [Setup] in
private lemma back_step {f : ℝ → ℝ} (hf : Continuous f)
    {t a : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Set.Icc 0 t, f x = a → ∃ d > 0, HasDerivAt f d x)
    (ha : f t ≤ a) : f 0 ≤ a := by
  obtain ⟨x,⟨hx,hle⟩,hl⟩ := (isCompact_Icc.inter_right
    (isClosed_le hf continuous_const)).exists_isLeast ⟨t, ⟨ht,le_rfl⟩, ha⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact hle
  have he : ∀ᶠ y in 𝓝[<] x, f y ≤ a := by
    rcases (show f x ≤ a from hle).eq_or_lt with he | he
    · obtain ⟨d,hd,hf⟩ := h x hx he
      filter_upwards [((hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually
          (lt_mem_nhds hd)), self_mem_nhdsWithin] with y hy (hyx : y < x)
      rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hyx), zero_mul, sub_neg] at hy
      exact hy.le.trans hle
    · exact ((hf.continuousAt.continuousWithinAt).tendsto.eventually
        (gt_mem_nhds he)).mono fun _ hy => hy.le
  have he' : ∀ᶠ y in 𝓝[<] x, y ∈ Set.Ioo 0 x := Ioo_mem_nhdsLT hx0
  obtain ⟨y, hy, hy'⟩ := (he.and he').exists
  exact False.elim (hy'.2.not_ge (hl ⟨⟨hy'.1.le,hy'.2.le.trans hx.2⟩,hy⟩))

/-! ## Sectors and the narrow retarded order -/

def Earlier (x y : V 4) : Prop :=
  ‖sp y - sp x‖ ≤ sail * (y 0 - x 0)

variable {x y z : V 4}

lemma Earlier.time (h : Earlier x y) : x 0 ≤ y 0 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) sail_pos)

lemma Earlier.refl (x : V 4) : Earlier x x := by
  unfold Earlier
  rw [sub_self, sub_self, norm_zero, mul_zero]

lemma Earlier.trans (h : Earlier x y) (h' : Earlier y z) : Earlier x z :=
  (norm_sub_le_norm_sub_add_norm_sub _ (sp y) _).trans <|
    (add_le_add h' h).trans (by rw [← mul_add, sub_add_sub_cancel])

lemma Earlier.velocity (h : Earlier x y) :
    ∃ v : V 3, ‖v‖ ≤ sail ∧ x + (y 0 - x 0) • tx 1 v = y := by
  rcases h.time.eq_or_lt with he | hlt
  · have e : sp y = sp x := by
      apply sub_eq_zero.mp
      simpa only [Earlier, he, sub_self, mul_zero, norm_le_zero_iff] using h
    have hxy : x = y := by
      calc x = tx (x 0) (sp x) := (tx_sp _).symm
           _ = y := by rw [he, ← e, tx_sp]
    exact ⟨0, by rw [norm_zero]; exact sail_pos.le,
      by rw [hxy, sub_self, zero_smul, add_zero]⟩
  · have hp := sub_pos.mpr hlt
    refine ⟨(y 0 - x 0)⁻¹ • (sp y - sp x), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_comm]
      exact h
    · rw [← tx_smul, mul_one, smul_inv_smul₀ hp.ne', tx_sub, tx_sp, tx_sp,
        add_sub_cancel]

section
variable [UIdx]

lemma Earlier.cone (h : Earlier x y) (hx : x ∈ slab) : x ∈ pastCone y :=
  ⟨hx, le_trans h (mul_le_mul_of_nonneg_right sail_le (sub_nonneg.mpr h.time))⟩

lemma Sound.side_mono [Load] (h : Sound) {a : ℝ} (ha : a ∈ Set.Icc 0 5)
    (hx : x ∈ slab) (hy : y ∈ slab) (he : Earlier x y)
    (hle : side y ≤ a) : side x ≤ a := by
  obtain ⟨v,hv,hr⟩ := he.velocity
  let g (t : ℝ) := x + t • tx 1 v
  have hg (t : ℝ) : HasDerivAt g (tx 1 v) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (tx 1 v)).const_add x
  have c : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hu : (side ∘ g) 0 ≤ a := by
    apply back_step (h.sideFine.cd.continuous.comp c) (sub_nonneg.mpr he.time)
    · intro t ht he'
      have hz : g t ∈ slab := by
        have eq : g t 0 = x 0 + t := by
          simp only [g, Pi.add_apply, Pi.smul_apply, tx_zero, smul_eq_mul, mul_one]
        exact ⟨by rarith [eq, hx.1, ht.1], by rarith [eq, hy.2, ht.2]⟩
      exact ⟨_, h.forward hz (by rw [show side (g t) = a from he']; exact ha) hv,
        (h.sideFine.diff _).hasFDerivAt.comp_hasDerivAt t (hg t)⟩
    · simpa only [Function.comp_apply, g, hr]
  simpa only [Function.comp_apply, g, zero_smul, add_zero] using hu

/-- A closed portion of the slab, closed to the past in the narrow
order, on which derivatives are unique. -/
structure Start (s : Set (V 4)) : Prop where
  sub : s ⊆ slab
  down {x y : V 4} : Earlier x y → x ∈ slab → y ∈ s → x ∈ s
  closed : IsClosed s
  unique : UniqueDiffOn ℝ s

variable {t : ℝ}

lemma closed_slabTo : IsClosed (slabTo t) :=
  isClosed_Icc.preimage (continuous_apply 0)

lemma convex_slabTo : Convex ℝ (slabTo t) :=
  fun _ hx _ hy => convex_Icc _ _ hx hy

lemma start_slabTo (h0 : firstTime < t) (h1 : t ≤ topTime) :
    Start (slabTo t) where
  sub _ h := ⟨h.1, h.2.trans h1⟩
  down he hx hy := ⟨hx.1, he.time.trans hy.2⟩
  closed := closed_slabTo
  unique := by
    apply uniqueDiffOn_convex convex_slabTo
    obtain ⟨a,ha,hat⟩ := exists_between h0
    exact ⟨fun _ => a, mem_interior_iff_mem_nhds.mpr
      ((continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousAt
        (Icc_mem_nhds ha hat))⟩

lemma Span.start (h : Span) : Start slab :=
  start_slabTo h.order le_rfl

def shadow (y : V 4) : Set (V 4) := {x ∈ slab | Earlier x y}

lemma mem_shadow (hy : y ∈ slab) : y ∈ shadow y := ⟨hy,.refl y⟩

lemma convex_shadow : Convex ℝ (shadow y) := by
  intro x hx z hz a b ha hb e
  refine ⟨convex_slabTo hx.1 hz.1 ha hb e, ?_⟩
  have h : sp y - sp (a • x + b • z) =
      a • (sp y - sp x) + b • (sp y - sp z) := by
    rw [sp_add, sp_smul, sp_smul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
      e, one_smul]
  rw [Earlier,h]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hz.2 hb)).trans
  rw [mul_left_comm a, mul_left_comm b, ← mul_add, mul_sub, mul_sub, sub_add_sub_comm,
    ← add_mul, e, one_mul]
  exact le_rfl

lemma start_shadow (hy : y ∈ slab) (h : firstTime < y 0) :
    Start (shadow y) where
  sub _ hx := hx.1
  down he hx hz := ⟨hx, he.trans hz.2⟩
  closed := closed_slabTo.inter
    (isClosed_le (continuous_const.sub continuous_sp).norm
      (continuous_const.mul (continuous_const.sub (continuous_apply 0))))
  unique := by
    apply uniqueDiffOn_convex convex_shadow
    obtain ⟨t, ht, hty⟩ := exists_between h
    let x := tx t (sp y)
    have hx : x 0 ∈ Set.Ioo firstTime topTime := ⟨ht, hty.trans_le hy.2⟩
    have h₁ : slab ∈ 𝓝 x := (continuous_apply 0).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have h₂ : ∀ᶠ z in 𝓝 x, ‖sp y - sp z‖ < sail * (y 0 - z 0) := by
      apply (isOpen_lt (continuous_const.sub continuous_sp).norm
        (continuous_const.mul (continuous_const.sub (continuous_apply 0)))).eventually_mem
      change ‖sp y - sp (tx t (sp y))‖ < _
      rw [sp_tx, sub_self, norm_zero]
      exact mul_pos sail_pos (sub_pos.mpr hty)
    exact ⟨x, mem_interior_iff_mem_nhds.mpr
      (inter_mem h₁ (h₂.mono fun _ hz => hz.le))⟩

/-- Last early-time slice of the region used for matching the opening expansion. -/
def mark : ℝ := crossing - 1.25*τ

def past [Load] : Set (V 4) := sector 4 1.25

lemma first_mark : firstTime < mark := by unfold firstTime mark; darith [τpos]

lemma mark_top (h : Span) : mark < topTime := by
  unfold mark topTime
  darith [τpos, h.cross]

lemma start_mark (h : Span) : Start (slabTo mark) :=
  start_slabTo first_mark (mark_top h).le

section
variable [Load] {a c : ℝ}

lemma mark_past (h : Span) : slabTo mark ⊆ past :=
  fun _ hx => ⟨(start_mark h).sub hx, Or.inr hx.2⟩

lemma sector_mono {b d : ℝ} (hab : a ≤ b) (hdc : d ≤ c) :
    sector a c ⊆ sector b d :=
  fun _ hx => ⟨hx.1, hx.2.imp (fun h => h.trans hab) (fun h =>
    h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hdc τpos.le) _))⟩

lemma known_past : known ⊆ past := sector_mono (by darith) (by darith)

lemma past_buffer : past ⊆ buffered := sector_mono (by darith) (by darith)

lemma Sound.startSector (h : Sound) (ha : a ∈ Set.Icc 0 5) (hc : c ∈ Set.Ico 1 2) :
    Start (sector a c) := by
  have down {x y : V 4} (he : Earlier x y) (hx : x ∈ slab) (hy : y ∈ sector a c) :
      x ∈ sector a c :=
    ⟨hx, hy.2.imp (h.side_mono ha hx hy.1 he) (he.time.trans ·)⟩
  refine ⟨fun _ hx => hx.1, down, ?_, ?_⟩
  · exact closed_slabTo.inter ((isClosed_le h.sideFine.cd.continuous continuous_const).union
      (isClosed_le (continuous_apply 0) continuous_const))
  intro x hx
  let t := crossing - c*τ
  have ht : firstTime < t :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hc.2 τpos) _
  rcases lt_or_ge (x 0) t with hx' | hx'
  · have ht' : t ≤ topTime := by
      have hp : 0 < c := one_pos.trans_le hc.1
      unfold t topTime
      darith [h.cross, mul_pos hp τpos]
    have hs := start_slabTo ht ht'
    exact (hs.unique x ⟨hx.1.1,hx'.le⟩).mono fun _ hy => ⟨hs.sub hy, Or.inr hy.2⟩
  · exact ((start_shadow hx.1 (ht.trans_le hx')).unique x (mem_shadow hx.1)).mono
      fun _ hy => down hy.2 hy.1 hx

lemma Sound.startPast (h : Sound) : Start past :=
  h.startSector ⟨by darith, by darith⟩ ⟨by darith, by darith⟩

lemma Sound.startKnown (h : Sound) : Start known :=
  h.startSector ⟨by darith, by darith⟩ ⟨by darith, by darith⟩

lemma Sound.startBuffer (h : Sound) : Start buffered :=
  h.startSector ⟨by darith, le_rfl⟩ ⟨le_rfl, by darith⟩

end
end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Start

variable [UIdx] {s : Set (V 4)} {f g : Fld E}

lemma eq_pds (hs : Start s) (hf : Fine f) (hg : Fine g) (e : s.EqOn f g) (l : Word) :
    s.EqOn (pds l f) (pds l g) := by
  intro x hx
  rw [← pdsWithin_eq_pds hs.unique hx hf.low,
    ← pdsWithin_eq_pds hs.unique hx hg.low]
  exact e.pdsWithin l hx

lemma eq_pd (hs : Start s) (hf : Fine f) (hg : Fine g) (e : s.EqOn f g) (i : Fin 4) :
    s.EqOn (pd i f) (pd i g) :=
  hs.eq_pds hf hg e [i]

lemma eq_parts (hs : Start s) (hf : Fine f) (hg : Fine g) (e : s.EqOn f g) :
    s.EqOn (parts f) (parts g) :=
  fun _ hx => funext fun i => hs.eq_pd hf hg e i hx

end Start

variable {s : Zone} {p v : ℝ}

lemma Spot.eqOn {f g : HF E} (hf : Spot s p v f) (hs : Ev (Start s)) (hg : Ev (Fine g))
    (e : Ev (s.EqOn f g)) : Spot s p v g :=
  ⟨hg, fun l x hx => (hf.est l x hx).congr
    (filter_all _ => (¡hs).eq_pds ¡hf.fine ¡hg ¡e l ¡hx)⟩

/-! ## Marking the matching region -/

section
omit [Setup]

/-- Transition on an interval of length d starting at t. -/
def ramp (t d : ℝ) : Fld ℝ :=
  fun x => Real.smoothTransition (d⁻¹ * (x 0 - t))

lemma ramp_zero {t d : ℝ} (hd : 0 < d) (hx : x 0 ≤ t) : ramp t d x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le) (sub_nonpos.mpr hx))

lemma ramp_one {t d : ℝ} (hd : 0 < d) (hx : t + d ≤ x 0) : ramp t d x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_inv_mul_iff₀ hd).mpr (by rarith [hx]))

lemma fine_ramp (t d : ℝ) : Fine (ramp t d) where
  cd := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).sub contDiff_const))
  periodic x k := by simp only [ramp, lat, Pi.add_apply, tx_zero, add_zero]

end

section
variable [UIdx] [Load]

/-- One over the region used for matching, zero outside the buffered region
(on the slab). -/
def badge : Fld ℝ := fun x =>
  1 - Real.smoothTransition (side x - 4) * ramp mark (τ/4) x

lemma badge_one (hx : x ∈ past) : badge x = 1 := by
  rcases hx.2 with h|h
  · rw [badge, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, sub_zero]
  · have hz := ramp_zero (t := mark) (d := τ/4) (div_pos τpos (by rarith)) h
    rw [badge,hz,mul_zero,sub_zero]

lemma Loaded.badge_zero (h : Loaded) (hx : x ∈ slab) (hn : x ∉ buffered) :
    badge =ᶠ[𝓝 x] 0 := by
  have hs : 5 < side x := lt_of_not_ge fun hs => hn ⟨hx,.inl hs⟩
  have ht : crossing - 1*τ < x 0 := lt_of_not_ge fun ht => hn ⟨hx,.inr ht⟩
  filter_upwards [h.sideFine.cd.continuous.continuousAt.eventually (lt_mem_nhds hs),
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousAt.eventually (lt_mem_nhds ht)]
    with y (hy₁ : 5 < side y) (hy₂ : crossing - 1*τ < y 0)
  have ht' : ramp mark (τ/4) y = 1 :=
    ramp_one (div_pos τpos (by rarith)) (by unfold mark; darith [hy₂])
  rw [badge, Real.smoothTransition.one_of_one_le (by rarith [hy₁]), ht', one_mul]
  exact sub_self _

lemma Loaded.fine_badge (h : Loaded) : Fine badge :=
  (Fine.const 1).sub (Fine.bi biMul
    ((h.sideFine.sub (.const 4)).post (fun _ => Real.smoothTransition.contDiffAt))
    (fine_ramp mark (τ/4)))

end

lemma Inputs.badgeFamily [UIdx] (h : Inputs) : Family (vary badge) :=
  (Family.fixed (.const 1)).sub (Family.bi biMul
    ((h.sideFamily.sub (.fixed (.const 4))).post
      (fun _ _ => Real.smoothTransition.contDiffAt))
    (.fixed (fine_ramp mark (τ/4))))

omit [Setup] in
lemma transition_safe (B : Budget) (x : Hy ℝ) :
    AllJetAt B 1 Real.smoothTransition x := by
  rcases ev_or.mp (.of_forall (lt_or_ge x 0)) with h | h
  · exact AllJetAt.zero.congr (h.mono fun hi =>
      (gt_mem_nhds hi).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le)
  rcases ev_or.mp (.of_forall (lt_or_ge 1 x)) with h' | h'
  · have k : AllJetAt B 1 (fun _ => (1 : ℝ)) x := AllJetAt.const (by simp only [norm_one]; exact .refl _)
    exact k.congr
      (h'.mono fun hi =>
        (lt_mem_nhds hi).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le)
  · exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiffAt)
      (ev_and.mpr ⟨h,h'⟩)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Spot.unit_tilt {f : HF E} (hf : Spot s p 0 f) {x : Hy (V 4)} (hx : Ev (x ∈ s)) :
    TiltAt loss 1 (fun _ => w ^ (-p)) f x := by
  simpa only [Real.rpow_zero] using hf.tilt hx

lemma Spot.of_unit_tilt {f : HF E} (hf : Ev (Fine f))
    (h : ∀ x : Hy (V 4), Ev (x ∈ s) → TiltAt loss 1 (fun _ => w ^ (-p)) f x) :
    Spot s p 0 f :=
  .ofTilt hf (by simp only [Real.rpow_zero]; exact h)

lemma Spot.transition {f : HF ℝ} (hf : Spot s p 0 f) :
    Spot s p 0 (fun y => Real.smoothTransition (f y)) :=
  .of_unit_tilt (hf.fine.mono fun hi => hi.post fun _ => Real.smoothTransition.contDiffAt)
    (fun _ hx => (hf.unit_tilt hx).post (transition_safe _ _))

lemma spot_ramp (t : Hy ℝ) {d : Hy ℝ} (hd : Size (-p) d⁻¹) :
    Spot s p 0 (ramp t d) := by
  apply Spot.of_unit_tilt (.of_forall (fine_ramp _ _))
  intro x _
  apply TiltAt.post_centered _ (transition_safe _ _)
  have hc := TiltAt.coord (x := x) (b := loss) (R := (fun _ => w ^ (-p)))
    (.of_forall fun _ => (wppos _).ne') 0
  have hb := hc.const_smul (Size.real.mp hd)
  simp only [← mul_sub, sub_sub_sub_cancel_right]
  have h [UIdx] : w^(-p) * (w^(-p))⁻¹ = 1 := mul_inv_cancel₀ (wppos _).ne'
  simpa only [h, smul_eq_mul] using hb

lemma inv_wp [UIdx] (a : ℝ) : (w ^ a)⁻¹ = w ^ (-a) :=
  (Real.rpow_neg wpos.le a).symm

omit [Setup] in
lemma q₀_pos : 0 < q₀ := by unfold q₀; darith

lemma b_le_q₀ : b ≤ q₀ := by unfold q₀; darith [Setup.b_le]

lemma spotBadge [Ready] [Pick] : Spot slab q₀ 0 badge := by
  have hs := (spotSide.sub (.const (.const 4))).transition
  have hd : Size (-q₀) (τ / 4)⁻¹ := by
    simp only [τ, inv_div]
    simp only [div_eq_mul_inv, inv_wp]
    toll [Size.wp (-b), Size.const (4 : ℝ), b_le_q₀]
  have hr : Spot slab q₀ 0 (ramp mark (τ/4)) := spot_ramp _ hd
  unfold badge
  toll [Spot.const (p := q₀) (s := slab) (Size.const (1 : ℝ)),hs,hr]

/-! ## Composition at background regularity -/

/-- Jets controlled through n derivatives; higher derivatives
cost p in the exponent. These are ordinary bounds without the
budget of subpower losses; for the regular background scale. -/
def SeasonAt (p : ℝ) (n : ℕ) (f : HF E) (x : Hy (V 4)) : Prop :=
  ∀ (l : Word), l.length ≤ n →
    TiltAt Budget.base 1 (fun _ => w ^ (-p)) (pds l f) x

lemma rate_nz (p : ℝ) : Ev (∀ _ : Fin 4, w ^ (-p) ≠ 0) :=
  .of_forall fun _ => (wppos _).ne'

lemma Tame.season {x : Hy (V 4)} {f : HF E}
    (hf : Tame s f) (hx : Ev (x ∈ s)) (hc : Ev (ContDiffAt ℝ ∞ f x)) :
    SeasonAt q₀ 20 f x :=
  fun _ => hf.tilt hx hc

namespace SeasonAt
variable {n m : ℕ} {f g : HF E} {x : Hy (V 4)} {p' : ℝ}

lemma tilt (h : SeasonAt p n f x) :
    TiltAt Budget.base 1 (fun _ => w ^ (-p)) f x :=
  h [] (Nat.zero_le _)

lemma zero_iff :
    SeasonAt p 0 f x ↔ TiltAt Budget.base 1 (fun _ => w ^ (-p)) f x := by
  refine ⟨tilt,fun h l hl => ?_⟩
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)]
  exact h

lemma val (h : SeasonAt p n f x) : ‖f x‖ ≲ 1 :=
  Budget.bound_base.mp h.tilt.val

lemma jet (h : SeasonAt p n f x) : JetAt Budget.base n 1 f x :=
  .of_std_pds (h.tilt.cd n) (fun l hl => (h l hl).val)

lemma mono (h : SeasonAt p n f x) (hm : m ≤ n) : SeasonAt p m f x :=
  fun l hl => h l (hl.trans hm)

lemma rate (h : SeasonAt p n f x) (hp : p ≤ p') : SeasonAt p' n f x :=
  fun l hl => (h l hl).mono_rate fun _ => .of_le
    (.of_forall (wppos _).le) (.of_forall (wple (neg_le_neg hp)))

lemma congr (h : SeasonAt p n f x) (e : Ev (g =ᶠ[𝓝 x] f)) : SeasonAt p n g x :=
  fun l hl => (h l hl).congr (e.mono fun he => he.pds _)

lemma congr_point (h : SeasonAt p n f x) {y : Hy (V 4)} (e : Ev (x = y)) :
    SeasonAt p n f y :=
  fun l hl => (h l hl).congr_point e

protected lemma pds (h : SeasonAt p n f x) (l : Word) (hm : m + l.length ≤ n) :
    SeasonAt p m (pds l f) x :=
  fun k hk => by
    simp only [← pds_append]
    exact h _ (by rw [List.length_append]; exact (Nat.add_le_add_right hk _).trans hm)

protected lemma pd (h : SeasonAt p (n+1) f x) (i : Fin 4) :
    SeasonAt p n (pd i f) x :=
  h.pds [i] (by exact le_rfl)

lemma succ
    (h : TiltAt Budget.base 1 (fun _ => w ^ (-p)) f x)
    (hd : ∀ i, SeasonAt p n (pd i f) x) : SeasonAt p (n+1) f x := by
  intro l hl
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l i _ =>
    rw [List.length_append] at hl
    simp only [pds_append]
    exact hd i _ (Nat.le_of_succ_le_succ hl)

lemma center (h : SeasonAt p (n+1) f x) :
    TiltAt Budget.base (w ^ (-p))⁻¹ (fun _ => w ^ (-p)) (fun y => f y - f x) x :=
  .centered_of_pd h.tilt.nz h.tilt.cd fun i =>
    (h.pd i).tilt.mono (.of_abs_le (.of_forall (by
      intro _; rw [inv_mul_cancel₀ (wppos _).ne'])))

lemma const {c : Hy E} (hc : ‖c‖ ≲ 1) :
    SeasonAt p n (fun _ => c) x := by
  intro l _
  by_cases hl : l = []
  · subst l
    exact TiltAt.const (rate_nz p) (Budget.bound_base.mpr hc)
  · exact (TiltAt.zero (rate_nz p)).congr
      (.of_forall (Eventually.of_forall fun _ => pds_const hl _))

omit [Setup] in
private lemma finiteJet (k : ℕ) : (k : ℕ∞ω) ≠ ∞ :=
  fun h => ENat.natCast_ne_top k (WithTop.coe_injective h)

lemma pair {g : HF F} (hf : SeasonAt p n f x) (hg : SeasonAt p n g x) :
    SeasonAt p n (fun y => (f y,g y)) x := by
  intro l hl
  apply ((hf l hl).prodMk (hg l hl)).congr
  filter_upwards [hf.tilt.cd l.length,hg.tilt.cd l.length] with _ hf hg
  filter_upwards [hf.eventually (finiteJet _), hg.eventually (finiteJet _)]
    with _ hf hg using pds_prodMk hf hg

lemma pi {ι : Type} [Fintype ι] {f : Hy (ι → Fld E)}
    (hf : ∀ i, SeasonAt p n (f i) x) : SeasonAt p n (fun y i => f i y) x := by
  intro l hl
  apply (TiltAt.pi (f := fun y i => pds l (f i) y) (rate_nz p)
    (fun i => hf i l hl)).congr
  filter_upwards [eventually_all.mpr (fun i => (hf i).tilt.cd l.length)] with _ hi
  filter_upwards [eventually_all.mpr (fun i => (hi i).eventually (finiteJet _))]
    with _ hi using pds_pi hi

omit [Setup] in
private lemma pdCompGerm {f : Fld E} {g : E → F} {x : V 4}
    (hf : ContDiffAt ℝ (1 : ℕ) f x) (hg : ContDiffAt ℝ (1 : ℕ) g (f x)) (i : Fin 4) :
    pd i (fun y => g (f y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ g (f y) (pd i f y)) := by
  filter_upwards [hf.eventually (finiteJet _),
    hf.continuousAt.eventually (hg.eventually (finiteJet _))]
    with _ hf hg using pd_comp (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)

lemma post {g : Hy (E → F)} (hf : SeasonAt p n f x)
    (hg : AllJetAt Budget.base 1 g (f x)) : SeasonAt p n (fun y => g (f y)) x := by
  induction n generalizing E with
  | zero => exact zero_iff.mpr (hf.tilt.post hg)
  | succ n ih =>
    apply succ (hf.tilt.post hg)
    intro i
    have h := (hf.mono (Nat.le_succ n)).pair (hf.pd i)
    have hid := AllJetAt.id h.tilt.val
    have ha := hid.fst.comp_left hg.fderiv
    have hb := ha.clm_apply hid.snd
    simp only [mul_one] at hb
    exact (ih h hb).congr
      (filter_all _ => pdCompGerm ¡(hf.tilt.cd 1) ¡((hg 1).cd) i)

lemma postWithin {g : E → F} (hf : SeasonAt p n f x)
    {P : E → Prop} (hh : Within P (f x)) (hg : ∀ z, P z → ContDiffAt ℝ ∞ g z) :
    SeasonAt p n (fun y => g (f y)) x := by
  obtain ⟨s,hs,hP,he⟩ := hh
  exact hf.post (.of_compact hs (fun z hz => hg z (hP z hz)) he)

lemma smooth [FiniteDimensional ℝ E] {g : E → F} (hf : SeasonAt p n f x)
    (hg : ContDiff ℝ ∞ g) : SeasonAt p n (fun y => g (f y)) x := by
  obtain ⟨c,hc⟩ := bound_one_iff.mp hf.val
  apply hf.post (.of_compact (isCompact_closedBall (0:E) c)
    (fun _ _ => hg.contDiffAt) ?_)
  simpa only [Metric.mem_closedBall, dist_zero_right, abs_norm] using hc

lemma lin (hf : SeasonAt p n f x) (L : E →L[ℝ] F) :
    SeasonAt p n (fun y => L (f y)) x :=
  hf.post ((AllJetAt.id hf.tilt.val).map L)

lemma add (hf : SeasonAt p n f x) (hg : SeasonAt p n g x) :
    SeasonAt p n (fun y => f y + g y) x :=
  have hi := AllJetAt.id (hf.pair hg).tilt.val
  (hf.pair hg).post (hi.fst.add hi.snd)

lemma sub (hf : SeasonAt p n f x) (hg : SeasonAt p n g x) :
    SeasonAt p n (fun y => f y - g y) x :=
  have hi := AllJetAt.id (hf.pair hg).tilt.val
  (hf.pair hg).post (hi.fst.sub hi.snd)

lemma centered (hf : SeasonAt p n f x) : SeasonAt p n (fun y => f y - f x) x :=
  hf.sub (.const hf.val)

/-- Composition when the inner jet is centered-tame at the right scale.
Even for n=0 one needs the displacement estimate. -/
lemma compCore {u : HF (V 4)} (hf : SeasonAt p n f (u x))
    (hc : TiltAt Budget.base (w ^ (-p))⁻¹ (fun _ => w ^ (-p))
      (fun y => u y - u x) x)
    (hd : ∀ i m, m+1 ≤ n → SeasonAt p m (pd i u) x) :
    SeasonAt p n (fun y => f (u y)) x := by
  have hu : Ev (ContDiffAt ℝ (1 : ℕ) u x) := (hc.cd 1).mono fun h => by
    simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := u x))
  induction n generalizing f with
  | zero =>
    exact zero_iff.mpr (hf.tilt.comp_coord hc.nz fun i => hc.apply i)
  | succ n ih =>
    apply succ (hf.tilt.comp_coord hc.nz fun i => hc.apply i)
    intro j
    have hi (i) := ih (hf.pd i) (fun k m hm => hd k m (Nat.le_succ_of_le hm))
    have h := (hd j n le_rfl).pair (pi (f := fun i y => pd i f (u y)) hi)
    have hid := AllJetAt.id h.tilt.val
    apply congr (post (g := fun z => ∑ i : Fin 4, z.1 i • z.2 i) h (.sum ?_))
    · filter_upwards [hu,hf.tilt.cd 1] with _ hu hf
      simpa only [fderiv_apply_eq_sum_pd] using pdCompGerm hu hf j
    · intro i _
      simpa only [mul_one] using (hid.fst.apply i).smul (hid.snd.apply i)

lemma comp {u : HF (V 4)} (hf : SeasonAt p (n+1) f (u x))
    (hu : SeasonAt p (n+1) u x) : SeasonAt p (n+1) (fun y => f (u y)) x :=
  hf.compCore hu.center (fun i _ hm => (hu.mono hm).pd i)

lemma comp_centered {u : HF (V 4)} (hf : SeasonAt p (n+1) f (u x))
    (hu : SeasonAt p (n+1) (fun y => u y - u x) x) :
    SeasonAt p (n+1) (fun y => f (u y)) x := by
  apply hf.compCore
  · simpa only [sub_self, sub_zero] using hu.center
  · intro i m hm
    exact ((hu.mono hm).pd i).congr (.of_forall
      (Eventually.of_forall fun _ => (pd_sub_const _).symm))

omit [Setup] in
private lemma pdTranslate {a : V 4} (l : Word) (f : Fld E) :
    pds l (fun y => f (a+y)) = fun y => pds l f (a+y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons,ih]
    funext y
    rw [pds_cons,pd,fderiv_comp_add_left]
    rfl

lemma translate (a : Hy (V 4)) (hf : SeasonAt p n f (a+x)) :
    SeasonAt p n (fun y => f (a+y)) x := by
  intro l hl
  simp only [pdTranslate]
  exact (hf l hl).translate a

lemma ofAll (hp : 0 ≤ p) (hf : AllJetAt Budget.base 1 f x) :
    SeasonAt p n f x :=
  fun l _ => .of_all (hf.pds l) fun _ => .of_le (.of_forall zero_le_one)
    (.of_forall (by intro _; simpa only [Real.rpow_zero] using wple (neg_nonpos.mpr hp)))

lemma displacement (hp : 0 ≤ p) : SeasonAt p n (fun y => y - x) x := by
  apply ofAll hp
  have h : AllJetAt Budget.base 1 (fun y => y) (-x+x) :=
    .id (by simp only [neg_add_cancel]; exact .const _)
  simpa only [neg_add_eq_sub] using h.comp_add_left (-x)

/-- Small smooth backgrounds also have background regularity if
the cost of n derivatives stays small. -/
lemma ofSpot {v : ℝ} (hf : Spot s p v f)
    (hp : 0 ≤ p) (hv : p*n < v) (hx : Ev (x ∈ s)) :
    SeasonAt p n f x := by
  intro l hl
  refine ⟨rate_nz p,(hf.tilt hx |>.pds l).cd, ?_⟩
  intro k
  simp only [← pds_append, one_mul, TiltAt.prod_map_const]
  have hi : -p * k.length < v - p*(k++l).length := by
    rw [List.length_append, Nat.cast_add, mul_add, neg_mul]
    rarith [hv,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hp]
  exact .of_le (.of_forall (norm_nonneg _))
    (((hf.est _ x hx).test hi).mono fun he => by
      rwa [Real.rpow_mul_natCast wpos.le] at he)

end SeasonAt

namespace SeasonAt
open Size.Extensions
variable {x : Hy (V 4)} {u : HF (V 4)} {A : HF (V 4 →L[ℝ] V 4)}

omit [Setup] in
private lemma jetFlow
    (hu : Ev (u x = 0)) (ha : AllJetAt Budget.base 1 A 0)
    (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt u (A (u y)) y)) :
    AllJetAt Budget.base 1 u x := by
  have hv : ‖u x‖ ≲[Budget.base] 1 :=
    .of_abs_le (hu.mono fun h => by rw [h,norm_zero,abs_zero]; exact abs_nonneg _)
  intro k
  induction k with
  | zero =>
    exact .of_order_zero (hd.mono fun hi =>
      contDiffAt_zero.mpr ⟨_,hi,fun _ h => h.continuousAt.continuousWithinAt⟩) hv
  | succ k ih =>
    have ha' := (ha k).congr_point (hu.mono fun h => h.symm)
    exact (ih.comp_left ha' (.const _)).of_hasFDerivAt hv hd

omit [Setup] in
private lemma rateFlow {u : Fld (V 4)} {A : Fld (V 4 →L[ℝ] V 4)} {x : V 4}
    (hd : ∀ᶠ y in 𝓝 x, HasFDerivAt u (A (u y)) y) {r : ℝ} (hr : r ≠ 0) :
    let v := fun y => r • (u (x + r⁻¹ • y) - u x)
    ∀ᶠ y in 𝓝 0, HasFDerivAt v (A (u x + r⁻¹ • v y)) y := by
  have ht : Tendsto (fun y => x + r⁻¹ • y) (𝓝 0) (𝓝 x) := by
    simpa only [id_eq, smul_zero, add_zero] using
      ((tendsto_id (α := V 4) (x := 𝓝 0)).const_smul r⁻¹).const_add x
  filter_upwards [ht.eventually hd] with y hy
  rw [inv_smul_smul₀ hr, add_sub_cancel]
  have h := hy.comp y (((hasFDerivAt_id y).const_smul r⁻¹).const_add x)
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h
  have h' := (h.sub_const (u x)).const_smul r
  rw [smul_inv_smul₀ hr] at h'
  exact h'

private lemma tiltFlow (ha : TiltAt Budget.base 1 (fun _ => w ^ (-p)) A (u x))
    (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt u (A (u y)) y)) :
    TiltAt Budget.base (w ^ (-p))⁻¹ (fun _ => w ^ (-p)) (fun y => u y - u x) x := by
  have hp : Ev (w ^ (-p) ≠ 0) := .of_forall (wppos _).ne'
  apply (TiltAt.iso_zoom_iff hp).mpr
  have hh := jetFlow (u := (fun y =>
      w ^ (-p) • (u (x + (w ^ (-p))⁻¹ • y) - u x))) (x := 0)
    (.of_forall (by intro _; rw [smul_zero, add_zero, sub_self, smul_zero]))
    ((TiltAt.iso_zoom_iff hp).mp ha)
    (hd.mono fun h => rateFlow h (wppos _).ne')
  have hh' := hh.const_smul (.refl (w ^ (-p))⁻¹)
  simp only [mul_one] at hh'
  exact hh'.congr (hp.mono fun hn => Eventually.of_forall fun _ => (inv_smul_smul₀ hn _).symm)

lemma of_flow {n : ℕ} (hp : 0 ≤ p) (ha : SeasonAt p n A (u x))
    (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt u (A (u y)) y)) :
    SeasonAt p (n+1) (fun y => u y - u x) x := by
  have hc := tiltFlow ha.tilt hd
  have hv : (w ^ (-p))⁻¹ ≲[Budget.base] 1 := by
    simp only [inv_wp, neg_neg]
    exact .of_le (.of_forall (wppos _).le) (.of_forall (by
      intro _; simpa only [Real.rpow_zero] using wple hp))
  have h (m : ℕ) (hm : m ≤ n) (i : Fin 4) : SeasonAt p m (pd i u) x := by
    induction m using Nat.strong_induction_on generalizing i with
    | h m ih =>
      have h' := (ha.mono hm).compCore hc
        (fun j k hk => ih k hk ((Nat.le_succ k).trans (hk.trans hm)) j)
      exact (h'.lin (ContinuousLinearMap.apply ℝ _ (Pi.single i 1))).congr
        (hd.mono fun hi => hi.mono fun y hy => by rw [pd, hy.fderiv]; rfl)
  exact succ (hc.mono hv) fun i =>
    (h n le_rfl i).congr (.of_forall (Eventually.of_forall fun _ => pd_sub_const _))

lemma parts {n : ℕ} {f : HF E} (hf : SeasonAt p (n+1) f x) :
    SeasonAt p n (CEFE.parts f) x :=
  pi (f := fun i => pd i f) hf.pd

protected lemma jacmat {n : ℕ} (hu : SeasonAt p (n+1) u x) :
    SeasonAt p n (jacmat u) x :=
  (hu.parts.lin (show (Fin 4 → V 4) →L[ℝ] Mtx from
    (show IsLinearMap ℝ (fun a : Fin 4 → V 4 => Matrix.of fun i j => a j i)
      from ⟨fun _ _ => rfl,fun _ _ => rfl⟩).tubeCL))

omit [Setup] in
private lemma inverseJac {u f : Fld (V 4)} {x : V 4}
    (hf : DifferentiableAt ℝ f (u x)) (hu : DifferentiableAt ℝ u x)
    (he : f ∘ u =ᶠ[𝓝 x] id) :
    HasFDerivAt u (mulVecB (jacmat f (u x))⁻¹) x := by
  have hi : jacmat f (u x) * jacmat u x = 1 := by
    rw [← jacmat_comp hf hu, ← jacmat_id (z := x)]
    exact Matrix.ext fun i j => congrFun (he.pd j).eq_of_nhds i
  rw [Matrix.inv_eq_right_inv hi,
    show mulVecB (jacmat u x) = fderiv ℝ u x from
      ContinuousLinearMap.ext fun v => by rw [mulVecB_apply,jacmat_mulVec]]
  exact hu.hasFDerivAt

end SeasonAt

omit [Setup] in
lemma within_det {m : Hy Mtx} (hm : ‖m‖ ≲ 1) (hd : 1 ≲ m.det) :
    Within (fun z => z.det ≠ 0) m := by
  obtain ⟨b,hb⟩ := bound_one_iff.mp hm
  obtain ⟨c,_,hc⟩ := hd
  refine ⟨_, (isCompact_closedBall (0:Mtx) b).inter_right
    (isClosed_le (continuous_const (y := |(1:ℝ)|))
      (continuous_const (y := c) |>.mul continuous_id.matrix_det.abs)), ?_,
    ev_and.mpr ⟨by simpa only [Metric.mem_closedBall,dist_zero_right,abs_norm] using hb,hc⟩⟩
  rintro z ⟨_,hz⟩ he
  change |1| ≤ c * |z.det| at hz
  rw [he,abs_zero,mul_zero,abs_one] at hz
  exact zero_lt_one.not_ge hz

lemma SeasonAt.inverse {n : ℕ} {u f : HF (V 4)} {x : Hy (V 4)}
    (hf : SeasonAt p (n+1) f (u x)) (hp : 0 ≤ p)
    (hd : 1 ≲ (jacmat f (u x)).det)
    (hu : Ev (ContDiffAt ℝ (1 : ℕ) u x))
    (he : Ev (f ∘ u =ᶠ[𝓝 x] id)) :
    SeasonAt p (n+1) (fun y => u y - u x) x := by
  apply of_flow hp ((hf.jacmat.postWithin (within_det hf.jacmat.val hd)
    (fun _ h => contDiffAt_matrix_inv h)).lin mulVecB)
  filter_upwards [hu, hf.tilt.cd 1, he] with _ hu hf he
  filter_upwards [hu.eventually (finiteJet _),
    hu.continuousAt.eventually (hf.eventually (finiteJet _)), eventually_eventually_nhds.mpr he]
    with _ hu hf he using inverseJac (hf.differentiableAt one_ne_zero)
      (hu.differentiableAt one_ne_zero) he

/-! ## Blanketing an operation defined near a compact set

Useful because we work with globally smooth field representatives. -/

section
omit [Setup]
variable {K : Set E} {f : E → F}

open Classical in
/-- Replace an operation, if possible, by an operation globally
smooth and compactly supported, agreeing near K. -/
@[no_expose] def blanket (K : Set E) (f : E → F) : E → F :=
  if h : ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    ∀ x ∈ K, g =ᶠ[𝓝 x] f then h.choose else 0

lemma blanket_cd : ContDiff ℝ ∞ (blanket K f) := by
  unfold blanket
  split
  · rename_i h; exact h.choose_spec.1
  · exact contDiff_const

lemma blanket_compact : HasCompactSupport (blanket K f) := by
  unfold blanket
  split
  · rename_i h; exact h.choose_spec.2.1
  · exact .zero

lemma blanket_agree [FiniteDimensional ℝ E] {U : Set E} (hk : IsCompact K)
    (hu : IsOpen U) (h : K ⊆ U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    ∀ x ∈ K, blanket K f =ᶠ[𝓝 x] f := by
  unfold blanket
  split
  · rename_i h; exact h.choose_spec.2.2
  rename_i hn
  exfalso
  apply hn
  obtain ⟨s,hs,hk',hs',hc⟩ := exists_open_between_and_isCompact_closure hk hu h
  obtain ⟨u,he,hd,hr⟩ := hs.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,ha,hb⟩ := hk.exists_forall_le' hd.continuous.continuousOn
    (a := 0) (fun x hx =>
      lt_of_le_of_ne (hr (Set.mem_range_self x)).1
        (Ne.symm (show x ∈ Function.support u by rw [he]; exact hk' hx)))
  obtain ⟨c,hcp,hca⟩ := exists_between ha
  let g x := Real.smoothTransition (u x / c) • f x
  have hz {x} (hx : x ∉ closure s) : g x = 0 := by
    have he' : u x = 0 := by
      by_contra h
      exact hx (subset_closure (he ▸ (h : x ∈ Function.support u)))
    unfold g
    rw [he',zero_div,Real.smoothTransition.zero_of_nonpos le_rfl, zero_smul]
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x => ?_), .of_support_subset_isCompact hc
    (fun _ hx => by_contra fun h => hx (hz h)), ?_⟩
  · by_cases hx : x ∈ closure s
    · exact (Real.smoothTransition.contDiff.comp (hd.div_const c)).contDiffAt.smul
        (hf _ (hs' hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((hc.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hz' => hz hz')
  · intro x hx
    filter_upwards [hd.continuous.continuousAt.eventually
      (lt_mem_nhds (hca.trans_le (hb x hx)))] with y (hy : c < u y)
    unfold g
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hcp).mpr hy.le), one_smul]

end

/-! ## Sharpening via interpolation on an anisotropic halo -/

lemma loss_limit {x A : Hy ℝ}
    (h : ∀ c < (0:ℝ), x ≲[loss] A * w ^ c) : x ≲[loss] A := by
  have hh : Size 0 (x / A) := size_of_lt fun c hc => Size.real.mpr (by ugrow [h c hc])
  have hr : x / A ≲[loss] 1 := by simpa only [Real.rpow_zero] using Size.real.mp hh
  ugrow [hr,h (-1) (by rarith)]

private lemma polishJet {P : Hy (V 4) → Prop} (hp : InterpCone loss P 0 1)
    (D : ℝ) {f : HF E} {A : Hy ℝ}
    (hv : ∀ z : Hy (V 4), P z → ‖f z‖ ≲[loss] A)
    (hb : ∀ z : Hy (V 4), P z → AllJetAt loss (A*w^D) f z) :
    AllJetAt loss A f 0 := by
  intro k
  refine ⟨(hb 0 hp.mem k).cd, loss_limit fun c hc => ?_⟩
  have hi : ∀ᶠ σ in 𝓝[<] (1:ℝ), c < D + -D * σ :=
    (continuous_const.add (continuous_const.mul continuous_id))
      |>.continuousAt.continuousWithinAt |>.tendsto.eventually
        (lt_mem_nhds (by change c < D + -D * 1; simpa only [mul_one, add_neg_cancel]))
  obtain ⟨σ,hs,hs₀,hs₁⟩ := (hi.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hv' (z : Hy (V 4)) (hz : P z) : ‖f z‖ ≲[loss] A*w^D*w^(-D) := by
    simpa only [mul_assoc, ← wp_add, add_neg_cancel, Real.rpow_zero, mul_one] using hv z hz
  have h := (hp.all_gain hv' hb (.of_forall (wppos _).le) hs₀.le hs₁ k).bound
  simp only [← wp_mul, mul_assoc, ← wp_add] at h
  exact h.trans (.mul (.refl _) (wp_bound hs.le))

open Metric in
private lemma zoom_ball [UIdx] {x R : V 4} {t r : ℝ}
    (hx : x ∈ slabTo t) (hp : 0 < R 0) (hr : 0 < r)
    (hw : 4*r ≤ (t - firstTime) * R 0) :
    ∃ u : V 4, ‖0-u‖ ≤ r ∧ ∀ z ∈ ball u r ∪ segment ℝ u 0,
      ‖z‖ ≤ 2*r ∧ x + R⁻¹ * z ∈ slabTo t := by
  have hl := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) hp.le
  have hh := mul_nonneg (sub_nonneg.mpr hx.2) hp.le
  rw [show t - firstTime = (t - x 0) - (firstTime - x 0)
    by rw [sub_sub_sub_cancel_right], sub_mul] at hw
  obtain ⟨c,hc,hcl,hch⟩ : ∃ c : ℝ, |c| ≤ r ∧ (firstTime - x 0) * R 0 ≤ c-r ∧
      c+r ≤ (t-x 0) * R 0 := by
    rcases le_total (2*r) ((t-x 0)*R 0) with h | h
    · exact ⟨r,(abs_of_pos hr).le, by rarith [hl], by rarith [h]⟩
    · exact ⟨-r,by rw [abs_neg,abs_of_pos hr], by rarith [h,hw], by rarith [hh]⟩
  let u : V 4 := fun _ => c
  have hv : ‖0-u‖ ≤ r := by
    unfold u
    rwa [zero_sub, norm_neg, pi_norm_const, Real.norm_eq_abs]
  refine ⟨_,hv,fun z hz => ?_⟩
  have hb : z ∈ closedBall u r :=
    hz.elim (fun h => ball_subset_closedBall h)
      (fun h => ((convex_closedBall ..).segment_subset (mem_closedBall_self hr.le)
        (mem_closedBall_iff_norm.mpr hv)) h)
  have hd := mem_closedBall_iff_norm.mp hb
  have hn : ‖z‖ ≤ 2*r := by
    rw [← sub_zero z, two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
      (add_le_add hd ((norm_sub_rev ..).le.trans hv))
  have he : |z 0 - c| ≤ r := (norm_le_pi_norm (z-u) 0).trans hd
  refine ⟨hn,?_⟩
  change x 0 + (R 0)⁻¹ * z 0 ∈ Set.Icc firstTime t
  rw [Set.mem_Icc, ← sub_le_iff_le_add', le_inv_mul_iff₀ hp, mul_comm,
    ← le_sub_iff_add_le', inv_mul_le_iff₀ hp, mul_comm (R 0)]
  exact ⟨by rarith [hcl,(abs_le.mp he).1], by rarith [hch,(abs_le.mp he).2]⟩

variable {t : Hy ℝ}

open Metric in
private lemma zoom_cone {x R : Hy (V 4)} (hx : Ev (x ∈ slabTo t))
    (hp : Ev (0 < R 0)) (hw : 1 ≲[loss] (t-firstTime)*R 0) :
    InterpCone loss (fun z => ‖z‖ ≺[loss] 1 ∧ Ev (x + R⁻¹*z ∈ slabTo t)) 0 1 where
  mem := ⟨by simp only [norm_zero]; ugrow [], by simpa only [mul_zero, add_zero]⟩
  sub r hr hrp := by
    have hn : Ev (0 ≤ (t-firstTime)*R 0) :=
      filter_all _ => mul_nonneg (sub_nonneg.mpr ((¡hx).1.trans (¡hx).2)) (¡hp).le
    have hq : Ev (4*r ≤ (t-firstTime)*R 0) := by ugrow [hr,hw,hn]
    have he : Ev (∃ u : V 4, ‖0-u‖ ≤ r ∧ ∀ z ∈ ball u r ∪ segment ℝ u 0,
        ‖z‖ ≤ 2*r ∧ x + R⁻¹ * z ∈ slabTo t) :=
      filter_all _ => zoom_ball ¡hx ¡hp ¡hrp ¡hq
    obtain ⟨u,hu⟩ := ev_exists.mp he
    refine ⟨_, .of_le (.of_forall (norm_nonneg _)) (ev_and.mp hu).1, fun z hz => ?_⟩
    obtain ⟨hs,hm⟩ := ev_and.mp (show Ev (‖z‖ ≤ 2*r ∧ x + R⁻¹*z ∈ slabTo t)
      from filter_all _ => (¡hu).2 z ¡hz)
    exact ⟨by ugrow [hs,hr],hm⟩

/-- Sharpen an anisotropic derivative bound from a pointwise
improvement. At points in an anisotropic halo (and still on the
slab), require a bound on the value; derivatives allowed worse
by the power D. The conclusion is the sharper bound through all
standard derivatives, with the original rates.

The slab may be narrow provided its width covers inverse time
rate up to subpower losses. -/
lemma polish (D : ℝ) {A : Hy ℝ} {R x : Hy (V 4)} {f : HF E}
    (hx : Ev (x ∈ slabTo t))
    (hp : Ev (0 < R 0)) (hw : 1 ≲[loss] (t-firstTime) * R 0)
    (h : ∀ y : Hy (V 4), Ev (y ∈ slabTo t) → ‖R * (y-x)‖ ≺[loss] 1 →
      ‖f y‖ ≲[loss] A ∧ TiltAt loss (A * w^D) R f y) :
    TiltAt loss A R f x := by
  have hn := (h x hx (by simp only [sub_self, mul_zero, norm_zero]; ugrow [])).2.nz
  have hm (z : Hy (V 4)) (hz : ‖z‖ ≺[loss] 1) :
      ‖R * (x + R⁻¹*z - x)‖ ≺[loss] 1 := by
    have he : Ev (‖R * (x + R⁻¹*z - x)‖ = ‖z‖) := by
      filter_upwards [hn] with _ hn
      rw [add_sub_cancel_left, ← mul_assoc,
        show R * R⁻¹ = 1 from funext fun i => mul_inv_cancel₀ (hn i), one_mul]
    exact fun g => hz (g.trans (.of_ev_eq he))
  apply TiltAt.of_zoom hn
  apply polishJet (zoom_cone hx hp hw) D
  · exact fun z hz => (h _ hz.2 (hm z hz.1)).1
  intro z hz
  have ht := (h _ hz.2 (hm z hz.1)).2
  exact (ht.affine (hn.mono fun hn i => inv_ne_zero (hn i))).to_all fun i =>
    .of_ev_eq (hn.mono fun hn => inv_mul_cancel₀ (hn i))

def Thick (t : Hy ℝ) (p : ℝ) : Prop :=
  1 ≲[loss] (t-firstTime) * w^(-p)

lemma thick_of_gap {p' : ℝ} (h : p' ≤ p)
    (hw : w^p' ≲[loss] (t-firstTime)) : Thick t p := by
  have hm := (wp_bound h).trans hw
  have he [UIdx] : w^p * w^(-p) = 1 := by rw [← wp_add, add_neg_cancel, Real.rpow_zero]
  simpa only [he,Thick] using hm.mul (.refl (w^(-p)))

lemma thick_topTime [Ready] (hp : 0 ≤ p) : Thick topTime p := by
  apply thick_of_gap hp
  have h : Ev (1 ≤ 20 * (topTime-firstTime)) :=
    span.mono fun hs => by darith [hs.gap]
  simp only [Real.rpow_zero]
  ugrow [h]

lemma thick_mark (hp : b ≤ p) : Thick mark p := by
  apply thick_of_gap hp
  have h : Ev (w ^ b ≤ 2 * (mark-firstTime)) := .of_forall (by
    intro _
    change τ ≤ _
    unfold mark firstTime
    darith [τpos])
  have hp' : Ev (0 < w ^ b) := .of_forall (wppos _)
  ugrow [h,hp']

lemma Spot.polishTo {f : HF E} {u : ℝ}
    (hf : Spot (slabTo t) p u f) (hw : Thick t p)
    (h : ∀ x : Hy (V 4), Ev (x ∈ slabTo t) → Size v (f x)) :
    Spot (slabTo t) p v f := by
  refine .ofTilt hf.fine fun _ hx => polish (u-v) hx (.of_forall (wppos _)) hw
    (fun y hy _ => ⟨h y hy, ?_⟩)
  simp only [← wp_add, add_sub_cancel]
  exact hf.tilt hy

lemma Spot.polish [Ready] {f : HF E} {u : ℝ} (hf : Spot slab p u f)
    (hp : 0 ≤ p) (h : ∀ x : Hy (V 4), Ev (x ∈ slab) → Size v (f x)) :
    Spot slab p v f :=
  hf.polishTo (thick_topTime hp) h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
