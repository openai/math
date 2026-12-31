module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal.CausalMaximal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.GeometryOverlapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Short vacuum overlap despite weak convergence

In Rg3 we need to transfer convergence through *derivatives* for an
outgoing null pencil across the cylinder/slab seam. Here we construct
an actual gauge identification on a short but fixed window for that
purpose.

* Diamond-shaped box with Cauchy slice
* CBG overlap relation
* Probe the relation with rays: near limiting cut, any nearby matched
  pair of points has the same standard part, even the gauge derivative
  there is standard-part identity.
* Thus coverage of a fixed window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Overlap

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Lor _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Two vacuum boxes with Cauchy slice -/

lemma distance {g : Lor (flat 4)} {U} {x y : V 4} {C : ℝ} (h : g.Causal U x y)
    (hs : ∀ z ∈ U, ∀ v, g.causal z v → ‖v‖ ≤ C * v 0) :
    dist x y ≤ C * (y 0 - x 0) := by
  refine dist_pi_le_iff'.mpr fun i => ?_
  have test (L : V 4 →L[ℝ] ℝ) (hl : ∀ v, ‖v‖ ≤ C * v 0 → 0 ≤ L v) : L x ≤ L y := by
    refine h.test_le fun z hz => ⟨?_, fun v hv => ?_⟩
    · exact (cdAt_iff_contDiffAt (flat 4) line).mpr L.contDiff.contDiffAt
    · rw [jac_mulVec, L.fderiv]
      exact hl v (hs z hz v hv)
  let p (i : Fin 4) : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have aux (v : V 4) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
  have h₁ : C * x 0 + x i ≤ C * y 0 + y i :=
    test (C • p 0 + p i) fun v hv => neg_le_iff_add_nonneg'.mp
      (abs_le.mp ((aux v).trans hv)).1
  have h₂ : C * x 0 - x i ≤ C * y 0 - y i :=
    test (C • p 0 - p i) fun v hv => sub_nonneg.mpr
      (abs_le.mp ((aux v).trans hv)).2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [h₁, h₂]

section Box

def size (a : V 4) (C : ℝ) (x : V 4) : ℝ :=
  dist x a + C * |x 0|

lemma continuous_size (a : V 4) (C : ℝ) : Continuous (size a C) :=
  (continuous_id'.dist continuous_const).add
    (continuous_const.mul (continuous_apply _).abs)

def box (a : V 4) (C R d : ℝ) : Set (V 4) :=
  {x | size a C x < R ∧ -d < x 0}

lemma open_box (a : V 4) (C R d : ℝ) : IsOpen (box a C R d) :=
  (isOpen_lt (continuous_size ..) continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply _))

lemma dist_le_size {C : ℝ} (hc : 0 < C) (a x : V 4) : dist x a ≤ size a C x :=
  le_add_of_nonneg_right (mul_nonneg hc.le (abs_nonneg _))

lemma trap {a : V 4} {C R d r b : ℝ} [LimitAPI] (hc : 0 < C)
    (hr : r < R) (hb : -d < b)
    {g : Lor (flat 4)} (hs : g.StronglyCausal (box a C R d)) {p : ℝ → V 4}
    (hp : g.Ray (box a C R d) p)
    (h : ∀ t ≥ 0, size a C (p t) ≤ r ∧ b ≤ p t 0) : False := by
  let K : Set (V 4) := {x | size a C x ≤ r ∧ b ≤ x 0}
  have kc : IsClosed K :=
    (isClosed_le (continuous_size ..) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply _))
  have kk : IsCompact K :=
    (isCompact_closedBall a r).of_isClosed_subset kc fun x hx => (dist_le_size hc a x).trans hx.1
  have sub : K ⊆ box a C R d := fun _ hx => ⟨hx.1.trans_lt hr, hb.trans_le hx.2⟩
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop 0).and (hp.escapes hs kk sub)).exists
  exact hn (h t ht)

structure Boxed (g : Bichar.Met) (a : V 4) (C R d : ℝ) : Prop where
  posC : 0 < C
  posD : 0 < d
  vac : (ofSlice g).Vacuum 40 (box a C R d)
  sliced : ∀ x ∈ box a C R d, Sliced (g x)
  speed : ∀ x ∈ box a C R d, ∀ v, (ofSlice g).causal x v → ‖v‖ ≤ C * v 0

namespace Boxed

variable {g : Bichar.Met} {a : V 4} {C R d : ℝ} (h : Boxed g a C R d)
include h

lemma time : (ofSlice g).TemporalOn (fun x : V 4 => x 0) (box a C R d) :=
  temporalOn_ofSlice h.sliced

lemma meets [LimitAPI] {p : ℝ → V 4} (hp : (ofSlice g).Line (box a C R d) p) :
    ∃ t, p t 0 = 0 := by
  have str := h.time.stronglyCausal h.vac.toGoodOn
  obtain ⟨t, ht⟩ : ∃ t, 0 ≤ p t 0 := by
    by_contra! hn
    refine trap h.posC (hp.mem 0).1 (hp.mem 0).2 str hp.ray fun t ht => ?_
    refine ⟨?_, (hp.causal ht).temporal_le h.time⟩
    have hd := distance (hp.causal ht) h.speed
    rw [dist_comm] at hd
    rw [size, size, abs_of_neg (hn _), abs_of_neg (hn _)]
    linarith only [hd, dist_triangle (p t) (p 0) a]
  obtain ⟨s, hs⟩ : ∃ s, p s 0 ≤ 0 := by
    by_contra! hn
    refine trap h.posC (hp.mem 0).1 (neg_neg_of_pos h.posD) str.reverse hp.reverse.ray ?_
    intro u hu
    refine ⟨?_, (hn _).le⟩
    rw [size, size, abs_of_pos (hn _), abs_of_pos (hn _)]
    linarith only [distance (hp.causal (neg_nonpos.mpr hu)) h.speed, dist_triangle (p (-u)) (p 0) a]
  exact (isPreconnected_range ((continuous_apply 0).comp hp.continuous)).ordConnected.out
    (mem_range_self s) (mem_range_self t) ⟨hs, ht⟩

lemma pos {y : V 3} (hy : tx 0 y ∈ box a C R d) :
    ((ofSlice g).first (flat 3) (tx 0) y).PosDef := by
  change (pull (g (tx 0 y)) (jacmat (tx 0) y)).PosDef
  rw [jacmat_tx_eq_sliceIncl]
  exact (h.sliced _ hy).sliceIncl_posDef

omit h in
lemma cd {k : ℕ∞ω} {y : V 3} : CdAt (flat 3) (flat 4) k (tx 0) y :=
  (cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr (contDiffAt_const.tx contDiffAt_id)

open Cau.Maximal

variable [LimitAPI] [PathTheory] [SurfaceAPI]

def model : Model (V 3) where
  M := flat 4
  g := ofSlice g
  U := box a C R d
  vac := h.vac
  σ := tx 0
  labels := tx 0 ⁻¹' box a C R d
  cont := fun _ _ => (continuous_const.tx continuous_id').continuousAt
  markEmb := (Function.LeftInverse.isEmbedding (sp_tx 0) continuous_id'.sp
    (continuous_const.tx continuous_id')).comp IsEmbedding.subtypeVal
  determines := fun _ hy => determines_slice cd (h.pos hy)
  cauchy := {
    subset := image_preimage_subset ..
    acausal := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ _ h₁ h₂
      by_contra hn
      have := (h₁.temporal_lt h.vac.toGoodOn h.time hn).trans_le (h₂.temporal_le h.time)
      rw [tx_zero, tx_zero] at this
      exact lt_irrefl _ this
    meets := by
      intro p hp
      obtain ⟨t, ht⟩ := h.meets hp
      have e := tx_sp (p t)
      rw [ht] at e
      refine ⟨t, sp (p t), ?_, e⟩
      exact mem_preimage.mpr (e.symm ▸ hp.mem t)
  }

lemma slice : h.model.Slice where
  isOpen := (open_box ..).preimage (continuous_const.tx continuous_id')
  cd := fun _ _ => cd
  pos := fun _ hy => h.pos hy

lemma after {x : V 4} (hx : x ∈ box a C R d) : x ∈ h.model.after ↔ 0 ≤ x 0 := by
  have z {y : V 4} (hy : y ∈ h.model.surface) : y 0 = 0 := by
    rcases hy with ⟨a, _, rfl⟩
    exact tx_zero 0 a
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (z hy).ge.trans (hxy.temporal_le h.time)
  · intro hx0
    rcases h.model.split hx with ha | ha
    · exact ha
    rw [Model.after_rev] at ha
    obtain ⟨y, hy, hxy⟩ := ha
    have : x = y := by
      by_contra hn
      exact not_lt.mpr ((z hy).le.trans hx0) (hxy.temporal_lt h.vac.toGoodOn h.time hn)
    exact h.model.after_surface (this.symm ▸ hy)

end Boxed

structure Pairing (g h : Bichar.Met) (U D : Set (V 4)) (f : V 4 → V 4) : Prop where
  sub : D ⊆ U
  iso : (ofSlice g).LocalIso (ofSlice h) 40 D U f
  slice (y : V 3) : tx 0 y ∈ U → tx 0 y ∈ D ∧ f (tx 0 y) = tx 0 y
  nonneg {x} : x ∈ D → 0 ≤ x 0 → 0 ≤ f x 0
  back {x y} : x ∈ D → (ofSlice g).Causal U y x → 0 ≤ y 0 → y ∈ D
  closedGraph {x y} : x ∈ U → y ∈ U →
    (∃ᶠ p in 𝓝 (x, y), p.1 ∈ D ∧ f p.1 = p.2) → x ∈ D ∧ f x = y

open Cau.Maximal

lemma pairing [LimitAPI] [PathTheory] [GeoAPI] [NormalAPI] [SurfaceAPI] [PDE.LocalUnq] [PushAPI]
    {a C R d} {g h : Bichar.Met} (hg : Boxed g a C R d) (hh : Boxed h a C R d)
    (he : EqOn ((ofSlice g).data (tx 0)) ((ofSlice h).data (tx 0)) (tx 0 ⁻¹' box a C R d)) :
    ∃ D f, Pairing g h (box a C R d) D f := by
  have hd := Model.match_slice hg.slice hh.slice (fun _ hy => he hy.1)
  refine ⟨_, _, {
    sub := hg.model.dom_sub hh.model
    iso := (hg.model.overlap hh.model).toLocalIso
    slice := fun _ hy => ⟨(hd.mate hy hy).in_dom, hd.agree hy hy⟩
    nonneg := fun hx hx0 => ?_
    back := fun hx hyx hy0 => Model.dom_beam hx ⟨(hg.after hyx.left_mem).mpr hy0, hyx⟩
    closedGraph := fun hx hy hf => ?_
  }⟩
  · have hm := Model.mate_send hx
    exact (hh.after hm.right_mem).mp (hm.after ((hg.after (Model.dom_sub _ _ hx)).mpr hx0))
  · have hm := Model.mate_of_limit hd hx hy <| hf.mono fun p hp => by
      rw [← hp.2]
      exact Model.mate_send hp.1
    exact ⟨hm.in_dom, hm.value⟩

end Box

open Bichar Ultra

/-! ## Box through the seam -/

lemma connected_box {a : V 4} {C R d : ℝ} (ha : a 0 = 0)
    (hc : 0 < C) (hr : 0 < R) (hd : 0 < d) :
    IsConnected (box a C R d) := by
  let L : V 4 →ₗ[ℝ] ℝ := LinearMap.proj 0
  have cv : ConvexOn ℝ univ (size a C) :=
    (convexOn_univ_dist a).add (ConvexOn.smul hc.le ((convexOn_univ_norm).comp_linearMap L))
  have cv' : Convex ℝ {x | size a C x < R} := by simpa using cv.convex_lt R
  exact (cv'.inter (convex_halfSpace_gt L.isLinear _)).isConnected
    ⟨a, by simpa [size, ha], by change -d < a 0; simpa [ha]⟩

lemma boxed {p : Met} {a : V 4} {C R d : ℝ} (ha : a 0 = 0)
    (hc : 0 < C) (hr : 0 < R) (hd : 0 < d) (hp : ∀ x ∈ box a C R d, Vac p x)
    (hs : ∀ x ∈ box a C R d, ∀ v, (ofSlice p).causal x v → ‖v‖ ≤ C * v 0) :
    Boxed p a C R d where
  posC := hc
  posD := hd
  sliced := fun x hx => (hp x hx).sliced
  speed := hs
  vac := {
    toRegular := regular_ofSlice (fun x hx => (hp x hx).sliced) (open_box ..)
      (fun x hx => (hp x hx).cd.contDiffWithinAt)
    ricci := fun x hx => by rw [Mfd.ricci_flat]; exact (hp x hx).ricci
    connected := connected_box ha hc hr hd
  }

lemma Seam.sliced {g p h w x} (v : Seam g p h w x) : Sliced (g x) := by
  rw [v.conf]
  exact v.left.sliced.smul (pow_pos v.pos _)

lemma Seam.causal {g p h w x} (v : Seam g p h w x) {u} :
    (ofSlice g).causal x u ↔ (ofSlice p).causal x u := by
  change (Cone.ofSlice (g x)).causal u ↔ _
  rw [v.conf, Cone.ofSlice_smul (pow_pos v.pos _), Cone.scale_causal _ (pow_pos v.pos _)]
  rfl

lemma extend_down {K : Set (V 4)} (hk : IsCompact K) (P : V 4 → Prop)
    (h : ∀ x ∈ K, 0 ≤ x 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∃ d > 0, ∀ x ∈ K, -d < x 0 → P x := by
  let W := interior {x | P x}
  by_cases hs : K ⊆ W
  · exact ⟨1, zero_lt_one, fun x hx _ => interior_subset (hs hx)⟩
  obtain ⟨z, hz, hmax⟩ := (hk.diff (isOpen_interior (s := {x | P x}))).exists_isMaxOn
    (sdiff_nonempty.mpr hs) (continuous_apply 0).continuousOn
  have ht : z 0 < 0 := lt_of_not_ge fun ht =>
    hz.2 (mem_interior_iff_mem_nhds.mpr (h z hz.1 ht))
  refine ⟨-z 0, neg_pos.mpr ht, fun x hx ht => ?_⟩
  rw [neg_neg] at ht
  have hxw : x ∈ W := by_contra fun hn => ht.not_ge (hmax ⟨hx, hn⟩)
  exact interior_subset hxw

/-- `U`: fixed lower bound on box through nonnegative times. -/
structure Short (g p h : Met) (w : V 4 → ℝ)
    (U B D : Set (V 4)) (f : V 4 → V 4) : Prop extends Pairing p h B D f where
  include_box : ∀ x ∈ U, 0 ≤ x 0 → x ∈ B
  isOpen : IsOpen B
  seam {x} : x ∈ B → Seam g p h w x

def Slow (g : Met) (C : ℝ) (x : V 4) : Prop :=
  ∀ v, (ofSlice g).causal x v → ‖v‖ ≤ C * v 0

section

variable {a : V 4} {U : Set (V 4)} {g₀ : Met} {g p h : Hy Met}
  {w : Hy (V 4 → ℝ)} (s : Setting a U g₀ g p h w)
include s

lemma Setting.mem : a ∈ U :=
  s.nbd.self_of_nhds s.time.ge

lemma slow : ∃ C > 0, ∀ x : Hy (V 4), Near (𝓝 a) x → Ev (0 ≤ x 0) →
    Ev (∀ᶠ y in 𝓝 x, Seam g p h w y ∧ Slow p C y ∧ Slow h C y) := by
  obtain ⟨C, hc, he⟩ := (s.left.regular s.mem).sliced_near.self_of_nhds.eventually_speed
  refine ⟨C, hc, fun x hx ht => ?_⟩
  obtain ⟨lg, cg⟩ := s.left.metric s.mem hx ht
  obtain ⟨lh, ch⟩ := s.right.metric s.mem hx ht
  have he' := eventually_eventually_nhds.mpr he
  filter_upwards [s.vac hx ht, lg, lh, cg.ev he', ch.ev he'] with i hv lg lh hg hh
  filter_upwards [hv, lg.cd.continuousAt.eventually hg, lh.cd.continuousAt.eventually hh]
    with y hy hg hh
  refine ⟨hy, fun v vc => ?_, fun v vc => ?_⟩
  · have ha := hy.sliced.causal_iff.mp (hy.causal.mpr vc)
    exact hg _ ha.2 ha.1
  · have ha := hy.right.sliced.causal_iff.mp vc
    exact hh _ ha.2 ha.1

lemma seam_data :
    ∃ V' ∈ 𝓝 a, Ev (EqOn (Coord.sliceData p 0) (Coord.sliceData h 0) (tx 0 ⁻¹' V')) := by
  let P : Hy (V 4 → Prop) := fun x => x 0 = 0 →
    Coord.sliceData p 0 (sp x) = Coord.sliceData h 0 (sp x)
  have ha (x : Hy (V 4)) (hx : Near (𝓝 a) x) : Ev (P x) := by
    refine ev_imp.mpr fun ht => s.data (y := sp x) ?_
    refine hx.tendsto.congr' ?_
    filter_upwards [ht] with i hi
    exact (hi ▸ tx_sp x).symm
  obtain ⟨V', hV, he⟩ := exists_set_of_near P ha
  refine ⟨V', hV, ?_⟩
  filter_upwards [he] with i hi
  intro y hy
  simpa only [sp_tx] using hi (tx 0 y) hy (tx_zero ..)

open Metric

lemma short [LimitAPI] [PathTheory] [GeoAPI] [NormalAPI] [SurfaceAPI]
    [PDE.LocalUnq] [PushAPI] [SecondAPI] :
    ∃ W ∈ 𝓝 a, Ev (∃ B D f, Short g p h w W B D f) := by
  obtain ⟨C, hc, he⟩ := slow s
  let P : Hy (V 4 → Prop) := fun x => Seam g p h w x ∧ Slow p C x ∧ Slow h C x
  obtain ⟨S, hs, he⟩ := exists_set_of_near (fun x : V 4 => 0 ≤ x 0 → ∀ᶠ y in 𝓝 x, P y)
    (fun x hx => ev_imp.mpr (he x hx))
  obtain ⟨T, ht, hd⟩ := seam_data s
  obtain ⟨R, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs ht)
  refine ⟨{x | size a C x < R}, ?_, ?_⟩
  · exact (continuous_size a C).continuousAt (gt_mem_nhds (by simpa [size, s.time]))
  filter_upwards [he, hd] with i hs ht
  obtain ⟨d, hd, hp⟩ := extend_down (isCompact_closedBall a R) P (fun x hx => hs x (sub hx).1)
  have hb {x} (hx : x ∈ box a C R d) : x ∈ closedBall a R :=
    (dist_le_size hc a x).trans hx.1.le
  have pp (x) (hx : x ∈ box a C R d) : P x := hp x (hb hx) hx.2
  obtain ⟨D, f, hf⟩ := pairing
    (boxed s.time hc hr hd (fun x hx => (pp x hx).1.left) (fun x hx => (pp x hx).2.1))
    (boxed s.time hc hr hd (fun x hx => (pp x hx).1.right) (fun x hx => (pp x hx).2.2))
    (fun y hy => by
      have eq := ht (x := y) (sub (hb hy)).2
      have pair := (pp _ hy).1
      rw [Coord.sliceData_eq_induced pair.left.sliced,
        Coord.sliceData_eq_induced pair.right.sliced] at eq
      exact eq)
  exact ⟨_, _, _, hf, fun _ hx hx0 => ⟨hx, (neg_neg_of_pos hd).trans_le hx0⟩,
    open_box .., fun hx => (pp _ hx).1⟩

end

/-!
## Closing coverage

Assume the probing conclusion (proved further below): if a pair is near
the window, its limiting positions coincide. For now, the closedness
argument. Work in nested closed half-balls. Pairs inside are compact;
ones on the outer cylindrical boundary are excluded. Thus first projection
is both open and closed in the inner half-ball.
-/

section
open Ultra.Extensions

open Metric

def half (a : V 4) (r : ℝ) : Set (V 4) :=
  closedBall a r ∩ {x | 0 ≤ x 0}

lemma compact_half (a : V 4) (r : ℝ) : IsCompact (half a r) :=
  (isCompact_closedBall a r).inter_right (isClosed_le continuous_const (continuous_apply _))

lemma preconnected_half (a : V 4) (r : ℝ) : IsPreconnected (half a r) :=
  let L : V 4 →ₗ[ℝ] ℝ := LinearMap.proj 0
  ((convex_closedBall ..).inter (convex_halfSpace_ge L.isLinear _)).isPreconnected

lemma Short.cover {g p h w W B D f} (s : Short g p h w W B D f)
    {a : V 4} {r R : ℝ} (ha : a 0 = 0) (hr : 0 < r) (hlt : r < R)
    (sub : closedBall a R ⊆ W)
    (avoid : ∀ x ∈ D, x ∈ half a r → f x ∈ half a R → f x ∈ ball a R) :
    ∀ x ∈ half a r, x ∈ D ∧ f x ∈ half a R := by
  let Z := half a r ×ˢ half a R
  have cz := (compact_half a r).prod (compact_half a R)
  have sb : half a R ⊆ B := fun _ hx => s.include_box _ (sub hx.1) hx.2
  have sm : half a r ⊆ half a R :=
    inter_subset_inter_left _ (closedBall_subset_closedBall hlt.le)
  let S := Z ∩ {p | p.1 ∈ D ∧ f p.1 = p.2}
  have cs : IsCompact S := by
    refine cz.of_isClosed_subset (isClosed_iff_frequently.mpr ?_) inter_subset_left
    rintro ⟨x, y⟩ hf
    have hz := isClosed_iff_frequently.mp cz.isClosed _ (hf.mono fun _ hp => hp.1)
    exact ⟨hz, s.closedGraph (sb (sm hz.1)) (sb hz.2) (hf.mono fun _ hp => hp.2)⟩
  let T := Prod.fst '' S
  let U := D ∩ f ⁻¹' ball a R
  have ct : IsClosed T := (cs.image continuous_fst).isClosed
  have ou : IsOpen U :=
    s.iso.cd.continuousOn.isOpen_inter_preimage s.iso.isOpen isOpen_ball
  have tu : T ⊆ U := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, xd, e⟩, rfl⟩
    change f x = y at e
    subst y
    exact ⟨xd, avoid x xd hx hy⟩
  have ut {x} (hx : x ∈ half a r) (xu : x ∈ U) : x ∈ D ∧ f x ∈ half a R :=
    ⟨xu.1, ball_subset_closedBall xu.2, s.nonneg xu.1 hx.2⟩
  have am : a ∈ half a r := ⟨mem_closedBall_self hr.le, ha.ge⟩
  have base := s.slice (sp a)
  rw [← ha, tx_sp] at base
  obtain ⟨ad, fa⟩ := base (sb (sm am))
  have au : a ∈ U := ⟨ad, mem_preimage.mpr (by rw [fa]; exact mem_ball_self (hr.trans hlt))⟩
  intro x hx
  apply ut hx
  by_contra xn
  obtain ⟨y, hy, yu, yn⟩ := preconnected_half a r U Tᶜ ou ct.isOpen_compl
    (fun z _ => or_iff_not_imp_left.mpr fun zn zt => zn (tu zt))
    ⟨a, am, au⟩ ⟨x, hx, fun xt => xn (tu xt)⟩
  exact yn ⟨(y, f y), ⟨⟨hy, (ut hy yu).2⟩, yu.1, rfl⟩, rfl⟩

variable {a : V 4} {g p h : Hy Met} {w : Hy (V 4 → ℝ)}
  {B D : Hy (Set (V 4))} {f : Hy (V 4 → V 4)} {W : Set (V 4)}

/-- If a pair is near window then the two standard parts coincide, the
derivative has standard part identity. -/
def Probe (L : Set (V 4)) (D : Hy (Set (V 4))) (f : Hy (V 4 → V 4)) : Prop :=
  ∀ x₀ ∈ L, ∀ y₀ ∈ L, ∀ x : Hy (V 4),
    Near (𝓝 x₀) x → Near (𝓝 y₀) (f x) → Ev (0 ≤ x 0) → Ev (x ∈ D) →
    y₀ = x₀ ∧ Near (𝓝 1) (jacmat f x)

lemma close (ha : a 0 = 0) (hw : W ∈ 𝓝 a)
    (s : Ev (Short g p h w W B D f))
    (pr : ∃ L ∈ 𝓝 a, Probe L D f) :
    ∀ᶠ x₀ in 𝓝 a, ∀ x : Hy (V 4), Near (𝓝 x₀) x → Ev (0 ≤ x 0) →
      Ev (x ∈ D) ∧ Near (𝓝 x₀) (f x) ∧ Near (𝓝 1) (jacmat f x) := by
  obtain ⟨L, hl, pr⟩ := pr
  obtain ⟨R, hR, sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hw hl)
  obtain ⟨r, hr, hlt⟩ := exists_between hR
  have subr : closedBall a r ⊆ L :=
    (closedBall_subset_closedBall hlt.le).trans (sub.trans inter_subset_right)
  have avoid : Ev (∀ x ∈ D, x ∈ half a r → f x ∈ half a R → f x ∈ ball a R) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun xd => ev_imp.mpr fun hx => ev_imp.mpr fun hy => ?_
    obtain ⟨x₀, hx₀, cx⟩ := (compact_half ..).exists_near hx
    obtain ⟨y₀, hy₀, cy⟩ := (compact_half ..).exists_near hy
    obtain ⟨e, _⟩ := pr _ (subr hx₀.1) _ (sub hy₀.1).2 x cx cy hx.right xd
    subst y₀
    exact cy.tendsto (isOpen_ball.mem_nhds (closedBall_subset_ball hlt hx₀.1))
  have cover : Ev (∀ x ∈ half a r, x ∈ D ∧ f x ∈ half a R) := by
    filter_upwards [s, avoid] with i si ai
    exact si.cover ha hr hlt (sub.trans inter_subset_left) ai
  filter_upwards [ball_mem_nhds a hr] with x₀ hx₀
  intro x cx ht
  have hx : Ev (x ∈ half a r) :=
    Ev.and (cx.tendsto (mem_of_superset (isOpen_ball.mem_nhds hx₀) ball_subset_closedBall)) ht
  obtain ⟨xd, hy⟩ := ev_and.mp (hx.mp (cover.all x))
  obtain ⟨y₀, hy₀, cy⟩ := (compact_half ..).exists_near hy
  obtain ⟨e, cj⟩ := pr _ (subr (ball_subset_closedBall hx₀)) _ (sub hy₀.1).2 x cx cy ht xd
  exact ⟨xd, e ▸ cy, cj⟩

end

/-!
## Probing by rays

For a matched pair at nonnegative times, with standard parts
`x` and `y`, probe with rays through the first point. The whole ray
segment up to the slice remains in the CBG overlap. Thus in the
other metric we get rays with the same phase at the slice, through
the second point.

Consequently selected rays through `x` hit `y` — a short locus like
this forces `y = x`. But now we know not only the map value but
also the pushed covectors to standard part. Even very few probes
detect the whole matrix; the opposite-spatial-momentum pair is
particularly useful to detect the action on the time covector.
-/

def changeOf (f : V 4 → V 4) (w : V 4 → ℝ) : Change := ⟨f, w, 1⟩

namespace Short

variable {g p h w W B D f} (s : Short g p h w W B D f)
include s

lemma change {x} (hx : x ∈ D) : (changeOf f w).At g h x := by
  have nb : ∀ᶠ y in 𝓝 x, y ∈ B := s.isOpen.mem_nhds (s.sub hx)
  have l := s.seam (s.sub hx)
  have r := s.seam (s.iso.mapsTo hx)
  refine ⟨?_, ?_, ?_, l.cd.of_le (by decide), l.pos, one_pow _, ?_, ?_⟩
  · have hg : ContDiffAt ℝ 40 g x := ((l.cd.pow 2).smul l.left.cd).congr_of_eventuallyEq
      (nb.mono fun _ hy => (s.seam hy).conf)
    exact ⟨hg.of_le (by decide), nb.mono fun _ hy => (s.seam hy).sliced⟩
  · exact ⟨r.right.cd.of_le (by decide),
      (s.isOpen.eventually_mem (s.iso.mapsTo hx)).mono fun _ hy => (s.seam hy).right.sliced⟩
  · exact ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mp (s.iso.cdAt hx)).of_le (by decide)
  · filter_upwards [s.iso.isOpen.mem_nhds hx] with y hy
    rw [(s.seam (s.sub hy)).conf, Change.metric, Change.frame, pull_smul]
    exact congrArg (w y ^ 2 • ·) (congrArg Cone.g (s.iso.cone y hy).symm)
  · have hv := l.left.sliced.sliceNormal_time
    refine ⟨sliceNormal (p x), ?_, ?_⟩
    · rw [l.conf, Cone.ofSlice_smul (pow_pos l.pos _), Cone.scale_time]
      exact hv
    · change ((ofSlice p).cone x).time _ at hv
      rw [← s.iso.cone x hx, Cone.pull_time] at hv
      exact mul_pos zero_lt_one hv.2

lemma face {y} (hy : tx 0 y ∈ B) : f ∘ tx 0 =ᶠ[𝓝 y] tx 0 :=
  ((continuous_const.tx continuous_id').continuousAt.eventually (s.isOpen.eventually_mem hy)).mono
    fun z hz => (s.slice z hz).2

lemma phase [ChangeAPI] {e : Phase} (he : tx 0 e.1 ∈ B) :
    (changeOf f w).phase g 0 e = e := by
  obtain ⟨hd, hf⟩ := s.slice _ he
  have a := s.change hd
  have df : DifferentiableAt ℝ f (tx 0 e.1) := a.cd.differentiableAt (by decide)
  have jac := (s.face he).jacmat_eq
  rw [jacmat_comp df (differentiableAt_const _ |>.tx differentiableAt_id)] at jac
  have dil : (changeOf f w).Dilation (tx 0 e.1) 1 := by
    refine ⟨zero_lt_one, rfl, fun v => ?_⟩
    change jacmat f _ *ᵥ _ = _
    rw [← jacmat_tx_mulVec 0 e.1 v, Matrix.mulVec_mulVec, jac, jacmat_tx_mulVec, one_smul]
  rw [Change.phase, a.push_dilation dil, inv_one, one_smul]
  change (sp (f _), _) = _
  rw [hf, sp_tx]

variable {t : ℝ} {e : Phase}

/-- Probe from the left-going (back to slice) direction. -/
lemma ray_back [ChangeAPI] [PathCalc] (ht : 0 ≤ t)
    (hc : Through g B t e 0) (he : tx t e.1 ∈ D) :
    ray h 0 (ray g t e 0) (f (tx t e.1) 0) = (changeOf f w).phase g t e := by
  have hd : Through g D t e 0 := by
    refine ⟨hc.lives, fun u hu => ?_⟩
    rw [uIcc_of_ge ht] at hu
    refine s.back he ?_ (by simpa using hu.1)
    have hs : Icc u t ⊆ uIcc t 0 := by
      rw [uIcc_of_ge ht]
      exact Icc_subset_Icc_left hu.1
    have ca : (ofSlice p).Causal B (tx u (ray g t e u).1) (tx t (ray g t e t).1) := by
      refine .of_deriv (q := fun v => tx v (ray g t e v).1) hu.2
        (fun v hv => (hc.lives.sub (hs hv)).base_deriv.differentiableAt)
        (fun v hv => hc.mem v (hs hv)) fun v hv => ?_
      have lv := hc.lives.sub (hs hv)
      rw [lv.base_deriv.deriv]
      exact (s.seam (hc.mem _ (hs hv))).causal.mp
        (tang_causal lv.finish.1.sliced lv.finish.2)
    simpa using ca
  have hj := hd.rev.ray_map (fun _ hx => s.change hx)
  have htime : (changeOf f w).time (tx 0 (ray g t e 0).1) = 0 := by
    change f _ 0 = 0
    rw [(s.slice _ hc.finish).2, tx_zero]
  rw [htime, s.phase hc.finish, hc.lives.back] at hj
  exact hj

end Short

/-- Only a finite set of probes is needed. -/
def unit (i : Fin 3) : V 3 := Pi.single i 1
def probes := range unit ∪ range (fun i => -unit i)

lemma plus (i) : unit i ∈ probes := .inl (mem_range_self i)
lemma minus (i) : -unit i ∈ probes := .inr (mem_range_self i)

lemma unit_rad {v} (hv : v ∈ probes) : rad v = 1 := by
  rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [unit, rad]
  · rw [rad_neg]
    simp [unit, rad]

lemma unit_ne {v} (hv : v ∈ probes) : v ≠ 0 :=
  rad_pos_iff.mp ((unit_rad hv).symm ▸ one_pos)

lemma lens_id {g₀ : Met} {z y : V 4}
    (hl : z 0 ≠ y 0 → AllLens g₀ (z 0) (sp z) (y 0))
    (h : ∀ v ∈ probes, (ray g₀ (z 0) (sp z, v) (y 0)).1 = sp y) :
    y = z := by
  have ht : y 0 = z 0 := by
    by_contra ne
    have e := (hl (Ne.symm ne)).uniq (unit_ne (plus 0)) (unit_ne (plus 1))
      ((h _ (plus 0)).trans (h _ (plus 1)).symm)
    have hh := congrArg (fun p : Phase => p.2 0) e
    simp [normed, rescale, unit_rad (plus 0), unit_rad (plus 1)] at hh
    simp [unit] at hh
  have hs : sp y = sp z := by simpa [ht] using (h _ (plus 0)).symm
  rw [← tx_sp y, hs, ht, tx_sp]

open _root_.Matrix

section Matrix

/-- Two opposite spatial momenta give a nontrivial pure time covector. -/
lemma sum_wave (G : Mat 4 4) (v : V 3) :
    wav G v + wav G (-v) = (wav G v 0 + wav G (-v) 0) • Pi.single (0 : Fin 4) (1 : ℝ) := by
  funext i
  cases i using Fin.cases
  · simp
  · simp [wav]

lemma sum_nonzero {G : Mat 4 4} (hg : Sliced G) {v : V 3} (hv : v ≠ 0) :
    wav G v 0 + wav G (-v) 0 ≠ 0 := by
  intro h
  have neg := add_neg (wav_spec hg hv).neg (wav_spec hg (neg_ne_zero.mpr hv)).neg
  rw [← Pi.add_apply, ← mulVec_add, sum_wave, h, zero_smul, mulVec_zero] at neg
  exact lt_irrefl _ neg

lemma wave_unit (G : Mat 4 4) (i : Fin 3) :
    Pi.single i.succ 1 =
      wav G (unit i) - wav G (unit i) 0 • Pi.single 0 (1 : ℝ) := by
  funext j
  cases j using Fin.cases
  · simp
  · simp [wav, unit, Pi.single_apply]

lemma detect {G₀ : Mat 4 4} (hg : Sliced G₀)
    {G Q : Hy (Mat 4 4)} (cg : Near (𝓝 G₀) G)
    (h : ∀ v ∈ probes, Near (𝓝 (wav G₀ v)) (Q *ᵥ wav G v)) :
    Near (𝓝 1) Q := by
  let e (i : Fin 4) : V 4 := Pi.single i (1 : ℝ)
  have w {v} (hv : v ∈ probes) : Near (𝓝 (wav G₀ v 0)) (wav G v 0) :=
    ((cg.prodMk (.const v)).map_nhds
      (cd_wav (n := 0) hg (unit_ne hv)).continuousAt).apply 0
  have z : Near (𝓝 (e 0)) (Q *ᵥ e 0) := by
    have c := (w (plus 0)).add (w (minus 0))
    have ne := sum_nonzero hg (unit_ne (plus 0))
    have ci := c.map_nhds (continuousAt_inv₀ ne)
    have d := ci.smul ((h _ (plus 0)).add (h _ (minus 0)))
    rw [sum_wave, inv_smul_smul₀ ne] at d
    refine d.congr ?_
    filter_upwards [c.ev_ne (.const _) ne] with i hi
    rw [← mulVec_add, sum_wave, mulVec_smul, inv_smul_smul₀ hi]
  have col (i) : Near (𝓝 (e i)) (Q *ᵥ e i) := by
    cases i using Fin.cases with
    | zero => exact z
    | succ i =>
      have d := (h _ (plus i)).sub ((w (plus i)).smul z)
      rw [← wave_unit] at d
      refine d.congr (.of_forall ?_)
      intros
      rw [← mulVec_smul, ← mulVec_sub, ← wave_unit]
  refine tendsto_matrix.mpr fun i j => ?_
  simpa [e, mulVec_single_one, Pi.single_apply, one_apply] using ((col j).apply i).tendsto

lemma inv_detect {J : Hy (Mat 4 4)} (hj : Ev (IsUnit J.det))
    (h : Near (𝓝 1) (J⁻¹ᵀ)) : Near (𝓝 1) J := by
  have c := h.tendsto.matrix_transpose.matrix_inv (by simp)
  simp only [transpose_transpose, transpose_one, inv_one] at c
  have c' : Near (𝓝 1) (J⁻¹⁻¹) := c
  exact c'.congr (hj.mono fun hi => nonsing_inv_nonsing_inv _ hi)

end Matrix

section

variable {a : V 4} {U W : Set (V 4)} {g₀ : Met} {g p h : Hy Met}
  {w : Hy (V 4 → ℝ)} {B D : Hy (Set (V 4))} {f : Hy (V 4 → V 4)}
  (s : Setting a U g₀ g p h w)
include s

/-- One probe. Carry the actual ray back to the slice, then
read along its image in the other metric. -/
lemma via_slice [ChangeAPI] [PathCalc]
    (hs : Ev (Short g p h w W B D f))
    {x₀ y₀ : V 4} {x : Hy (V 4)}
    (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 y₀) (f x))
    (ht : Ev (0 ≤ x 0)) (hd : Ev (x ∈ D))
    {v : V 3} (test : Through g₀ (U ∩ interior W) (x₀ 0) (sp x₀, v) 0 ∧
      Through g₀ U (x₀ 0) (sp x₀, v) (y₀ 0)) :
    Near (𝓝 (ray g₀ (x₀ 0) (sp x₀, v) (y₀ 0)))
      (sp (f x), (changeOf f w).push g x v) := by
  have e₀ := test.1.mono inter_subset_left
  have t := hx.apply 0
  have e := (near_sp hx).prodMk (.const v)
  have z : Ev (0 ≤ (0 : ℝ)) := .of_forall le_rfl
  have hyt : Ev (0 ≤ f x 0) := by
    filter_upwards [hs, ht, hd] with i hi ht hd
    exact hi.nonneg hd ht
  have leg : Ev (Through g B (x 0) (sp x, v) 0) := by
    refine s.left.through e₀ t e (.const _) ht z ?_
    intro u hu b cb bz
    filter_upwards [hs, cb.mem (mem_interior_iff_mem_nhds.mp (test.1.mem u hu).2), bz]
      with i hi hw hz
    exact hi.include_box _ hw hz
  have cut := (s.left.flow e₀ t e (.const _) ht z).2
  have endp := (s.right.flow (e₀.changeStart test.2) (.const _) cut (hy.apply 0) z hyt).2
  rw [e₀.lives.comp test.2.lives] at endp
  refine endp.congr ?_
  filter_upwards [hs, leg, hd, ht] with i hi leg hd ht
  simpa only [Change.phase, tx_sp, changeOf] using hi.ray_back ht leg (by simpa)

/-- Positions close enough to probe through any pair in the window. -/
lemma window [LensAPI] (hw : W ∈ 𝓝 a) :
    ∃ L ∈ 𝓝 a, ∀ x ∈ L, ∀ y ∈ L, 0 ≤ x 0 → 0 ≤ y 0 →
      (x 0 ≠ y 0 → AllLens g₀ (x 0) (sp x) (y 0)) ∧
      ∀ v ∈ probes, Through g₀ (U ∩ interior W) (x 0) (sp x, v) (y 0) := by
  obtain ⟨O, oo, ho, ao⟩ := mem_nhds_iff.mp (inter_mem s.nbd hw)
  have aO : tx (a 0) (sp a) ∈ O := by simpa
  have ar : Bichar.Regular g₀ (tx (a 0) (sp a)) := by simpa using s.left.regular s.mem
  have hs : Continuous (sp : V 4 → V 3) := continuous_sp
  have lens : ∀ᶠ z in 𝓝 (a, a), z.1 0 ≠ z.2 0 → AllLens g₀ (z.1 0) (sp z.1) (z.2 0) := by
    have cont : Continuous (fun z : V 4 × V 4 => (z.1 0, sp z.1, z.2 0)) := by fun_prop
    exact (cont.continuousAt (x := (a, a))).eventually ar.allLens_short
  have through : ∀ᶠ z in 𝓝 (a, a), ∀ v ∈ probes,
      Through g₀ O (z.1 0) (sp z.1, v) (z.2 0) := by
    have fin : probes.Finite := (finite_range _).union (finite_range _)
    refine fin.eventually_all.mpr fun v hv => ?_
    have th : Through g₀ O (a 0) (sp a, v) (a 0) := through_refl ⟨ar, unit_ne hv⟩ aO
    have cont : Continuous (fun z : V 4 × V 4 => (z.1 0, (sp z.1, v), z.2 0)) := by fun_prop
    exact (cont.continuousAt (x := (a, a))).eventually (th.eventually ho)
  obtain ⟨X, hx, Y, hy, sub⟩ := mem_nhds_prod_iff.mp (lens.and through)
  refine ⟨X ∩ Y, inter_mem hx hy, fun x hx y hy tx' ty => ?_⟩
  obtain ⟨l, th⟩ := sub (a := (x, y)) ⟨hx.1, hy.2⟩
  refine ⟨l, fun v hv => ⟨(th v hv).lives, fun u hu => ?_⟩⟩
  have o := (th v hv).mem u hu
  exact ⟨(oo o).1 (by rw [tx_zero]; exact (le_min tx' ty).trans hu.1),
    ho.subset_interior_iff.mpr (oo.trans inter_subset_right) o⟩

variable [LensAPI] [ChangeAPI] [PathCalc]

lemma probe (hw : W ∈ 𝓝 a) (hs : Ev (Short g p h w W B D f)) :
    ∃ L ∈ 𝓝 a, Probe L D f := by
  obtain ⟨L, hl, win⟩ := window s hw
  refine ⟨L, hl, ?_⟩
  intro x₀ lx y₀ ly x hx hy ht hd
  have hyt : Ev (0 ≤ f x 0) := by
    filter_upwards [hs, ht, hd] with i hi ht hd
    exact hi.nonneg hd ht
  have xt := (Near.const _).le (hx.apply 0) ht
  obtain ⟨lens, through⟩ := win _ lx _ ly xt ((Near.const _).le (hy.apply 0) hyt)
  have face := (win _ lx _ (mem_of_mem_nhds hl) xt s.time.ge).2
  rw [s.time] at face
  have via (v) (hv : v ∈ probes) := via_slice s hs hx hy ht hd
    ⟨face v hv, (through v hv).mono inter_subset_left⟩
  have eq : y₀ = x₀ := lens_id lens (fun v hv => (via v hv).fst.unique (near_sp hy))
  subst y₀
  refine ⟨rfl, inv_detect (J := (changeOf f w).jac x) ?_ ?_⟩
  · filter_upwards [hs, hd] with i hi hd
    exact (hi.change hd).jac_unit
  have xu : x₀ ∈ U := by simpa using (face _ (plus 0)).start.1
  have sl := (s.left.regular xu).sliced
  refine detect sl (s.left.metric xu hx ht).2 fun v hv => ?_
  have cp : Near (𝓝 v) ((changeOf f w).push g x v) := by simpa using (via v hv).snd
  have ch := (s.right.metric xu hy hyt).2
  have cw := (ch.prodMk cp).map_nhds (cd_wav (n := 0) sl (unit_ne hv)).continuousAt
  refine cw.congr ?_
  filter_upwards [hs, hd] with i hi hd
  simpa only [changeOf, one_smul] using (hi.change hd).wav_push v

end

public theorem api [LimitAPI] [PathTheory] [GeoAPI] [NormalAPI] [SurfaceAPI]
    [PDE.LocalUnq] [PushAPI] [SecondAPI] [ChangeAPI] [LensAPI] : API where
  gauge {a U g₀ g p h w} s := by
    obtain ⟨W, hw, hs⟩ := short s
    obtain ⟨B, hs⟩ := ev_exists.mp hs
    obtain ⟨D, hs⟩ := ev_exists.mp hs
    obtain ⟨f, hs⟩ := ev_exists.mp hs
    refine ⟨f, ?_⟩
    filter_upwards [close s.time hw hs (probe s hw hs)] with x₀ hx₀
    intro x hx ht
    obtain ⟨hd, hc, hj⟩ := hx₀ x hx ht
    constructor
    · filter_upwards [hd, hs] with i hd hi
      exact ⟨hi.change hd, fun he => hi.face (by rw [← he, tx_sp]; exact hi.sub hd)⟩
    have cd : Ev (ContDiffAt ℝ 2 f x) := by
      filter_upwards [hd, hs] with i hd hi
      exact (hi.change hd).cd
    have idcd : ContDiffAt ℝ 2 id x₀ := contDiffAt_id
    refine .succ hc (cd.mono fun hi => hi.of_le (by decide)) contDiffAt_id
      (.zero hx ?_ (cd.mono fun hi => hi.fderiv_right (by decide)) (idcd.fderiv_right (by decide)))
    rw [← show jacmat id x₀ = 1 from jacmat_id] at hj
    simpa only [matCL_jacmat] using hj.map_nhds (matCL 4 4).continuous.continuousAt

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Overlap.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Overlap
