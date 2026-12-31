module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TopologyBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Extend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural

/-!
# Baire via stable slabs

ADf3 and the Baire observation following the reflecting theorem.

We build a tree of open sets of initial data, each defined by
existence of actual solution germs with certain finite bounds
through a common slab. The two ingredients:
* openness by stability (`test_open`, using `Sweep.Gloss`);
* compactness (`limit`) along branches directly on the slab,
  without having to realize formal limit jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Geo.Baire

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Sweep _root_.Set _root_.Filter
open scoped Real
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Spacelike levels with timelike threading; the signature condition
will be used on symmetric matrices only. -/
def room : Set (Mat 4 4) :=
  {g | g.IsSymm → Sliced g} ∩ {g | bil g (tx 1 0) (tx 1 0) < 0}

/-- A slab width and a slightly stricter open condition on metric values.
This leaves room to pass to limits without losing nondegeneracy. -/
structure Box where
  width : ℝ
  positive : 0 < width
  target : Set (Mat 4 4)
  isOpen : IsOpen target
  safe : closure target ⊆ room

namespace Box

variable (s : Box)

def strip : Set (V 4) := {p | |p 0| < s.width}
def slab : Set (V 4) := s.strip ∩ tube
def K : Set (V 4) := {p | |p 0| ≤ s.width} ∩ tube

lemma strip_open : IsOpen s.strip :=
  isOpen_lt (continuous_apply _).abs continuous_const

lemma rel : RelOpen s.slab tube :=
  RelOpen.open_inter s.strip_open (.refl _)

lemma sheet_sub : sheet ⊆ s.slab := by
  rintro _ ⟨x, h, rfl⟩
  exact ⟨by simpa [strip] using s.positive, tx_mem_tube.mpr h⟩

lemma slab_sub : s.slab ⊆ s.K :=
  fun p hp => ⟨(show |p 0| < s.width from hp.1).le, hp.2⟩

end Box

structure Solution (s : Box) (a : Rep) : Prop where
  wall : a.wall.Good ∞ s.slab
  target : MapsTo a s.slab s.target

variable {s : Box} {a : Rep} {p q : V 4}

lemma room_open : IsOpen room :=
  (isOpen_symm_imp (P := Sliced) fun _ => Sliced.eventually_symm).inter
    (isOpen_lt (continuous_id.bil continuous_const continuous_const) continuous_const)

lemma cd_of_basic {U : Set (V 4)} (h : a.wall.Basic ∞ U) (hp : p ∈ U) :
    ContDiffAt ℝ ∞ a p := by
  obtain ⟨O, sub, ho⟩ := h.regularNear
  obtain ⟨-, ho, hc⟩ := Lor.regular_flat.mp ho
  exact hc.contDiffAt (ho.mem_nhds (sub hp))

lemma Solution.cd (h : Solution s a) (hp : p ∈ s.slab) :
    ContDiffAt ℝ ∞ a p :=
  cd_of_basic h.wall.toBasic hp

lemma Solution.symm (h : Solution s a) (hp : p ∈ s.slab) : (a p).IsSymm :=
  (h.wall.isMetricAt hp).eventually_isSymm.self_of_nhds

lemma drum_tube : Drum.unit.tube = tube :=
  Set.ext fun _ => mem_disk.symm

/-! ### Extend for Ascoli -/

abbrev collar := Drum.unit.collar

abbrev extRep (a : Rep) : Rep := collar.extend a

lemma sample (hp : p ∈ s.strip) (hq : q ∈ collar.touch p) : q ∈ s.slab := by
  refine ⟨?_, drum_tube ▸ collar.touch_subset _ hq⟩
  rw [Drum.touch_sp] at hq
  obtain ⟨_, _, rfl⟩ := hq
  simpa [Box.strip] using hp

lemma ext_symm (h : Solution s a) (hp : p ∈ s.strip) :
    (extRep a p).IsSymm := by
  let T := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap
  change (T ∘ collar.extend a) p = collar.extend a p
  rw [← collar.extend_map]
  exact collar.extend_congr fun _ hq => h.symm (sample hp hq)

lemma ext_eq (a : Rep) (hp : p ∈ tube) :
    extRep a p = a p :=
  collar.extend_eq (drum_tube.symm ▸ hp)

section ascoli
variable [Seeley.Theory]

lemma ext_cd (h : Solution s a) (hp : p ∈ s.strip) :
    ContDiffAt ℝ ∞ (extRep a) p :=
  collar.cd_extend le_rfl fun _ hq => (h.cd (sample hp hq)).contDiffWithinAt

variable {u : Ultrafilter ℕ} {g : ℕ → Rep}

/-- Uniform bounds on the slab ⇒ a smooth limit through the wall. -/
lemma ext_limit (h : ∀ n, Solution s (g n))
    (hb : ∀ k, ∃ B : ℝ, ∀ᶠ n in u, ∀ p ∈ s.slab, jnorm k (g n) p ≤ B) :
    ∃ a : Rep, TendsCOn ∞ u (fun n => extRep (g n)) a s.strip := by
  refine ⟨fun p => limUnder (↑u) (fun n => extRep (g n) p), fun p hp =>
    TendsCAt.infty fun k => ?_⟩
  obtain ⟨B, hB⟩ := hb (k + 1)
  obtain ⟨C, -, hC⟩ := collar.local_estimate (F := Mat 4 4) (k + 1) p
  apply TendsCAt.ascoli (B := C * max 0 B)
  filter_upwards [tendsto_fst.eventually hB, tendsto_snd.eventually hC,
    tendsto_snd.eventually (s.strip_open.eventually_mem hp)] with ⟨n, q⟩ hn hy hq
  have hc : ∀ z ∈ collar.touch q, ContDiffAt ℝ (↑(k + 1 : ℕ)) (g n) z :=
    fun _ hz => ((h n).cd (sample hq hz)).of_le (cast_le_infty _)
  refine ⟨(ext_cd (h n) hq).of_le (by simp),
    hy _ (fun z hz => (hc z hz).contDiffWithinAt)
      _ (le_max_left ..) (fun z hz => ?_)⟩
  rw [jnormWithin_eq_jnorm collar.uniq (collar.touch_subset q hz) (hc z hz)]
  exact (hn z (sample hq hz)).trans (le_max_right ..)

end ascoli

/-! ### Equations pass to the limit -/

structure Converges (l : Filter ℕ) (s : Box) (g : ℕ → Rep) (a : Rep) : Prop where
  sol : ∀ n, Solution s (g n)
  tends : TendsCOn ∞ l (fun n => extRep (g n)) a s.strip

namespace Converges

variable {l : Filter ℕ} {g : ℕ → Rep} (h : Converges l s g a)
include h

lemma point (hp : p ∈ s.slab) :
    Tendsto (fun n => g n p) l (𝓝 (a p)) :=
  ((h.tends p hp.1).tendsto_apply tendsto_const_nhds).congr fun _ => ext_eq _ hp.2

lemma cd (hp : p ∈ s.strip) : ContDiffAt ℝ ∞ a p :=
  (h.tends p hp).contDiffAt

variable [NeBot l]

lemma symm (hp : p ∈ s.strip) : (a p).IsSymm := by
  have ht := (h.tends p hp).tendsto_apply tendsto_const_nhds
  exact tendsto_nhds_unique (ht.matrix_transpose.congr fun n => ext_symm (h.sol n) hp) ht

lemma safe (hp : p ∈ s.slab) : a p ∈ room :=
  s.safe (isClosed_closure.mem_of_tendsto (h.point hp)
    (.of_forall fun n => subset_closure ((h.sol n).target hp)))

lemma sliced (hp : p ∈ s.slab) : Sliced (a p) :=
  (h.safe hp).1 (h.symm hp.1)

lemma adapted : a.Adapted where
  spacelike x hx := by
    rw [first_tx]
    exact (h.sliced (s.sheet_sub ⟨x, hx, rfl⟩)).sliceMetric_posDef
  time p hp := (Cone.ofSlice_time ..).mpr ⟨(h.safe (s.sheet_sub hp)).2, by simp⟩

lemma basic : a.wall.Basic ∞ s.slab := by
  let O := s.strip ∩ a ⁻¹' room
  have hc : ContDiffOn ℝ ∞ a s.strip :=
    fun _ hp => (h.cd hp).contDiffWithinAt
  have ho : IsOpen O := hc.continuousOn.isOpen_inter_preimage s.strip_open room_open
  exact a.basic (by decide) le_rfl s.rel ⟨O, fun _ hp => ⟨hp.1, h.safe hp⟩,
    a.regular_of_sliced ho (hc.mono inter_subset_left) (fun _ hp => hp.2.1 (h.symm hp.1))⟩

lemma dirichlet : a.wall.Dirichlet ∞ s.slab := by
  apply a.dirichlet h.basic
  intro q hq
  refine ⟨-bil (a (cylMap q)) (tx 1 0) (tx 1 0), neg_pos.mpr (h.safe hq).2, ?_⟩
  change pull _ (jac cyl (flat 4) cylMap q) = _
  refine tendsto_nhds_unique_of_eventuallyEq ((h.point hq).pull tendsto_const_nhds)
    (((h.point hq).bil tendsto_const_nhds tendsto_const_nhds).neg.smul tendsto_const_nhds)
    (.of_forall fun n => ?_)
  obtain ⟨r, -, hr⟩ := ((g n).isParam (h.sol n).wall.toDirichlet).conformal q hq
  change pull (g n _) (jac cyl (flat 4) cylMap q) = _ at hr
  dsimp only
  rw [hr, ← jac_cylMap_time q, ← bil_pull, hr, smul_bil, bil_single,
    cylMetric_zero_zero, mul_neg_one, neg_neg]

lemma physical (hp : p ∈ interior s.slab) :
    TendsCAt ∞ l (fun n => (g n).wall.g.mat) a.wall.g.mat p := by
  let w (q : V 4) : ℝ := if 0 < defZ q then (defZ q ^ 2)⁻¹ else 1
  have hp' : 0 < defZ p := h.basic.pos hp
  have hz := ((cd_iff_contDiff (flat 4) line).mp (cd_defZ ∞)).contDiffAt (x := p)
  have hc : ContDiffAt ℝ ∞ w p :=
    ((hz.pow 2).inv (pow_ne_zero _ hp'.ne')).congr_of_eventuallyEq
      ((hz.continuousAt.eventually (lt_mem_nhds hp')).mono fun _ hq => ite_eq_left hq)
  have ht : TendsCAt ∞ l g a p := by
    apply (h.tends p (interior_subset hp).1).congr _ (.refl ..)
    filter_upwards [tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hp)]
      with z hz using ext_eq _ hz.2
  exact hc.tendsCAt.smul ht

lemma einstein : a.wall.g.Einstein (-3) ∞ (interior s.slab) := by
  refine ⟨h.basic.phys, fun p hp => ?_⟩
  -- Ricci contraction as in Geometry.Kernel.SpecOpen.
  let L : T4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun t => Matrix.of fun a b => ∑ i, t i a i b
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have ht := h.physical hp
  have hc : TendsCAt 0 l (fun n => Coord.ricci (g n).wall.g.mat)
      (Coord.ricci a.wall.g.mat) p :=
    (ht.riemannUp (by decide) (h.basic.phys.isMetricAt hp).det_ne).clm L.toContinuousLinearMap
  simp_rw [← Mfd.ricci_flat] at hc
  exact tendsto_nhds_unique_of_eventuallyEq (hc.tendsto_apply tendsto_const_nhds)
    (tendsto_const_nhds.smul (ht.tendsto_apply tendsto_const_nhds))
    (.of_forall fun n => (h.sol n).wall.einstein.ricci p hp)

lemma germ : a.Germ :=
  ⟨h.adapted, s.slab, s.sheet_sub, a.good ⟨h.dirichlet, h.einstein⟩⟩

omit [NeBot l] in
lemma jets [Seeley.Theory] (n k : ℕ) (hp : p ∈ s.slab) :
    jnorm k (g n - a) p = jnorm k (extRep (g n) - a) p := by
  apply jnorm_congr_rel collar.uniq (drum_tube.symm ▸ hp.2)
    ((((h.sol n).cd hp).sub (h.cd hp.1)).of_le (cast_le_infty _))
    (((ext_cd (h.sol n) hp.1).sub (h.cd hp.1)).of_le (cast_le_infty _))
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [ext_eq _ (drum_tube ▸ hq)]

omit [NeBot l] in
lemma close [Seeley.Theory] (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, Rep.size (g n - a) k < ε := by
  have ht : TendsCOn ∞ l (fun n => extRep (g n)) a sheet :=
    fun p hp => h.tends p (s.sheet_sub hp).1
  filter_upwards [((ht.tendsto_jnorm_sub isCompact_sheet (cast_le_infty k)).eventually
    (gt_mem_nhds (half_pos he))).curry] with n hn
  apply lt_of_le_of_lt _ (half_lt_self he)
  unfold Rep.size
  refine ciSup_le fun p => Real.iSup_le (fun hp => ?_) (half_pos he).le
  rw [h.jets n k (s.sheet_sub hp)]
  exact ((hn.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds).le

end Converges

/-- Compactness over a common slab. Need not control extensions of
the metrics beyond the wall. -/
theorem limit [Seeley.Theory] {u : Ultrafilter ℕ} {g : ℕ → Rep}
    (h : ∀ n, Solution s (g n))
    (hb : ∀ k, ∃ B : ℝ, ∀ᶠ n in u, ∀ p ∈ s.slab, jnorm k (g n) p ≤ B) :
    ∃ a : Rep, a.Germ ∧ ∀ k ε, 0 < ε → ∀ᶠ n in u, Rep.size (g n - a) k < ε := by
  obtain ⟨a, ha⟩ := ext_limit h hb
  have ht : Converges u s g a := ⟨h, ha⟩
  exact ⟨a, ht.germ, fun k _ => ht.close k⟩

/-! ### Slabs as sweep regions -/

namespace Box
variable {g : Lor (flat 4)} {U : Set (V 4)}

lemma bottom (s : Box) : sheet ⊆ s.K :=
  s.sheet_sub.trans s.slab_sub

lemma K_compact (s : Box) : IsCompact s.K := by
  have hk : s.K = (fun z : ℝ × V 3 => tx z.1 z.2) '' (Icc (-s.width) s.width ×ˢ disk) := by
    apply Subset.antisymm
    · rintro p ⟨hb, ht⟩
      exact ⟨(p 0, sp p), ⟨abs_le.mp hb, ht⟩, tx_sp _⟩
    · rintro _ ⟨⟨t, x⟩, ⟨hb, ht⟩, rfl⟩
      exact ⟨show |t| ≤ _ from abs_le.mpr hb, tx_mem_tube.mpr ht⟩
  rw [hk]
  exact (isCompact_Icc.prod isCompact_disk).image (continuous_fst.tx continuous_snd)

lemma drained [Lor.PathCalc] (sub : s.K ⊆ U) (ho : RelOpen U tube)
    (ht : g.TemporalOn (fun p : V 4 => p 0) U) :
    Drained .unit g s.K where
  compact := s.K_compact
  sub := by rw [drum_tube]; exact inter_subset_right
  pos p hp hpos := by
    let V := U ∩ {q | 0 < q 0}
    refine ⟨V, ?_, fun y h => ?_⟩
    · rw [drum_tube]
      exact inter_mem (ho.mem _ (sub hp)) (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (continuous_apply _)).mem_nhds hpos))
    · have hle : y 0 ≤ p 0 := h.temporal_le (ht.mono inter_subset_left)
      have hpos' : 0 < y 0 := h.left_mem.2
      refine ⟨?_, ho.subset h.left_mem.1⟩
      exact le_trans (by rwa [abs_of_pos hpos', abs_of_pos hpos]) (show |p 0| ≤ _ from hp.1)
  neg p hp hneg := by
    let V := U ∩ {q | q 0 < 0}
    refine ⟨V, ?_, fun y h => ?_⟩
    · rw [drum_tube]
      exact inter_mem (ho.mem _ (sub hp)) (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_apply _) continuous_const).mem_nhds hneg))
    · have hle : -(y 0) ≤ -(p 0) := h.temporal_le (ht.reverse.mono inter_subset_left)
      have hneg' : y 0 < 0 := h.left_mem.2
      refine ⟨?_, ho.subset h.left_mem.1⟩
      exact le_trans (by rwa [abs_of_neg hneg', abs_of_neg hneg]) (show |p 0| ≤ _ from hp.1)

lemma find (ho : RelOpen U tube) (sub : sheet ⊆ U)
    (hc : ContinuousOn a U) (hs : MapsTo a sheet room) :
    ∃ box : Box, box.K ⊆ U ∧ MapsTo a box.K box.target := by
  obtain ⟨V, hV, hvsafe, hcl⟩ := normal_exists_closure_subset
    (isCompact_sheet.image_of_continuousOn (hc.mono sub)).isClosed room_open
    (mapsTo_iff_image_subset.mp hs)
  have he : RelOpen (U ∩ a ⁻¹' V) tube :=
    ⟨inter_subset_left.trans ho.subset, fun p hp =>
      inter_mem (ho.mem _ hp.1) ((ho.nhds_eq hp.1) ▸ hc _ hp.1 (hV.mem_nhds hp.2))⟩
  obtain ⟨W, hW, e⟩ := he.exists_open
  have hw : sheet ⊆ W := fun p hp => (show p ∈ tube ∩ W by
    rw [← e]; exact ⟨sub hp, hvsafe ⟨p, hp, rfl⟩⟩).2
  obtain ⟨A, B, hA, -, h0, hB, hw⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) isCompact_disk
    (hW.preimage (continuous_fst.tx continuous_snd)) (by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      change t = 0 at ht
      subst t
      exact hw (mem_image_of_mem _ hx))
  obtain ⟨r, hr, hA'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hA.mem_nhds (h0 (mem_singleton _)))
  let box : Box := ⟨r, hr, V, hV, hcl⟩
  have hh : box.K ⊆ U ∩ a ⁻¹' V := by
    rw [e]
    rintro p ⟨hb, hp⟩
    have ht := hA' (a := p 0) (by rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    refine ⟨hp, ?_⟩
    simpa only [mem_preimage, tx_sp] using hw (a := (p 0, sp p)) ⟨ht, hB hp⟩
  exact ⟨box, hh.trans inter_subset_left, hh.trans inter_subset_right⟩

end Box

/-! ### Strict bounds and stability -/

structure Cap (s : Box) (n : ℕ) (b : ℕ → ℝ) (a : Rep) : Prop where
  target : MapsTo a s.K s.target
  bound : ∀ k < n, ∀ p ∈ s.K, jnorm k a p < b k

variable {n : ℕ} {b : ℕ → ℝ}

lemma Cap.raise (h : Cap s n b a)
    (hc : ∀ p ∈ s.K, ContDiffAt ℝ ∞ a p) :
    ∃ b' : ℕ → ℝ, (∀ k < n, b' k = b k) ∧ Cap s (n + 1) b' a := by
  have ct : ContinuousOn (jnorm n a) s.K := fun p hp =>
    ((hc p hp).of_le (cast_le_infty n)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨M, hM⟩ := s.K_compact.bddAbove_image ct
  refine ⟨fun k => if k < n then b k else M + 1, fun _ hk => ite_eq_left hk,
    h.target, fun k hk p hp => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · simpa [hk] using h.bound k hk p hp
  · simpa using lt_add_of_le_of_pos (hM ⟨_, hp, rfl⟩) zero_lt_one

lemma Cap.eventually {I : Type} {l : Filter I} {f : I → Rep}
    (h : Cap s n b a) (ht : TendsCOn n l f a s.K) :
    ∀ᶠ i in l, Cap s n b (f i) := by
  have h1 : ∀ᶠ i in l, ∀ p ∈ s.K, f i p ∈ s.target :=
    s.K_compact.eventually_all fun p hp =>
      (ht p hp).tendsto.eventually (s.isOpen.eventually_mem (h.target hp))
  have h2 : ∀ᶠ i in l, ∀ k ∈ Iio n, ∀ p ∈ s.K, jnorm k (f i) p < b k := by
    refine (eventually_all_finite (finite_Iio _)).mpr fun k hk =>
      s.K_compact.eventually_all fun p hp => ?_
    exact ((ht p hp).tendsto_jnorm (Nat.cast_le.mpr (mem_Iio.mp hk).le)).eventually
      (gt_mem_nhds (h.bound k hk p hp))
  exact (h1.and h2).mono fun _ hi => ⟨fun _ => hi.1 _, hi.2⟩

open Ultra in
lemma from_near {k : ℕ} {P : Rep → Prop}
    (h : ∀ f : Hy Rep, Ev (Rep.Germ f) → Near (𝓝 0) (Rep.size (f - a) k) → Ev (P f)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Rep, f.Germ → Rep.size (f - a) k < ε → P f := by
  let v (f : {f : Rep // f.Germ}) := Rep.size (f.1 - a) k
  have he : ∀ᶠ f in comap v (𝓝 0), P f.1 :=
    eventually_iff_near.mpr fun f hf =>
      h f.1 (.of_forall f.2)
        (show Tendsto (v ∘ @f) uf (𝓝 0) from tendsto_comap_iff.mp hf)
  obtain ⟨ε, hp, hh⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp he)
  refine ⟨ε, hp, fun f hf hv => hh ?_ ⟨f, hf⟩ rfl⟩
  have h0 : 0 ≤ v ⟨f, hf⟩ :=
    Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => jnorm_nonneg ..
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h0]
  exact hv

/-! ### Nested sets with rising finite controls -/

section nested
variable {X : Type} [TopologicalSpace X]
variable {B : Type}

structure Stage (P : ℕ → B → Set X) (n : ℕ) where
  budget : B
  point : X
  closed : Set X
  closed_ok : IsClosed closed
  nhds : closed ∈ 𝓝 point
  mem : point ∈ P n budget

/-- In a regular space try to meet dense opens by nesting closed
neighborhoods. To get a cluster point impose auxiliary open conditions
with some budget for n levels. Allow many systems of conditions (indexed
by `i`); choose one at the start. -/
lemma baire_of_budgets [RegularSpace X] {I : Type} (next : ℕ → B → B → Prop)
    (P : I → ℕ → B → Set X)
    (ho : ∀ i n b, IsOpen (P i n b))
    (start : ∀ x, ∃ i b, x ∈ P i 0 b)
    (upgrade : ∀ i n b x, x ∈ P i n b → ∃ b', next n b b' ∧ x ∈ P i (n + 1) b')
    (compactness : ∀ i (b : ℕ → B) (x : ℕ → X), (∀ n, next n (b n) (b (n + 1))) →
      (∀ n, x n ∈ P i n (b n)) → ∃ y, Tendsto x (Ultrafilter.of (atTop (α := ℕ))) (𝓝 y)) :
    BaireSpace X := by
  constructor
  intro U huo hud
  rw [dense_iff_inter_open]
  rintro S hS ⟨x₀, hx₀⟩
  obtain ⟨i, b₀, h₀⟩ := start x₀
  obtain ⟨C, hC, hcc, hcs⟩ := exists_mem_nhds_isClosed_subset (hS.mem_nhds hx₀)
  have move (n : ℕ) (s : Stage (P i) n) : ∃ t : Stage (P i) (n + 1),
      next n s.budget t.budget ∧ t.closed ⊆ s.closed ∧ t.closed ⊆ U n := by
    obtain ⟨y, ⟨hy, hp⟩, hu⟩ := dense_iff_inter_open.mp (hud n)
      (interior s.closed ∩ P i n s.budget) (isOpen_interior.inter (ho ..))
      ⟨s.point, mem_interior_iff_mem_nhds.mpr s.nhds, s.mem⟩
    obtain ⟨b, hb, hm⟩ := upgrade _ _ _ _ hp
    obtain ⟨D, hD, hc, hsub⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem (mem_interior_iff_mem_nhds.mp hy) ((huo n).mem_nhds hu))
    exact ⟨⟨b, y, D, hc, hD, hm⟩, hb, subset_inter_iff.mp hsub⟩
  choose f hf using move
  let s (n : ℕ) : Stage (P i) n :=
    Nat.rec ⟨b₀, x₀, C, hcc, hC, h₀⟩ f n
  obtain ⟨y, hy⟩ := compactness i (fun n => (s n).budget) (fun n => (s n).point)
    (fun n => (hf n (s n)).1) fun n => (s n).mem
  have ha : Antitone fun n => (s n).closed :=
    antitone_nat_of_succ_le fun n => (hf n (s n)).2.1
  have mem (n) : y ∈ (s n).closed := (s n).closed_ok.mem_of_tendsto hy <|
    (Ultrafilter.of_le _) <| (eventually_ge_atTop n).mono fun m h =>
      ha h (mem_of_mem_nhds (s m).nhds)
  exact ⟨y, hcs (mem 0), mem_iInter.mpr fun n => (hf n (s n)).2.2 (mem (n + 1))⟩

end nested

def Next (n : ℕ) (b₀ b₁ : ℕ → ℝ) : Prop :=
  ∀ k < n, b₁ k = b₀ k

lemma Next.stable {b : ℕ → ℕ → ℝ} (h : ∀ n, Next n (b n) (b (n + 1)))
    (k : ℕ) {n : ℕ} (hn : k + 1 ≤ n) : b n k = b (k + 1) k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (h n k hn).trans ih

/-! ### Application to geometric data -/

/-- Open condition on data: existence of a representative smooth
solution through the slab respecting `b` (first n bounds). -/
def test (s : Box) (n : ℕ) (b : ℕ → ℝ) : Set IData :=
  {d | ∃ a : Rep, ∃ U, s.K ⊆ U ∧ a.wall.Pane ∞ U ∧ Cap s n b a ∧ a.data = d}

lemma test_start [CompatibleAPI] [PaneAPI] (d : Datum) :
    ∃ s, d.data ∈ test s 0 0 := by
  obtain ⟨a, ha, e⟩ := d.admissible.exists_germ
  obtain ⟨U, hu, hp⟩ := ha.pane
  obtain ⟨s, hk, hv⟩ := Box.find hp.tube hu (a := a)
    (fun _ hx => (cd_of_basic hp.toBasic hx).continuousAt.continuousWithinAt)
    (fun _ hx => ⟨fun _ => hp.sliced (hu hx),
      ((Cone.ofSlice_time ..).mp (hp.time _ (hu hx))).1⟩)
  exact ⟨s, a, U, hk, hp, ⟨hv, fun k h => absurd h (Nat.not_lt_zero _)⟩, e⟩

lemma test_open [Gloss] [PaneAPI] [Lor.PathCalc] :
    IData.Open (test s n b) where
  admissible := by
    rintro _ ⟨a, U, hk, hp, -, rfl⟩
    exact (hp.germ (s.bottom.trans hk)).admissible
  jet := by
    rintro a ha ⟨g, U, hk, hp, hc, e⟩
    refine ⟨glossPrice n, from_near ?_⟩
    intro f hf hsize
    obtain ⟨D, g', hk', -, hev, ht⟩ := Gloss.perturb_rep hp hk
      (s.drained hk hp.tube hp.temporal) s.bottom ha e.symm (k := n) hf hsize
    filter_upwards [hev, hc.eventually ht] with i hi hc'
    exact ⟨_, D, hk', hi.1, hc', hi.2⟩

lemma test_upgrade {d : IData} (hd : d ∈ test s n b) :
    ∃ b', Next n b b' ∧ d ∈ test s (n + 1) b' := by
  obtain ⟨a, U, hk, hp, hc, e⟩ := hd
  obtain ⟨b', hn, hc'⟩ := hc.raise fun _ hx => cd_of_basic hp.toBasic (hk hx)
  exact ⟨b', hn, a, U, hk, hp, hc', e⟩

variable [TopologyTheory]

lemma image_open {U : Set Datum} (ho : IsOpen U) :
    IData.Open (Datum.data '' U) := by
  apply (TopologyTheory.open_iff _).mpr
  constructor
  · rintro _ ⟨d, -, rfl⟩; exact d.admissible
  · simpa only [preimage_image_eq _ (show Function.Injective Datum.data
      from fun _ _ h => Datum.ext h)]

lemma test_compactness [Seeley.Theory] {b : ℕ → ℕ → ℝ} {d : ℕ → Datum}
    (hn : ∀ n, Next n (b n) (b (n + 1)))
    (h : ∀ n, (d n).data ∈ test s n (b n)) :
    ∃ y, Tendsto d (Ultrafilter.of (atTop (α := ℕ))) (𝓝 y) := by
  choose g U hk hp hc e using h
  have hsol (n) : Solution s (g n) := by
    have sub := s.slab_sub.trans (hk n)
    exact ⟨(hp n).toGood.mono (s.rel.mono sub (hp n).tube.subset),
      fun _ hx => (hc n).target (s.slab_sub hx)⟩
  obtain ⟨a, ha, ht⟩ := limit (u := Ultrafilter.of atTop) hsol fun k =>
    ⟨b (k + 1) k, Ultrafilter.of_le _
      ((eventually_ge_atTop (k + 1)).mono fun n hnk p hx => by
        rw [← Next.stable hn k hnk]
        exact ((hc n).bound k hnk p (s.slab_sub hx)).le)⟩
  let y : Datum := ⟨a.data, ha.admissible⟩
  refine ⟨y, tendsto_nhds.mpr fun V hv hy => ?_⟩
  obtain ⟨k, ε, he, reach⟩ := (image_open hv).jet a ha ⟨y, hy, rfl⟩
  refine (ht k ε he).mono fun n hs => ?_
  obtain ⟨d', hd', hh⟩ := reach _ ((hp n).germ (s.bottom.trans (hk n))) hs
  exact Datum.ext (hh.trans (e n)) ▸ hd'

variable [CompatibleAPI] [PaneAPI] [Gloss] [Lor.PathCalc] [Seeley.Theory]

lemma baire : BaireSpace Datum :=
  baire_of_budgets Next (fun s n b => Datum.data ⁻¹' test s n b)
    (fun _ _ _ => ((TopologyTheory.open_iff _).mp test_open).2)
    (fun d => (test_start d).imp fun _ h => ⟨0, h⟩)
    (fun _ _ _ _ => test_upgrade)
    (fun _ _ _ => test_compactness)

public theorem provide : GeoTopologyAPI :=
  ⟨inferInstance, baire⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Geo.Baire.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Geo.Baire
