module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Background
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.MatRoot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pasting

* `stitch`: from disk solutions with exact coherence (also for
  the extensions past the slab faces), obtain a global vacuum
  solution. Read directly in preferred coordinates.
* `Dressing.dress`: from slab solution (gas) to data for our
  analysis, extended over the entire Fourier torus, including
  auxiliary coframes. We extend across chart edges using the atlas
  geometry. There is some additional work to make the coframe
  transitions time-independent rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set Pack _root_.Filter Reduction
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

variable {Y : Mfd 3} [Pack Y] {i j k : Disk Y} {x : V 3} {z : V 4}
variable {g : MetricField Y} {f : Density Y}

/-- Even at a chart edge, one can travel to the inside of another chart. -/
lemma inner_disk (hx : x ∈ closure (patch i).target) :
    ∃ j, move i j x ∈ precinct j := by
  have c : IsClosed (⋃ j, move i j ⁻¹' closedDisk j (1 / 4)) :=
    isClosed_iUnion_of_finite fun j =>
      (closedDisk_compact ..).isClosed.preimage (move_cd i j).continuous
  obtain ⟨j, hj⟩ := mem_iUnion.mp (closure_minimal (by
    intro x hx
    have h : cross i (pref ((patch i).symm x)) x := ⟨hx, pref_mem _⟩
    exact mem_iUnion.mpr ⟨pref ((patch i).symm x), by
      rw [mem_preimage, h.eq]; exact pref_closedDisk _⟩) c hx)
  exact ⟨j, quarter_precinct hj⟩

lemma into_inner (hx : x ∈ (patch i).target) :
    ∃ j, cross i j x ∧ move i j x ∈ precinct j := by
  obtain ⟨j, hj⟩ := inner_disk (subset_closure hx)
  exact ⟨j, cross_of hx (precinct_patch hj), hj⟩

lemma sliced_across (i j : Disk Y) (x) {m : Mat 4 4} (h : Sliced m) :
    Sliced (pull m (block (jmat i j x))) :=
  h.pull_of_zero (by rw [block_det]; exact jmat_det_ne i j x) (fun _ hv => by
    rw [block_mulVec, tx_zero]; exact hv)

/-! ## Stitching -/

section
open SmoothBranching.Coord SmoothBranching.Bichar

def readMetric (H : Met) : MetricField Y :=
  fun y => H (tx y.1 (patch (pref y.2) y.2))

variable {a : Auxiliary Y} {D : Set Y} {H : Met}

lemma read_eq (r : LocalResult a D H) (hi : sp z ∈ precinct i) :
    formula (readMetric H) i z = H z := by
  let p := (patch i).symm (sp z)
  have hs : p ∈ (patch i).source := (patch i).map_target (precinct_patch hi)
  have he : patch i p = sp z := (patch i).right_inv (precinct_patch hi)
  have h : cross i (pref p) (sp z) := ⟨precinct_patch hi, pref_mem _⟩
  rw [← r.cross hi (j := pref p) (by rw [h.eq]; exact quarter_precinct (pref_closedDisk p))]
  have hh := formula_at (readMetric H) hs (z 0)
  rw [he, tx_sp] at hh
  rw [hh, trip, h.eq]
  rfl

lemma read_germ (r : LocalResult a D H) (h : cross i j (sp z))
    (hj : move i j (sp z) ∈ precinct j) :
    formula (readMetric H) i =ᶠ[𝓝 z] pullback (trip i j) H := by
  refine (formula_trip _ h).symm.trans ?_
  refine (continuous_sp.continuousAt.eventually
    ((move_cd i j).continuous.continuousAt.eventually
      ((precinct_open j).eventually_mem hj))).mono ?_
  intro w hw
  rw [pullback, pullback, read_eq r (by rw [sp_trip]; exact hw)]

lemma read_smooth (r : LocalResult a D H) (hz : sp z ∈ (patch i).target) :
    ContDiffAt ℝ ∞ (formula (readMetric H) i) z ∧ (formula (readMetric H) i z).IsSymm := by
  obtain ⟨j, h, hj⟩ := into_inner hz
  have e := read_germ r h hj
  have c := (trip_cd i j).contDiffAt (x := z)
  exact ⟨((r.cd.contDiffAt.comp z c).pull
    (c.jacmat (by simp))).congr_of_eventuallyEq e, by
    rw [e.eq_of_nhds, pullback]; exact (r.symm _).pull _⟩

lemma LocalResult.smooth (r : LocalResult a D H) (hz : z ∈ plank (precinct i)) :
    IsMetricAt ∞ H z :=
  ⟨r.cd.contDiffAt, Eventually.of_forall r.symm, (r.sliced hz).det_ne⟩

lemma read_at [CurvatureAPI] (r : LocalResult a D H) (hz : z ∈ box i) :
    Sliced (formula (readMetric H) i z) ∧
    ricci (formula (readMetric H) i) z = 0 := by
  obtain ⟨j, h, hj⟩ := into_inner hz.2
  have e := read_germ r h hj
  have ht : trip i j z ∈ plank (precinct j) := ⟨hz.1, by rw [sp_trip]; exact hj⟩
  have hc := (trip_cd i j).contDiffAt (x := z)
  have hd := trip_det_ne i j z
  constructor
  · rw [e.eq_of_nhds, pullback, trip_jac]
    exact sliced_across _ _ _ (r.sliced ht)
  · rw [ricci_congr e, ((r.smooth ht).of_le (by decide)).ricci_pullback
      (hc.of_le (by decide)) hd, pullback, r.zero ht, pull, Matrix.mul_zero, Matrix.zero_mul]

lemma read_same [SecondAPI] (m : Matches g a) (r : LocalResult a D H) :
    SameOutside D g (readMetric H) := by
  intro i x hx hd
  obtain ⟨j, h, hj⟩ := into_inner hx
  have hs : tx 0 x ∈ box i := ⟨left_mem_Icc.mpr zero_le_one, hx⟩
  have ht : tx 0 (move i j x) ∈ plank (precinct j) := ⟨hs.1, hj⟩
  rw [sliceData_congr (read_germ r (z := tx 0 x) h hj),
    slice_trip ((r.smooth ht).of_le (by decide)) (r.sliced ht),
    sliceData_congr (m hs), a.data_cross h, r.initial hj (by rw [h.symm_eq]; exact hd)]

public theorem stitch [CurvatureAPI] [SecondAPI] (m : Matches g a) (r : LocalResult a D H) :
    ∃ g' : MetricField Y, Vacuum g' ∧ SameOutside D g g' ∧
      ∀ i z, sp z ∈ precinct i → formula g' i z = H z :=
  ⟨_, {
    cd hz := (read_smooth r hz).1
    symm hz := (read_smooth r hz).2
    sliced hz := (read_at r hz).1
    zero hz := (read_at r hz).2
  }, read_same m r, fun _ _ => read_eq r⟩

end

namespace Dressing
open SmoothBranching.Micro

/-! ## Pasting device

Given data (`read`) over the disks; to extend, we want smoothness plus
some convex constraint. Enough to have local extensions *across disk
edges*, using extended changes of chart: we ask for a candidate where
`move i j` lands in the j-disk.
-/

lemma select {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (read : Disk Y → A → E) {x : A → V 3} (cx : Continuous x)
    {ok : A → Set E} (conv : ∀ a, Convex ℝ (ok a)) {d : E} (hd : ∀ a, d ∈ ok a)
    (model : ∀ i j, ∃ v, ∀ a, move i j (x a) ∈ (patch j).target →
      ContDiffAt ℝ ∞ v a ∧ v a ∈ ok a ∧ (cross i j (x a) → v a = read i a)) :
    ∃ v, ContDiff ℝ ∞ v ∧ (∀ a, v a ∈ ok a) ∧
      ∀ i a, x a ∈ (patch i).target → v a = read i a := by
  let S a := {e ∈ ok a | ∀ i, x a ∈ (patch i).target → e = read i a}
  have cv a : Convex ℝ (S a) := fun _ he _ hf _ _ h k l =>
    ⟨conv a he.1 hf.1 h k l, fun i hi => by
      rw [he.2 i hi, hf.2 i hi, ← add_smul, l, one_smul]⟩
  have loc a : ∃ v, ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ v b ∧ v b ∈ S b := by
    have near : ∀ᶠ b in 𝓝 a, ∀ i : Disk Y,
        x b ∈ (patch i).target → x a ∈ closure (patch i).target := by
      refine eventually_all.mpr fun i => ?_
      by_cases h : x a ∈ closure (patch i).target
      · exact Eventually.of_forall fun _ _ => h
      · exact (cx.continuousAt.eventually
          (isClosed_closure.isOpen_compl.eventually_mem h)).mono fun _ k hb =>
            (k (subset_closure hb)).elim
    by_cases h : ∃ i : Disk Y, x a ∈ closure (patch i).target
    · obtain ⟨i, hi⟩ := h
      obtain ⟨j, hj⟩ := inner_disk hi
      obtain ⟨v, hv⟩ := model i j
      refine ⟨v, ?_⟩
      filter_upwards [near, ((move_cd i j).continuous.comp cx).continuousAt.eventually
        ((patch j).open_target.eventually_mem (precinct_patch hj))] with b hb hj
      obtain ⟨c, k, e⟩ := hv b hj
      refine ⟨c, k, fun l hl => ?_⟩
      have sub (l : Disk Y) := closure_minimal target_closedDisk (closedDisk_compact l 1).isClosed
      obtain rfl := closedDisk_unique (sub i hi) (sub l (hb l hl))
      exact e (cross_of hl hj)
    · exact ⟨fun _ => d, near.mono fun b hb =>
        ⟨contDiffAt_const, hd b, fun i hi => (h ⟨i, hb i hi⟩).elim⟩⟩
  obtain ⟨v, h⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (modelWithCornersSelf ℝ A) (n := ⊤) cv (fun a => by
      obtain ⟨v, hv⟩ := loc a
      obtain ⟨U, h, openU, ha⟩ := eventually_nhds_iff.mp hv
      exact ⟨U, openU.mem_nhds ha, v, contMDiffOn_iff_contDiffOn.mpr
        (fun b hb => (h b hb).1.contDiffWithinAt), fun b hb => (h b hb).2⟩)
  exact ⟨v, contMDiff_iff_contDiff.mp v.contMDiff, fun a => (h a).1, fun i a => (h a).2 i⟩

/-! ## Folding the argument

After extending, precompose with `fold` for periodicity and time tails.
It preserves a neighborhood of the slab (on the disks), and on overlaps,
even well outside the slab time, commutes with changing disk.
-/

def κ : ContDiffBump (0 : V 3) := ⟨1 / 10, 1 / 4, by norm_num, by norm_num⟩
def τ : ContDiffBump (0 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

def fold (z : V 4) : V 4 :=
  tx (τ (z 0) * z 0) (PDE.periodize (fun x => κ x • x) (sp z))

lemma fold_cd : ContDiff ℝ ∞ fold := by
  refine ((τ.contDiff.mul contDiff_id).comp (contDiff_apply ℝ ℝ 0)).tx
    ((PDE.contDiff_periodize (κ.contDiff.smul contDiff_id) (r := 1 / 4) (a := 0)
      (by norm_num) ?_).comp contDiff_sp)
  intro x hx
  change κ x • x = 0
  rw [κ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le), zero_smul]

lemma fold_per (t x k) : fold (tx t (x + grid k)) = fold (tx t x) := by
  simp only [fold, tx_zero, sp_tx]
  exact congrArg (tx _) (PDE.isPeriodic_periodize _ x k)

lemma fold_tail {t : ℝ} (ht : 2 < |t|) (x) : fold (tx t x) = fold (tx 3 x) := by
  have h {t : ℝ} (ht : 2 < |t|) : τ t = 0 := τ.zero_of_le_dist (by rw [dist_zero_right]; exact ht.le)
  rw [fold, fold, tx_zero, tx_zero, sp_tx, sp_tx, h ht, h (by norm_num), zero_mul, zero_mul]

lemma sp_fold (hi : sp z ∈ (patch i).target) : sp (fold z) = sp z := by
  have h := target_small hi
  rw [fold, sp_tx, PDE.periodize_eq _ ((mem_ball_zero_iff.mp h).trans (by norm_num)),
    κ.one_of_mem_closedBall (Metric.ball_subset_closedBall h), one_smul]

lemma fold_mem (hi : sp z ∈ (patch i).target) : sp (fold z) ∈ (patch i).target := by
  rwa [sp_fold hi]

lemma fold_trip (h : cross i j (sp z)) :
    fold (trip i j z) = trip i j (fold z) := by
  have hj : sp (trip i j z) ∈ (patch j).target := by rw [sp_trip]; exact h.mem
  rw [← tx_sp (fold _), sp_fold hj, sp_trip, ← sp_fold h.1]
  rfl

lemma fold_time (ht : z 0 ∈ Icc 0 1) : ∀ᶠ y in 𝓝 z, fold y 0 = y 0 := by
  have h : z 0 ∈ Metric.ball 0 τ.rIn := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by norm_num [τ])
  exact ((continuous_apply 0).continuousAt.eventually
    (τ.eventuallyEq_one_of_mem_ball h)).mono (fun y hy => by rw [fold, tx_zero, hy]; exact one_mul _)

def Reads {E : Type} (v : Disk Y → V 4 → E) (w : V 4 → E) : Prop :=
  ∀ ⦃i z⦄, sp z ∈ (patch i).target → w z = v i (fold z)

lemma Reads.near {E : Type} {v : Disk Y → V 4 → E} {w : V 4 → E}
    (h : Reads v w) (hz : z ∈ box i) : w =ᶠ[𝓝 z] v i := by
  filter_upwards [fold_time hz.1,
    continuous_sp.continuousAt.eventually ((patch i).open_target.eventually_mem hz.2)] with y ht hi
  rw [h hi, ← tx_sp (fold y), ht, sp_fold hi, tx_sp]

/-! ## Extending the metric

Rather than average Lorentzian metrics, select a coframe in the convex
cone of triangular matrices with positive diagonal.
-/

lemma det_coframe (A : Mat 4 4) (h : ∀ j : Fin 3, A 0 j.succ = 0) :
    A.det = A 0 0 * (sliceMetric A).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h, sliceMetric]

def triangles : Set (Mat 4 4) :=
  {A | (∀ i, 0 < A i i) ∧ (∀ j : Fin 3, A 0 j.succ = 0) ∧
    (∀ i j : Fin 3, j < i → A i.succ j.succ = 0)}

lemma triangles_convex : Convex ℝ triangles :=
  fun _ h _ g _ _ a b e =>
    ⟨fun i => convex_Ioi (0 : ℝ) (h.1 i) (g.1 i) a b e,
      fun j => by simp [h.2.1, g.2.1],
      fun i j hij => by simp [h.2.2 i j hij, g.2.2 i j hij]⟩

lemma triangle_of {G : Mat 4 4} (h : Sliced G) : sliceCoframe G ∈ triangles := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      simpa only [sliceCoframe_zero, Pi.single_eq_same] using h.lapse_pos
    | succ i =>
      simp only [sliceCoframe, Matrix.of_apply, Fin.cons_succ, tx_succ]
      exact cholesky_diag_pos h.sliceMetric_posDef i
  · simp [sliceCoframe_zero, Pi.single_eq_of_ne]
  · intro i j hij
    simpa [sliceCoframe] using cholesky_upper (sliceMetric G) i j hij

lemma triangle_sliced {A} (h : A ∈ triangles) : Sliced (pull (eta 4) A) := by
  refine (sliced_eta 4).pull_of_zero ?_ (fun v hv => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h.2.1, hv])
  have u : (sliceMetric A).BlockTriangular id := fun {_ _} => h.2.2 _ _
  rw [det_coframe _ h.2.1, Matrix.det_of_isUpperTriangular u]
  exact mul_ne_zero (h.1 _).ne' (Finset.prod_ne_zero_iff.mpr fun i _ => (h.1 i.succ).ne')

structure Lining (g : MetricField Y) (G : V 4 → Mat 4 4) : Prop where
  cd : ContDiff ℝ ∞ G
  per (t) : TPer fun x => G (tx t x)
  tail {t} : 2 < |t| → ∀ x, G (tx t x) = G (tx 3 x)
  sliced (z : V 4) : Sliced (G z)
  reads : Reads (formula g) G

lemma extendMetric (s : Gas g f) : ∃ G, Lining g G := by
  let model (i j : Disk Y) (z : V 4) :=
    pull (formula g j (trip i j z)) (block (jmat i j (sp z)))
  obtain ⟨v, cv, tv, e⟩ := select (fun i z => sliceCoframe (formula g i z))
    continuous_sp (fun _ => triangles_convex) (fun _ => triangle_of (sliced_eta 4))
    (fun i j => by
      refine ⟨sliceCoframe ∘ model i j, fun z hj => ?_⟩
      have hz : sp (trip i j z) ∈ (patch j).target := by rw [sp_trip]; exact hj
      have S : Sliced (model i j z) := sliced_across _ _ _ (s.sliced hz)
      have c : ContDiffAt ℝ ∞ (model i j) z :=
        ((s.cd hz).comp z (trip_cd i j).contDiffAt).pull
          (cd_block.comp ((jmat_cd i j).comp contDiff_sp)).contDiffAt
      exact ⟨S.contDiffAt_sliceCoframe.comp z c, triangle_of S,
        fun h => congrArg sliceCoframe (formula_cross g h)⟩)
  exact ⟨fun z => pull (eta 4) (v (fold z)), {
    cd := contDiff_const.pull (cv.comp fold_cd)
    per t x k := by simp only [fold_per]
    tail ht x := by rw [fold_tail ht]
    sliced _ := triangle_sliced (tv _)
    reads := fun _ _ hi => by
      dsimp only
      rw [e _ _ (fold_mem hi), (s.sliced (fold_mem hi)).sliceCoframe_pull]
  }⟩

/-! ## Extending matter

Select with nonnegativity in the time slab. Insert a final momentum cutoff.
-/

structure Matter (f : Density Y) (F : V 4 → V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ (Function.uncurry F)
  per (t) : TPer fun x => F (tx t x)
  tail {t} : 2 < |t| → ∀ x, F (tx t x) = F (tx 3 x)
  band : ∃ b B : ℝ, 0 < b ∧ ∀ (z p), F z p ≠ 0 → ‖p‖ ∈ Icc b B
  nonneg {z : V 4} : z 0 ∈ Icc 0 1 → ∀ p, 0 ≤ F z p
  reads : Reads (distribution f) F

lemma distribution_cross (h : cross i j (sp z)) (p) :
    distribution f i z ((jmat i j (sp z))ᵀ *ᵥ p) = distribution f j (trip i j z) p := by
  have he := jac_patch ((patch i).map_target h.1) h.2
  rw [(patch i).right_inv h.1] at he
  unfold distribution
  rw [panel_symm_trip h, panel_symm]
  dsimp
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, he]

lemma extendMatter (s : Gas g f) : ∃ F, Matter f F := by
  have c : ContDiff ℝ ∞ (fun y : V 4 × V 3 => sp y.1) := contDiff_sp.comp contDiff_fst
  let ok (y : V 4 × V 3) := {a : ℝ | y.1 0 ∈ Icc 0 1 → 0 ≤ a}
  have cv y : Convex ℝ (ok y) := fun _ ha _ hb _ _ h k _ ht =>
    add_nonneg (mul_nonneg h (ha ht)) (mul_nonneg k (hb ht))
  obtain ⟨v, C, pos, e⟩ := select (fun i y => distribution f i y.1 y.2)
    c.continuous cv (d := 0) (fun _ _ => le_rfl) (fun i j => by
      refine ⟨fun y => distribution f j (trip i j y.1)
        ((jmat j i (move i j (sp y.1)))ᵀ *ᵥ y.2), fun y hy => ?_⟩
      have hm : sp (trip i j y.1) ∈ (patch j).target := by rw [sp_trip]; exact hy
      have cJ := (jmat_cd j i).comp ((move_cd i j).comp c)
      refine ⟨?_, fun ht => s.nonneg (z := trip i j y.1) ⟨ht, hm⟩ _, fun h => ?_⟩
      · exact (s.cd_f hm _).comp y (((trip_cd i j).comp contDiff_fst).prodMk
          (cJ.matrix_transpose.matrix_mulVec contDiff_snd)).contDiffAt
      · dsimp only
        rw [← distribution_cross h, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          jmat_left_inv, Matrix.transpose_one, Matrix.one_mulVec])
  obtain ⟨b, B, hb, h⟩ := s.band
  let S := {p : V 3 | ‖p‖ ∈ Icc b B}
  let U := {p : V 3 | ‖p‖ ∈ Ioo (b / 2) (B + 1)}
  have hd : S ⊆ U := fun _ hp =>
    ⟨(half_lt_self hb).trans_le hp.1, hp.2.trans_lt (lt_add_one _)⟩
  have ou : IsOpen U := isOpen_Ioo.preimage continuous_norm
  obtain ⟨w, h₁, h₀, hw⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (V 3)) (n := ⊤) (s := S) (t := U)
    (isClosed_Icc.preimage continuous_norm) (by rwa [ou.interior_eq])
  refine ⟨fun z p => w p * v (fold z, p), {
    cd := ((contMDiff_iff_contDiff.mp w.contMDiff).comp contDiff_snd).mul
      (C.comp ((fold_cd.comp contDiff_fst).prodMk contDiff_snd))
    per t x k := by simp only [fold_per]
    tail ht x := by rw [fold_tail ht]
    band := ?_
    nonneg hz p := mul_nonneg (hw p).1 (pos _ (by dsimp; rwa [(fold_time hz).self_of_nhds]))
    reads := ?_
  }⟩
  · refine ⟨b / 2, B + 1, half_pos hb, fun z p hp => ?_⟩
    have hh : p ∈ U := by
      by_contra hn
      exact hp (by rw [h₀ p hn, zero_mul])
    exact ⟨hh.1.le, hh.2.le⟩
  · intro i z hz
    funext p
    simp only [e i (fold z, p) (fold_mem hz)]
    by_cases hp : distribution f i (fold z) p = 0
    · rw [hp, mul_zero]
    · have he : w p = 1 := subset_of_mem_nhdsSet h₁ (h i _ p (fold_mem hz) hp)
      rw [he, one_mul]

/-!
## The card: a coframe respecting the fixed internal transition rotations

Use the positive square root in spatial coordinates relative to a
reference spatial coframe. (So it is the *reference* coframe which can be
arbitrarily fixed by Cholesky.)
-/

section
open _root_.Matrix

variable {G H : Mat 4 4} {F P R J : Mat 3 3}

lemma slice_block (H : Mat 4 4) (J : Mat 3 3) :
    sliceMetric (pull H (block J)) = pull (sliceMetric H) J := by
  have h : block J * sliceIncl 3 = sliceIncl 3 * J := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec, sliceIncl_mulVec, sliceIncl_mulVec, block_mulVec_tx]
  rw [← pull_sliceIncl, ← pull_mul, h, pull_mul, pull_sliceIncl]

lemma lapse_shift (h : pull H (block J) = G) (hj : J.det ≠ 0) :
    sliceLapse H = sliceLapse G ∧ J *ᵥ sliceShift G = sliceShift H := by
  have hh : block J * G⁻¹ = H⁻¹ * (block J⁻¹)ᵀ := by
    rw [← h, inv_pull, ← mul_assoc, ← mul_assoc, mul_nonsing_inv, one_mul, block_inv J hj]
    rw [block_det]
    exact hj.isUnit
  have col : block J *ᵥ G⁻¹.col 0 = H⁻¹.col 0 := by
    change (block J * G⁻¹).col 0 = _
    rw [hh]
    funext i
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
  have tt : G⁻¹ 0 0 = H⁻¹ 0 0 := by
    rw [block_mulVec] at col
    exact congrFun col 0
  have flow : block J *ᵥ sliceFlow G = sliceFlow H := by
    rw [sliceFlow, sliceFlow, tt, mulVec_smul, col]
  constructor
  · rw [sliceLapse, sliceLapse, tt]
  · rw [sliceShift, sliceShift, mulVec_neg, ← flow, block_mulVec, sp_tx]

/-! ### Spatial part -/

def base (G : Mat 4 4) (F : Mat 3 3) := pull (sliceMetric G) F⁻¹
def leg (G : Mat 4 4) (F : Mat 3 3) := matRoot (base G F) * F

lemma pos_base (hg : Sliced G) (hf : F.det ≠ 0) : (base G F).PosDef :=
  hg.sliceMetric_posDef.pull_of_det_ne (mat_inv_det_ne hf)

lemma metric_leg (hg : Sliced G) (hf : F.det ≠ 0) :
    pull 1 (leg G F) = sliceMetric G := by
  rw [pull, mul_one]
  exact root_gram hf hg.sliceMetric_posDef

lemma pos_leg (hg : Sliced G) (hf : 0 < F.det) : 0 < (leg G F).det := by
  rw [leg, det_mul]
  exact mul_pos (matRoot_pos (pos_base hg hf.ne')).det_pos hf

lemma leg_cross (h : pull H (block J) = G) (hr : IsTurn R)
    (hf : F.det ≠ 0) (hp : P.det ≠ 0) (he : R * P * J = F) :
    R * leg H P * J = leg G F := by
  have k : Rᵀ * F = P * J := by
    rw [← he, ← mul_assoc, ← mul_assoc, hr.1, one_mul]
  have t : pull (sliceMetric H) J = sliceMetric G := by rw [← slice_block, h]
  unfold leg base
  rw [← root_change hf hp hr.1 he t]
  simp only [mul_assoc, k]

/-! ### Spacetime coframe

The same formula and some of the same proofs as `sliceCoframe`,
with `leg` replacing Cholesky.
-/

def card (G : Mat 4 4) (F : Mat 3 3) : Mat 4 4 :=
  let L := leg G F
  Matrix.of (Fin.cons (Pi.single 0 (sliceLapse G))
    (fun i => tx ((L *ᵥ sliceShift G) i) (L i)))

lemma row (G : Mat 4 4) (F : Mat 3 3) :
    card G F 0 = Pi.single 0 (sliceLapse G) := rfl

lemma space (G : Mat 4 4) (F : Mat 3 3) :
    sliceMetric (card G F) = leg G F := by
  ext i j
  change card G F i.succ j.succ = _
  simp only [card, of_apply, Fin.cons_succ, tx_succ]

lemma card_mulVec (G : Mat 4 4) (F : Mat 3 3) (v : V 4) :
    card G F *ᵥ v =
    tx (sliceLapse G * v 0) (leg G F *ᵥ (sp v + v 0 • sliceShift G)) := by
  rw [mulVec_add, mulVec_smul]
  funext i
  cases i using Fin.cases with
  | zero =>
      rw [tx_zero, mulVec, row, single_dotProduct]
  | succ i =>
      rw [tx_succ, mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [card, of_apply, Fin.cons_succ, tx_zero, tx_succ,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_comm, mul_comm _ (v 0)]
      rfl

lemma card_metric (hg : Sliced G) (hf : F.det ≠ 0) :
    pull (eta 4) (card G F) = G := by
  apply bil_ext
  intro v w
  rw [bil_pull, card_mulVec, card_mulVec, bil_eta_tx, ← bil_one, ← bil_pull,
    metric_leg hg hf, hg.bil_decomp]
  ring

lemma card_pos (hg : Sliced G) (hf : 0 < F.det) : 0 < (card G F).det := by
  rw [det_coframe _ (by simp [row, Pi.single_eq_of_ne]),
    row, Pi.single_eq_same, space]
  exact mul_pos hg.lapse_pos (pos_leg hg hf)

lemma card_init (hf : F.det ≠ 0) (h : Fᵀ * F = sliceMetric G) :
    sliceMetric (card G F) = F := by
  have hh : sliceMetric G = pull 1 F := by rw [pull, mul_one, h]
  rw [space, leg, base, hh, pull_pull_inv _ hf, matRoot_one, one_mul]

lemma card_cross (h : pull H (block J) = G) (hj : J.det ≠ 0) (hr : IsTurn R)
    (hf : F.det ≠ 0) (hp : P.det ≠ 0) (he : R * P * J = F) :
    block R * card H P * block J = card G F := by
  obtain ⟨hl, hs⟩ := lapse_shift h hj
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, block_mulVec J, card_mulVec, card_mulVec,
    block_mulVec_tx, tx_zero, sp_tx, hl, ← hs, ← mulVec_smul, ← mulVec_add,
    mulVec_mulVec, mulVec_mulVec]
  rw [leg_cross h hr hf hp he]

lemma card_cd {x : V 4} {g : V 4 → Mat 4 4} {f : V 4 → Mat 3 3}
    (cg : ContDiffAt ℝ ∞ g x) (cf : ContDiffAt ℝ ∞ f x)
    (hg : Sliced (g x)) (hf : (f x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => card (g z) (f z)) x := by
  have cb : ContDiffAt ℝ ∞ (fun z => base (g z) (f z)) x :=
    cg.sliceMetric.pull (cf.matrix_inv hf)
  have c : ContDiffAt ℝ ∞ (fun z => leg (g z) (f z)) x :=
    ((matRoot_cd (pos_base hg hf)).comp x cb).matrix_mul cf
  refine contDiffAt_matrix.mpr fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [card, of_apply, Fin.cons_zero, Fin.cons_succ,
      tx_zero, tx_succ, Pi.single_eq_same]
  · exact cg.sliceLapse hg
  · simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
    exact contDiffAt_const
  · exact contDiffAt_pi.mp (c.matrix_mulVec (cg.sliceShift hg)) _
  · exact c.matrix_elem _ _

lemma card_adapt (hg : Sliced G) (hf : 0 < F.det) :
    CEFE.Wave.Adapt (card G F) where
  det := (card_pos hg hf).ne'
  hor := by
    funext i
    rw [row]
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
  dt := by
    let e := card G F
    have hv (j) : sliceLapse G * e⁻¹ 0 j = (1 : Mat 4 4) 0 j := by
      rw [← mul_nonsing_inv e (card_pos hg hf).ne'.isUnit]
      change _ = card G F 0 ⬝ᵥ _
      rw [row, single_dotProduct]
    have pos : 0 < e⁻¹ 0 0 := by
      have h := hv 0
      rw [Matrix.one_apply_eq] at h
      exact pos_of_mul_pos_right (h.symm ▸ one_pos) hg.lapse_pos.le
    have zero : CEFE.tail (e⁻¹ 0) = 0 := by
      funext i
      have h := hv i.succ
      rw [Matrix.one_apply_ne (Ne.symm (Fin.succ_ne_zero i))] at h
      exact (mul_eq_zero.mp h).resolve_left hg.lapse_pos.ne'
    have d : CEFE.dot 0 0 = 0 := by simp [CEFE.dot, CEFE.sum3]
    change CEFE.timelike (e⁻¹ 0)
    refine ⟨pos, ?_⟩
    rw [CEFE.mdot, zero, d, add_zero]
    exact neg_neg_of_pos (mul_pos pos pos)

end

/-! ## Assemble

* `rack` (reference spatial coframe taking coordinate to auxiliary
  components); `turn` (rotation between two such reference frames,
  extended to a change-of-basis even off overlap)
* matching spacetime coframes, using `card`
-/

def rack (G : V 4 → Mat 4 4) (x : V 3) := cholesky (sliceMetric (G (tx 0 x)))

def side (G : V 4 → Mat 4 4) (i j : Disk Y) (x : V 3) :=
  rack G (move i j x) * jmat i j x

def turn (G : V 4 → Mat 4 4) (i j : Disk Y) (x : V 3) :=
  rack G x * (side G i j x)⁻¹

variable {G : V 4 → Mat 4 4}

namespace Lining

variable (s : Lining g G)
include s

lemma gcross (h : cross i j (sp z)) :
    pull (G (trip i j z)) (block (jmat i j (sp z))) = G z := by
  have ht : sp (trip i j z) ∈ (patch j).target := by rw [sp_trip]; exact h.mem
  have hc : cross i j (sp (fold z)) := by rwa [sp_fold h.1]
  rw [s.reads ht, fold_trip h, s.reads h.1, ← formula_cross g hc, sp_fold h.1]

lemma rack_pos (x) : 0 < (rack G x).det :=
  det_cholesky_pos (s.sliced _).sliceMetric_posDef

lemma rack_spec (x) :
    (rack G x)ᵀ * rack G x = sliceMetric (G (tx 0 x)) :=
  cholesky_spec (s.sliced _).sliceMetric_posDef

lemma rack_cd : ContDiff ℝ ∞ (rack G) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (contDiffAt_cholesky (s.sliced (tx 0 x)).sliceMetric_posDef).comp x
    (s.cd.sliceMetric.comp (contDiff_const.tx contDiff_id)).contDiffAt

lemma rack_per : TPer (rack G) := by
  intro x k
  exact congrArg (cholesky ∘ sliceMetric) (s.per 0 x k)

lemma side_unit (i j : Disk Y) (x) : IsUnit (side G i j x).det := by
  rw [side, Matrix.det_mul]
  exact (mul_ne_zero (s.rack_pos _).ne' (jmat_det_ne i j _)).isUnit

lemma turns (i j : Disk Y) (x) :
    turn G i j x * rack G (move i j x) * jmat i j x = rack G x := by
  rw [mul_assoc, ← side, turn, mul_assoc, Matrix.nonsing_inv_mul _ (s.side_unit i j x), mul_one]

lemma turn_cd (i j : Disk Y) : ContDiff ℝ ∞ (turn G i j) :=
  s.rack_cd.matrix_mul
    (((s.rack_cd.comp (move_cd i j)).matrix_mul (jmat_cd i j)).matrix_inv
      (fun x => (s.side_unit i j x).ne_zero))

lemma turn_per (i j : Disk Y) : TPer (turn G i j) := by
  intro x k
  unfold turn side
  rw [s.rack_per x k, move_grid, s.rack_per _ k, jmat_per i j x k]

lemma turn_self (i : Disk Y) (x) : turn G i i x = 1 := by
  rw [turn, side, move_self, jmat_self, mul_one,
    Matrix.mul_nonsing_inv _ (s.rack_pos _).ne'.isUnit]

lemma turn_comp (h : cross i j x) (g' : cross i k x) :
    turn G i j x * turn G j k (move i j x) = turn G i k x := by
  have he : turn G i j x * turn G j k (move i j x) * side G i k x = rack G x := by
    rw [side, ← h.comp g', ← h.jmat_comp g', mul_assoc,
      ← mul_assoc (rack G _), ← mul_assoc (turn G j k _),
      ← mul_assoc (turn G j k _), s.turns, ← mul_assoc, s.turns]
  apply Eq.trans _ (show rack G x * (side G i k x)⁻¹ = _ from rfl)
  rw [← he, mul_assoc (_ * turn G j k _),
    Matrix.mul_nonsing_inv _ (s.side_unit i k x), mul_one]

lemma rotation (h : cross i j x) : IsTurn (turn G i j x) := by
  have met : pull (sliceMetric (G (tx 0 (move i j x)))) (jmat i j x) =
      sliceMetric (G (tx 0 x)) := by
    have e := s.gcross (z := tx 0 x) (i := i) (j := j) (by rw [sp_tx]; exact h)
    rw [trip_tx, sp_tx] at e
    rw [← slice_block, e]
  have p (x) : pull 1 (rack G x) = sliceMetric (G (tx 0 x)) := by
    rw [pull, mul_one, s.rack_spec]
  have e : pull 1 (rack G x) = pull 1 (side G i j x) := by
    rw [p, side, pull_mul, p, met]
  have r : (turn G i j x)ᵀ * turn G i j x = 1 := by
    have r' : pull 1 (turn G i j x) = 1 := by
      rw [turn, pull_mul, e, pull_pull_inv _ (s.side_unit i j x).ne_zero]
    rwa [pull, mul_one] at r'
  refine ⟨r, ?_⟩
  have hd := congrArg Matrix.det (s.turns i j x)
  rw [Matrix.det_mul, h.det, mul_one, Matrix.det_mul] at hd
  have hp : 0 < (turn G i j x).det :=
    pos_of_mul_pos_left (hd.symm ▸ s.rack_pos x) (s.rack_pos _).le
  have he := congrArg Matrix.det r
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  exact (sq_eq_sq₀ hp.le zero_le_one).mp (by rw [one_pow, sq, he])

lemma turn_swap (h : cross i j x) :
    (turn G i j x)ᵀ = turn G j i (move i j x) := by
  have e := s.turn_comp h (cross_self h.1)
  rw [s.turn_self] at e
  rw [← (s.rotation h).inv]
  exact Matrix.inv_eq_right_inv e

end Lining

variable {F : V 4 → V 3 → ℝ}

lemma f_cross (r : Matter f F) (h : cross i j (sp z)) (p) :
    F z ((jmat i j (sp z))ᵀ *ᵥ p) = F (trip i j z) p := by
  have ht : sp (trip i j z) ∈ (patch j).target := by rw [sp_trip]; exact h.mem
  have hc : cross i j (sp (fold z)) := by rwa [sp_fold h.1]
  rw [r.reads h.1, r.reads ht, fold_trip h, ← distribution_cross hc, sp_fold h.1]

lemma carries (gas : Gas g f) (s : Lining g G) (r : Matter f F)
    (hz : z ∈ box i) : Carries G F z := by
  intro p hp
  have he : Function.uncurry F =ᶠ[𝓝 (z, p)] Function.uncurry (distribution f i) :=
    (continuous_fst.continuousAt.eventually (r.reads.near hz)).mono (fun _ e => congrFun e _)
  have hm := s.reads.near hz
  rw [he.fderiv_eq, hm.eq_of_nhds, Bichar.force_congr hm]
  exact gas.carries hz p hp

def dressed (gas : Gas g f) (s : Lining g G) (r : Matter f F) : Auxiliary Y where
  G := G
  e z := card (G z) (rack G (sp z))
  f := F
  F := rack G
  rot := turn G
  G_cd := s.cd
  e_cd := contDiff_iff_contDiffAt.mpr fun z => card_cd s.cd.contDiffAt
    (s.rack_cd.comp contDiff_sp).contDiffAt (s.sliced z) (s.rack_pos _).ne'
  f_cd := r.cd
  F_cd := s.rack_cd
  rot_cd := s.turn_cd
  G_per := s.per
  e_per t x k := by
    dsimp only
    rw [sp_tx, sp_tx, s.rack_per x k]
    exact congrArg (fun B => card B (rack G x)) (s.per t x k)
  f_per := r.per
  F_per := s.rack_per
  rot_per := s.turn_per
  e_tail ht x := by rw [sp_tx, sp_tx, s.tail ht]
  f_tail := r.tail
  sliced := s.sliced
  metric z := card_metric (s.sliced z) (s.rack_pos _).ne'
  adapt z := card_adapt (s.sliced z) (s.rack_pos _)
  e_pos z := card_pos (s.sliced z) (s.rack_pos _)
  e_init x := by rw [sp_tx]; exact card_init (s.rack_pos x).ne' (s.rack_spec x)
  F_chol _ := rfl
  F_pos := s.rack_pos
  G_cross := s.gcross
  e_cross {i j z} h := by
    rw [sp_trip]
    exact card_cross (s.gcross h) (jmat_det_ne i j _) (s.rotation h)
      (s.rack_pos _).ne' (s.rack_pos _).ne' (s.turns i j _)
  f_cross := f_cross r
  F_cross := s.turns
  rot_turn := s.rotation
  rot_self := s.turn_self
  rot_swap := s.turn_swap
  rot_comp := s.turn_comp
  band := r.band
  nonneg := r.nonneg
  carries := carries gas s r
  einstein hz := by
    have hm := s.reads.near hz
    rw [Coord.einstein_congr hm, hm.eq_of_nhds, (r.reads.near hz).eq_of_nhds, gas.einstein hz]

public theorem dress (gas : Gas g f) : ∃ a : Auxiliary Y, Matches g a ∧ a.fuel ⊆ fuel f := by
  obtain ⟨G, s⟩ := extendMetric gas
  obtain ⟨F, r⟩ := extendMatter gas
  refine ⟨dressed gas s r, fun _ _ hz => (s.reads.near hz).symm, closure_mono ?_⟩
  rintro x ⟨i, hx, p, hp⟩
  have hz : tx 0 (patch i x) ∈ box i :=
    ⟨left_mem_Icc.mpr zero_le_one, (patch i).map_source hx⟩
  change F _ _ ≠ 0 at hp
  rw [(r.reads.near hz).eq_of_nhds, distribution, panel_symm, sp_tx, tx_zero, (patch i).left_inv hx] at hp
  exact ⟨_, hp⟩

end Dressing

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
