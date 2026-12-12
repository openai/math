import OAI.Geometry.ExoticSphere.PageFibration.OrbitPants
import OAI.Geometry.Manifold.PlanarMulticurve.FourEnds

/-!
Embedded lobes in a twice-punctured disk identify peripheral level circles in the page.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open Metric PuncturedDisk

abbrev BoundaryLabel := Option Bool

def BoundaryLabel.toBool : BoundaryLabel → Bool
  | none => false
  | some i => i

variable {r : PuncturedDisk} {c d : Set ℂ} {l : BoundaryLabel}

structure EnclosesBoundary (r : PuncturedDisk) (l : BoundaryLabel) (c : Set ℂ) : Prop where
  smoothJordanCurve : SmoothJordanCurve c
  sub : c ⊆ r.disk
  test : ∀ i, r.hole i ∈ innerRegion c ↔ l = none ∨ l = some i

lemma EnclosesBoundary.unique {m : BoundaryLabel} (x : EnclosesBoundary r l c)
    (y : EnclosesBoundary r m c) :
    l = m := by
  have a := (x.test false).symm.trans (y.test false)
  have b := (x.test true).symm.trans (y.test true)
  rcases l with _|(_|_) <;> rcases m with _|(_|_) <;> simp_all

lemma EnclosesBoundary.base (x : EnclosesBoundary r l c) : r.hole l.toBool ∈ innerRegion c :=
  (x.test _).mpr (by cases l; left; rfl; right; rfl)

private def normalizer (r : PuncturedDisk) : OAI.Topology.Schoenflies.PlaneDiffeomorph := by
  have n : 1 - r.left ≠ 0 := by unfold left; split <;> norm_num
  exact {
    toFun := fun z => (z - r.left)/(1 - r.left)
    invFun := fun z => z*(1 - r.left) + r.left
    left_inv := fun z => by dsimp; rw [div_mul_cancel₀ _ n, sub_add_cancel]
    right_inv := fun z => by dsimp; rw [add_sub_cancel_right,mul_div_cancel_right₀ _ n]
    contMDiff_toFun := (show ContDiff ℝ ∞ (fun z : ℂ => (z - r.left)/(1 - r.left)) by
      fun_prop (disch := assumption)).contMDiff
    contMDiff_invFun := (show ContDiff ℝ ∞ (fun z : ℂ => z*(1 - r.left) + r.left) by fun_prop).contMDiff
  }

private lemma holes (r : PuncturedDisk) :
    punctures 2 = range (normalizer r ∘ r.hole) := by
  have n : 1 - r.left ≠ 0 := by unfold left; split <;> norm_num
  change punctures 2 = range (fun i => (_ - r.left) / (1 - r.left))
  ext z
  simp [punctures, Fin.exists_fin_two, PuncturedDisk.hole, n]

  exact or_congr eq_comm eq_comm

private lemma normalizer_mem_iff {z : ℂ} :
    normalizer r z ∈ Pages.PlanarCurves.puncturedPlane 2 ↔ ∀ i, z ≠ r.hole i := by
  rw [Pages.PlanarCurves.puncturedPlane, mem_compl_iff, holes r, mem_range]
  simp only [comp_apply, (show Injective (normalizer r) from (normalizer r).injective).eq_iff,
      not_exists]
  exact forall_congr' fun i => not_congr eq_comm

private lemma normal_essentialCurve (x : EnclosesBoundary r l c) :
    EssentialCurve 2 (normalizer r '' c) := by
  refine ⟨x.smoothJordanCurve.diffeo _, ?_, ?_⟩
  · rintro _ ⟨z, h, rfl⟩; exact normalizer_mem_iff.mpr (r.disk_iff.mp (x.sub h)).2
  rw [← diffeo_innerRegion, holes r]
  exact ⟨_, mem_image_of_mem _ x.base, ⟨_, rfl⟩⟩

private lemma normal_label [BoundaryClassification] (x : EnclosesBoundary r l c)
    (y : EnclosesBoundary r l d) :
    label 2 (normalizer r '' c) = label 2 (normalizer r '' d) := by
  apply (normal_essentialCurve x).essentialMulticurve.label_isotopicWithin
  rw [← isotopyClass_eq]
  obtain ⟨i, e⟩ := (normal_essentialCurve y).essentialClass.peripheral_two
  rw [e]
  apply BoundaryClassification.perimeter ⟨by decide, by decide⟩
    (normal_essentialCurve x).essentialClass
  rw [← e, enclosedPunctures_isotopyClass, enclosedPunctures_isotopyClass, holes r,
      ← diffeo_innerRegion, ← diffeo_innerRegion]
  ext z
  apply and_congr_right
  rintro ⟨j, rfl⟩
  rw [comp_apply, (show Injective (normalizer r) from (normalizer r).injective).mem_set_image,
      (show Injective (normalizer r) from (normalizer r).injective).mem_set_image]
  exact (x.test j).trans (y.test j).symm

private lemma isotopy_restrict (r : PuncturedDisk) {a : ℝ} (ha : 1 < a) (le : a ≤ r.radius)
    (x : IsCompact c) (y : IsCompact d)
    (small : c ∪ d ⊆ ball (0 : ℂ) a)
    (e : IsotopicWithin ComplexPlane (Pages.PlanarCurves.puncturedPlane 2) (normalizer r '' c)
        (normalizer r '' d)) :
    IsotopicWithin ComplexPlane (r.disk ∩ (ball 0 a : Set ℂ)) c d := by
  let s := (c ∪ d) ∪ closedBall (0 : ℂ) 1
  have k := mem_closedBall_self (x := (0 : ℂ)) zero_le_one
  obtain ⟨z, hz, m⟩ := (show IsCompact s from
    (x.union y).union (isCompact_closedBall ..)).exists_isMaxOn
      ⟨0, Or.inr k⟩ continuous_norm.continuousOn
  obtain ⟨b, hb, h⟩ := exists_between (show ‖z‖ < a by
    rw [← mem_ball_zero_iff]; exact hz.elim (fun u => small u) (fun u => closedBall_subset_ball ha u))
  have p := (norm_nonneg _).trans_lt hb
  have ss : s ⊆ closedRegion (sphere 0 b) := by
    rw [sphere_closedRegion _ p]
    exact fun _ hx => mem_closedBall_zero_iff.mpr ((m hx).trans hb.le)
  obtain ⟨F, pos, inj, rg, fix⟩ := peel (sphere_smoothJordanCurve (0 : ℂ) p)
    (isOpen_ball.mem_nhdsSet.mpr (by rw [sphere_closedRegion _ p]; exact closedBall_subset_ball h))

  let G := F ∘ (normalizer r).symm
  have eq : EqOn (G ∘ normalizer r) id s := by
    intro w hw; rw [comp_apply, show G _ = _ from congrArg F ((normalizer r).symm_apply_apply w)]
    exact (fix.filter_mono (nhds_le_nhdsSet (ss hw))).eq_of_nhds
  have ij : Injective G := inj.comp (normalizer r).symm.injective
  have e' := e.go (B := ComplexPlane) (i := G) isOpen_univ (subset_univ _)
    (fun _ _ => LocalDiffeoAt.comp (B := ComplexPlane) (pos.regular _) (localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) (normalizer r).symm _))
    ij.injOn (subset_univ _)
  rw [← image_comp, ← image_comp,
    (eq.mono (by dsimp [s]; exact subset_union_left.trans subset_union_left)).image_eq,
    (eq.mono (by dsimp [s]; exact subset_union_right.trans subset_union_left)).image_eq,
    image_id, image_id] at e'
  apply e'.mono
  rintro _ ⟨w, hw, rfl⟩
  have z : G w ∈ ball (0 : ℂ) a := rg (mem_range_self _)
  refine ⟨r.disk_iff.mpr ⟨(mem_ball_zero_iff.mp z).trans_le le, ?_⟩, z⟩
  intro i e0
  have ew := ij (e0.trans (eq (Or.inr (mem_closedBall_zero_iff.mpr (r.hole_norm i)))).symm)
  subst w; exact normalizer_mem_iff.mp hw i rfl

lemma one_piece {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {s : Set X} {u : ι → Set X}
    (hs : IsPreconnected s) (cl : ∀ i, IsClosed (u i)) (sep : Pairwise (Disjoint on u))
    (sub : s ⊆ ⋃ i, u i) {i} (m : (s ∩ u i).Nonempty) : s ⊆ u i := by
  let t := ⋃ j : {j : ι // i ≠ j}, u j
  have ct : IsClosed t := isClosed_iUnion_of_finite fun _ => cl _
  have l : s ⊆ u i ∪ t := by
    refine sub.trans (iUnion_subset fun j => ?_)
    by_cases e : i = j
    · rw [e]; exact subset_union_left
    exact (subset_iUnion (fun j : {j : ι // i ≠ j} => u j) ⟨j, e⟩).trans subset_union_right
  intro x hx; rcases l hx with h | h
  · exact h
  obtain ⟨_, _, a, b⟩ := isPreconnected_closed_iff.mp hs _ _ (cl i) ct l m ⟨x, hx, h⟩
  obtain ⟨j, y⟩ := mem_iUnion.mp b
  exact False.elim (disjoint_left.mp (sep j.property) a y)

def PuncturedDisk.truncatedDisk (r : PuncturedDisk) (s : ℝ) := r.disk ∩ ball 0 (r.radiusAtHeight s)

lemma PuncturedDisk.truncatedDisk_iff (r : PuncturedDisk) {s z} (hs : s ∈ wide) :
    z ∈ r.truncatedDisk s ↔ z ∈ r.disk ∧ r.orientHeight (r.height z) < r.orientHeight s :=
  and_congr Iff.rfl (mem_ball_zero_iff.trans (r.lt_rad hs (norm_nonneg _)))

lemma match_lobes [BoundaryClassification] {ι : Type} [Finite ι] {u v : ι → Set ℂ}
    {m : ι → BoundaryLabel}
    {s} (hs : s ∈ seamInterval)
    (x : ∀ i, EnclosesBoundary r (m i) (u i)) (y : ∀ i, EnclosesBoundary r (m i) (v i))
    (xs : ∀ i, u i ⊆ r.truncatedDisk s) (ys : ∀ i, v i ⊆ r.truncatedDisk s)
    (xd : Pairwise (Disjoint on u)) (yd : Pairwise (Disjoint on v)) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within (r.truncatedDisk s) ∧
      ∃ e : ι ≃ ι, (∀ i, m (e i) = m i) ∧
        ∀ i, p.f 1 '' u i = v (e i) := by
  obtain ⟨p, w, E⟩ : IsotopicWithin ComplexPlane (r.truncatedDisk s) (⋃ i, u i) (⋃ i, v i) := by
    have h := r.rad_hi (wide_of hs)
    apply isotopy_restrict r (by linarith) (r.rad_in hs).le
      (isCompact_iUnion fun i => (x i).smoothJordanCurve.compact)
      (isCompact_iUnion fun i => (y i).smoothJordanCurve.compact)
      (union_subset (iUnion_subset fun i => (xs i).trans inter_subset_right)
        (iUnion_subset fun i => (ys i).trans inter_subset_right))
    rw [image_iUnion, image_iUnion]
    have X i := (normal_essentialCurve (x i)).essentialMulticurve
    have Y i := (normal_essentialCurve (y i)).essentialMulticurve
    have xu : Pairwise (Disjoint on fun i => normalizer r '' u i) :=
      fun _ _ h => disjoint_image_of_injective (normalizer r).injective (xd h)
    have yu : Pairwise (Disjoint on fun i => normalizer r '' v i) :=
      fun _ _ h => disjoint_image_of_injective (normalizer r).injective (yd h)
    apply BoundaryClassification.isotopic_of_equal_class ⟨by decide, by decide⟩
      (EssentialMulticurve.iUnion X xu) (EssentialMulticurve.iUnion Y yu)
    rw [label_iUnion (fun i => (X i).toMulticurve) xu, label_iUnion (fun i => (Y i).toMulticurve)
        yu]
    exact finsum_congr fun i => normal_label (x i) (y i)
  let g i : Set ℂ := p.f 1 '' u i
  have hg i : SmoothJordanCurve (g i) := (x i).smoothJordanCurve.diffeo _
  have gd : Pairwise (Disjoint on g) :=
    fun _ _ h => disjoint_image_of_injective (p.f 1).injective (xd h)
  have e : (⋃ i, g i) = ⋃ i, v i := (image_iUnion ..).symm.trans E
  have ex i : ∃ j, g i = v j := by
    obtain ⟨z, Z⟩ := (hg i).connected.nonempty
    obtain ⟨j, m⟩ := mem_iUnion.mp (e.subset (mem_iUnion_of_mem i Z))
    exact ⟨j, Subset.antisymm
      (one_piece (hg i).connected.isPreconnected
        (fun k => (y k).smoothJordanCurve.compact.isClosed) yd
        ((subset_iUnion g i).trans e.subset) ⟨z, Z, m⟩)
      (one_piece (y j).smoothJordanCurve.connected.isPreconnected
        (fun k => (hg k).compact.isClosed) gd
        ((subset_iUnion v j).trans e.symm.subset) ⟨z, m, Z⟩)⟩
  choose f hf using ex
  have inj : Injective f := by
    intro i j h
    by_contra n
    obtain ⟨z, Z⟩ := (hg i).connected.nonempty
    exact disjoint_left.mp (gd n) Z (by rwa [hf, ←h, ←hf])

  refine ⟨p, w, Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, ?_, hf⟩
  intro i
  refine (y (f i)).unique ⟨(y (f i)).smoothJordanCurve, (y (f i)).sub, fun j => ?_⟩
  have fix : p.f 1 (r.hole j) = _ := w.fixed 1
    (show r.hole j ∉ r.truncatedDisk s from fun m => (r.disk_iff.mp m.1).2 j rfl)
  rw [← hf, ← (x i).test j]
  change _ ∈ innerRegion (_ '' u i) ↔ _
  let A : OAI.Topology.Schoenflies.PlaneDiffeomorph := p.f 1
  change _ ∈ innerRegion (A '' _) ↔ _
  rw [← diffeo_innerRegion]
  change A _ = r.hole j at fix
  conv_lhs => rw [← fix]
  exact A.injective.mem_set_image

lemma EnclosesBoundary.isotopicWithin [BoundaryClassification] (x : EnclosesBoundary r l c)
    (y : EnclosesBoundary r l d) :
    IsotopicWithin ComplexPlane r.disk c d := by
  apply IsotopicWithin.mono (s := c) (t := d) (isotopy_restrict r
    (show 1 < r.radius by unfold PuncturedDisk.radius powRad; split <;> norm_num) le_rfl
    x.smoothJordanCurve.compact y.smoothJordanCurve.compact
    (union_subset (fun _ h => mem_ball_zero_iff.mpr (x.sub h).1)
      (fun _ h => mem_ball_zero_iff.mpr (y.sub h).1)) _) inter_subset_left
  exact BoundaryClassification.isotopic_of_equal_class ⟨by decide, by decide⟩
    (normal_essentialCurve x).essentialMulticurve
    (normal_essentialCurve y).essentialMulticurve (normal_label x y)

namespace PuncturedDisk

def center (r : PuncturedDisk) : BoundaryLabel → ℂ
  | none => 0
  | some i => r.hole i

def size (r : PuncturedDisk) : BoundaryLabel → Set ℝ
  | none => Ioo 3 r.radius
  | some _ => Ioo 0 (1/2)

variable {t : ℝ} {z : ℂ}

lemma size_pos (ht : t ∈ r.size l) : 0 < t := by
  cases l
  · exact lt_trans (by norm_num) ht.1
  exact ht.1

lemma norm_lt_two_of_mem_hole (r : PuncturedDisk) {i : Bool} (h : z ∈ ball (r.hole i) 1) :
    ‖z‖ < 2 := by
  rw [mem_ball, dist_eq_norm] at h
  linarith [norm_le_norm_sub_add z (r.hole i), r.hole_norm i]

lemma hole_sep (r : PuncturedDisk) {i j} (n : i ≠ j) :
    1 ≤ dist (r.hole i) (r.hole j) := by
  rw [dist_eq_norm]; unfold hole left; cases i <;> cases j <;> try contradiction
  all_goals dsimp; split <;> norm_num

def levelCircle (r : PuncturedDisk) (l : BoundaryLabel) (t : ℝ) := sphere (r.center l) t

lemma levelCircle_bound {i} (ht : t ∈ r.size (some i)) (h : z ∈ r.levelCircle (some i) t) :
    ‖z‖ < 2 ∧ dist z (r.hole i) < 1/2 := by
  have d := (mem_sphere.mp h).trans_lt ht.2
  exact ⟨r.norm_lt_two_of_mem_hole (mem_ball.mpr (d.trans (by norm_num))), d⟩

lemma levelCircle_outer (ht : t ∈ r.size none) (h : z ∈ r.levelCircle none t) : 3 < ‖z‖ :=
  ht.1.trans_eq (mem_sphere_zero_iff_norm.mp h).symm

lemma levelCircle_eq_of {l' t'} (ht : t ∈ r.size l) (ht' : t' ∈ r.size l')
    (h : z ∈ r.levelCircle l t) (h' : z ∈ r.levelCircle l' t') : l = l' ∧ t = t' := by
  suffices l = l' by subst l; exact ⟨rfl,(mem_sphere.mp h).symm.trans (mem_sphere.mp h')⟩
  rcases l with _|i <;> rcases l' with _|j
  · rfl
  · linarith [levelCircle_outer ht h, (levelCircle_bound ht' h').1]
  · linarith [(levelCircle_bound ht h).1, levelCircle_outer ht' h']
  by_cases e : i = j
  · rw [e]
  linarith [r.hole_sep e, (levelCircle_bound ht h).2, (levelCircle_bound ht' h').2,
    dist_triangle (r.hole i) z (r.hole j), dist_comm z (r.hole i)]

lemma levelCircle_enclosesBoundary (ht : t ∈ r.size l) :
    EnclosesBoundary r l (r.levelCircle l t) := by
  have p := size_pos ht
  refine ⟨sphere_smoothJordanCurve _ p, ?_, ?_⟩
  · intro z h
    rcases l with _|i
    · exact r.disk_outer (lt_trans (by norm_num) (levelCircle_outer ht h))
        ((mem_sphere_zero_iff_norm.mp h).trans_lt ht.2)
    refine r.disk_iff.mpr ⟨(levelCircle_bound ht h).1.trans (by
      unfold PuncturedDisk.radius powRad; split <;> norm_num), ?_⟩
    rintro j rfl
    have d : dist (r.hole j) (r.hole i) = t := mem_sphere.mp h
    by_cases e : j = i
    · rw [e, dist_self] at d; linarith
    linarith [r.hole_sep e, ht.2]
  intro i; rw [levelCircle, sphere_innerRegion _ p]
  rcases l with _|j
  · exact iff_of_true (mem_ball_zero_iff.mpr (lt_trans
      ((r.hole_norm i).trans_lt (by norm_num)) ht.1)) (.inl rfl)
  change dist (r.hole i) (r.hole j) < t ↔ _
  by_cases e : i = j
  · simp [e, p]
  simp [Ne.symm e]; linarith [ht.2, r.hole_sep e]

lemma seamChart_size (r : PuncturedDisk) {s} (hs : s ∈ seamInterval) :
    r.radiusAtHeight s ∈ r.size none :=
  ⟨lt_trans (by norm_num) (r.rad_hi (wide_of hs)), r.rad_in hs⟩

lemma polarPoint_range (p : ℂ) (ht : 0 < t) :
    range (fun x : Circle => p + polarPoint x t) = sphere p t := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩; rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, polarPoint_norm _ ht.le]
  intro z h; rw [mem_sphere, dist_eq_norm] at h
  exact ⟨unitDirection (z - p), by dsimp; rw [← h, polarPoint_unitDirection, add_sub_cancel]⟩

lemma pc_hole (b i) : (productModel b).hole i = pole i := by cases b <;> rfl

lemma levelCircle_endCircle (M : PageCharts) (b i : Bool) (ht : 0 < t) :
    M.map b '' (productModel b).levelCircle (some i) t = M.endCircle (b, i) t := by
  rw [levelCircle, center, pc_hole, ← polarPoint_range _ ht, ← range_comp]; rfl

lemma levelCircle_tip (b : Bool) {s} (hs : s ∈ seamInterval) :
    (productModel b).levelCircle none ((productModel b).radiusAtHeight s) =
      range (fun y => annulusCoords b (y, s)) := by
  ext w
  change w ∈ sphere (0 : ℂ) _ ↔ _
  rw [mem_sphere_zero_iff_norm, PuncturedDisk.norm_rad _ (wide_of hs), pc_h]
  refine ⟨fun h => tip_reach b hs h, ?_⟩
  rintro ⟨y, rfl⟩; exact tip_h b y hs

lemma levelCircle_row (M : PageCharts) (b : Bool) {s} (hs : s ∈ Icc (-4 : ℝ) 4) :
    M.map b '' (productModel b).levelCircle none ((productModel b).radiusAtHeight s) =
      M.centralCircle s := by
  rw [levelCircle_tip b (seamInterval_of hs), ← range_comp]
  exact congrArg range (funext (fun y => M.map_annulusCoords b y hs))

end PuncturedDisk

lemma EnclosesBoundary.essentialCurve [BoundaryClassification] {b : Bool} (M : PageCharts)
    (x : EnclosesBoundary (productModel b) l c) :
    EssentialCurve 3 (M.map b '' c) := by
  obtain ⟨d, y, p⟩ :
      ∃ d, EnclosesBoundary (productModel b) l d ∧ EssentialCurve 3 (M.map b '' d) := by
    rcases l with _ | i
    · have n : (0:ℝ) ∈ Icc (-4:ℝ) 4 := by norm_num
      exact ⟨_, levelCircle_enclosesBoundary (seamChart_size _ seamInterval_zero),
        by rw [levelCircle_row M b n]; exact M.centralCircle_essentialCurve n⟩
    exact ⟨_, levelCircle_enclosesBoundary (show 1/4 ∈ (productModel b).size
          (some i) from ⟨by norm_num, by norm_num⟩),
      by rw [levelCircle_endCircle _ _ _ (by norm_num)]; exact M.endCircle_essentialCurve _ ⟨by norm_num, by norm_num⟩⟩
  have e := y.isotopicWithin x
  have s := y.sub
  rw [pc_disk] at e s
  exact p.isotopicWithin ((e.go (B := ComplexPlane) (i := M.map b) twicePuncturedDisk_open
        Subset.rfl
    (fun _ h => (M.oriented b h).regular) (M.inj b) s).mono (M.sub b).image_subset)

end PageFibration

end

end OAI.Geometry.ExoticSphere
