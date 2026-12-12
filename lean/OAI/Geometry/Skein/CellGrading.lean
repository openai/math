import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.Metrizable
import OAI.Geometry.Skein.EulerShift
import OAI.Geometry.Skein.Retiming.Cylinder
import OAI.Topology.SurfaceCells

/-!
The quantum shift equals the negative alternating cell count for surfaces. In particular it vanishes
on tori.
-/

/-! For use with the actual representative-grade checks (worked over the collar). -/

namespace OAI.Geometry.Skein.CellGrading

noncomputable section
open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Classical

open OAI.Topology.AlexanderSpanier OAI.Topology.NeighborhoodRetract Skein OAI.Topology.SurfaceCells

variable {X : Type} [TopologicalSpace X]

private lemma hasEuler_sphere_of_equiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n v}
    (l : Cube n ≃L[ℝ] E) (h : HasEuler (sphere (0 : E) 1) v) : HasEuler
      (sphere (0 : Cube n) 1) v := by
  let L := l.toHomeomorph
  let V : Set E := L '' closedBall 0 1
  have c : Convex ℝ V := (convex_closedBall (0 : Cube n) 1).linear_image l.toLinearMap
  have e : (interior V).Nonempty := by rw [show interior V=L '' _ from (L.image_interior _).symm]; apply Set.Nonempty.image; exact ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  obtain ⟨b, -, -, w⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall c e
    (((isCompact_closedBall _ _).image L.continuous).isBounded)
  rw [show frontier V = L '' _ from (L.image_frontier _).symm,
      frontier_closedBall _ one_ne_zero] at w
  let p :=
    (L.isEmbedding.homeomorphImage _).trans ((b.isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr w))
  exact hasEuler_homeomorph p.symm h

lemma hasEuler_sphere (n : ℕ) (hn : n ≤ 2) : HasEuler (sphere (0 : Cube n) 1) (1-(-1)^n) := by
  interval_cases n
  · have e : sphere (0 : Cube 0) 1=∅ := eq_empty_iff_forall_notMem.mpr fun x => by rw [Subsingleton.elim x (0:Cube 0)]; rw [mem_sphere,dist_self]; exact zero_ne_one
    rw [e]; exact (show (1 : ℤ)-(-1)^0 = 0 by norm_num) ▸ hasEuler_empty
  · apply hasEuler_sphere_of_equiv (E := ℝ) (ContinuousLinearEquiv.ofFinrankEq (by simp [Cube])); rw [Real.sphere_eq_pair _ (by norm_num)]
    norm_num; have he := hasEuler_finset ({-(1 : ℝ), 1} : Finset ℝ)
    rw [show ({(0 : ℝ)-1, 0+1} : Set ℝ) = (↑({-1, 1} : Finset ℝ) : Set ℝ) by ext; simp]; convert he using 1; norm_num
  · apply hasEuler_sphere_of_equiv (E := Euclidean 2) (ContinuousLinearEquiv.ofFinrankEq (by simp [Cube, Euclidean]));
    norm_num; exact hasEuler_oneManifold _

lemma hasEuler_ball (n : ℕ) (hn : n ≤ 2) :
    HasEulerWithCompactSupport (ball (0 : Cube n) 1) ((-1)^n) := by
  have c :=
    hasEuler_sdiff sphere_subset_closedBall (isCompact_sphere (0 : Cube n) 1)
      (isCompact_closedBall _ _)
    (hasEuler_sphere n hn) (hasEuler_convex (isCompact_closedBall _ _) (convex_closedBall ..) ⟨0, mem_closedBall_self zero_le_one⟩)
  rw [closedBall_sdiff_sphere] at c
  simpa using c

variable [MetrizableSpace X] {S : Set X} (C : Decomposition S)
include C

def openCell (i) (a) := (C.characteristicMap i a).target

def closedCell (i) (a) := C.characteristicMap i a '' closedBall 0 1

omit [MetrizableSpace X] in
lemma openCell_eq_image (n) (a : C.cell n) :
    openCell C n a = C.characteristicMap n a '' ball 0 1 := by
  rw [← C.source]; exact (C.characteristicMap n a).image_source_eq_target.symm

omit [MetrizableSpace X] in
lemma isCompact_closedCell (i a) : IsCompact (closedCell C i a) :=
  (isCompact_closedBall _ _).image_of_continuousOn (C.continuousOn i a)

omit [MetrizableSpace X] in
lemma closedCell_subset {i} (a : C.cell i) :
    closedCell C i a ⊆ ⋃ (n) (_ : n < i+1) (b : C.cell n), openCell C n b := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rintro _ ⟨x, e, rfl⟩
    by_cases b : x ∈ ball (0 : Cube i) 1
    · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
          ⟨by omega, mem_iUnion.mpr ⟨a, (openCell_eq_image C i a) ▸ mem_image_of_mem _ b⟩⟩⟩
    obtain ⟨n, hn, b', he⟩ := C.boundary i a x (show dist x 0 = 1 from le_antisymm e (not_lt.mp b))
    obtain ⟨m, t⟩ := mem_iUnion.mp (ih n hn b' he); obtain ⟨v, g⟩ := mem_iUnion.mp t
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨by omega, g⟩⟩

omit [MetrizableSpace X] in
theorem mem_openCell_or_lower {i} (a : C.cell i) {x : X} (hx : x ∈ closedCell C i a) :
    x ∈ openCell C i a ∨ ∃ n, ∃ (_ : n < i) (b : C.cell n), x ∈ closedCell C n b := by
  obtain ⟨z, h, rfl⟩ := hx; by_cases v : z ∈ ball (0 : Cube i) 1
  · exact Or.inl ((openCell_eq_image C i a) ▸ mem_image_of_mem _ v)
  exact Or.inr (C.boundary i a z (le_antisymm h (not_lt.mp v) : dist z 0 = 1))

def skeleton (n : ℕ) := ⋃ (i) (_ : i < n) (a : C.cell i), closedCell C i a

def partialSkeleton (n) (J : Finset (C.cell n)) := skeleton C n ∪ ⋃ i ∈ J, closedCell C n i

omit [MetrizableSpace X] in
lemma isCompact_partialSkeleton (n J) (e : IsCompact (skeleton C n)) :
    IsCompact (partialSkeleton C n J) :=
  e.union (J.isCompact_biUnion (fun _ _ => isCompact_closedCell ..))

omit [MetrizableSpace X] in
lemma partialSkeleton_insert (n J a) :
    partialSkeleton C n (insert a J) = partialSkeleton C n J ∪ closedCell C n a := by
  rw [partialSkeleton, partialSkeleton, Finset.set_biUnion_insert]; grind

omit [MetrizableSpace X] in
lemma partialSkeleton_sdiff (n : ℕ) (a) (J) (h : a ∉ J) :
    partialSkeleton C n (insert a J) \ partialSkeleton C n J = openCell C n a := by
  rw [partialSkeleton_insert]; ext p; constructor
  · rintro ⟨v, hv⟩
    rcases mem_openCell_or_lower _ _ (v.resolve_left hv) with b|⟨i,hi,k,t⟩; exact b
    exact (hv (Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, mem_iUnion.mpr ⟨k, t⟩⟩⟩))).elim
  intro hp
  have a_same {i} (b : C.cell i) (v : p ∈ openCell C i b) :=
    C.unique_cell _ a _ b fun h => Set.disjoint_left.mp h hp v
  have no {i} (e : i < n) (b : C.cell i) : p ∉ closedCell C i b := by
    intro s; obtain ⟨i', hi⟩ := mem_iUnion.mp (closedCell_subset C b s); obtain ⟨m, h⟩ := mem_iUnion.mp hi; obtain ⟨k, hp⟩ := mem_iUnion.mp h
    exact (show n ≠ i' by omega) (congrArg Sigma.fst (a_same k hp))
  have sa : openCell C n a ⊆ closedCell C n a := by rw [openCell_eq_image]; exact image_mono ball_subset_closedBall
  refine ⟨Or.inr (sa hp), ?_⟩
  rintro (e|e)
  · obtain ⟨i, h⟩ := mem_iUnion.mp e; obtain ⟨m, b, hb⟩ :=
      (show ∃ (_ : i < n) (b : C.cell i), p ∈ _ from mem_iUnion₂.mp h); exact no m b hb
  obtain ⟨b,k,v⟩ := mem_iUnion₂.mp e; rcases mem_openCell_or_lower C _ v with v | ⟨l,e,b',v⟩
  · exact h ((Sigma.mk.inj_iff.mp (a_same b v)).2 |> eq_of_heq |> fun he => he ▸ k)
  exact no e b' v

def cellHomeomorph {n} (a : C.cell n) : (ball (0 : Cube n) 1 : Type) ≃ₜ openCell C n a where
  toFun z := ⟨C.characteristicMap n a z.val, (C.characteristicMap n a).map_source (by rw [C.source]; exact z.prop)⟩
  invFun z := ⟨(C.characteristicMap n a).symm z.val, (C.source n a) ▸ (C.characteristicMap n a).map_target z.prop⟩
  left_inv z := Subtype.ext ((C.characteristicMap n a).left_inv (by rw [C.source]; exact z.prop))
  right_inv z := Subtype.ext ((C.characteristicMap n a).right_inv z.prop)
  continuous_toFun := IsInducing.subtypeVal.continuous_iff.mpr ((C.continuousOn n a).mono ball_subset_closedBall).domRestrict
  continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr (C.continuousOn_symm n a).domRestrict

def addCellCount (n : ℕ) (i : ℤ) : ℤ := i + (-1 : ℤ)^n * Nat.card (C.cell n)

lemma skeleton_succ (n : ℕ) (hn : n ≤ 2) {v} (e : IsCompact (skeleton C n))
    (h : HasEuler (skeleton C n) v) :
    IsCompact (skeleton C (n+1)) ∧ HasEuler (skeleton C (n+1)) (addCellCount C n v) := by
  let := Fintype.ofFinite (C.cell n)
  have total : skeleton C (n+1) = partialSkeleton C n Finset.univ := by
    ext p; constructor
    · intro he; obtain ⟨t, u⟩ := mem_iUnion.mp he; obtain ⟨k, hh⟩ := mem_iUnion.mp u
      by_cases b : t = n
      · subst t; right; simpa using hh
      exact Or.inl (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨by omega, hh⟩⟩)
    rintro (h|h)
    · obtain ⟨t, m⟩ := mem_iUnion.mp h; obtain ⟨l, k⟩ := mem_iUnion.mp m
      exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨by omega, k⟩⟩
    obtain ⟨i, -, m⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨i, m⟩⟩⟩
  have H (J : Finset (C.cell n)) : HasEuler (partialSkeleton C n J) (v + (-1 : ℤ)^n * J.card) := by
    induction J using Finset.induction with
    | empty => rw [partialSkeleton,show (⋃ i∈(∅ : Finset (C.cell n)),_) = _ from (by simp : _ = (∅ : Set X)),union_empty]; simpa using h
    | insert a J he ih =>
      let A := partialSkeleton C n J; let B := partialSkeleton C n (insert a J)
      have sr : A ⊆ B := by unfold B; rw [partialSkeleton_insert]; exact subset_union_left
      let k : Set B := Subtype.val ⁻¹' A
      let l : (ball (0 : Cube n) 1 : Type) ≃ₜ (B \ A : Set X) :=
        (cellHomeomorph C a).trans (Homeomorph.setCongr (partialSkeleton_sdiff C n a J he).symm)
      have vK : IsClosed A := (isCompact_partialSkeleton C n J e).isClosed
      have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_partialSkeleton C _ _ e)
      obtain ⟨f, g⟩ := open_diff sr vK
      have q := hasEuler_of_complement (X := B) (A := k) (f.comp l.isOpenEmbedding) (by rw [(show Surjective l from l.surjective).range_comp]; exact g)
        ((vK.preimage continuous_subtype_val).isCompact) (hasEuler_homeomorph (inclusionHomeomorph sr) ih) (hasEuler_ball n hn)
      rw [Finset.card_insert_of_notMem he]; convert q using 1; push_cast; ring
  rw [total]; exact ⟨isCompact_partialSkeleton _ _ _ e, by simpa [addCellCount, Nat.card_eq_fintype_card] using H Finset.univ⟩

theorem exteriorShift_eq_alternatingSum : EulerShift.exteriorShift S = C.negativeEuler := by
  have e : skeleton C 0 = ∅ := by simp [skeleton];
  have Hi := skeleton_succ C 0 (by omega) (e ▸ isCompact_empty) (v := 0) (e ▸ hasEuler_empty)
  have L := skeleton_succ C 1 (by omega) Hi.1 Hi.2
  have t : skeleton C 3 = S := by
    ext x; constructor
    · intro h; obtain ⟨n, s⟩ := mem_iUnion.mp h; obtain ⟨m, h⟩ := mem_iUnion.mp s; obtain ⟨a, h⟩ := mem_iUnion.mp h; exact (C.covering x).mpr ⟨n, a, h⟩
    intro h; obtain ⟨n, a, e⟩ := (C.covering x).mp h; have q : n ≤ 2 := le_of_not_gt fun h => (C.empty_of_two_lt n h).false a
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨a, e⟩⟩⟩
  have w := skeleton_succ C 2 (by omega) L.1 L.2
  have eq := w.2.2; rw [t] at eq; rw [EulerShift.exteriorShift, eq]; simp [addCellCount, Decomposition.negativeEuler]; abel

end

end OAI.Geometry.Skein.CellGrading

namespace OAI.Geometry.Skein.Retiming

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
open EulerShift
open OAI.Topology.NeighborhoodRetract OAI.Topology.AlexanderSpanier
variable {S : Ambient} {A B : Boundary S}

local instance ambientMetrizable (S : Ambient) : TopologicalSpace.MetrizableSpace S.X := Manifold.metrizableSpace (𝓡 4) S.X
local instance hypersurfaceMetrizable (S : Ambient) : TopologicalSpace.MetrizableSpace S.Y := Manifold.metrizableSpace (𝓡 3) S.Y

namespace EulerGrading

lemma regular_of_collared (F : FramedSubmanifold AmbientSpace S.X 2) (x : F.support)
    (e : S.height x.val = B.time)
    (h : B.Collared F) : IsRegularAt (collarHeight (s := F) S.collar) x := by
  have ht := B.target e
  let p := S.collar.symm x.val
  refine regularAt_collarHeight S.collar x (S.collar.mem_source ht)
    (S.collar.apply_symm_apply ht).symm 0 ?_
  rw [(h x.val e).self_of_nhds]
  have k := B.frame_apply (S.collar.mem_source ht) (1, 0)
  rw [S.collar.apply_symm_apply ht] at k; exact k.trans (map_zero _)

lemma adaptedAt_slab (F : RelativeFilling A B) (x : F.sheet.support)
    (hx : x.val ∈ S.slab A.time B.time) :
    AdaptedAt (Subtype.val ⁻¹' S.slab A.time B.time) x := by
  have u : Continuous (S.height ∘ (Subtype.val : F.sheet.support → S.X)) :=
    S.height_cont.comp continuous_subtype_val
  rcases hx.1.lt_or_eq with v|v
  · rcases hx.2.lt_or_eq with r|r
    · left; apply u.continuousAt;
      exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨v, r⟩) Ioo_subset_Icc_self
    right; refine ⟨_, regularAt_neg (regular_of_collared F.sheet x r F.valid.ceiling), ?_⟩
    filter_upwards [u.continuousAt.eventually (lt_mem_nhds v),
      continuous_subtype_val.continuousAt (S.collar.open_target.mem_nhds (B.target r))] with y hy hy'
    rw [neg_le_neg_iff, collarHeight, collarHeight, S.height_symm (B.target r), S.height_symm hy',
        r]
    exact and_iff_right hy.le
  right; use collarHeight (s := F.sheet) S.collar, regular_of_collared F.sheet x v.symm F.valid.floor
  have he := (v ▸ F.valid.lt : S.height x.val < B.time)
  filter_upwards [u.continuousAt.eventually (gt_mem_nhds he),
    continuous_subtype_val.continuousAt (S.collar.open_target.mem_nhds (A.target v.symm))] with y hy hy'
  rw [collarHeight, collarHeight, S.height_symm (A.target v.symm), S.height_symm hy', ← v]
  exact and_iff_left hy.le

lemma finite_cohomology (F : RelativeFilling A B) : FiniteCohomology F.exteriorSurface := by
  let a := F.slots.get
  let l := fun i => (a i).link
  let c (i : Fin F.slots.length) := (a i).port
  have r (i : Fin F.slots.length) : a i ∈ F.slots := List.get_mem ..
  have e : F.exteriorSurface = F.sheet.support ∩ (S.slab A.time B.time \ ⋃ i, (c i).inside) := by
    change _ ∩ (_ \ holes _) = _ ; rw [show holes F.slots = _ from ?_];
    ext x
    simp only [mem_iUnion, mem_holes]
    exact ⟨fun ⟨z,h,w⟩ => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h; exact ⟨i,w⟩,
      fun ⟨i, h⟩ => ⟨_, r i, h⟩⟩
  rw [e]
  apply exteriorSurface_finiteCohomology (l := l) c _ (fun i => (F.valid.matchSlots _ (r i)).collar)
    _ (fun i => (F.valid.fits _ (r i)).trans
    (interior_maximal (S.gap_subset_slab) S.gap_open)) (e ▸ F.valid.bounded) (fun x h _ => adaptedAt_slab F x h)
  intro i j s; rcases lt_or_gt_of_ne s with h|h; exact F.valid.apart.rel_get_of_lt h; exact (F.valid.apart.rel_get_of_lt h).symm

lemma torus_euler_eq_zero : HasEuler Torus 0 := by
  let C := Topology.SurfaceCells.Torus.decomposition
  have e : CellGrading.skeleton C 3 = univ := by
    ext x; constructor
    · exact fun _ => mem_univ _
    intro h; obtain ⟨i, j, r⟩ := (C.covering x).1 h; have p : i ≤ 2 := le_of_not_gt fun h => (C.empty_of_two_lt i h).false j
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨j, r⟩⟩⟩
  have t : CellGrading.skeleton C 0=∅ := by simp [CellGrading.skeleton]
  have Hi :=
    CellGrading.skeleton_succ C 0 (by omega) (t ▸ isCompact_empty) (v := 0) (t ▸ hasEuler_empty)
  have L := CellGrading.skeleton_succ C 1 (by omega) Hi.1 Hi.2
  have K := (CellGrading.skeleton_succ C 2 (by omega) L.1 L.2).2.1
  rw [e] at K
  refine hasEuler_homeomorph (Homeomorph.Set.univ Torus) ⟨K, neg_eq_zero.mp ?_⟩
  exact (CellGrading.exteriorShift_eq_alternatingSum C).trans
    Topology.SurfaceCells.Torus.negativeEuler_eq_zero

end EulerGrading

def eulerGrading (χb : HasEulerShift S.ballData) : GradingRule S where
  quantumScale := 1
  surfaceInvariant A _ := -(χ A)
  homeo_invariant e := congrArg Neg.neg (Complex.euler_equiv (k := ℚ) (homeomorphEquiv e))
  torus e := by
    have p := hasEuler_homeomorph e EulerGrading.torus_euler_eq_zero
    have := e.compactSpace
    exact ⟨⟨isCompact_iff_compactSpace.mpr this, p.1⟩, by rw [p.2, neg_zero]⟩
  admissible K := IsCompact K ∧ FiniteCohomology K
  void := ⟨⟨isCompact_empty, hasEuler_empty.1⟩, by rw [(hasEuler_empty (X:=↥(∅ : Set S.X))).2, neg_zero]⟩
  surfaces F := ⟨F.valid.bounded, EulerGrading.finite_cohomology F⟩
  ball P := by
    have t : IsCompact (SeparatingCut.ballSurface P.ball) := P.ball.compact_exterior
    have := isCompact_iff_compactSpace.mp t
    have k : CompactSpace P.patch := Homeomorph.compactSpace P.patchHomeo
    exact ⟨isCompact_iff_compactSpace.mpr k, (hasEuler_homeomorph P.patchHomeo
          ⟨ballSurface_finiteCohomology P.ball, rfl⟩).1⟩
  union {P T} p t e := by
    have h : HasEuler (P∩T : Set S.X) 0 := by
      generalize P∩T = z at e ⊢; cases e with
      | void => exact hasEuler_empty
      | inY L q => exact hasEuler_homeomorph q.some (euler_link _ L.closed.isCompact)
      | boundaryLink L q => exact hasEuler_homeomorph q.some (euler_link _ L.closed.isCompact)
    obtain ⟨j, r⟩ := hasEuler_union p.1 t.1 ⟨p.2, rfl⟩ ⟨t.2, rfl⟩ h
    exact ⟨⟨p.1.union t.1, j⟩, by rw [r]; abel⟩
  ball_ok D := by rw [χb D,one_mul]; rfl

end

end OAI.Geometry.Skein.Retiming
