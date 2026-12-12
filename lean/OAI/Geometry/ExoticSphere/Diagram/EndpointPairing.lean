import OAI.Geometry.ExoticSphere.Diagram.DiagonalChart

/-!
The four endpoints determine which configuration in a crossing triple splits along the two inner
strands.
-/

/-! Four feet. One of the three diagrams splits on its inner strands. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

namespace EndpointColors

abbrev signedEnd (b : Bool) := sideSign b * (3/4)

lemma abs_signedEnd (b) : |signedEnd b| = 3/4 := by rw [signedEnd,abs_mul,abs_sideSign]; norm_num

abbrev closedSlab := {p ∈ barrel | |axisCoord p| ≤ 3/4}

abbrev cut := {p ∈ bore | |axisCoord p| < 3/4}

abbrev endpoint (east high : Bool) := point (signedEnd east) (rowHeight high) 0

lemma endpoint_axle (i j) : |axisCoord (endpoint i j)| = 3/4 := abs_signedEnd _

lemma endpoint_normalCoord (i j) : normalCoords (endpoint i j) = strandCenter j := rfl

lemma endpoint_left (b) : endpoint false b = entryPoint b := by
  rw [endpoint, signedEnd, sideSign, ite_eq_right (by decide), neg_one_mul]

lemma endpoint_back : endpoint true false = exitPoint := by
  rw [endpoint, signedEnd, sideSign, ite_eq_left rfl, one_mul]

lemma bore_endpoint (i j) : endpoint i j ∈ bore :=
  ⟨by rw [endpoint_axle]; norm_num, by rw [endpoint_normalCoord, norm_strandCenter]; norm_num⟩

lemma closedSlab_endpoint (i j) : endpoint i j ∈ closedSlab :=
  ⟨bore_subset (bore_endpoint i j), (endpoint_axle i j).le⟩

lemma compact : IsCompact closedSlab :=
  compact_barrel.inter_right (isClosed_le continuous_axisCoord.abs continuous_const)

abbrev openSlab := {p ∈ barrel | |axisCoord p| < 3/4}

variable {M : OpenManifold 3} {o : Orientation.Field M} {c : Chart o} {a : Ribbon M}

abbrev resolutionBoxes (c : Chart o) (a : Ribbon M) := a.s \ (c.f '' openSlab)

abbrev placedEndpoint (c : Chart o) (b : Bool × Bool) := c.f (endpoint b.1 b.2)

lemma inj_signedEnd : Injective signedEnd := by
  rintro (_|_) (_|_) h <;> norm_num [signedEnd,sideSign] at h <;> rfl

lemma inj_endpoint (c : Chart o) : Injective (placedEndpoint c) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have e := c.inj (closedSlab_endpoint i j).1 (closedSlab_endpoint k l).1 h
  exact Prod.ext (inj_signedEnd (by have t := congrArg axisCoord e; exact t)) (strandCenter_inj (by
    have t := congrArg normalCoords e; rw [endpoint_normalCoord, endpoint_normalCoord] at t; exact t))

lemma squareChart {p} (m : p ∈ barrel) :
    c.f p ∈ resolutionBoxes c a ↔ c.f p ∈ a.s ∧ 3/4 ≤ |axisCoord p| := by
  rw [resolutionBoxes, Set.mem_sdiff]
  refine and_congr Iff.rfl ⟨fun n => le_of_not_gt fun l => n ⟨_, ⟨m, l⟩, rfl⟩, ?_⟩
  rintro k ⟨q, ⟨l, u⟩, e⟩
  rw [c.inj l m e] at u
  exact u.not_ge k

lemma same {b} (away : Away c a b) : resolutionBoxes c a = resolutionBoxes c b := by
  ext x; rw [resolutionBoxes, resolutionBoxes, Set.mem_sdiff, Set.mem_sdiff, mem_support_iff, mem_support_iff]
  by_cases n : x ∈ c.f '' openSlab
  · exact iff_of_false (fun m => m.2 n) (fun m => m.2 n)
  rw [away (show x ∈ _ from
    fun ⟨_,⟨m,k⟩,e⟩ => n ⟨_,⟨m,k.trans_lt (by norm_num)⟩,e⟩)]

variable {t : ℝ} (s : SupportInChart t c a ThroughLanes)
include s

lemma endpoint_resolutionBoxes (b) : placedEndpoint c b ∈ resolutionBoxes c a :=
  (squareChart (closedSlab_endpoint b.1 b.2).1).mpr
    ⟨(s.support_iff _ (closedSlab_endpoint _ _).1).mpr ⟨_, rfl⟩, (endpoint_axle _ _).ge⟩

lemma cp : IsCompact (resolutionBoxes c a) := by
  have r : IsOpen (c.f '' EndpointColors.cut) :=
    LocalDiffeoAt.isOpen_image (A := ambientSpace) (B := M) EndpointColors.cut
    (open_bore.inter (isOpen_lt continuous_axisCoord.abs continuous_const))
    (fun _ m => c.regular (bore_subset m.1))
  suffices e : resolutionBoxes c a = a.s \ (c.f '' EndpointColors.cut) by rw [e]; exact a.compact.diff r
  refine Subset.antisymm (sdiff_subset_sdiff Subset.rfl
    (image_mono (fun _ m => ⟨bore_subset m.1, m.2⟩))) ?_
  rintro _ ⟨i, n⟩
  refine ⟨i, ?_⟩
  rintro ⟨p, ⟨m, k⟩, rfl⟩

  obtain ⟨j, w⟩ := (s.support_iff _ m).mp i
  exact n ⟨p, ⟨⟨k.trans (by norm_num), by rw [w, norm_strandCenter];norm_num⟩, k⟩, rfl⟩

lemma axialPoint_endpoint (i j) : Endpoint M (resolutionBoxes c a) (placedEndpoint c (i, j)) := by
  let f := fun x => c.f (axialPoint x (strandCenter j))
  let b := signedEnd i
  have i' : ImmersionAt R ambientSpace (fun x => axialPoint x (strandCenter j)) b :=
    ImmersionAt.of_comp (C := R) (g := axisCoord) localDiffeoAt_id.immersionAt (smoothAt_axialPoint smoothAt_id (smoothAt_const _)) (smoothAt_axisCoord _)
  have g : ImmersionAt R M f b := (c.regular (closedSlab_endpoint i j).1).immersionAt.comp i'
  have m : ∀ᶠ x in 𝓝 b,
      f x ∈ a.s ∧ (f x ∈ resolutionBoxes c a ↔ 3/4 ≤ |x|) := by
    filter_upwards [i'.continuous.eventually (open_bore.mem_nhds (bore_endpoint i j))]
      with x v
    have k := (s.support_iff _ (bore_subset v)).mpr ⟨j, normalCoord_axialPoint ..⟩
    exact ⟨k, (squareChart (bore_subset v)).trans (and_iff_right k)⟩
  have curve : LocallyEmbedded M a.s (f b) := Or.inl (a.interiorPoint _ m.self_of_nhds.1)
  have r := curve.full g (le_inf g.continuous (le_principal_iff.mpr (m.mono fun _ k => k.1)))

  have k : map f (𝓝[f ⁻¹' resolutionBoxes c a] b) = 𝓝[resolutionBoxes c a] (f b) := by
    rw [nhdsWithin, map_inf_principal_preimage, r, ← nhdsWithin_inter',
      inter_eq_self_of_subset_right (show resolutionBoxes c a ⊆ a.s from sdiff_subset)]
  cases i
  · refine endpoint' g ?_
    rw [← k, nhdsWithin_eq_iff_eventuallyEqSet.mpr (show
      Iic b =ᶠ[𝓝 b] f ⁻¹' resolutionBoxes c a from ?_)]
    have e : b = -(3/4) := by norm_num [b,signedEnd,sideSign]
    filter_upwards [m, gt_mem_nhds (show b < 0 by rw [e]; norm_num)] with x h l
    exact propext (show x ≤ b ↔ f x ∈ resolutionBoxes c a by rw [e, h.2, abs_of_neg l, le_neg])
  · refine ⟨f, b, rfl, g, ?_⟩
    change _ = 𝓝[resolutionBoxes c a] (f b)
    rw [← k, nhdsWithin_eq_iff_eventuallyEqSet.mpr (show
      Ici b =ᶠ[𝓝 b] f ⁻¹' resolutionBoxes c a from ?_)]
    have e : b = 3/4 := by norm_num [b,signedEnd,sideSign]
    filter_upwards [m, lt_mem_nhds (show 0 < b by rw [e]; norm_num)] with x h l
    exact propext (show b ≤ x ↔ f x ∈ resolutionBoxes c a by rw [e, h.2, abs_of_pos l])

omit s in
lemma endpoint_exists {p} (s0 : ThroughLanes p) (l : |axisCoord p| = 3/4) :
    ∃ i j, p = endpoint i j := by
  obtain ⟨j, w⟩ := s0
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3/4)).mp l with e|e
  · exact ⟨true, j, extPoint (e.trans (show _ = signedEnd true by norm_num [signedEnd, sideSign]))
        w⟩
  · exact ⟨false, j, extPoint (e.trans (show _ = signedEnd false by norm_num [signedEnd, sideSign]))
        w⟩

lemma exists_endpoint {p} (m : p ∈ closedSlab) (l : c.f p ∈ resolutionBoxes c a) :
    ∃ i j, p = endpoint i j :=
  endpoint_exists ((s.support_iff _ m.1).mp l.1) (le_antisymm m.2 ((squareChart m.1).mp l).2)

variable [T2Space M.X]

lemma mid {x} (h : x ∈ resolutionBoxes c a) (n : x ∉ range (placedEndpoint c)) :
    InteriorPoint M (resolutionBoxes c a) x := by
  have l : x ∉ c.f '' closedSlab := by
    rintro ⟨p, m, rfl⟩
    obtain ⟨i, j, rfl⟩ := exists_endpoint s m h
    exact n ⟨(i, j), rfl⟩
  have cp : IsCompact (c.f '' closedSlab) :=
    compact.image_of_continuousOn (fun _ m => (c.regular m.1).continuous.continuousWithinAt)
  refine (a.interiorPoint _ h.1).congr ?_
  filter_upwards [cp.isClosed.isOpen_compl.mem_nhds l] with y k
  exact propext ⟨fun i => ⟨i, fun ⟨_, ⟨l, w⟩, e⟩ => k ⟨_, ⟨l, w.le⟩, e⟩⟩, fun i => i.1⟩

lemma feet : endpoints M (resolutionBoxes c a) = range (placedEndpoint c) := by
  apply Subset.antisymm
  · intro x t
    exact by_contra (fun n => Endpoint.not_interiorPoint t (mid s (Endpoint.mem t) n))
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact axialPoint_endpoint s i j

lemma curve : CompactCurve M (resolutionBoxes c a) where
  compact := cp s
  curve x h := by
    by_cases k : x ∈ range (placedEndpoint c)
    · rw [← feet s] at k
      exact Or.inr k
    exact Or.inl (mid s h k)

omit s in
lemma pair_tips {u} (w : CompactCurve M u) (j : IsConnected u)
    {x} (x0 : x ∈ endpoints M u) :
    ∃ y, y ≠ x ∧ endpoints M u = {x, y} := by
  obtain ⟨i, f, h, rfl⟩ := w.embeddedArc j
  rw [h.endpoints_eq] at *
  cases i
  case loop =>
    obtain ⟨_, n, _⟩ := x0
    exact n.elim
  change x ∈ f '' ({0, 1} : Set ℝ) at x0
  have ne : f (0 : ℝ) ≠ f (1 : ℝ) := fun k => (by norm_num : (0 : ℝ) ≠ 1)
    (h.inj seg_zero seg_one k)
  change ∃ y, _ ∧ f '' ({0, 1} : Set ℝ) = _
  rw [image_insert_eq, image_singleton] at *
  rcases x0 with e|e
  · exact ⟨_, e.symm ▸ ne.symm, by rw [show x = f (0 : ℝ) from e]⟩
  · rw [mem_singleton_iff] at e
    subst x
    exact ⟨_, ne, pair_comm ..⟩

abbrev NW : Bool × Bool := (false, true)

lemma links :
    ∃ (D G : Set M.X) (P : Bool × Bool),
      IsClosed D ∧ IsClosed G ∧ Disjoint D G ∧
      resolutionBoxes c a = D ∪ G ∧ P ≠ NW ∧
      ∀ b, placedEndpoint c b ∈ D ↔ b = NW ∨ b = P := by
  let x := placedEndpoint c NW
  let D := connectedComponentIn (resolutionBoxes c a) x
  let G := resolutionBoxes c a \ D
  have t : Endpoint M (resolutionBoxes c a) x := axialPoint_endpoint s false true
  have U := curve s
  have V : CompactCurve M D := U.component t.mem
  have conn : IsConnected D := ⟨⟨_, mem_connectedComponentIn t.mem⟩,
    isPreconnected_connectedComponentIn⟩
  have E {y} (m : y ∈ D) : resolutionBoxes c a =ᶠ[𝓝 y] D :=
    (show D = _ from connectedComponentIn_eq m).symm ▸ U.component_germ
      ((connectedComponentIn_subset _ _) m)
  have gc : IsClosed G := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    by_cases i : y ∈ resolutionBoxes c a
    · have j : y ∈ D := by_contra fun n => hy ⟨i, n⟩
      filter_upwards [E j] with z e
      exact fun h => h.2 (Eq.mp e h.1)
    filter_upwards [U.compact.isClosed.isOpen_compl.mem_nhds i]
      with z e using fun h => e h.1

  have xd : x ∈ D := mem_connectedComponentIn t.mem
  obtain ⟨y, n, h⟩ := pair_tips V conn (t.congr (E xd))
  have ty : Endpoint M D y := by
    exact show y ∈ endpoints M D from h.symm ▸ (by simp)
  obtain ⟨P, rfl⟩ : y ∈ range (placedEndpoint c) := by
    rw [← feet s]
    exact ty.congr (E ty.mem).symm
  have u : D ∪ G = resolutionBoxes c a :=
    union_sdiff_cancel (connectedComponentIn_subset _ _)
  refine ⟨D, G, P, V.compact.isClosed, gc,
    disjoint_left.mpr (fun _ d g => g.2 d), u.symm,
    fun e => n (congrArg (placedEndpoint c) e), fun b => ⟨fun m => ?_, ?_⟩⟩
  · have k : Endpoint M (resolutionBoxes c a) (placedEndpoint c b) := axialPoint_endpoint s b.1 b.2
    have z : placedEndpoint c b ∈ endpoints M D := k.congr (E m)
    rw [h] at z
    exact z.imp (fun e => inj_endpoint c e) (fun e => inj_endpoint c e)
  · rintro (rfl | rfl)
    · exact xd
    · exact ty.mem

lemma split_on {b : Ribbon M} {D G : Set M.X}
    (dc : IsClosed D) (gc : IsClosed G) (dg : Disjoint D G) (u : resolutionBoxes c a = D ∪ G)
    (v : resolutionBoxes c a = resolutionBoxes c b)
    {f : Solid → ℝ} (cf : Continuous f)
    (nf : ∀ p ∈ closedSlab, c.f p ∈ b.s → f p ≠ 0)
    (sign : ∀ i j, placedEndpoint c (i, j) ∈ D ↔ 0 < f (endpoint i j))
    {x y} (xd : x ∈ D) (yg : y ∈ G) :
    y ∉ connectedComponentIn b.s x := by
  let k := closedSlab ∩ (c.f ⁻¹' b.s)
  have C : ContinuousOn c.f closedSlab :=
    fun _ m => (c.regular m.1).continuous.continuousWithinAt
  have kc : IsCompact k :=
    compact.of_isClosed_subset (C.preimage_isClosed_of_isClosed compact.isClosed b.compact.isClosed)
      inter_subset_left
  let R := D ∪ c.f '' (k ∩ {p | 0 ≤ f p})
  let L := G ∪ c.f '' (k ∩ {p | f p ≤ 0})
  have rc : IsClosed R := dc.union
    (((kc.inter_right (isClosed_le continuous_const cf)).image_of_continuousOn
      (C.mono (fun _ m => m.1.1))).isClosed)
  have lc : IsClosed L := gc.union
    (((kc.inter_right (isClosed_le cf continuous_const)).image_of_continuousOn
      (C.mono (fun _ m => m.1.1))).isClosed)
  have sub : b.s ⊆ R ∪ L := by
    intro z m
    by_cases l : z ∈ c.f '' openSlab

    · obtain ⟨p, ⟨h, j⟩, rfl⟩ := l
      have i : p ∈ k := ⟨⟨h, j.le⟩, m⟩
      rcases le_total 0 (f p) with h|h
      · exact Or.inl (Or.inr ⟨_, ⟨i, h⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, ⟨i, h⟩, rfl⟩)
    · have t : z ∈ D ∪ G := by rw [← u,v]; exact ⟨m,l⟩
      exact t.imp Or.inl Or.inl
  intro h
  have xm := connectedComponentIn_nonempty_iff.mp ⟨y, h⟩
  obtain ⟨z, _, r, l⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn R L
    rc lc ((connectedComponentIn_subset b.s x).trans sub)
    ⟨_, mem_connectedComponentIn xm, Or.inl xd⟩ ⟨_, h, Or.inl yg⟩
  rcases r with d | ⟨p,⟨⟨m,w⟩,t⟩,rfl⟩
  · rcases l with g | ⟨p,⟨⟨m,_⟩,t⟩,rfl⟩
    · exact disjoint_left.mp dg d g
    obtain ⟨i, j, rfl⟩ := exists_endpoint s m (by rw [u]; exact Or.inl d)
    exact ((sign i j).mp d).not_ge t

  have e := lt_of_le_of_ne (show 0 ≤ f p from t) (nf p m w).symm
  rcases l with g | ⟨q,⟨⟨n,_⟩,v⟩,eq⟩
  · obtain ⟨i, j, rfl⟩ := exists_endpoint s m (by rw [u]; exact Or.inr g)
    exact disjoint_left.mp dg ((sign i j).mpr e) g
  exact e.not_ge (c.inj n.1 m.1 eq ▸ (show f q ≤ 0 from v))

end EndpointColors

open EndpointColors

def rotatedCoordinate (m : BendProfile) (e : Bool) (p : Solid) :=
  rotateNormal (-(m.angle e (axisCoord p))) (normalCoords p) 0

lemma c_rotatedCoordinate (m : BendProfile) (e : Bool) : Continuous (rotatedCoordinate m e) := by
  have w : Continuous (fun p => rotateNormal (-(m.angle e (axisCoord p))) (normalCoords p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (smoothAt_rotateNormal (((smoothAt_axisCoord p).comp_smoothMap (m.smoothAt_angle e _)).neg) (smoothAt_normalCoords p)).continuous
  unfold rotatedCoordinate
  exact (show Continuous (fun v : Skein.Euclidean 2 => v 0) from by fun_prop).comp w

lemma rotatedCoordinate_endpoint (m : BendProfile) (e i j : Bool) :
    rotatedCoordinate m e (endpoint i j) = if i then -(rowHeight j) else rowHeight j := by
  rw [rotatedCoordinate, endpoint_normalCoord]
  cases i
  · rw [m.angle_west _ _, neg_zero, rotateNormal_zero]
    · rfl
    exact show signedEnd false ≤ _ from (by norm_num [signedEnd, sideSign]; linarith [m.k_half])
  · rw [m.angle_east _ _, ← row_not, rotateNormal_half]
    · rfl
    exact show _ ≤ signedEnd true from (by norm_num [signedEnd, sideSign]; linarith [m.k_half])

lemma choice_tips {M : OpenManifold 3} [T2Space M.X] {o : Orientation.Field M} {c : Chart o}
    {t m e a p b} (V : CrossingAndResolution t c m e a p b) :
    Split c a ∨ Split c p ∨ Parted c b := by
  obtain ⟨D, G, P, dc, gc, dg, u, n, E⟩ := links V.throughLanes
  have dg' i j (w : (i, j) ≠ NW) (h : (i, j) ≠ P) : placedEndpoint c (i, j) ∈ G := by
    have l := endpoint_resolutionBoxes V.throughLanes (i, j)
    rw [u] at l
    exact l.resolve_left (mt (E _).mp (not_or.mpr ⟨w, h⟩))
  have xd : placedEndpoint c NW ∈ D := (E _).mpr (Or.inl rfl)
  have q (i) : Split c i ↔ placedEndpoint c (false, false) ∉
      connectedComponentIn i.s (placedEndpoint c NW) := by
    rw [EndpointColors.placedEndpoint, endpoint_left, NW, EndpointColors.placedEndpoint, endpoint_left]; rfl
  rcases P with ⟨_|_,_|_⟩
  · refine Or.inr (Or.inr ?_)
    rw [Parted, ← endpoint_back, ← endpoint_left]
    refine split_on V.throughLanes dc gc dg u (same V.smoothing_agrees_off)
      continuous_axisCoord.neg ?_ ?_
      ((E (false, false)).mpr (Or.inr rfl)) (dg' true false (by decide) (by decide))
    · intro z l h
      have hb := (V.bent.support_iff _ l.1).mp h
      exact neg_ne_zero.mpr (abs_pos.mp (hb.1.trans_gt (m.roundedAbs_pos _)))
    · intro i j
      rw [E]
      change _ ↔ 0 < -(signedEnd i)
      cases i <;> cases j <;> norm_num [signedEnd, sideSign, NW]
  · exact (n rfl).elim

  · refine Or.inr (Or.inl ((q _).mpr (split_on V.throughLanes dc gc dg u
            (same V.crossing_agrees_off)
      (c_rotatedCoordinate m e) ?_ ?_ xd (dg' false false (by decide) (by decide)))))
    · intro z l h
      obtain ⟨j, w⟩ := (V.cross.support_iff _ l.1).mp h
      rw [rotatedCoordinate, w, BendProfile.twistedCenter, rotateNormal_neg]
      exact row_ne j
    · intro i j
      rw [E, rotatedCoordinate_endpoint]
      cases i <;> cases j <;> norm_num [rowHeight, sideSign, NW]
  · refine Or.inl ((q _).mpr (split_on V.throughLanes dc gc dg u rfl continuous_fst.snd
      ?_ ?_ xd (dg' false false (by decide) (by decide))))
    · intro z l h
      obtain ⟨j, w⟩ := (V.throughLanes.support_iff _ l.1).mp h
      change normalCoords z 0 ≠ 0
      rw [w]
      exact row_ne j
    · intro i j
      rw [E]
      change _ ↔ 0 < rowHeight j
      cases i <;> cases j <;> norm_num [rowHeight, sideSign, NW]

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
