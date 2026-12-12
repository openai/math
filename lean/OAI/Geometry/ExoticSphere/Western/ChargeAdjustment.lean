import OAI.Geometry.ExoticSphere.SlotActions.StraightGenerators
import OAI.Geometry.ExoticSphere.VertexCharge.ChargeBalance

/-!
Adding pairs of disjoint curves in trimmed collars balances the charges of an elementary diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.TestBound

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Skein.FramedFamily
open scoped ContDiff

namespace CollarTrim

def profile : Manifold.Collars.IncreasingDiffeo :=
  ⟨CollarShift.η, CollarShift.smooth, CollarShift.deriv_pos, CollarShift.surjective⟩

def path (t : ℝ) := Manifold.Collars.IncreasingDiffeo.blend .refl profile (Real.smoothTransition t)
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma path_eq (t x) :
    path t x = (1-Real.smoothTransition t)*x + Real.smoothTransition t * CollarShift.η x := rfl

lemma path_zero (x) : path 0 x = x := by simp [path_eq]

lemma path_one (x) : path 1 x = CollarShift.η x := by simp [path_eq]

lemma path_last (t : ℝ) {x} (h : 3/4 ≤ x) : path t x = x := by
  rw [path_eq, CollarShift.eta_eq_self h]; ring

def radialMap (t : ℝ) (x : OpenUnit) : OpenUnit :=
  ⟨path t x.val,
    (show 0 ≤ path t 0 by
      rw [path_eq, CollarShift.eta_zero, mul_zero, zero_add]
      exact mul_nonneg (Real.smoothTransition.nonneg _) CollarShift.width_pos.le).trans_lt
        ((path t).strict x.prop.1),
    ((path t).strict x.prop.2).trans_eq (path_last _ (by norm_num))⟩

lemma positive_radialMap (t) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation (radialMap t) :=
  Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp (path t).positive)

lemma smooth_path (z : ℝ × ℝ) :
    SmoothAt (R.prod R) R (fun y => path y.1 y.2) z := by
  have s : ContDiff ℝ ∞ (fun z : ℝ × ℝ => path z.1 z.2) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (CollarShift.smooth.comp contDiff_snd))
  exact smoothAt_of_global (s.contMDiff.comp (ContMDiff.prodMk_space contMDiff_fst contMDiff_snd)) _

lemma smooth_radialMap (z : ℝ × OpenUnit) :
    SmoothAt (R.prod openUnitInterval) openUnitInterval (fun y => radialMap y.1 y.2) z := by
  let f := fun y : ℝ × OpenUnit => path y.1 y.2.val
  have s : SmoothAt (R.prod openUnitInterval) R f z :=
    (smooth_path _).comp (smoothAt_fst.pair
      ((show LocalDiffeoAt openUnitInterval R _ z.2 from Manifold.Orientation.positive_pos_val.regular z.2).smoothAt.comp smoothAt_snd))
  have i : LocalDiffeoAt openUnitInterval R Subtype.val (radialMap z.1 z.2) :=
    Manifold.Orientation.positive_pos_val.regular _
  refine (i.localDiffeoAt_inv.smoothAt.comp s).congr ?_
  filter_upwards [s.continuous.eventually i.right] with y hy
  exact Subtype.ext hy

variable {n : ℕ} (M : Manifold.Collars.CollaredPiece n)

open Classical in
def trimMap (t : ℝ) (x : M.inside.X) :=
  if h : x ∈ range M.body.innerCollar then
    M.body.innerCollar (Prod.map id (radialMap t) h.choose) else x

lemma map_collar (t x) :
    trimMap M t (M.body.innerCollar x) = M.body.innerCollar (Prod.map id (radialMap t) x) :=
  let h := mem_range_self (f := M.body.innerCollar) x
  (dite_eq_left h).trans (congrArg _ (congrArg _ (M.innerCollar_embedding.injective h.choose_spec)))

lemma fixed (t : ℝ) {x} (h : 3/4 ≤ M.interiorDepth x) : trimMap M t x = x := by
  by_cases e : x ∈ range M.body.innerCollar
  · obtain ⟨⟨y, u⟩, rfl⟩ := e
    rw [M.interiorDepth_innerCollar] at h
    exact (map_collar M t _).trans (congrArg _ (Prod.ext rfl (Subtype.ext (path_last _ h))))
  exact dite_eq_right e

lemma inj (t) : Injective (trimMap M t) := by
  intro x y e
  by_cases a : x ∈ range M.body.innerCollar <;> by_cases b : y ∈ range M.body.innerCollar
  · obtain ⟨x, rfl⟩ := a
    obtain ⟨y, rfl⟩ := b
    rw [map_collar, map_collar] at e
    have s := M.innerCollar_embedding.injective e
    exact congrArg _ (Prod.ext (without_expected_type congrArg Prod.fst s)
      (Subtype.ext ((path t).inj (congrArg (fun z => z.2.val) s))))
  · obtain ⟨_, rfl⟩ := a
    exact (b ⟨_, (map_collar ..).symm.trans (e.trans (dite_eq_right b))⟩).elim
  · obtain ⟨_, rfl⟩ := b
    exact (a ⟨_, (map_collar ..).symm.trans (e.symm.trans (dite_eq_right a))⟩).elim
  · rwa [trimMap, dite_eq_right a, trimMap, dite_eq_right b] at e

def place (t : ℝ) : Manifold.Collars.OrientedEmbedding M.inside M.inside where
  f := trimMap M t
  inj := inj M t
  preservesOrientation := by
    apply Manifold.Orientation.positive_of
    intro x
    rcases lt_or_ge (M.interiorDepth x) 1 with a|b
    · obtain ⟨y, u, rfl⟩ := M.interiorDepth_low a
      have i := Manifold.Orientation.positive_innerCollar M.cell.toRegionOver M.cell.orientation
      rw [Manifold.Orientation.withOpenInterval_eq] at i
      apply (i.pointwise (y, u)).of_comp_right
      rw [show trimMap M t ∘ M.body.innerCollar = M.body.innerCollar ∘
          Prod.map id (radialMap t) from funext (map_collar M t)]
      exact ((((Manifold.Orientation.PreservesOrientation.identity _).prod
              (positive_radialMap t)).neg).comp i).pointwise _
    · apply ((Manifold.Orientation.PreservesOrientation.identity _).pointwise x).germ
      filter_upwards [M.interiorDepth_continuous.continuousAt.eventually
        (eventually_gt_nhds (lt_of_lt_of_le (show (3:ℝ)/4 < 1 by norm_num) b))]
        with y hy using (fixed M t hy.le).symm

lemma place_zero : place M 0 = .refl _ := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  by_cases h : x ∈ range M.body.innerCollar
  · obtain ⟨y, rfl⟩ := h
    exact (map_collar M 0 y).trans (congrArg _ (Prod.ext rfl (Subtype.ext (path_zero _))))
  exact dite_eq_right h

lemma smooth (z) :
    SmoothAt (R.prod M.inside.toOpenManifold) M.inside.toOpenManifold (fun y => (place M y.1).f y.2)
      z := by
  obtain ⟨t, x⟩ := z
  rcases lt_or_ge (M.interiorDepth x) 1 with a|b
  · obtain ⟨y, u, rfl⟩ := M.interiorDepth_low a
    have i :
        ∀ z, LocalDiffeoAt (M.bd.prod openUnitInterval) M.inside.toOpenManifold M.body.innerCollar
          z :=
      (Manifold.Orientation.positive_innerCollar M.cell.toRegionOver M.cell.orientation).regular
    let j := i (y, u)
    have r := j.localDiffeoAt_inv.smoothAt.comp (A := R.prod M.inside.toOpenManifold)
      (x := (t, M.body.innerCollar (y, u))) (f := Prod.snd) smoothAt_snd
    apply ((i _).smoothAt.comp (r.fst.pair ((smooth_radialMap _).comp
            (smoothAt_fst.pair r.snd)))).congr
    filter_upwards [continuous_snd.continuousAt.eventually j.right] with x hx
    exact (map_collar M x.1 (j.inv x.2)).symm.trans (congrArg _ hx)
  · apply smoothAt_snd.congr
    filter_upwards [(M.interiorDepth_continuous.comp continuous_snd).continuousAt.eventually
      (eventually_gt_nhds (lt_of_lt_of_le (show (3:ℝ)/4 < 1 by norm_num) b))]
      with y hy using (fixed M _ hy.le).symm

lemma trim {X : Type} (front seam : M.X → X)
    (cuff : ∀ y u, front (M.collar y (CollarShift.shift u)) = seam (M.collar y u))
    (elsewhere : ∀ x ∉ range M.body.collar.map, front x = seam x)
    (x : M.inside.X) :
    front (M.interiorInclusion ((place M 1).f x)) = seam (M.interiorInclusion x) := by
  rcases lt_or_ge (M.interiorDepth x) 1 with a|b
  · obtain ⟨y, u, rfl⟩ := M.interiorDepth_low a
    have e : (place M 1).f (M.body.innerCollar (y, u)) = M.body.innerCollar (y, radialMap 1 u) :=
      map_collar M 1 _
    rw [e, M.interiorInclusion_innerCollar, M.interiorInclusion_innerCollar,
      show toHalf (radialMap 1 u) = CollarShift.shift (toHalf u) from Subtype.ext (path_one _), cuff]
  · rw [show (place M 1).f x = x from fixed M 1 ((show (3 : ℝ)/4 ≤ 1 by norm_num).trans b)]
    apply elsewhere
    rintro ⟨⟨y, u⟩, e⟩
    exact not_lt_of_ge b ((congrArg M.depth e.symm).trans_lt
      ((M.depth_at y u).trans_lt u.prop.2))

end CollarTrim
end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.TestBound

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.TorusSlopes
open scoped VertexCharge.CohomologyCharts

open Manifold.TorusGluing Incidence

variable {r : HeightSplitting} {p : SeamDecomposition r} {i : Seam} (T : VertexCharge.SeamModel p i)

abbrev vertexInterior (p : SeamDecomposition r) (i : Seam) := (p.cut.part i).toCollaredPiece.inside

private lemma exists_antitone_reparam (u : Band) :
    ∃ h : Band → Band,
      StrictAnti h ∧ Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation.neg h ∧ ∀ x, u < h x := by
  obtain ⟨p, a, b⟩ :=
    Manifold.Collars.IncreasingDiffeo.through (by norm_num : (-1 : ℝ) < 1) u.property.2
  let h (x : Band) := p (-x.val)
  have hu x : u.val < h x := a ▸ p.strict (neg_lt_neg x.property.2)
  have m x : h x ∈ Band :=
    ⟨u.2.1.trans (hu x), (p.strict (show -x.val < 1 by linarith [x.property.1])).trans_eq b⟩
  have e :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg Neg.neg :=
    Manifold.Orientation.negative_real contDiff_id.neg (fun x => by simp)
  exact ⟨fun x => ⟨_, m x⟩, (fun _ _ k => p.strict (neg_lt_neg k)),
    Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
      ((Manifold.Orientation.positive_band_val.comp e).comp p.positive.neg), hu⟩

private lemma exists_upper_bound (j : IncidentSlots i)
    (x : Ribbon (vertexInterior p i).toOpenManifold) :
    ∃ u : Band, ∀ w, (T.collarPlacement j).f w ∈ x.s → w.2 ≤ u := by
  obtain ⟨d, k⟩ := (PhasedTangle.nearBoundary_tends (VertexCharge.piece p i)).eventually
    (x.compact.compl_mem_cocompact)
  obtain ⟨u, e⟩ := VertexCharge.collarDepth_surj d
  refine ⟨u, ?_⟩
  rintro ⟨⟨z, w⟩, v⟩ r
  rw [T.collarPlacement_apply] at r
  exact le_of_not_gt fun h => k _ (e ▸ VertexCharge.collarDepth_strict h) r

local instance : T2Space (vertexInterior p i).toOpenManifold.X := (vertexInterior p i).hausdorff

private lemma exists_collar_reparam (j : IncidentSlots i) (u : Band) :
    ∃ (c : TorusReparametrization) (q : Manifold.Collars.OrientedEmbedding thickenedTorus
        (vertexInterior p i)), c.linearPart = 1 ∧ StrictAnti c.reparametrize ∧
      q.f = (T.collarPlacement j).f ∘ c.fn ∧
      ∀ x, u < c.reparametrize x := by
  obtain ⟨h, r, e, v⟩ := exists_antitone_reparam u
  let c : TorusReparametrization := ⟨1, 1, h, .inr r, e.regular⟩
  have f :
      Manifold.Orientation.PreservesOrientation thickenedTorus.orientation.neg
        thickenedTorus.orientation c.fn := by
    rw [show c.fn = Prod.map id h by
      funext x
      exact Prod.ext ((one_mul _).trans (TorusMatrix.one_act _)) rfl]
    apply Manifold.Orientation.PreservesOrientation.negL
    rw [VertexCharge.drum_dir, VertexCharge.oriTorusBand,
        ← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod e
  have g :
      Manifold.Orientation.PreservesOrientation thickenedTorus.orientation.neg
        (vertexInterior p i).orientation.neg ((T.collarPlacement j).f ∘ c.fn) :=
    f.comp (T.collarPlacement j).preservesOrientation
  have pq :
      Manifold.Orientation.PreservesOrientation thickenedTorus.orientation
        (vertexInterior p i).orientation ((T.collarPlacement j).f ∘ c.fn) := by
    simpa only [Manifold.TangentOrientation.AtlasOrientation.neg_neg] using g.neg
  exact ⟨c, ⟨_, pq, (T.collarPlacement j).inj.comp c.inj⟩, rfl, r, rfl, v⟩

structure ElementaryDiagram (T : VertexCharge.SeamModel p i) (flag : Bool) where
  link : Ribbon (vertexInterior p i).toOpenManifold
  elementary : T.NormalForm flag link
  frame : Frame (vertexInterior p i).toOpenManifold
  tidy : CompactFraming _ frame
  fit : link.CompatibleFrame frame

abbrev ElementaryDiagram.charge {T : VertexCharge.SeamModel p i} {flag}
    (x : ElementaryDiagram T flag) :
    VertexCharge.SeamModel.ChargeGroup p i :=
  cohomologyClass _ x.frame

lemma exists_frame (j : IncidentSlots i) (s : OrderedSlopes) :
    ∃ w : Frame (vertexInterior p i).toOpenManifold,
      CompactFraming _ w ∧ (s.link.place (T.collarPlacement j)).CompatibleFrame w ∧
      cohomologyClass _ w = T.chargeMap j s.slopes.sum := by
  obtain ⟨w, t, f, c⟩ := s.exists_framing_with_charge
  have a := (PushesFrame.canonical (T.collarPlacement j) w).cohomologyClass_eq t
  refine ⟨_, t.pushesFrame (T.collarPlacement j), f.place (T.collarPlacement j), a.trans ?_⟩
  have co : Continuous VertexCharge.collarDepth := by unfold VertexCharge.collarDepth; fun_prop
  rw [T.chargeMap_d j co VertexCharge.collarDepth_strict, ← c, AddEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (push_congr (by
    funext ⟨⟨y, z⟩, b⟩
    exact T.collarPlacement_apply j y z b)) _

variable {T} {flag : Bool}

theorem exists_extended_diagram (x : ElementaryDiagram T flag) (j : IncidentSlots i)
    (s : OrderedSlopes) :
    ∃ (y : ElementaryDiagram T flag) (q : Manifold.Collars.OrientedEmbedding thickenedTorus
        (vertexInterior p i)),
      Disjoint x.link.s (range q.f) ∧
      y.charge = x.charge + T.chargeMap j s.slopes.sum ∧
      ∃ d, y.link = x.link.union (s.link.place q) d := by
  obtain ⟨u, k⟩ := exists_upper_bound T j x.link
  obtain ⟨c, q, e, r, g, h⟩ := exists_collar_reparam T j u
  have safe : Disjoint x.link.s (range q.f) := by
    rw [g, disjoint_left]
    rintro _ a ⟨⟨z, w⟩, rfl⟩
    exact (h w).not_ge (k _ a)
  have m : s.link.place q = (c.orderedSlopes s).link.place (T.collarPlacement j) :=
    c.orderedSlopes_via_map g s
  have before :
      ∀ z, (T.collarPlacement j).f z ∈ x.link.s → ∀ w ∈ (c.orderedSlopes s).link.s, z.2 < w.2 := by
    intro z hz w hw
    have a : (T.collarPlacement j).f w ∈ (s.link.place q).s := by
      rw [m]
      exact ⟨w, hw, rfl⟩
    obtain ⟨v, -, hv⟩ := a
    rw [g] at hv
    cases (T.collarPlacement j).inj hv
    exact (k z hz).trans_lt (h v.2)
  obtain ⟨d, t⟩ :=
    VertexCharge.SeamModel.join_collarPlacement x.elementary (c.orderedSlopes s) before
  obtain ⟨w, tw, fw, cw⟩ := exists_frame T j (c.orderedSlopes s)

  have a : Disjoint (TangleCategory.support x.frame) (TangleCategory.support w) := d.mono x.fit.supp.le fw.supp.le
  refine ⟨⟨_, t, _, x.tidy.add tw a, x.fit.union fw d⟩, q, safe, ?_, ?_⟩
  · rw [c.slopes_down r,e, show Charge.Collar.transform 1 = id by funext; exact move_one _,
      List.map_id, List.sum_reverse] at cw
    exact (x.tidy.cohomologyClass_add tw a).trans (congrArg _ cw)
  · rw [m]
    exact ⟨d, rfl⟩

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.TestBound

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.TorusSlopes
open scoped VertexCharge.CohomologyCharts

open Manifold.TorusGluing Incidence

open Skein.SolidTorus Skein.EnhancedSewing Annulus.MixedDiagrams Annulus.ParallelCores

def AddPair (X : Manifold.Collars.OrientedManifold 3) (x y : Ribbon X.toOpenManifold) :=
  ∃ P : EmbeddedSolidTorus X, x = P.framedLink ∧ y = P.act VacuumSummand.pairFrame

abbrev AddPairs (X) := Relation.ReflTransGen (AddPair X)

lemma AddPairs.retract {F : TangleOperad} {g : MixedEvaluation F} (split : VacuumSummand.Split g)
    {M : Manifold.Collars.CollaredPiece 2}
    (k : NoTwoTorsion M.inside.X)
    {x y} (h : AddPairs M.inside x y)
    (a) (hx : a ∈ g.val (TangleOperad.Color.empty .lifted M) 0 x) :
    ∃ b ∈ g.val (TangleOperad.Color.empty .lifted M) 0 y,
      Nonempty ((F.nil .lifted M).Retract a b) := by
  induction h with
  | refl => exact ⟨_,hx,⟨.refl _ _⟩⟩
  | tail _ d ih =>
    obtain ⟨c, hc, ⟨r⟩⟩ := ih
    obtain ⟨P, rfl, rfl⟩ := d
    obtain ⟨b, hb, ⟨t⟩⟩ := split P k c hc
    exact ⟨_, hb, ⟨r.trans t⟩⟩

variable {X Y Z : Manifold.Collars.OrientedManifold 3}

structure DisjointPlacements (X Y Z : Manifold.Collars.OrientedManifold 3) where
  l : Manifold.Collars.OrientedEmbedding X Z
  r : Manifold.Collars.OrientedEmbedding Y Z
  apart : Disjoint (range l.f) (range r.f)

namespace DisjointPlacements
variable (B : DisjointPlacements X Y Z)

def join (x : Ribbon X.toOpenManifold) (y : Ribbon Y.toOpenManifold) : Ribbon Z.toOpenManifold :=
  (x.place B.l).union (y.place B.r)
    (B.apart.mono (image_subset_range ..) (image_subset_range ..))

def reverse : DisjointPlacements Y X Z := ⟨B.r, B.l, B.apart.symm⟩

lemma reverse_join (x y) : B.reverse.join y x = B.join x y := by
  apply Ribbon.graph_inj
  rw [join, join, Ribbon.graph_union, Ribbon.graph_union, union_comm]; rfl

lemma join_right (x) {y y'} (h : AddPairs Y y y') :
    AddPairs Z (B.join x y) (B.join x y') := by
  refine Relation.ReflTransGen.lift (p := AddPair Z) (B.join x) ?_ y y' h
  rintro _ _ ⟨P, rfl, rfl⟩
  have d : Disjoint (B.join x P.framedLink).s (range (P.embedding.comp B.r).f) := by
    rw [join, Ribbon.union_s, disjoint_union_left]
    exact ⟨B.apart.mono (image_subset_range ..) (range_comp_subset_range P.embedding.f B.r.f),
      (disjoint_image_of_injective B.r.inj P.free).mono_right (range_comp B.r.f P.embedding.f).le⟩
  exact ⟨⟨_, _, d⟩, rfl, by
    apply Ribbon.graph_inj
    simp only [EmbeddedSolidTorus.act, join, Ribbon.graph_union, Ribbon.place_union, Ribbon.place_then, union_assoc]⟩

lemma addPairs {x x' y y'} (h : AddPairs X x x') (k : AddPairs Y y y') :
    AddPairs Z (B.join x y) (B.join x' y') := by
  apply Relation.ReflTransGen.trans _ (B.join_right x' k)
  rw [← B.reverse_join, ← B.reverse_join]
  exact B.reverse.join_right y h

end DisjointPlacements

variable {r : HeightSplitting} {p : SeamDecomposition r} {i : Seam} (T : VertexCharge.SeamModel p i)

private def allowableCharges (flag : Bool) :
    AddSubmonoid (VertexCharge.SeamModel.ChargeGroup p i) where
  carrier := { d | ∀ x : ElementaryDiagram T flag, ∃ y : ElementaryDiagram T flag,
    AddPairs (vertexInterior p i) x.link y.link ∧ y.charge = x.charge + (d+d) }
  zero_mem' := fun x => ⟨x, .refl, by simp⟩
  add_mem' {a b} ha hb x := by
    obtain ⟨y, r, e⟩ := ha x
    obtain ⟨z, s, f⟩ := hb y
    exact ⟨z, r.trans s, by rw [f, e]; abel⟩

private lemma mem_allowable (flag) (j : IncidentSlots i) {l} (h : Primitive l) :
    T.chargeMap j l ∈ allowableCharges T flag := by
  intro x
  obtain ⟨s, e, a, b⟩ := SlotActions.SlideInvariance.double_turn h
  obtain ⟨y, q, free, w, d, e'⟩ := exists_extended_diagram x j s
  rw [a, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, map_add] at w
  refine ⟨y, .single ⟨⟨_, e.comp q, ?_⟩, rfl, ?_⟩, w⟩
  · exact free.mono_right (range_comp_subset_range e.f q.f)
  · apply Ribbon.graph_inj
    simp only [e', EmbeddedSolidTorus.act, Ribbon.graph_union, Ribbon.place_then, b]

theorem exists_charge_adjustment {flag : Bool} (x : ElementaryDiagram T flag)
    (d : VertexCharge.SeamModel.ChargeGroup p i) :
    ∃ y : ElementaryDiagram T flag, AddPairs (vertexInterior p i) x.link y.link ∧ y.charge =
      x.charge + (d+d) := by
  suffices d ∈ allowableCharges T flag from this x
  obtain ⟨b, rfl⟩ := T.totalCharge_surj d
  rw [VertexCharge.SeamModel.totalCharge_apply]
  refine AddSubmonoid.sum_mem _ (fun j _ => ?_)
  obtain ⟨l, h, n, e⟩ := multiple (b j)
  rw [e, map_nsmul]
  exact AddSubmonoid.nsmul_mem _ (mem_allowable T flag j h) _

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.TestBound

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.TorusSlopes
open scoped VertexCharge.CohomologyCharts

open Manifold.TorusGluing Incidence

open Skein.SolidTorus Skein.EnhancedSewing Annulus.MixedDiagrams Annulus.ParallelCores

variable {r : HeightSplitting} {p : SeamDecomposition r} {i j : Seam}
  {W : Manifold.Collars.CollaredPiece 2}

abbrev trim (p : SeamDecomposition r) (i : Seam) := CollarTrim.place (p.cut.part i).toCollaredPiece

lemma pushforward_trim (T : VertexCharge.SeamModel p i)
    (x : VertexCharge.SeamModel.ChargeGroup p i) :
    push (trim p i 1).embedding 2 x = x := by
  let f (w : Band) : OpenUnit := ⟨(7-w.val)/8, by
    obtain ⟨a, b⟩ := w.property; constructor <;> linarith⟩
  have m : StrictAnti f := fun _ _ e =>
    div_lt_div_of_pos_right (sub_lt_sub_left (show (_ : Band).val < _ from e) _) (by norm_num)
  have c : Continuous f := by unfold f; fun_prop
  obtain ⟨b, rfl⟩ := T.totalCharge_surj x
  rw [VertexCharge.SeamModel.totalCharge_apply, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [T.chargeMap_d k c m]
  symm
  apply VertexCharge.push_comp_eq
  funext ⟨z, w⟩
  symm
  apply CollarTrim.fixed
  have dep : (3:ℝ)/4 ≤ (f w).val := by dsimp [f]; linarith [w.property.2]
  exact ((p.cut.part i).toCollaredPiece.interiorDepth_innerCollar _ (f w)).symm ▸ dep

namespace DisjointPlacements

abbrev Line (p : SeamDecomposition r) (i j : Seam) (W : Manifold.Collars.CollaredPiece 2) :=
  DisjointPlacements (vertexInterior p i) (vertexInterior p j) W.inside

variable (B : DisjointPlacements.Line p i j W)

def trimPlacements (t : ℝ) : DisjointPlacements.Line p i j W :=
  ⟨(trim p i t).comp B.l, (trim p j t).comp B.r,
    B.apart.mono (range_comp_subset_range (trim p i t).f B.l.f) (range_comp_subset_range (trim p j t).f B.r.f)⟩

lemma trimPlacements_zero : trimPlacements B 0 = B := by
  unfold trimPlacements trim
  simp only [CollarTrim.place_zero]
  rfl

lemma trim_run (x : Ribbon (vertexInterior p i).toOpenManifold)
    (e : Manifold.Collars.OrientedEmbedding (vertexInterior p i) W.inside) :
    Ribbon.SmoothFamily R seg (fun t => x.place ((trim p i t).comp e)) := by
  obtain ⟨a, h, k⟩ := (Ribbon.smoothFamily_const (P := R) compact_seg x).map
    (N := W.inside.toOpenManifold) (f := fun z => e.f ((trim p i z.1).f z.2))
    (fun t _ y _ => (placeHere e _).smoothAt.comp (CollarTrim.smooth _ (t, y)))
    (fun t _ y _ => (placeHere ((trim p i t).comp e) y).immersionAt)
    (fun t _ => ((trim p i t).comp e).inj.injOn)
  exact h.congr (fun t ht => k t ht)

lemma move_trim (x y) : Ribbon.Isotopic (B.join x y) ((trimPlacements B 1).join x y) := by
  obtain ⟨a, h, k⟩ := Ribbon.smoothFamily_union (trim_run x B.l) (trim_run y B.r)
    (fun t _ => (trimPlacements B t).apart.mono (image_subset_range ..) (image_subset_range ..))
  rw [← show (trimPlacements B 0).join x y = B.join x y from congrArg (fun b => join b x y)
      (trimPlacements_zero B)]
  exact ⟨_, k 0 ⟨le_rfl, zero_le_one⟩, k (1 : ℝ) ⟨zero_le_one, le_rfl⟩, h⟩

local instance : T2Space W.inside.X := W.inside.hausdorff

abbrev totalCharge (a : VertexCharge.SeamModel.ChargeGroup p i)
    (b : VertexCharge.SeamModel.ChargeGroup p j) :=
  push B.l.embedding 2 a + push B.r.embedding 2 b

variable {T : VertexCharge.SeamModel p i} {U : VertexCharge.SeamModel p j} {f g : Bool}
  (x : ElementaryDiagram T f) (y : ElementaryDiagram U g)

abbrev unionFrame : Frame W.inside.toOpenManifold :=
  pushFrame B.l x.frame + pushFrame B.r y.frame

lemma fits : (B.join x.link y.link).CompatibleFrame (unionFrame B x y) :=
  (x.fit.place B.l).union (y.fit.place B.r) _

lemma disjoint_support :
    Disjoint (TangleCategory.support (pushFrame B.l x.frame)) (TangleCategory.support (pushFrame B.r y.frame)) :=
  B.apart.mono
    (subset_trans (x.fit.place B.l).supp.le (image_subset_range ..))
    (subset_trans (y.fit.place B.r).supp.le (image_subset_range ..))

lemma tidy : CompactFraming _ (unionFrame B x y) :=
  (x.tidy.pushesFrame B.l).add (y.tidy.pushesFrame B.r) (disjoint_support B x y)

lemma union_charge :
    cohomologyClass _ (unionFrame B x y) = totalCharge B x.charge y.charge :=
  ((x.tidy.pushesFrame B.l).cohomologyClass_add (y.tidy.pushesFrame B.r)
      (disjoint_support B x y)).trans
    (congrArg₂ (· + ·) ((PushesFrame.canonical B.l _).cohomologyClass_eq x.tidy)
      ((PushesFrame.canonical B.r _).cohomologyClass_eq y.tidy))

private lemma pushforward_then (e : Manifold.Collars.OrientedEmbedding
      (vertexInterior p i) W.inside) :
    push ((trim p i 1).comp e).embedding 2 x.charge = push e.embedding 2 x.charge :=
  (push_comp (trim p i 1).embedding e.embedding x.charge).trans
    (congrArg _ (pushforward_trim T x.charge))

lemma trim_charge :
    cohomologyClass _ (unionFrame (trimPlacements B 1) x y) = totalCharge B x.charge y.charge :=
  (union_charge (trimPlacements B 1) x y).trans
    (congrArg₂ (· + ·) (pushforward_then x B.l) (pushforward_then y B.r))

def SaturatedAtTwo :=
  ∀ x, (∃ a b, totalCharge B a b = x+x) → ∃ a b, totalCharge B a b = x

lemma totalCharge_add (a b a' b') :
    totalCharge B (a+a') (b+b') = totalCharge B a b + totalCharge B a' b' :=
  by unfold totalCharge; rw [map_add,map_add]; abel

lemma balance_charge (s : SaturatedAtTwo B) (m : FramedDiagrams)
    (acc : (B.join x.link y.link).AdmitsFraming 0) :
    ∃ (x' : ElementaryDiagram T f) (y' : ElementaryDiagram U g),
      AddPairs W.inside (B.join x.link y.link) (B.join x'.link y'.link) ∧
      totalCharge B x'.charge y'.charge = 0 := by
  obtain ⟨d, hd⟩ := m.parity W.inside acc (tidy B x y) (fits B x y).supp
  rw [union_charge] at hd
  have half : totalCharge B (-x.charge) (-y.charge) = d+d := by
    rw [← neg_eq_of_add_eq_zero_right hd.symm]
    unfold totalCharge
    rw [map_neg, map_neg, neg_add]
  obtain ⟨a, b, e⟩ := s d ⟨_, _, half⟩
  obtain ⟨x', hx, w⟩ := exists_charge_adjustment T x a
  obtain ⟨y', hy, v⟩ := exists_charge_adjustment U y b
  exact ⟨_, _, B.addPairs hx hy, by rw [w, v, totalCharge_add, totalCharge_add, e]; exact hd.symm⟩

variable {F : TangleOperad} (m : MixedEvaluation F)

def UnionDiagram (T : VertexCharge.SeamModel p i) (U : VertexCharge.SeamModel p j) (f g : Bool)
    (w : EnhancedSewing.PhasedTangle (nil .lifted W)) :=
  ∃ (x : ElementaryDiagram T f) (y : ElementaryDiagram U g), w.tangle.w =
    unionFrame (trimPlacements B 1) x y

def ShiftedRetract (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (x y : S) :=
  ∃ (z : S), Nonempty (S.Retract x z) ∧
    ∃ d : ℤ, Nonempty (S.ShiftedIso y z (AnnularWords.writheShift d))

lemma exists_balanced_union
    (split : VacuumSummand.Split m) (s : SaturatedAtTwo B) (free : NoTwoTorsion W.inside.X)
    {a : Ribbon (vertexInterior p i).toOpenManifold}
      {b : Ribbon (vertexInterior p j).toOpenManifold}
    (ga : T.NormalForm f a) (gb : U.NormalForm g b) (z)
    (hz : z ∈ m.val (TangleOperad.Color.empty .lifted W) 0 (B.join a b)) :
    ∃ w, UnionDiagram B T U f g w ∧ ShiftedRetract (F.nil .lifted W) z
      (F.objectOfBasedTangle w) := by
  obtain ⟨_, ta, fa⟩ := m.orient (vertexInterior p i) a
  obtain ⟨_, tb, fb⟩ := m.orient (vertexInterior p j) b
  obtain ⟨u, v, h, c⟩ := balance_charge B ⟨a, ga, _, ta, fa⟩ ⟨b, gb, _, tb, fb⟩ s m.toFramedDiagrams
    (m.val_accept hz)
  obtain ⟨z', hz', r⟩ := h.retract split free z hz
  rw [m.val_move _ 0 (move_trim B u.link v.link)] at hz'
  obtain ⟨t, e, d, change⟩ := m.val_get_actual free hz' (tidy (trimPlacements B 1) u v)
    (fits (trimPlacements B 1) u v) ((trim_charge B u v).trans c)
  exact ⟨PhasedTangle.basedTangle _ t, ⟨u, v, e⟩, _, r, d, change⟩

end DisjointPlacements
end Western.TestBound

end

end OAI.Geometry.ExoticSphere
