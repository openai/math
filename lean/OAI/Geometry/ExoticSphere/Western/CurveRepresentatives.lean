import OAI.Geometry.ExoticSphere.CollarSlots.CuffCoordinates
import OAI.Geometry.ExoticSphere.CollarSlots.VertexGeneration
import OAI.Geometry.ExoticSphere.Western.BalancedCap
import OAI.Geometry.ExoticSphere.Western.ChargeAdjustment

/-!
Disjoint elementary diagrams give representatives supported in the two western vertex interiors.
-/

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

open Charge.PhasedTangles CollarSlots SlotAction Incidence Manifold.TorusGluing

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} (W : SlotAtlas O)
variable {i : Seam} (T : VertexCharge.SeamModel p i)

abbrev vertexManifold (p : SeamDecomposition r) (i : Seam) := (vertex p i).inside.toOpenManifold

def ElementaryFrame (flag : Bool) (w : Frame (vertexManifold p i)) :=
  ∃ a : Ribbon (vertexManifold p i), T.NormalForm flag a ∧ a.CompatibleFrame w

lemma leg_label (j : IncidentSlots i) (z : Angles) (u : Band)
    (k : (VertexCharge.collarDepth u).val < 3/4) :
    W.pointLabel (.vertex i) ((T.collarPlacement j).f (z, u)) =
      .tube j ((Leg.flip i j).act z) (Leg.fromJoint i j (-(VertexCharge.collarDepth u).val)) :=
  (congrArg (W.pointLabel (.vertex i)) (T.collarPlacement_apply j z.1 z.2 u)).trans
    (Leg.pointLabel_cuff W j z _ k)

lemma joint_height_abs (i : Seam) (s : Slot) (v : OpenUnit) :
    |Leg.fromJoint i s (-v.val)| = 1 + v.val := by
  have : 0 ≤ 1 + v.val := add_nonneg zero_le_one v.property.1.le
  unfold Leg.fromJoint
  split
  · rw [show -v.val-1 = -(1+v.val) by ring, abs_neg, abs_of_nonneg this]
  · rw [sub_neg_eq_add, abs_of_nonneg this]

lemma height_lt {x y : Band} (h : (VertexCharge.collarDepth y).val <
      (VertexCharge.collarDepth x).val) :
    x < y :=
  lt_of_not_ge fun e => not_le_of_gt h (VertexCharge.collarDepth_strict.antitone e)

lemma exists_monotone_reparam (i : Seam) (s : Slot) (f : Manifold.Collars.IncreasingDiffeo)
    (k : MapsTo f Band (openSlot (.vertex i) s)) :
    ∃ h : Band → Band, (StrictMono h ∨ StrictAnti h) ∧
      ∀ u, (VertexCharge.collarDepth (h u)).val < 3/4 ∧
        Leg.fromJoint i s (-(VertexCharge.collarDepth (h u)).val) = f u.val := by
  have localH (u : Band) :
      ∃ b : Band, (VertexCharge.collarDepth b).val < 3/4 ∧
        Leg.fromJoint i s (-(VertexCharge.collarDepth b).val) = f u.val := by
    obtain ⟨l, r⟩ := (Leg.leg_to ..).mpr (k u.property)
    obtain ⟨b, e⟩ := VertexCharge.collarDepth_surj ⟨-Leg.toJoint i s (f u.val), by constructor <;> linarith⟩
    exact ⟨b, by rw [e]; simp only [neg_neg, Leg.from_to, and_true]; linarith⟩
  choose h small eq using localH
  refine ⟨h, ?_, fun u => ⟨small u, eq u⟩⟩
  have a {u v : Band} (e : u < v) := (eq u).trans_lt ((f.strict e).trans_eq (eq v).symm)
  by_cases p : lo s = i
  · left; intro u v e
    exact height_lt (by simpa [Leg.fromJoint, p] using a e)
  right; intro u v e
  exact height_lt (by simpa [Leg.fromJoint, p] using a e)

lemma exists_reparam (j : IncidentSlots i) (f : Manifold.Collars.IncreasingDiffeo)
    (q : Manifold.Collars.OrientedEmbedding thickenedTorus (VertexCharge.piece p i).inside)
    (k : W.MapsToTube (c := .vertex i) j f q) :
    ∃ c : TorusReparametrization, q.f = (T.collarPlacement j).f ∘ c.fn ∧
      ∀ u, |f u.val| = 1 + (VertexCharge.collarDepth (c.reparametrize u)).val := by
  have r : MapsTo f Band (openSlot (.vertex i) j) := by
    intro x hx
    have a := W.pointLabel_valid (.vertex i) (q.f ((1 : Angles), ⟨x, hx⟩))
    rw [k] at a
    exact a.2
  obtain ⟨h, m, s⟩ := exists_monotone_reparam i j f r
  have e : q.f = (T.collarPlacement j).f ∘ Prod.map (fun z => 1 * (Leg.flip i j).act z) h := by
    funext ⟨z, u⟩
    apply W.pointLabel_inj (.vertex i)
    rw [k, comp_apply, Prod.map_apply, one_mul, leg_label _ _ _ _ _ (s u).1, Leg.flip_cancel,
        (s u).2]
  exact ⟨⟨_, _, h, m, TorusReparametrization.reg_of_places e⟩, e,
    fun u => by rw [← (s u).2,joint_height_abs]⟩

lemma radial_lt (j : IncidentSlots i) (d : ℝ) (k : d < collarLength)
    {w : Frame (vertexManifold p i)} (tips : W.AvoidsEnds j d i w)
    {x : thickenedTorus.X} (hx : (T.collarPlacement j).f x ∈ TangleCategory.support w)
    {y} (hy : 1 + (VertexCharge.collarDepth y).val < d) : x.2 < y := by
  by_cases h : (VertexCharge.collarDepth x.2).val < 3/4
  · have c := tips _ hx _ _ (leg_label W T j x.1 x.2 h)
    rw [joint_height_abs] at c
    exact height_lt (by linarith)
  unfold collarLength at k
  exact height_lt (by linarith)

lemma height (c : TorusReparametrization) (s : OrderedSlopes) {x : thickenedTorus.X}
    (hx : x ∈ (c.orderedSlopes s).link.s) : ∃ u, x.2 = c.reparametrize u := by
  rw [← c.orderedSlopes_link s (i := fun x _ => (c.localDiffeoAt x).immersionAt) (j := c.inj.injOn),
      Ribbon.map_s] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact ⟨u.2, rfl⟩

theorem elementary_supported (flag : Bool) : W.StableUnderInsertion i (ElementaryFrame T flag) := by
  intro s d _ k f q hit m w tips hyp n
  have v := W.pointLabel_valid (.vertex i) (q.f ((1 : Angles), (0 : Band)))
  rw [hit] at v
  let j : IncidentSlots i := ⟨s, v.1⟩
  obtain ⟨a, r, fit⟩ := hyp
  obtain ⟨c, e, g⟩ := exists_reparam W T j f q hit
  let t := c.orderedSlopes (.one n.toFramedSlope)
  have before : ∀ x, (T.collarPlacement j).f x ∈ a.s → ∀ y ∈ t.link.s, x.2 < y.2 := by
    rw [← fit.supp]
    intro x hx y hy
    obtain ⟨u, h⟩ := height c _ hy
    rw [h]
    exact radial_lt W T j d k tips hx (g u ▸ abs_lt.mpr (m u.property))
  obtain ⟨dis, good⟩ := VertexCharge.SeamModel.join_collarPlacement r t before
  have caseq : t.link.place (T.collarPlacement j) = n.toFramedSlope.link.place q :=
    (c.orderedSlopes_via e (.one n.toFramedSlope)).symm.trans (by rw [OrderedSlopes.link_one])
  have : T2Space (vertexManifold p i).X := (vertex p i).inside.hausdorff
  exact ⟨_, good, fit.union (caseq.symm ▸ n.fits.place q) dis⟩

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.TestBound

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein.EnhancedSewing Skein Skein.TangleCategory
  Skein.FramedCurve OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.TorusSlopes
open scoped VertexCharge.CohomologyCharts

open Charge.PhasedTangles CollarSlots SlotAction Incidence Manifold.TorusGluing

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} (W : SlotAtlas O)
variable (T : ∀ i, VertexCharge.SeamModel p i)

abbrev vertexFrames (T : ∀ i, VertexCharge.SeamModel p i) (f : live false → Bool) :
    SlotAtlas.FrameCondition false p :=
  fun i => ElementaryFrame (T i) (f i)

abbrev exteriorFrame (O : WestComplement p) :=
  Frame (SlotAtlas.UnionRegion O false).inside.toOpenManifold

def SupportedFrame (s : Set Incidence.Seam) (flag : Bool) (w : exteriorFrame O) :=
  ∃ f, W.VertexConditions false (vertexFrames T f) w ∧
    (∀ i : live false, i.val ∉ s → W.pull false i w = 0) ∧
    (flag = true → ∃ i : live false, i.val ∈ s ∧ f i = true)

lemma single (i : live false) (flag : Bool) {w : Frame (vertexManifold p i)}
    (h : ElementaryFrame (T i) flag w) :
    SupportedFrame W T {i.val} flag (pushFrame (W.vertexIn false i) w) := by
  let a := PushesFrame.canonical (W.vertexIn false i) w
  have out (j : live false) (ne : j ≠ i) :
      W.pull false j (pushFrame (W.vertexIn false i) w) = 0 := by
    have e := W.pull_carry_ne false ne 0 w
    rw [zero_add] at e
    exact e
  classical
  refine ⟨fun j => if j = i then flag else false, ⟨?_, ?_⟩,
    fun j ne => out j (by rintro rfl; exact ne rfl),fun c => ⟨i,rfl,ite_eq_left rfl |>.trans c⟩⟩
  · intro x hx
    apply mem_iUnion.mpr
    exact ⟨i, image_subset_range _ _ (a.supp_eq ▸ hx)⟩
  intro j
  dsimp only [vertexFrames]
  split
  · next e =>
      subst j
      exact show ElementaryFrame _ _ (pullFrame _ _ _) from a.back'.symm ▸ h
  · next e =>
      rw [out j e]
      exact ⟨_, (T j).normalForm_empty, Ribbon.compatibleFrame_empty⟩

variable {W T}

lemma SupportedFrame.less {s} {flag flag' : Bool} {w} (h : SupportedFrame W T s flag w)
    (e : flag' = true → flag = true) :
    SupportedFrame W T s flag' w :=
  let ⟨_, a, b, c⟩ := h
  ⟨_, a, b, fun k => c (e k)⟩

lemma SupportedFrame.add {s t} {a b} {w u}
    (left : SupportedFrame W T s a w) (right : SupportedFrame W T t b u) (d : Disjoint s t) :
    SupportedFrame W T (s ∪ t) (a || b) (w+u) := by
  classical
  obtain ⟨f, l, y, k⟩ := left
  obtain ⟨g, r, z, k'⟩ := right
  have p (i) : W.pull false i (w+u) = W.pull false i w + W.pull false i u := rfl
  refine ⟨fun i => if i.val ∈ s then f i else g i, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    by_contra hs
    apply hx
    rw [Pi.add_apply, zero_of_off (fun k => hs (l.supportedOnVertices k)), zero_add,
      zero_of_off (fun k => hs (r.supportedOnVertices k))]
  · intro i
    dsimp only [vertexFrames]
    split
    · next h =>
        rw [p, z i (disjoint_left.mp d h), add_zero]
        exact l.vertex_condition i
    · next h =>
        rw [p, y i h, zero_add]
        exact r.vertex_condition i
  · intro i h
    rw [p, y i (fun a => h (.inl a)), zero_add, z i (fun a => h (.inr a))]
  · rw [Bool.or_eq_true]
    rintro (a|b)
    · obtain ⟨i, h, s⟩ := k a
      exact ⟨i, .inl h, (ite_eq_left h).trans s⟩
    · obtain ⟨i, h, t⟩ := k' b
      exact ⟨i, .inr h, (ite_eq_right (disjoint_right.mp d h)).trans t⟩

lemma pushforward_eq {i : live false} {X : Manifold.Collars.CollaredPiece 2}
    (j : Manifold.Collars.OrientedEmbedding X.inside O.interior.withoutBoundary.neg.inside)
      (e : Manifold.Collars.OrientedEmbedding (vertexInterior p i) X.inside)
    (g : j.f ∘ e.f = (W.vertexIn false i).f)
    (w : Frame (vertexInterior p i).toOpenManifold) :
    pushFrame j (pushFrame e w) = pushFrame (W.vertexIn false i) w :=
  (pushesFrame_then e j w).symm.trans
    (congrArg (fun f => extendFrame (vertexInterior p i).toOpenManifold
          O.interior.withoutBoundary.neg.inside.toOpenManifold f univ w 0) g)

open DisjointPlacements AnnularWords _root_.OAI.Geometry.ExoticSphere.Western.Cap Pages

lemma supportedFrame_pair {i j : live false} (n : i ≠ j) {X : Manifold.Collars.CollaredPiece 2}
    (B : DisjointPlacements.Line p i j X) (h : Manifold.Collars.OrientedEmbedding X.inside
        O.interior.withoutBoundary.neg.inside)
    (l : h.f ∘ (trimPlacements B 1).l.f = (W.vertexIn false i).f)
    (r : h.f ∘ (trimPlacements B 1).r.f = (W.vertexIn false j).f)
    {f w} (x : UnionDiagram B (T i) (T j) false f w) :
    SupportedFrame W T ({i.val} ∪ {j.val}) f (without_expected_type pushFrame h w.tangle.w) := by
  obtain ⟨x, y, e⟩ := x
  rw [e, unionFrame, pushesFrame_add, pushforward_eq h _ l, pushforward_eq h _ r]
  exact (single W T i false ⟨_, x.elementary, x.fit⟩).add
    (single W T j f ⟨_, y.elementary, y.fit⟩)
    (disjoint_singleton.mpr (fun e => n (Subtype.ext e)))

lemma pushforward_pair {X Y Z : Site} (d : BinaryPlacement X Y Z)
    {a b} (vac : (d.obj a b).w = 0) (x y) :
    (d.obj x y).w = pushFrame d.l x.w + pushFrame d.r y.w := by
  have c := PushesFrame.canonical d.l x.w
  have k := PushesFrame.canonical d.r y.w
  funext z
  rw [Pi.add_apply]
  by_cases hl : z ∈ range d.l.f
  · rw [k.off _ (disjoint_left.mp d.disjointRanges hl), add_zero]
    obtain ⟨z, rfl⟩ := hl
    exact (placeHere d.l z).cancel.mp (congrFun ((d.innerL x y).trans c.back'.symm) z)
  rw [c.off _ hl, zero_add]
  by_cases hr : z ∈ range d.r.f
  · obtain ⟨z, rfl⟩ := hr
    exact (placeHere d.r z).cancel.mp (congrFun ((d.innerR x y).trans k.back'.symm) z)
  rw [k.off _ hr]
  exact (d.outside x y a b (not_or.mpr ⟨hl, hr⟩)).trans (congrFun vac z)

lemma binary_action_frame (p : EmptyBoundaryOps) (h : PhaseMode)
    (X Y Z : Manifold.Collars.CollaredPiece 2) (s) (x y) :
    ((p.binaryOp h X Y Z s).obj x y).tangle.w = pushFrame s.l x.tangle.w +
      pushFrame s.r y.tangle.w := by
  rw [← (p.binary_supported h X Y Z s).1, ← (p.binary_supported h X Y Z s).2.1]
  exact pushforward_pair (p.binaryOp h X Y Z s).underlying
    (a := EnhancedSewing.emptyTangle.tangle) (b := EnhancedSewing.emptyTangle.tangle)
    (congrArg (fun z => z.tangle.w) (p.binary_empty h X Y Z s)) x.tangle y.tangle

variable (W T) {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {X : Manifold.Collars.CollaredPiece 2} {s : Page H R}

def HasSupportedFrame (j : Manifold.Collars.OrientedEmbedding X.inside
      O.interior.withoutBoundary.neg.inside)
    (v : Set Incidence.Seam) (flag : Bool) (x : perfectCategory H R X) :=
  ∃ w : EnhancedSewing.PhasedTangle (nil .lifted X),
    SupportedFrame W T v flag (without_expected_type pushFrame j w.tangle.w) ∧
    ShiftedRetract (perfectCategory H R X) x (obj H R w)

structure CurveRepresentatives (j : Manifold.Collars.OrientedEmbedding X.inside
      O.interior.withoutBoundary.neg.inside) (v : Set Incidence.Seam)
    (l : PageBounds X s) (b : WritheResolutions H R) : Prop where
  ordinary : ∀ x, l.Elementary b x → HasSupportedFrame W T j v false x
  exceptional : ∀ x, l.Vanishing b x → HasSupportedFrame W T j v true x

def DisjointRepresentatives (A : WestPages O) (l : PageBounds (orientedPagePiece A .B) s)
    (r : PageBounds (orientedPagePiece A .C) s) (b : WritheResolutions H R) :=
  ∃ v u, Disjoint v u ∧ CurveRepresentatives W T A.leftToWest v l b ∧
    CurveRepresentatives W T A.rightToWest u r b

lemma pair_frame {A : WestPages O} (e : DisjointArms A) (x y) :
    (disjointPair R e x y).tangle.w =
      (without_expected_type pushFrame A.leftToWest x.tangle.w +
          pushFrame A.rightToWest y.tangle.w) :=
  binary_action_frame R.emptyBoundaryOps .lifted (orientedPagePiece A .B)
    (orientedPagePiece A .C) O.interior.withoutBoundary.neg ⟨_, _, e⟩ x y

end Western.TestBound

end

end OAI.Geometry.ExoticSphere
