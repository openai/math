import OAI.CategoryTheory.BigradedDG.UpperBounds
import OAI.Geometry.ExoticSphere.Charge.ChargeBlocks
import OAI.Geometry.ExoticSphere.Western.CurveRepresentatives
import OAI.Geometry.ExoticSphere.Western.TestDecomposition
import OAI.Geometry.ExoticSphere.Western.ZeroWidth

/-!
The zero-width estimate and representatives for each charge block bound the support of the western
test module.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.TestBound
open Set Function Filter _root_.Topology OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
  Decomposition Skein.FramedCurve
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation Manifold.TorusGluing
open Incidence Decomposition.Western Decomposition.Seams
open scoped VertexCharge.CohomologyCharts

variable (c : Bool)

open DisjointPlacements PageCharts
variable (D : CollarSlots.SlotAtlas westComplement)

def pairedRegions :
    DisjointPlacements.Line decomposition (pantsIndex c) (cableVertex c)
      (filledPage c).toCollaredPiece :=
  ⟨productEmbedding c, cableEmbedding c, disjoint_pieces c⟩

lemma weights_saturated : SaturatedAtTwo (pairedRegions c) :=
  fun _ ⟨_, _, e⟩ => degreeTwo_decomposes_of_double c _ e

open SlotAction hiding vertex

def primaryIndex : live false :=
  ⟨pantsIndex c, show pantsIndex c ≠ 3 from by cases c <;> decide⟩

def cableIndex : live false :=
  ⟨cableVertex c, show cableVertex c ≠ 3 from by cases c <;> decide⟩

def seamIndices : Set Seam := {pantsIndex c} ∪ {cableVertex c}

private lemma include_trim (i : Seam) (x) :
    ungappedVertex i ((vertex i).toCollaredPiece.interiorInclusion ((trim decomposition i 1).f x)) =
      vertexInSeparator i ((vertex i).toCollaredPiece.interiorInclusion x) :=
  CollarTrim.trim (vertex i).toCollaredPiece (ungappedVertex i) (vertexInSeparator i)
    (ungappedVertex_shift i) (ungappedVertex_out i) x

private lemma placement_eq (i : live false)
    (e : Manifold.Collars.OrientedEmbedding (vertexInterior decomposition i)
        (filledPage c).toCollaredPiece.inside)
    (front : ∀ x, pageInSeparator c ((filledPage c).toCollaredPiece.interiorInclusion (e.f x)) =
      ungappedVertex i ((vertex i).toCollaredPiece.interiorInclusion x)) :
    (pageInComplement c).f ∘ e.f ∘ (trim decomposition i 1).f = (D.vertexIn false i).f := by
  funext x
  apply westComplement.inclusion.inj
  simp only [comp_apply, pageInComplement_f]
  exact ((front _).trans (include_trim i x)).trans
    (congrFun ((D.vertex_minus i i.property).trans (D.vertex_full i)) x).symm

lemma left_placement :
    (pageInComplement c).f ∘ (trimPlacements (pairedRegions c) 1).l.f =
      (D.vertexIn false (primaryIndex c)).f :=
  placement_eq c D (primaryIndex c) (productEmbedding c)
    (fun x => (congrArg _ ((vertexGluing c).L.formula x)).trans (pageInSeparatorP c _))

lemma right_placement :
    (pageInComplement c).f ∘ (trimPlacements (pairedRegions c) 1).r.f =
      (D.vertexIn false (cableIndex c)).f :=
  placement_eq c D (cableIndex c) (cableEmbedding c)
    (fun x => (congrArg _ ((vertexGluing c).R.formula x)).trans (pageInSeparatorQ c _))

open Skein.EnhancedSewing AnnularWords _root_.OAI.Geometry.ExoticSphere.Western.Cap Pages Annulus.MixedDiagrams Annulus.ParallelCores
variable (T : VertexModels)
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  (F : Skein.TangleOperad.PerfectAction H R) (m : MixedEvaluation F.action)
variable (split : VacuumSummand.Split m)
variable {s : Page H R}
include split

omit split in
lemma indices_ne : primaryIndex c ≠ cableIndex c :=
  fun e => (show pantsIndex c ≠ cableVertex c from by cases c <;> decide) (congrArg Subtype.val e)

lemma has_packed_frame {f f'} (h : f' = true → f = true)
    {a} (q : IsSplitLink T c f a) {x}
    (e : x ∈ m.val (Skein.TangleOperad.Color.empty .lifted (filledPage c).toCollaredPiece) 0 a) :
    HasSupportedFrame D T (pageInComplement c) (seamIndices c) f' (x : perfectCategory H R
        (filledPage c).toCollaredPiece) := by
  obtain ⟨a, b, wa, wb, rfl⟩ := q
  obtain ⟨w, d, k⟩ :=
    exists_balanced_union (pairedRegions c) m split (weights_saturated c)
      (noTwoTorsion c T) wa wb x e
  exact ⟨w, (supportedFrame_pair (W := D) (T := T) (i := primaryIndex c) (j := cableIndex c)
    (indices_ne c) (pairedRegions c) (pageInComplement c) (left_placement c D) (right_placement c D) d).less h, k⟩

lemma curves_represented (shows : ExchangeRealizable) (e n nh) :
    CurveRepresentatives D T (pageInComplement c) (seamIndices c) (ofEmbedding (s := s) T c e n nh)
      (bareTheory F m shows) where
  ordinary x hx :=
    let ⟨_, _, a, k⟩ := (admissible_iff_split F m shows T c e n nh x).mp hx
    has_packed_frame c D T F m split (by simp) a k
  exceptional x hx :=
    let ⟨_, a, k⟩ := (flagged_iff_split F m shows T c e n nh x).mp hx
    has_packed_frame c D T F m split id a k

omit split in
lemma disjoint_seams : Disjoint (seamIndices false) (seamIndices true) := by
  unfold seamIndices
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right,
    disjoint_singleton, disjoint_singleton, disjoint_singleton, disjoint_singleton]
  decide

theorem disjointRepresentatives (a : PagePresentation) (shows : ExchangeRealizable)
    (e n nh e' n' nh') :
    DisjointRepresentatives D T a.toWestPages
      (ofEmbedding (s := s) T false e n nh) (ofEmbedding T true e' n' nh') (bareTheory F m shows) :=
  ⟨_, _, disjoint_seams, curves_represented false D T F m split shows ..,
      curves_represented true D T F m split shows ..⟩

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.TestBound
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

open CollarSlots SlotAction
variable (W : SlotAtlas o) (T : ∀ i, VertexCharge.SeamModel p i)
variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

def SupportBound (s : Set Degree) (flag : Bool) :=
  ∀ k ∈ s, 0 ≤ totalDegree k ∧ flag = false

lemma supportBound_empty (flag : Bool) : TestBound.SupportBound ∅ flag := by
  intro k h; cases h

lemma SupportBound.holds {s} {f} (g : TestBound.SupportBound s f) : Morita.HasDeltaLowerBound s 0 :=
  fun _ h => (g _ h).1

lemma SupportBound.vanishes {s} (g : TestBound.SupportBound s true) : s = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro k h
  cases (g _ h).2

lemma SupportBound.of_sub {s t} {f} (g : TestBound.SupportBound t f) (sub : s ⊆ t) :
    TestBound.SupportBound s f :=
  fun _ h => g _ (sub h)

lemma SupportBound.shiftedRetract {f} {S : Morita.BundledCategory} {p : S → Set Degree}
    (b : S.DegreeSupport p) {x y} (m : DisjointPlacements.ShiftedRetract S x y)
    (g : TestBound.SupportBound (p y) f) : TestBound.SupportBound (p x) f := by
  obtain ⟨z, ⟨r⟩, i, ⟨h⟩⟩ := m
  intro k hk
  have c := g (k - writheShift i) ((b.shift h _).mp
    (by rw [sub_add_cancel]; exact b.retract r hk))
  rwa [Morita.delta_sub, show totalDegree (writheShift i) = 0 from add_neg_cancel i, sub_zero] at c

def FrameBound :=
  ∀ (z : closedSite .lifted o.interior) (L : BoundedTest N) f v,
    SupportedFrame W T v f z.tangle.w → TestBound.SupportBound (degreeSupport d N L z) f

variable {a : WestPages o} {e : DisjointArms a} {s : Pages.Page h R} {W T d N}
variable {u : SupportPairing e d N}
variable (b : SlotInsertion.SeparateBounds u) (t : FrameBound W T d N)

include b t

lemma paired_bound (L : BoundedTest N)
    {v v'} (dis : Disjoint v v') {x : perfectCategory h R (orientedPagePiece a .B)} {y} {f g}
    (l : HasSupportedFrame W T a.leftToWest v f x) (r : HasSupportedFrame W T a.rightToWest v' g
        y) :
    TestBound.SupportBound (u.look L x y) (f || g) := by
  obtain ⟨x, m, p⟩ := l
  obtain ⟨y, n, q⟩ := r
  apply SupportBound.shiftedRetract (b.left L _) p
  apply SupportBound.shiftedRetract (b.right L _) q
  rw [u.match_up]
  apply t _ _ _ (v ∪ v')
  rw [pair_frame]
  exact m.add n dis

lemma test_bound {l : PageBounds (orientedPagePiece a .B) s} {r : PageBounds (orientedPagePiece a .C) s} {bare}
    (h : DisjointRepresentatives W T a l r bare) : SupportBounds l r bare u := by
  obtain ⟨_, _, dis, left, right⟩ := h
  refine ⟨fun L _ _ g k =>
    (paired_bound b t L dis (left.ordinary _ g) (right.ordinary _ k)).holds, ?_⟩
  rintro L x y g k (f | f)
  · exact (paired_bound b t L dis (left.exceptional _ f) (right.ordinary _ k)).vanishes
  · exact (paired_bound b t L dis (left.ordinary _ g) (right.exceptional _ f)).vanishes

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.TestBound
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

open CollarSlots SlotAction
variable (W : SlotAtlas o) (T : ∀ i, VertexCharge.SeamModel p i)
variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

open CollarSlots.SlotAtlas Annulus.MixedDiagrams Skein.PhasedTangle

set_option backward.isDefEq.respectTransparency false

variable (F) (t : TorusLines F.annular)

abbrev localizeInHull (x : VertexWires false p) (i : includedSeams) :=
  ((F.v i).vertex.onPerfect h).obj (obj h R (x i))

abbrev includeLocalized (x : VertexWires false p) (i : includedSeams) :=
  ((F.v i).vertex.toPerfect h).obj (x i)

lemma comparison_equiv (x : VertexWires false p) (i : includedSeams) :
    (F.v i).category.Isomorphic (includeLocalized F x i) (localizeInHull F x i) :=
  (Morita.BundledCategory.CohomologyNatIso.ofDerivedIso ((F.v i).vertex.toPerfect h)
    (((F.v i).vertex.onPerfect h).after (h.hull _).inclusionFunctor)
    (h.extendMap (F.v i).vertex.map).comparison).isomorphic (x i)

def BlockBound (i : Incidence.Seam) (flag : Bool) (a : (F.v i).category) :=
  (F.v i).OrthogonalComplement t a ∨ (flag = false ∧
    (F.v i).category.RetractOfShifts a (fun z g => z ∈ Set.range ((F.v i).block t) ∧ totalDegree g = 0))

def VertexBound :=
  ∀ (x : VertexWires false p) (i : includedSeams) (flag : Bool), ElementaryFrame (T i) flag
    (x i).tangle.w →
    BlockBound F t i flag (localizeInHull F x i)

variable {H : Skein.TangleOperad.PerfectAction h R} (g : MixedEvaluation H.action)

def ElementaryBound :=
  ∀ {i flag a x}, (T i).NormalForm flag a →
    x ∈ g.val (Skein.TangleOperad.Color.empty .lifted (negativePortPiece p i)) 0 a →
    BlockBound F t i flag (((F.v i).vertex.onPerfect h).obj x)

lemma vertexBound (ok : ElementaryBound F T t g) : VertexBound F T t := by
  rintro x i flag ⟨a, w, f⟩
  have k :=
    g.val_actual (Skein.TangleOperad.Color.empty .lifted (negativePortPiece p i))
      (decoratedTangle (x i)) rfl f
  rw [show (decoratedTangle (x i)).wt = 0 from g.wt_nil _] at k
  exact ok w k

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.TestBound
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

open CollarSlots SlotAction
variable (W : SlotAtlas o) (T : ∀ i, VertexCharge.SeamModel p i)
variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

open CollarSlots.SlotAtlas

set_option backward.isDefEq.respectTransparency false

def RowBound :=
  ∀ (L : BoundedTest N) (x : VertexWires false p) (f : includedSeams → Bool) (flag : Bool),
    (flag = true → ∃ i, f i = true) → (∀ i : includedSeams, ElementaryFrame (T i) (f i)
        (x i).tangle.w) →
    TestBound.SupportBound (degreeSupport d N L (W.vertexRow false x)) flag

variable {W T d N}

lemma spec_sub (L : BoundedTest N) {z y : PhasedTangle (closedSite .lifted o.interior)}
    (e : (Charge.PhasedTangles.ChamberCategory R (UnionRegion o false)).Retract z y) :
    degreeSupport d N L z ⊆ degreeSupport d N L y :=
  rightSupport.retract (S := Charge.PhasedTangles.ChamberCategory R (UnionRegion o false))
    (RestrictedTestModule d N L) e

lemma frame_bound_of_rows (ok : RowBound W T d N) (rays : Charge.PhasedTangles.PhaseInvariance R)
    (font : Charge.PhasedTangles.PrimitiveRealization R) :
    FrameBound W T d N := by
  rintro z L flag _ ⟨f, h, -, c⟩
  obtain ⟨x, ⟨e⟩, k⟩ := W.generates_of_vertexConditions false (P := vertexFrames T f) rays font
    (fun i => elementary_supported W (T i) (f i)) z h
  exact (ok L x f flag (fun g => (c g).imp fun _ => And.right) k).of_sub
    (spec_sub L e)

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.TestBound
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

open CollarSlots SlotAction
variable (W : SlotAtlas o) (T : ∀ i, VertexCharge.SeamModel p i)
variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

open CollarSlots.SlotAtlas

set_option backward.isDefEq.respectTransparency false

def RowRealization :=
  ∀ x : VertexWires false p, ∃ z,
    underlyingWire rail N.restrictedSlots z = W.vertexRow false x ∧
    N.omitted.category.Isomorphic (ZeroWidth.HullObj N z) (N.omitted.tuple (includeLocalized F x))

variable {W T N} {t : TorusLines F.annular}
variable (s : RowRealization W N) (jam : VertexBound F T t)
variable (reg : N.omitted.Regular) (cost : N.omitted.OrthogonalBlocks t)

include reg s in
lemma spec_row (L : BoundedTest N) (U : ZeroWidth.SupportComparison d N L)
    (x : VertexWires false p) :
    degreeSupport d N L (W.vertexRow false x) = rightSupport U.testModule
      (N.omitted.tuple (localizeInHull F x)) := by
  obtain ⟨z, e, k⟩ := s x
  rw [← e, U.support_eq]
  exact rightSupport.eq_of_equivalent U.testModule (k.trans (reg.like (comparison_equiv F x)))

include reg cost in
lemma support_of_vertex_bound (L : BoundedTest N) (U : ZeroWidth.SupportComparison d N L)
    (x : ∀ i : includedSeams, (F.v i).category) (f : includedSeams → Bool) (flag : Bool)
    (c : flag = true → ∃ i, f i = true)
    (hBlocks : ∀ i, BlockBound F t i.val (f i) (x i)) :
    TestBound.SupportBound (rightSupport U.testModule (N.omitted.tuple x)) flag := by
  by_cases r : ∃ i : includedSeams, (F.v i).OrthogonalComplement t (x i)
  · obtain ⟨i, y⟩ := r
    rw [U.orthogonal_support (cost.tupleDegree x i y)]
    exact supportBound_empty flag
  have both (i : includedSeams) : f i = false ∧
      (F.v i).category.DiagonalGenerated (x i) (Set.range ((F.v i).block t)) :=
    (hBlocks i).resolve_left (fun e => r ⟨i, e⟩)
  have off : flag = false := by
    by_contra k
    obtain ⟨i, t⟩ := c (Bool.eq_true_of_not_eq_false k)
    cases t.symm.trans (both i).1
  have h : Morita.HasDeltaLowerBound (rightSupport U.testModule (N.omitted.tuple x)) 0 := by
    apply rightSupport.hasDeltaLowerBound_of_generated U.testModule
      (reg.row_generated cost x (fun i =>
      (both i).2.mono (by rintro _ ⟨_,rfl⟩; exact .inl ⟨_,rfl⟩)))
    rintro _ d ⟨(rfl|a),base⟩
    · rw [show totalDegree d = 0 from base, add_zero]
      exact U.vacuum_nonnegative
    · rw [U.orthogonal_support a]
      intro k; simp
  exact fun _ k => ⟨h _ k, off⟩

include reg cost s jam

lemma rowBound : RowBound W T d N := by
  intro L x f flag c h
  rw [spec_row d s reg L (ZeroWidth.supportComparison d N L) x]
  exact support_of_vertex_bound d reg cost L _ _ f flag c (fun i => jam x i _ (h i))

lemma frameBound (rays : Charge.PhasedTangles.PhaseInvariance R)
    (font : Charge.PhasedTangles.PrimitiveRealization R) :
    FrameBound W T d N :=
  frame_bound_of_rows (rowBound d s jam reg cost) rays font

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.TestBound

open Decomposition Skein.EnhancedSewing SlotActions Charge.Collar Annulus.MixedDiagrams
  Annulus.ParallelCores PageCharts
open OAI.CategoryTheory.DG SlotAction SlotAction.GluingSquare BigradedTrace

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {D : CylinderOps} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {m : PlacementData AnnularWords.models Seams.decomposition} {dust : PhaseErasure R}
variable (scene : PhasedActions H D pin m (rawForgetPhase AnnularWords.models Seams.decomposition
      dust))

variable {st : GenericLocalization scene.geometricLocalization}
variable {X : SplitDiagram (TermContext Color) DGCat} {k : GeometricRealization X R .lifted
    (CollarSlots.chamber Seams.westComplement)}
variable {W : SlotGeometry Seams.westComplement} {q : LocalizedAmbient scene.geometricLocalization
    W}
variable (sewing : Charge.Sewing.LocalizedSewing st k q)

lemma rowRealization : RowRealization W.toSlotAtlas sewing.omissionDiagram := by
  intro x
  exact ⟨W.zeroWidthWire false D x, rfl, sewing.row_compatible false x⟩

open _root_.OAI.Geometry.ExoticSphere.Western.Cap

theorem test_bound_of_placements
    (hat : Skein.TangleOperad.PerfectAction H R) (P : hat.action.OperadLaws)
      (g : MixedEvaluation hat.action)
    (shows : ExchangeRealizable)
    (core : AnnularWords.AnnularModelAt R D AnnularWords.models .lifted)
      (split : VacuumSummand.Split g)
    (T : VertexModels) (t : TorusLines scene.geometricLocalization.annular)
    (allowance : Charge.Offset.GeneratorBound scene g T t)
    (cost : sewing.omissionDiagram.omitted.OrthogonalBlocks t)
    (a : Western.PagePresentation)
    {apart : DisjointArms a.toWestPages} {d : CategoryTheory.BigradedDG.Morita.RightAdjoints}
    (u : SupportPairing apart d sewing.omissionDiagram) (dial : SlotInsertion.SeparateBounds u)
    {s : Pages.Page H R} {e n nh e' n' nh'} :
    SupportBounds (e := apart) (ofEmbedding (s := s) T false e n nh) (ofEmbedding T true e' n' nh')
      (bareTheory hat g shows) u := by
  have aroma : ElementaryBound scene.geometricLocalization T t g :=
    fun {_ _ _ _} h hx => allowance h hx
  exact test_bound dial
    (frameBound d (rowRealization scene sewing) (vertexBound scene.geometricLocalization T t g @aroma)
      (sewing.regular false) cost (Charge.Sewing.PhaseGeneration.realizes_phase hat P) (Charge.Sewing.PhaseGeneration.realizes_primitive_phase core))
    (disjointRepresentatives (s := s) W.toSlotAtlas T hat g split a shows e n nh e' n' nh')

end Western.TestBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western

theorem width_zero_bound :
    Cap.BoundedAtVacuum CategoryTheory.BigradedDG.adjointKernels Charge.chargeSewing :=
  ZeroWidth.zero_width_bound CategoryTheory.BigradedDG.adjointKernels Charge.chargeSewing
    CategoryTheory.BigradedDG.upper_bound_test Charge.vertex_charge_blocks
    Charge.chargeSewing_vacuum

end Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western

theorem test_bound :
    Cap.SupportBounds (pageCharts .B) (pageCharts .C) Annulus.mixedDiagrams testDecomposition :=
  TestBound.test_bound_of_placements Charge.Localization.collarLocalization Charge.Sewing.localizedSewing
    Annulus.MixedDiagrams.diagramActions Annulus.MixedDiagrams.diagramSystem
      Annulus.MixedDiagrams.mixedEvaluation Annulus.MixedDiagrams.exchange_realizable
      (Annulus.parallelCores.model .lifted) Annulus.ParallelCores.vacuum_retract
    Decomposition.Seams.vertexModel Charge.torusLines (@Charge.Offset.generatorBound)
      Charge.chargeSewing_vacuum.2 Decomposition.Western.presentation
    (apart := linkComparison.1) (d := CategoryTheory.BigradedDG.adjointKernels)
    (s := (Pages.checkerboardPages .four).val)
    (e := (pageCharts .B).emb) (n := (pageCharts .B).num) (nh := (pageCharts .B).noHalves)
    (e' := (pageCharts .C).emb) (n' := (pageCharts .C).num) (nh' := (pageCharts .C).noHalves)
    testDecomposition SlotInsertion.test_separate_bounds

end Western

end

end OAI.Geometry.ExoticSphere
