import OAI.Geometry.ExoticSphere.Annulus.DiagramTransfer
import OAI.Geometry.ExoticSphere.Diagram.CrossingReduction
import OAI.Geometry.ExoticSphere.Disk.LocalSwitches

/-!
Normalize the evaluation of mixed diagrams by writhe and compute the shift at a resolved crossing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

/-- Leaf configurations indexed by sign. -/
def leafIx : LocalCrossings.ResolutionRelation :=
  fun X pos a p b => Leaf X.orientation (fun i => if i = pos then a else b) p

structure WritheNormalization (F : Skein.TangleOperad) extends DotEvaluation F where
  redCorrection : RedCorrectionInvariant
  twistRules : DegreeLaws
  cancellingPair_inhabitedOfFits : Realizability → ExchangeLaw
  crossingRule_inhabitedOfFits : Realizability → LocalCrossings.CrossingReduction leafIx

namespace WritheNormalization
variable {F : Skein.TangleOperad} (T : WritheNormalization F)
include T

lemma inhabitedOfFits : Realizability := realizability_of T.diskRules.toGradedRealization

lemma cancellingPair : ExchangeLaw := T.cancellingPair_inhabitedOfFits T.inhabitedOfFits

lemma crossingRule : LocalCrossings.CrossingReduction leafIx :=
  T.crossingRule_inhabitedOfFits T.inhabitedOfFits

end WritheNormalization
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

namespace WritheNormalization

variable {F : Skein.TangleOperad} (T : WritheNormalization F)
variable {M : Manifold.Collars.CollaredPiece 2} {m n : ColoredLink (Inner M)}
include T

lemma adjust_support {w} (t : CompactFraming (Inner M) w) (s : Skein.TangleCategory.support m.blue = Skein.TangleCategory.support w) :
    ∃ n k, RealizedDegree M m n k ∧ n.blue = w ∧
      ∀ a : Ribbon (Inner M), a.CompatibleFrame m.blue → a.CompatibleFrame w → k = 0 := by
  obtain ⟨u, k, g, r, h⟩ := whole_change M.inside.orientation m.compactFramingBlue t s
  obtain ⟨l, p, rfl⟩ := T.cancellingPair.replace_blue g (m := m) rfl
  obtain ⟨n, e, -, q⟩ := T.twistRules.blue (m := l) r
  exact ⟨n, k, (p.trans q).cast (zero_add _), e, h⟩

lemma adjust_fit {w} (t : CompactFraming (Inner M) w) {a : Ribbon (Inner M)}
    (x : a.CompatibleFrame m.blue) (y : a.CompatibleFrame w) :
    ∃ n, RealizedDegree M m n 0 ∧ n.blue = w :=
  let ⟨n, _, p, e, h⟩ := T.adjust_support t (m := m) (x.supp.trans y.supp.symm)
  ⟨n, p.cast (h a x y), e⟩

lemma motley_for {a : Ribbon (Inner M)} {u w} (x : a.AdmitsFraming u)
    (t : CompactFraming (Inner M) w) (s : Skein.TangleCategory.support w = a.s) :
    ∃ m : ColoredLink (Inner M), m.blue = w ∧ m.charge = u := by
  obtain ⟨b, k, e, r, rfl⟩ := x
  obtain ⟨v, l, rfl, h⟩ :=
    T.redCorrection.exists_disjoint_representative r (finite_singleton (Skein.TangleCategory.support b))
    (by rintro _ rfl; exact k.closedCurve.curveSet)
  let m : ColoredLink (Inner M) := ⟨b, v, k, l, (h _ rfl).symm⟩
  obtain ⟨n, _, p, z, -⟩ := T.adjust_support (m := m) t (e.trans s.symm)
  exact ⟨n, z, p.wt.symm⟩

def writheLaws := Disk.Writhe.writheLaws T.redCorrection

def framedDiagrams : FramedDiagrams where
  writhe := T.writheLaws.writhe
  writhe_empty := T.writheLaws.writhe_empty
  writhe_move := T.writheLaws.writhe_move
  writhe_place := T.writheLaws.writhe_place
  writhe_diagramSystem := T.writheLaws.writhe_pack
  writhe_graph := T.writheLaws.writhe_graph
  draw X _ t := t.draw X.orientation
  orient X a := let ⟨w, t, x⟩ := a.orient X.orientation; ⟨w, t, x.compatibleFrame⟩
  parity X _ _ _ x t s := by
    obtain ⟨m, rfl, e⟩ := T.motley_for (M := X.withoutBoundary) x t s
    exact ⟨_, e.symm⟩
  realize X u := T.redCorrection.allClasses u
  correct X {a} _ x := by
    obtain ⟨w, t, y⟩ := a.orient X.orientation
    obtain ⟨m, rfl, e⟩ := T.motley_for (M := X.withoutBoundary) x t y.compatibleFrame.supp
    exact ⟨m, y.compatibleFrame, e⟩
  regular := DecoratedTangle.compactSupport
  exists_tangle_with_framing := Background.RealizedClosedWeight.exists_tangle_with_framing
  unique_live := Background.RealizedClosedWeight.unique

  live_bare := by
    intro N i c u
    obtain ⟨w, t, rfl⟩ := T.redCorrection.allClasses u (M := Inner N)
    obtain ⟨a, rfl⟩ := c.exists_tangle_with_framing t
    exact ⟨c, a, rfl⟩

lemma normalizedValue_of_twiceFree {a : Ribbon (Inner M)}
    (h : NoTwoTorsion M.inside.X)
    (x : a.CompatibleFrame m.blue) (y : a.CompatibleFrame n.blue) (e : m.charge = n.charge) :
    RealizedDegree M m n 0 := by
  obtain ⟨l, p, b⟩ := T.adjust_fit n.compactFramingBlue x y
  refine p.trans (T.twistRules.equivalent_of_offset T.redCorrection b ?_)
  have eq := p.wt.symm.trans e
  rw [ColoredLink.charge, ColoredLink.charge, b, add_right_inj] at eq
  exact sub_eq_zero.mp (h _ (by linear_combination (norm := abel) eq))

lemma chargeShift_of_move {d} (p : PlacedRelation M m n d) :
    T.toDotEvaluation.ChargeShift M m n d := by
  induction p with
  | post g => exact T.toDotEvaluation.band_shiftByMoves g
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | extend _ H ih => exact ih.wear T.framedDiagrams H

lemma coloredValues_cancel {h} (i : Skein.TangleOperad.Color h M)
    (c : ColoredLink.Cancel M.inside.orientation m n) :
    T.coloredValues i m = T.coloredValues i n := by
  obtain ⟨_, w⟩ := bare_strandExchange c
  exact (T.shiftByMoves i (T.cancellingPair _ w)).eq

end WritheNormalization
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.coloredValues

abbrev Role := Option Bool

def shift : Role → ℤ := (Option.elim · 0 Disk.Matching.sign)

abbrev CrossingTriangle (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (x : Role → S) :=
  S.FormsTriangle (x (some true)) (x none) (x (some false))

def castList {α : Type} (x : α) (y : Bool → α) (r : Role) : α := r.elim x y

namespace WritheNormalization
variable {F : Skein.TangleOperad} (T : WritheNormalization F)
variable {M : Manifold.Collars.CollaredPiece 2}

/-- One through-triangle inside closed site. -/
structure CrossingTriple (M : Manifold.Collars.CollaredPiece 2)
    (scene : Role → Ribbon (Inner M)) where
  diagrams : Role → ColoredLink (Inner M)
  values : Role → ℤ
  depict (r) : (scene r).CompatibleFrame (diagrams r).blue
  realizes (r) : WritheRelation M.inside.orientation (diagrams r) (diagrams none) (2 * values r - LocalEvaluation.shift r)
  triangle (h : PhaseMode) :
    ∃ (i : Skein.TangleOperad.Color h M) (x : Role → F.category i), CrossingTriangle (F.category i) x ∧
      ∀ r, ∃ y ∈ T.coloredValues i (diagrams r),
        Nonempty ((F.category i).ShiftedIso y (x r) (writheShift (values r)))

lemma crossingTriple {scene : Role → Ribbon (Inner M)}
    (g : Leaf M.inside.orientation (scene ∘ some) (scene none)) :
    Nonempty (T.CrossingTriple M scene) := by
  obtain ⟨e, w, t, c, p, fit, l, j, r, s, v⟩ := g
  choose m u f k post mirror using v
  let pay (a : Bool) : ℤ := (if a then 1 else 0) - (if e then 1 else 0)
  refine ⟨⟨castList (.blueLink w t) m, castList 0 pay,
    (fun | none => fit | some a => f a),?_,?_⟩⟩
  · rintro (_|a)
    · exact .refl _
    · rw [show 2 * castList 0 pay (some a) - LocalEvaluation.shift (some a) =
          -Disk.Matching.sign e by
        cases a <;> cases e <;> rfl]
      exact (k a).symm
  intro h
  obtain ⟨i, h⟩ := T.framedDiagrams.live_exists h M (cohomologyClass _ w)
  let B : InhabitedPort := ⟨p, ⟨j.diskTangle⟩⟩
  obtain ⟨g, a⟩ := DotEvaluation.unaryExterior (B := B) t j h
  obtain ⟨x, q, hx⟩ := T.exists_lift_of_unaryExterior t j a h.closed
  obtain ⟨_, b, _⟩ := T.diskRules.single j l r s
  choose y z pays color change using fun r =>
    T.realizesSlot t j a h.closed (post r) (mirror r) (b r).fits (Disk.Matching.shift e r)
  let L := T.slot B i g
  have tri := T.diskRules.tri_zero j l r s (pays true) (pays false)
  have pull :=
    (CategoryTheory.BigradedDG.Morita.BundledCategory.FormsTriangle.map_iff (B.forgetLift F _)
        (T.ff B _)).mp
    (tri.isomorphic (.refl ..) q.symm (.refl ..))
  exact ⟨i, castList (L.obj x) (L.obj ∘ z), pull.map L,
    (fun | none => ⟨_,hx,⟨.refl ..⟩⟩
         | some r => ⟨_,color r,⟨(change r).some.map L⟩⟩)⟩

end WritheNormalization
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.coloredValues

namespace WritheNormalization

variable {F : Skein.TangleOperad} (T : WritheNormalization F)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M}
  {u : Charge M.inside}
variable {a b : Ribbon (Inner M)} {m n : ColoredLink (Inner M)}
variable {k l : ℤ} {x y : F.category i}

def NormalizedByWrithe (i : Skein.TangleOperad.Color h M) (u : Charge M.inside)
    (m : ColoredLink (Inner M)) (k : ℤ) (x : F.category i) :=
  m.charge = u ∧ ∃ v ∈ T.coloredValues i m, ∃ d : ℤ,
    (u = 0 → T.writheLaws.writhe M.inside m + k = 2*d) ∧
    Nonempty ((F.category i).ShiftedIso v x (writheShift d))

def normalizedValues (i : Skein.TangleOperad.Color h M) (u : Charge M.inside)
    (a : Ribbon (Inner M)) :
    Skein.ResolutionCube.GradedFamily (F.category i) :=
  fun k x => ∃ m, a.CompatibleFrame m.blue ∧ T.NormalizedByWrithe i u m k x

lemma roll {j} (p : RealizedDegree M m n j) (s : T.NormalizedByWrithe i u m k x)
    (c : (F.category i).ShiftedIso x y (0, -j)) (e : k = l+j) :
    T.NormalizedByWrithe i u n l y := by
  obtain ⟨w, v, h, d, g, ⟨f⟩⟩ := s
  have z := p.wt.symm.trans w
  obtain ⟨r, t, a⟩ := p
  obtain ⟨v', h', ⟨f'⟩⟩ := (T.chargeShift_of_move a).left h
  refine ⟨z, v', h', d+r, fun i => ?_, ?_⟩
  · rw [t.writhe_eq_add T.writheLaws (z.trans i)]; specialize g i; omega
  · refine ⟨LocalEvaluation.adjust (f'.symm.trans (f.trans c)) ?_⟩
    rw [curlDegree, AnnularWords.writheShift_neg, AnnularWords.writheShift_add]
    abel

lemma swap (s : T.NormalizedByWrithe i u m k x) (p : RealizedDegree M m n 0) :
    T.NormalizedByWrithe i u n k x :=
  T.roll p s (.refl ..) (add_zero _).symm

lemma get (f : NoTwoTorsion M.inside.X)
    (h : x ∈ T.normalizedValues i u a k) (fit : a.CompatibleFrame m.blue) (e : m.charge = u) :
    T.NormalizedByWrithe i u m k x := by
  obtain ⟨_, y, s⟩ := h
  exact T.swap s (T.normalizedValue_of_twiceFree f y fit (s.1.trans e.symm))

lemma move_le (r : a.Isotopic b) :
    T.normalizedValues i u a ≤ T.normalizedValues i u b := by
  rintro k x ⟨m, y, s⟩
  obtain ⟨n, f, e⟩ := Ribbon.Isotopic.coloredLink (X := M.inside) r y
  exact ⟨n, f, T.swap s (.move e)⟩

lemma move (i : Skein.TangleOperad.Color h M) (u : Charge M.inside) (r : a.Isotopic b) :
    T.normalizedValues i u a = T.normalizedValues i u b :=
  le_antisymm (T.move_le r) (T.move_le r.symm)

lemma shift (s : x ∈ T.normalizedValues i u a k)
    (c : (F.category i).ShiftedIso x y (writheShift l)) : y ∈ T.normalizedValues i u a (k+2*l) :=
  let ⟨m, f, e, v, g, t, r, ⟨p⟩⟩ := s
  ⟨m, f, e, v, g, l+t, fun i => by have := r i; omega, by rw [AnnularWords.writheShift_add]; exact ⟨p.trans c⟩⟩

lemma unique (f : NoTwoTorsion M.inside.X)
    (s : x ∈ T.normalizedValues i u a k) (t : y ∈ T.normalizedValues i u a l) :
    ∃ p, IdentityPlacement i.background p ∧ ∃ d : ℤ,
      (u = 0 → k + 2*d = l) ∧
      Nonempty ((F.category i).ShiftedIso (F.one i i p x) y (writheShift d)) := by
  obtain ⟨m, fit, e, _, g, d, r, ⟨c⟩⟩ := s
  obtain ⟨-, _, b, h, t, ⟨w⟩⟩ := T.get f t fit e
  obtain ⟨p, v, ⟨i'⟩⟩ := T.coloredValues_unique i g b
  refine ⟨p, v, h+(-d), fun z => by have := r z; have := t z; omega, ?_⟩
  exact ⟨LocalEvaluation.adjust (((c.map (T.diagramSystem.one i i p)).symm.trans i'.change).trans w)
    (by rw [zero_add,AnnularWords.writheShift_add,AnnularWords.writheShift_neg])⟩

lemma force (s : x ∈ T.normalizedValues i u a k)
    {w} (t : CompactFraming (Inner M) w) (f : a.CompatibleFrame w) :
    ∃ m, m.blue = w ∧ T.NormalizedByWrithe i u m k x :=
  let ⟨_, g, h⟩ := s
  let ⟨m, p, e⟩ := T.adjust_fit t g f
  ⟨m, e, T.swap h p⟩

lemma turn_forward {w v j} (r : Reframed M.inside.orientation w v j)
    (f : a.CompatibleFrame w) (g : b.CompatibleFrame v)
    (c : (F.category i).ShiftedIso x y (0, -j))
    (s : x ∈ T.normalizedValues i u a k) (e : k = l+j) :
    y ∈ T.normalizedValues i u b l := by
  obtain ⟨m, rfl, t⟩ := T.force s r.before f
  obtain ⟨n, rfl, -, p⟩ := T.twistRules.blue r
  exact ⟨n, g, T.roll p t c e⟩

lemma turn {w v j} (r : Reframed M.inside.orientation w v j)
    (f : a.CompatibleFrame w) (g : b.CompatibleFrame v) :
    Curl (F.category i) (T.normalizedValues i u a) (T.normalizedValues i u b) j :=
  fun c => ⟨fun s => T.turn_forward r f g c s rfl,
    fun s => T.turn_forward r.symm g f c.symm s (by omega)⟩

lemma curl (i : Skein.TangleOperad.Color h M) (u : Charge M.inside) {j}
    (t : Ribbon.Twist M.inside.orientation a b j) :
    Curl (F.category i) (T.normalizedValues i u a) (T.normalizedValues i u b) j :=
  let ⟨_, _, f, g, r⟩ := t.frame_pair
  T.turn r f g

lemma reframe (i : Skein.TangleOperad.Color h M) (u : Charge M.inside) (e : a.s = b.s) :
    ∃ j, Curl (F.category i) (T.normalizedValues i u a) (T.normalizedValues i u b) j :=
  let ⟨_, _, _, f, g, r⟩ := Ribbon.frame_pair M.inside.orientation e
  ⟨_, T.turn r f g⟩

lemma framingCovariant : LocalCrossings.EvaluationInvariance M.inside (T.normalizedValues i u) :=
  ⟨⟨F.shift i⟩, T.move i u, T.shift, T.curl i u⟩

variable {J : Type} [Fintype J]

lemma many_fit {a : J → Ribbon (Inner M)} {w : J → Frame (Inner M)}
    (f : ∀ j, (a j).CompatibleFrame (w j)) (d : Ribbon.PairwiseDisjoint a) :
    (Ribbon.many a d).CompatibleFrame (∑ j, w j) := by
  classical
  have at_one {x j} (i : x ∈ (a j).s) : (∑ k, w k) x = w j x := by
    rw [Finset.sum_apply]
    apply Fintype.sum_eq_single j
    intro k n
    exact zero_of_off (by rw [(f k).supp]; exact Set.disjoint_right.mp (d n) i)
  have p : ∀ x ∈ (Ribbon.many a d).s,
      0 < (∑ k, w k) x ((Ribbon.many a d).v x) 0 := by
    intro x m
    obtain ⟨j, i⟩ := mem_iUnion.mp m
    rw [at_one i, Ribbon.many_v d i]; exact (f j).good x i
  refine ⟨Subset.antisymm ?_ ?_, p⟩
  · intro x m
    by_contra h
    apply m; rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun j _ =>
      zero_of_off (by rw [(f j).supp]; exact fun i => h (mem_iUnion.mpr ⟨_,i⟩)))
  · intro x i z
    specialize p x i
    rw [z] at p; exact lt_irrefl (0 : ℝ) p

lemma place {L : J → Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, Skein.TangleOperad.Color h (L j)) (r : Skein.TangleOperad.Color h M)
      (p : Insertion (fun j => (i j).background) r.background)
    (g : p.SupportedOnImages) (cl : r.background.Closed)
    {a : ∀ j, Ribbon (Inner (L j))} {u : ∀ j, Charge (L j).inside}
    {k : J → ℤ} {x}
    (s : ∀ j, x j ∈ T.normalizedValues (i j) (u j) (a j) (k j)) :
    ∃ l, ((∀ j, u j = 0) → l = ∑ j, k j) ∧
      F.insertion i r p x ∈ T.normalizedValues r (p.wt u) (p.fiber a) l := by
  choose m f s using s
  have e := funext (fun j => (s j).1); subst u
  choose y h d g' c using fun j => (s j).2
  refine ⟨2*(∑ j, d j) - T.writheLaws.writhe M.inside
      (ColoredLink.pack p.placements p.disjoint_ranges m), ?_,
    ColoredLink.pack p.placements p.disjoint_ranges m, ?_, ColoredLink.charge_pack ..,
    _,T.coloredValues_place i r p g cl h, ∑ j,d j, fun _ => by omega,?_⟩
  · intro z
    rw [T.writheLaws.writhe_pack _ _ _ z, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _; rw [← g' j (z j)]; abel
  · rw [ColoredLink.pack, ColoredLink.many_blue]
    exact many_fit (fun j => (f j).place _) (p.sep a)
  · have hc (j) : (unmarked (y j)).ShiftedIsomorphic (unmarked (x j)) (writheShift (d j)) :=
      ⟨(c j).some, fun v => v.elim⟩

    refine ⟨LocalEvaluation.adjust ((T.diagramSystem.onMorphisms i r p).shiftedIsomorphic
          hc).shiftedIso ?_⟩
    rw [finsum_eq_sum_of_fintype]
    exact (map_sum (⟨⟨writheShift, rfl⟩, AnnularWords.writheShift_add⟩ : ℤ →+ Degree) d Finset.univ).symm

end WritheNormalization
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

def AllowsRedCorrection {X Y : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding X Y) (v : Frame Y.toOpenManifold) :
    Prop :=
  ∀ d, ∃ H : DisjointPlacement X Y, H.f = f ∧ H.complement.blue = v ∧
    cohomologyClass _ H.complement.red = d

lemma allowsRedCorrection_margin {X Y : Manifold.Collars.OrientedManifold 3}
    {f : Manifold.Collars.OrientedEmbedding X Y}
    (p : LocalCrossings.AvoidsPrescribedSet f) : AllowsRedCorrection f 0 := by
  intro d
  obtain ⟨w, t, e, g⟩ := p d
  exact ⟨⟨f, .redLink w t, by rw [ColoredLink.redLink_s]; exact g.symm⟩, rfl, rfl, e⟩

lemma redCharge_add {X Y : Manifold.Collars.OrientedManifold 3} (H : DisjointPlacement X Y)
    (m : ColoredLink X.toOpenManifold) :
    cohomologyClass _ (H.extend m).red =
      cohomologyClass _ (pushFrame H.f m.red) + cohomologyClass _ H.complement.red :=
  (m.place H.f).compactFramingRed.cohomologyClass_add H.complement.compactFramingRed
    (ColoredLink.sep_red (H.sep m))

attribute [local irreducible] DotEvaluation.coloredValues

namespace WritheNormalization

variable {F : Skein.TangleOperad} (T : WritheNormalization F)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M}
  {u : Charge M.inside}
variable {a b : Ribbon (Inner M)} {m n : ColoredLink (Inner M)}
variable {k l : ℤ} {x y : F.category i}

variable {N : Manifold.Collars.CollaredPiece 2} {f : Manifold.Collars.OrientedEmbedding N.inside
    M.inside} {v : Frame (Inner M)}

lemma exists_placement_realizing (r : AllowsRedCorrection f v) (s : x ∈ T.normalizedValues i u a k)
    (l : ColoredLink (Inner N)) (g : a.CompatibleFrame (pushFrame f l.blue + v)) :
    ∃ H : DisjointPlacement N.inside M.inside, H.f = f ∧ H.complement.blue = v ∧
      T.NormalizedByWrithe i u (H.extend l) k x := by
  obtain ⟨G, rfl, rfl, -⟩ := r 0
  obtain ⟨m, e, z⟩ := T.force s (G.extend l).compactFramingBlue g
  obtain ⟨H, q, p, h⟩ := r (cohomologyClass _ m.red - cohomologyClass _ (pushFrame G.f l.red))
  refine ⟨H, q, p, T.swap z (T.twistRules.equivalent_of_offset T.redCorrection ?_ ?_)⟩
  · rw [e]
    change _ = pushFrame H.f l.blue + H.complement.blue
    rw [p, q]; rfl
  · rw [redCharge_add, h, q]; abel

lemma realizesSimultaneously {J : Type} (r : AllowsRedCorrection f v)
    (m : J → ColoredLink (Inner N)) (t : J → Ribbon (Inner M))
    (fit : ∀ b, (t b).CompatibleFrame (pushFrame f (m b).blue + v))
    (offsetBy shiftBy : J → ℤ)
    (anchor : J)
    (hWrithe : ∀ b, WritheRelation N.inside.orientation (m b) (m anchor) (2*shiftBy b - offsetBy b))
    {j : Skein.TangleOperad.Color h N} {z : J → F.category j}
    (act : ∀ b, ∃ w ∈ T.coloredValues j (m b),
      Nonempty ((F.category j).ShiftedIso w (z b) (writheShift (shiftBy b))))
    (e : J) (s : x ∈ T.normalizedValues i u (t e) (k+offsetBy e)) :
    ∃ (B : F.category j ⥤ₕ F.category i) (d : Degree) (y : J → F.category i),
      y e = x ∧
      ∀ b, y b ∈ T.normalizedValues i u (t b) (k+offsetBy b) ∧
        Nonempty ((F.category i).ShiftedIso (B.obj (z b)) (y b) d) := by
  obtain ⟨H, rfl, rfl, p, w, g, d, c, ⟨l⟩⟩ := T.exists_placement_realizing r s _ (fit e)
  obtain ⟨_, a, ⟨l'⟩⟩ := act e
  obtain ⟨B, q, h⟩ := T.match_colors T.framedDiagrams H a g
  let D := d - shiftBy e
  have go : (F.category i).ShiftedIso (B.obj (z e)) x (writheShift D) :=
    LocalEvaluation.adjust (((l'.map B).symm.trans h.some.change).trans l) (by
      rw [zero_add]; unfold D; rw [sub_eq_add_neg, AnnularWords.writheShift_add, AnnularWords.writheShift_neg])

  have target b : ∃ v, Nonempty ((F.category i).ShiftedIso (B.obj (z b)) v (writheShift D)) ∧
      (b = e → v = x) := by
    by_cases n : b = e
    · subst b; exact ⟨x, ⟨go⟩, fun _ => rfl⟩
    · exact ⟨_, ⟨(F.shift i).iso _ _⟩, fun m => (n m).elim⟩
  choose y change t using target
  refine ⟨B, _, y, t e rfl, fun b => ⟨?_, change b⟩⟩
  obtain ⟨_, a, ⟨l'⟩⟩ := act b
  have hPlaced := H.writheRelation ((hWrithe b).trans (hWrithe e).symm)
  have wt := hPlaced.wt.trans p
  exact ⟨H.extend (m b), fit b, wt, _, q a, D + shiftBy b,
    fun i => by rw [hPlaced.writhe_eq_add T.writheLaws (wt.trans i)]; specialize c i; omega,
    by rw [AnnularWords.writheShift_add]; exact ⟨(l'.map B).trans (change b).some⟩⟩

end WritheNormalization
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] WritheNormalization.normalizedValues

open Skein.ResolutionCube

lemma cross_crossingTriple {S : CategoryTheory.BigradedDG.Morita.BundledCategory}
    (A : Role → GradedFamily S)
    (t : ∀ (k : ℤ) (e : Role) (x : S), x ∈ A e (k+LocalEvaluation.shift e) →
      ∃ y : Role → S, y e = x ∧ (∀ b, y b ∈ A b (k+LocalEvaluation.shift b)) ∧ LocalEvaluation.CrossingTriangle S y) :
    Skein.ResolutionCube.CrossingTriangle (A (some true)) (A none) (A (some false)) := by
  intro k
  have z : k + LocalEvaluation.shift none = k := add_zero k
  constructor
  · intro x h
    obtain ⟨y, rfl, a, b⟩ := t k (some true) x h
    exact ⟨_, _, z ▸ a none, a (some false), b⟩
  · intro x h
    obtain ⟨y, rfl, a, b⟩ := t k none x (by rwa [z])
    exact ⟨_, _, a (some true), a (some false), b⟩
  · intro x h
    obtain ⟨y, rfl, a, b⟩ := t k (some false) x h
    exact ⟨_, _, a (some true), z ▸ a none, b⟩

namespace WritheNormalization

variable {F : Skein.TangleOperad} (T : WritheNormalization F)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M)
  (u : Charge M.inside)

lemma representsCrossing {N : Manifold.Collars.CollaredPiece 2}
    (f : Manifold.Collars.OrientedEmbedding N.inside M.inside)
    (r : LocalCrossings.AvoidsPrescribedSet f)
    (t : Role → Ribbon (Inner N))
    (g : Leaf N.inside.orientation (t ∘ some) (t none)) :
    let A := fun b => T.normalizedValues i u ((t b).place f)
    Skein.ResolutionCube.CrossingTriangle (A (some true)) (A none) (A (some false)) := by
  obtain ⟨l⟩ := T.crossingTriple g
  obtain ⟨j, z, a, p⟩ := l.triangle h
  intro A
  apply cross_crossingTriple A
  intro k e x s
  obtain ⟨B, d, y, eq, v⟩ :=
    T.realizesSimultaneously (allowsRedCorrection_margin r) l.diagrams (fun b => (t b).place f)
    (fun b => by rw [add_zero]; exact (l.depict b).place f)
    LocalEvaluation.shift l.values none l.realizes p e s
  exact ⟨y, eq, fun b => (v b).1,
    ((show (F.category j).FormsTriangle _ _ _ from a).map B).shift
      (v (some true)).2.some (v none).2.some (v (some false)).2.some⟩

lemma normalizedByWrithe :
    LocalCrossings.PreservesResolutions leafIx M.inside (T.normalizedValues i u) := by
  intro X f r pos a p b g
  have k := T.representsCrossing i u (N := X.withoutBoundary) f r
    (castList p (fun v => if v = pos then a else b)) g
  cases pos <;> exact k

lemma cross {t} (c : Cut M.inside.orientation t) :
    Skein.ResolutionCube.CrossingTriangle (T.normalizedValues i u (t 0))
      (T.normalizedValues i u (t 1)) (T.normalizedValues i u (t 2)) :=
  T.crossingRule.all T.framingCovariant (T.normalizedByWrithe i u) c

end WritheNormalization
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere
