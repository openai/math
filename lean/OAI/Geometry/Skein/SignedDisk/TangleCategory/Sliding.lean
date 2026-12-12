import OAI.Geometry.Skein.SignedDisk.Motion.Overpass
import OAI.Geometry.Skein.SignedDisk.TangleCategory.EmptyFactor

/-!
Sliding a closed tangle past a boundary point intertwines the two tangle projections.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Lee.Diagram (OrientedBoundary)

open ResolutionCube MovieMap OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D L R : OrientedBoundary}

open _root_.OAI.Geometry.Skein.SignedDisk.Motion

attribute [local irreducible] Tangle.place

private lemma slide_square (S : Motion.ClosedSlide) {u : Loop} {v : Tangle A B}
    (b : PlanarRescaling) (h : Overpass u (v.place b)) :
    Commutes (sideIso h.low) (sideIso h.high)
      (S.slideIso _ _) (h.family.familyTransport .special (-1) 1) := by
  have e :=
    (S.turn (identityIso (reducedComplex u)) (BaseChange.place .special v b)).trans
      (S.slide_square h)
  unfold Overpass.enter Overpass.leave at e
  rw [← assoc, ← sideIsos_trans, refl_trans, trans_refl,
    ← assoc, ← sideIsos_trans, trans_refl, refl_trans] at e
  exact e

attribute [local semireducible] Tangle.place

lemma slide_realizesTransport (S : Motion.ClosedSlide) {u : Loop} {v v₀ v₁ : Tangle A B}
    (b : PlanarRescaling) (h : Overpass u (v.place b))
    (l : Juxtaposed (u.place (h.path (-1))) (v.place b) v₀)
    (r : Juxtaposed (v.place b) (u.place (h.path 1)) v₁)
    {z : ℝ → Tangle A B} (e : ∀ t, (z t).field = (h.atTime t).field)
    {f : TransportIso .special v₀ v₁}
    (k : RealizesTransport z f) :
    Commutes (sideIso l) (sideIso r) (S.slideIso _ _) f := by
  cases l.unique h.low
  cases r.unique h.high
  cases show z = h.atTime from funext fun t => Tangle.ext (e t)
  rw [RealizesTransport.rate h.family k]
  exact slide_square S b h

lemma NaturalAlong.overpass (S : Motion.ClosedSlide) (s : Motion.AxialExchange)
    {d p q : Boundary} (ed : d = Boundary.empty)
    (e : A = p.boundary) (f : B = q.boundary)
    {x x' : BasedTangle d d} {y y' : BasedTangle p q}
    {z z' : PathTime → Tangle A B}
    (h : ∀ t, (z t).field = (x.place (s.movingDisk t.pos)).field + (y.place s.fixedDisk).field)
    (h' : ∀ t, (z' t).field = (x'.place (s.movingDisk t.pos)).field + (y'.place s.fixedDisk).field)
    {l : Juxtaposed (x.place (s.movingDisk (-1))).toTangle (y.place s.fixedDisk).toTangle (z .lo)}
    {l' : Juxtaposed (x'.place (s.movingDisk (-1))).toTangle (y'.place s.fixedDisk).toTangle
        (z' .lo)}
    {r : Juxtaposed (y.place s.fixedDisk).toTangle (x.place (s.movingDisk 1)).toTangle (z .hi)}
    {r' : Juxtaposed (y'.place s.fixedDisk).toTangle (x'.place (s.movingDisk 1)).toTangle (z' .hi)}
    (a : Motion.CubeHom x.toTangle x'.toTangle) (b : Motion.CubeHom y.toTangle y'.toTangle)
    (even : HomogeneousInDegreeZero a ∨ HomogeneousInDegreeZero b) {c g}
    (bot : JoinSquare l l' a b c)
    (top : JoinSquare r r' b a g) :
    NaturalAlong z z' c g := by
  subst d A B
  intro u v k k'
  exact transfer
    (slide_realizesTransport S _ (s.overpass x y) l r (fun t => by
      rw [Function.comp_apply, h, parametrize_pos]
      rfl) k)
    (slide_realizesTransport S _ (s.overpass x' y') l' r' (fun t => by
      rw [Function.comp_apply, h', parametrize_pos]
      rfl) k')
    (S.natural a b even) bot top

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Motion

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

variable {p q r s i j : OrderedConfig}

private lemma swapUnion {I : Type} (f g : Bool → Set I)
    (a : g false = f true) (b : g true = f false) :
    (⋃ t, g t)ᶜ ⊆ (⋃ t, f t)ᶜ :=
  compl_subset_compl.mpr (iUnion_subset fun
    | true => by rw [← a]; exact subset_iUnion g false
    | false => by rw [← b]; exact subset_iUnion g true)

def swapOp (F : LineOp p q r s i j) : LineOp r s p q i j where
  placements := PhasedTangle.both (F.placements true) (F.placements false)
  disjoint_ranges := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact F.disjoint_ranges h.symm
    · exact F.disjoint_ranges h.symm
    · exact (h rfl).elim
  insertRaw x := F.insertRaw (PhasedTangle.both (x true) (x false))
  pull_insertRaw x
    | true => F.pull_insertRaw _ false
    | false => F.pull_insertRaw _ true
  insertRaw_eq_off x y := (F.insertRaw_eq_off ..).mono (swapUnion _ _ rfl rfl)
  gauges := PhasedTangle.both (F.gauges true) (F.gauges false)
  gaugeOn
    | true => F.gaugeOn false
    | false => F.gaugeOn true
  insert x := F.insert (PhasedTangle.both (x true) (x false))
  underlying_insert x := by
    refine (F.underlying_insert _).trans (congrArg F.insertRaw ?_)
    funext i; cases i <;> rfl
  pull_insert x
    | true => F.pull_insert _ false
    | false => F.pull_insert _ true
  insert_eq_off x y := (F.insert_eq_off ..).mono (swapUnion _ _ rfl rfl)

lemma send_swapOp (A : CylinderAlgebra .bare) (F : LineOp p q r s i j)
    {x y : boundaryTangles p q} {u v : boundaryTangles r s}
    (a : A.Hom x y) (b : A.Hom u v)
    (even : (∃ k : ℤ, CategoryTheory.BigradedDG.Morita.Homogeneous (0, k) a) ∨
        (∃ k : ℤ, CategoryTheory.BigradedDG.Morita.Homogeneous (0, k) b)) :
    A.send₂ (swapOp F) b a = A.send₂ F a b :=
  A.swap_slot F a b even

end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

open Motion

variable {p q i j : OrderedConfig} (s : AxialExchange)

structure UpperPlacement (s : AxialExchange) (t : PathTime) (p q i j : OrderedConfig) where
  op : LineOp .nil .nil p q i j
  low : (op.placements false).f = PlaneEquiv.slot (s.movingDisk t.pos)
  boundedIsotopy : (op.placements true).f = PlaneEquiv.slot s.fixedDisk
  onTangles : TanglePresentation .nil .nil → TanglePresentation p q → TanglePresentation i j
  head (x y) : (onTangles x y).unframed = applyBinary op x.unframed y.unframed
  view (x y) : (onTangles x y).basedTangle.field =
    (x.basedTangle.place (s.movingDisk t.pos)).field + (y.basedTangle.place s.fixedDisk).field

lemma slots_apart (u : ℝ) :
    Disjoint (range (PlaneEquiv.slot (s.movingDisk u))) (range (PlaneEquiv.slot s.fixedDisk)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  have a := s.above u _ (plateCoords_inDisk x.1) _ (plateCoords_inDisk y.1)
  rw [← PlaneEquiv.plateCoords_place, ← PlaneEquiv.plateCoords_place] at a
  exact (ne_of_lt a) (congrArg (fun z => (plateCoords z.1).2) h)

def openSlot (T : TangleCategory.TangleOperations) (a : DiskPlacement) :=
  (T.over (PlaneEquiv.place a) OrderedConfig.nil.config OrderedConfig.nil.config).s

lemma open_slot (T : TangleCategory.TangleOperations) (a : DiskPlacement) :
    (openSlot T a).f = PlaneEquiv.slot a :=
  (T.over_eq ..).1

section

variable (t : PathTime) (l : p.orderedDiagram.place s.fixedDisk = i.orderedDiagram)
  (r : q.orderedDiagram.place s.fixedDisk = j.orderedDiagram)

def aboveWay (x : DiskTangle .nil .nil) (y : DiskTangle p q) : DiskTangle i j :=
  tangleEquiv.symm <|
    (s.tanglePath ((tangleEquiv x).retype orderedDiagram_nil orderedDiagram_nil) (tangleEquiv y) t.pos).retype l r

lemma aboveWay_sheet (x : DiskTangle .nil .nil) (y : DiskTangle p q) :
    (tangleEquiv (aboveWay s t l r x y)).field =
      ((tangleEquiv x).place (s.movingDisk t.pos)).field +
        ((tangleEquiv y).place s.fixedDisk).field := by
  rw [aboveWay, tangleEquiv.apply_symm_apply]
  rfl

lemma above_pushforwardFrame (x : DiskTangle .nil .nil) (y : DiskTangle p q) :
    PushforwardPair (PlaneEquiv.slot (s.movingDisk t.pos)) (PlaneEquiv.slot s.fixedDisk)
      x.w y.w (aboveWay s t l r x y).w := by
  rw [← strand_crop (aboveWay ..), aboveWay_sheet, CoordinateChart.crop_add]
  exact (pushforwardFrame_way x _).add (pushforwardFrame_way y _) (slots_apart s t.pos)

variable (T : TangleCategory.TangleOperations)

def aboveOp : LineOp .nil .nil p q i j := by
  let a := openSlot T (s.movingDisk t.pos)
  let b := openSlot T s.fixedDisk
  have P (x : DiskTangle .nil .nil) (y : DiskTangle p q) :
      PushforwardPair a.f b.f x.w y.w (aboveWay s t l r x y).w := by
    dsimp only [a, b]
    rw [open_slot, open_slot]
    exact above_pushforwardFrame ..
  have d : Disjoint (range a.f) (range b.f) := by
    dsimp only [a, b]; rw [open_slot, open_slot]; exact slots_apart ..
  refine unphasedInsertion (PhasedTangle.both a b) ?_
    (fun x => aboveWay s t l r (x false) (x true)) ?_ ?_
  · rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact d
    · exact d.symm
    · exact (h rfl).elim
  · rintro x (_|_)
    · exact (P ..).pullback_left
    · exact (P ..).pullback_right
  · intro x y z h
    have hz : z ∉ range a.f ∪ range b.f :=
      compl_subset_compl.mpr (union_subset (subset_iUnion _ false) (subset_iUnion _ true)) h
    exact (plant_off (P ..).supported hz).trans (plant_off (P ..).supported hz).symm

def interior : UpperPlacement s t p q i j where
  op := aboveOp s t l r T
  low := open_slot ..
  boundedIsotopy := open_slot ..
  onTangles x y :=
    { way := aboveWay s t l r x.way y.way
      unframed := applyBinary (aboveOp s t l r T) x.unframed y.unframed
      unframed_eq := congrArg₂ (aboveWay s t l r) x.unframed_eq y.unframed_eq
      basedTangle := tangleEquiv (aboveWay s t l r x.way y.way)
      based_eq := rfl }
  head _ _ := rfl
  view x y := by rw [← x.based_eq,← y.based_eq]; exact aboveWay_sheet ..

end

structure Overpass (p q i j : OrderedConfig) where
  overpass : AxialExchange
  left : p.orderedDiagram.place overpass.fixedDisk = i.orderedDiagram
  right : q.orderedDiagram.place overpass.fixedDisk = j.orderedDiagram

namespace Overpass

variable (P : TangleCategory.Motion.Overpass p q i j)

lemma exists_some (p q : OrderedConfig) :
    ∃ i j, Nonempty (TangleCategory.Motion.Overpass p q i j) := by
  let s := AxialExchange.standard
  obtain ⟨i, l⟩ := orderedDiagram_surjective (p.orderedDiagram.place s.fixedDisk)
  obtain ⟨j, r⟩ := orderedDiagram_surjective (q.orderedDiagram.place s.fixedDisk)
  exact ⟨i, j, ⟨⟨s, l.symm, r.symm⟩⟩⟩

private lemma west (p : MovieMap.Boundary) :
    OrderedConfig.nil.orderedDiagram.join p s.start = p.place s.fixedDisk := by
  rw [orderedDiagram_nil]
  exact BasedTangle.identityMapL (p.strand.empty_join s.start)

private lemma east (p : MovieMap.Boundary) :
    p.join OrderedConfig.nil.orderedDiagram s.finish = p.place s.fixedDisk := by
  rw [orderedDiagram_nil]
  exact BasedTangle.identityMapL (p.strand.join_empty s.finish)

variable {T : TangleCategory.TangleOperations} (J : Juxtaposition T)

def first : SidePlacement J .nil .nil p q i j :=
  .sized J P.overpass.start ((Overpass.west _ _).trans P.left) ((Overpass.west _ _).trans P.right)

def last : SidePlacement J p q .nil .nil i j :=
  .sized J P.overpass.finish ((Overpass.east _ _).trans P.left) ((Overpass.east _ _).trans P.right)

def upperPlacement : (t : PathTime) → UpperPlacement P.overpass t p q i j
  | .lo =>
    { op := (P.first J).op
      low := (P.first J).slots.1
      boundedIsotopy := (P.first J).slots.2
      onTangles := (P.first J).join
      head := fun _ _ => rfl
      view := fun x y => (P.first J).based_join x y }
  | .hi =>
    { op := swapOp (P.last J).op
      low := (P.last J).slots.2
      boundedIsotopy := (P.last J).slots.1
      onTangles := fun x y => (P.last J).join y x
      head := fun _ _ => rfl
      view := fun x y => ((P.last J).based_join y x).trans (add_comm _ _) }
  | .along _ => interior _ _ P.left P.right T

abbrev op (t) := (P.upperPlacement J t).op

def lift (x : TanglePresentation .nil .nil) (y : TanglePresentation p q) (t : PathTime) :
    TanglePresentation i j :=
  let r := P.upperPlacement J t
  { r.onTangles x y with
    unframed := applyBinary (P.op J t) x.unframed y.unframed
    unframed_eq := by change (applyBinary r.op _ _).tangle = _; rw [← r.head]; exact (r.onTangles x y).unframed_eq }

lemma view (x : TanglePresentation .nil .nil) (y : TanglePresentation p q) (t : PathTime) :
    (P.lift J x y t).basedTangle.field =
      (x.basedTangle.place (P.overpass.movingDisk t.pos)).field +
        (y.basedTangle.place P.overpass.fixedDisk).field :=
  (P.upperPlacement J t).view x y

lemma isSmoothFamily (x : TanglePresentation .nil .nil) (y : TanglePresentation p q) :
    IsSmoothFamily (P.lift J x y) := by
  unfold IsSmoothFamily BasedTangle.curve
  have e t : (P.lift J x y (parametrize t)).basedTangle.field =
      (x.basedTangle.place (P.overpass.movingDisk t)).field + (y.basedTangle.place P.overpass.fixedDisk).field := by
    rw [P.view, parametrize_pos]
  simp only [e]
  exact P.overpass.family (x.basedTangle.retype orderedDiagram_nil orderedDiagram_nil) y.basedTangle

lemma wide_op (x : TanglePresentation .nil .nil) (y : TanglePresentation p q) :
    InsertionFamilyOn R unitIntervalSet (fun t => P.op J (timeAt t)) := by
  have a : IsDiskFamily (fun t => P.overpass.movingDisk t.pos) := by
    unfold IsDiskFamily; simp only [Function.comp_def, parametrize_pos]; exact P.overpass.plot
  exact sideOp_wide (P.op J)
    (of_planeEquiv a (fun t => (P.upperPlacement J t).low))
    (of_planeEquiv (a := fun _ => P.overpass.fixedDisk) (PlanarRescaling.plot_const P.overpass.fixedDisk.toPlanarRescaling) (fun t => (P.upperPlacement J t).boundedIsotopy))
    (x := fun _ => x.unframed) (y := fun _ => y.unframed)
    (.const _) (.const _) (P.isSmoothFamily J x y).wide

end Overpass
end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

open Motion

variable [HasMovieOperations] (E : DiskModel)

lemma transportAlong_fixed {p q : OrderedConfig}
    (x y : PathTime → TanglePresentation p q)
    (a : E.Hom (x .lo) (y .lo)) (b : E.Hom (x .hi) (y .hi))
    (u : TransportSquare E.ordinary (fun t => (x t).unframed) (fun t => (y t).unframed)
        (E.ordinaryMap a) (E.ordinaryMap b))
    (v : NaturalAlong (fun t => (x t).basedTangle.toTangle) (fun t => (y t).basedTangle.toTangle)
      (E.reducedMap a) (E.reducedMap b)) :
    TransportAlong E x y a b where
  rings := u
  natural_withFixedEnds {A B} l r := by
    have e := l .lo
    have f := r .lo
    subst A B
    exact @v

variable [E.RespectsLayouts] {p q i j : OrderedConfig}

lemma transportAlong_overpass (S : ClosedSlide) (P : TangleCategory.Motion.Overpass p q i j)
    {x x' : TanglePresentation .nil .nil} {y y' : TanglePresentation p q}
    (a : E.Hom x x') (b : E.Hom y y') (even : E.categories.HomogeneousAtZero a ∨
        E.categories.HomogeneousAtZero b) :
    TransportAlong E (P.lift E.cubes.juxtaposition x y) (P.lift E.cubes.juxtaposition x' y')
      (E.sideMaps (P.first E.cubes.juxtaposition) a b) (E.sideMaps (P.last E.cubes.juxtaposition) b a) := by
  let u := P.first E.cubes.juxtaposition
  let v := P.last E.cubes.juxtaposition
  apply transportAlong_fixed

  · have e := send_swapOp E.ordinary v.op (E.ordinaryMap b) (E.ordinaryMap a)
      (even.symm.imp (E.ordinaryMap_homogeneous (a := b)) (E.ordinaryMap_homogeneous (a := a)))
    rw [E.c_sideMaps u a b, E.c_sideMaps v b a, ← e]
    exact TransportSquare.pair (P.op E.cubes.juxtaposition) (P.wide_op E.cubes.juxtaposition x y)
      (x := fun _ => x.unframed) (y := fun _ => x'.unframed)
      (u := fun _ => y.unframed) (v := fun _ => y'.unframed)
      (.const _) (.const _) (.const _) (.const _)
      (.const E.ordinary (E.ordinaryMap a)) (.const E.ordinary (E.ordinaryMap b))
  · exact NaturalAlong.overpass S P.overpass orderedDiagram_nil
      (p := p.orderedDiagram) (q := q.orderedDiagram)
      (x := x.basedTangle) (x' := x'.basedTangle) (y := y.basedTangle) (y' := y'.basedTangle)
      (z := fun t => (P.lift E.cubes.juxtaposition x y t).basedTangle.toTangle)
      (z' := fun t => (P.lift E.cubes.juxtaposition x' y' t).basedTangle.toTangle)
      (without_expected_type congrArg Boundary.boundary P.left.symm)
      (without_expected_type congrArg Boundary.boundary P.right.symm)
      (P.view E.cubes.juxtaposition x y) (P.view E.cubes.juxtaposition x' y')
      (l := u.split x y) (l' := u.split x' y') (r := v.split y x) (r' := v.split y' x')
      (E.reducedMap a) (E.reducedMap b) (even.imp (E.reducedMap_homogeneous (a := a)) (E.reducedMap_homogeneous (a := b)))
      (DiskModel.RespectsLayouts.y_square u a b) (DiskModel.RespectsLayouts.y_square v b a)

end Motion

namespace DiskModel

open Motion

attribute [local instance] laws

variable [HasMovieOperations] (E : DiskModel) [E.RespectsLayouts] [E.HasTraces]

lemma slide (S : Motion.ClosedSlide)
    {I : Type} {p q : OrderedConfig} (z : E.categories.MorphismFamily I .nil .nil)
      (a : E.categories.MorphismFamily I p q)
    (easy : E.categories.DegreeZeroFamily z ∨ E.categories.DegreeZeroFamily a) :
    ∃ e e', E.connectors.Compare (E.categories.sideFamily e z a)
      (E.categories.sideFamily e' a z) := by
  obtain ⟨_, _, ⟨P⟩⟩ := Overpass.exists_some p q
  let u := P.first E.cubes.juxtaposition
  let v := P.last E.cubes.juxtaposition
  refine ⟨_, _, (E.connectors.left u z a _).mp ((E.connectors.right v a z _).mp ?_)⟩
  exact PairedCategories.EquivalentFamilies.compare E.connectors <|
    match_of E (P.isSmoothFamily E.cubes.juxtaposition z.sourceModel a.sourceModel) (P.isSmoothFamily E.cubes.juxtaposition z.targetModel a.targetModel)
      (fun i => E.sideMaps u (z.arrow i) (a.arrow i))
      (fun i => E.sideMaps v (a.arrow i) (z.arrow i))
      (fun i => transportAlong_overpass E S P (z.arrow i) (a.arrow i)
        (easy.imp (fun h => h i) (fun h => h i)))

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.DiskModel

noncomputable section

open CylinderMovie CylinderReparam

variable [HasMovieOperations] [IntervalOperations] (E : DiskModel) [E.HasTraces] [E.RespectsLayouts]
attribute [local instance] laws

def layoutModel (S : Motion.ClosedSlide) : E.categories.LayoutModel E.stackCoherence where
  connectors := E.connectors
  ad_unit := E.ad_unit
  ad_x := E.ad_x
  ad_y e := E.ad_y e
  grid e := E.grid e
  y_movieEquiv e f := E.y_movieEquiv e f
  y_left a := ⟨_, E.y_left E.connectors.any a⟩
  y_right a := ⟨_, E.y_right E.connectors.any a⟩
  y_assoc := E.y_assoc E.connectors
  slide := E.slide S

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.DiskModel
