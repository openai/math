import OAI.Geometry.Skein.SignedDisk.TangleCategory.Comparison

/-!
Repositioning tangles gives natural unit and associativity maps in both categories.
-/

/-! Associator and unitors in both readings, and coherence. -/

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
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

namespace DiskModel

variable (E : DiskModel) {x y z : TanglePresentation p q}
attribute [local instance] laws
variable [E.HasTraces] [E.RespectsLayouts] [IntervalOperations]

def leftUnitPath (x : TanglePresentation p q) :
    E.Pairing (E.stack (E.unitTangle p) x) x :=
  E.pathIso _ _ (unitorL x.unframed)

def rightUnitPath (x : TanglePresentation p q) :
    E.Pairing (E.stack x (E.unitTangle q)) x :=
  E.pathIso _ _ (unitorR x.unframed)

abbrev rightAssociated (x : TanglePresentation p q) (u : TanglePresentation q r)
    (v : TanglePresentation r s) :=
  StackPlacement.early.stack x (E.stack u v)

def assocPath (x : TanglePresentation p q) (u : TanglePresentation q r)
    (v : TanglePresentation r s) :
    E.Pairing (E.stack (E.stack x u) v) (E.stack x (E.stack u v)) :=
  E.trans
    (E.pathIso _ (E.rightAssociated x u v) (associateFirst x.unframed u.unframed v.unframed rfl
          rfl))
    (E.pathIso _ _ (associateLast x.unframed u.unframed v.unframed rfl rfl))

section
omit [HasMovieOperations] [E.HasTraces] [E.RespectsLayouts]
variable {u v : TanglePresentation q r}

omit [IntervalOperations] in
private lemma step_stack (a : BasedIsotopy x.basedTangle y.basedTangle)
    (d : BasedIsotopy u.basedTangle v.basedTangle) (b : AdjacentIntervals) (t) :
    (a.stack d b).step t = (a.step t).stack (d.step t) b :=
  BasedTangle.ext (congrArg Tangle.field (a.isotopy.step_stack d.isotopy
        (a.rhs.trans d.lhs.symm) b t))

private lemma joint_step {g : CylinderReparam.OrderedPair} (b : StackPlacement g)
    (j : ObjectPath x.unframed y.unframed) (k : ObjectPath u.unframed v.unframed) (t) :
    (walk (b.stack x u) (b.stack y v) (CylinderReparam.joint j k rfl g)).step t =
      ((walk x y j).step t).stack ((walk u v k).step t) b.tray := by
  let m := b.stack (.ofUnframed (j.curve (smoothTime t))) (.ofUnframed (k.curve (smoothTime t)))
  rw [walk_step, walk_step, walk_step]
  exact m.tangleRepresentative_eq

end

omit [E.HasTraces] in
lemma stackMaps_pathMap {u v : TanglePresentation q r} (j : ObjectPath x.unframed y.unframed)
    (k : ObjectPath u.unframed v.unframed) :
    E.stackMaps (E.pathMap x y j) (E.pathMap u v k) =
      E.pathMap (E.stack x u) (E.stack y v) (CylinderReparam.joint j k rfl .half) := by
  unfold pathMap
  rw [← run_stack]
  apply congrArg _
  apply MoviePresentation.take_injective
  exact congrArg BasedIsotopy.toBasedMovie
    (walk_unique fun t => (step_stack (walk x y j) (walk u v k) E.stackPlacement.tray t).trans
      (joint_step E.stackPlacement j k t).symm)

abbrev Realizes (x : TanglePresentation p q) := CylinderReparam.Realizes x.unframed

def ModelsPath (a : E.Hom x y) (m : RelativeMarks Manifold.Collars.planeDisk) (t u : Intervals) :
    Prop :=
  (E.pathModel p q).RepresentsSlide (E.transportPair x y a) m t u

variable {m n l : RelativeMarks Manifold.Collars.planeDisk} {t u v : Intervals}

omit [E.RespectsLayouts] [IntervalOperations] in
lemma modelsPath_one (hx : DiskModel.Realizes x m t) :
    E.ModelsPath (E.one x) m t t := by
  rw [ModelsPath, transportPair_one]; exact (E.pathModel p q).id_representsSlide hx

omit [E.RespectsLayouts] in
lemma modelsPath_leftUnitPath (hx : DiskModel.Realizes x m t) :
    E.ModelsPath (E.forward (E.leftUnitPath x)) m (Intervals.orderedPair [] t .half) t := by
  rw [leftUnitPath, forward_pathIso, ModelsPath, transportPair_pathMap]
  exact (E.pathModel p q).left_representsSlide hx

omit [E.RespectsLayouts] in
lemma modelsPath_rightUnitPath (hx : DiskModel.Realizes x m t) :
    E.ModelsPath (E.forward (E.rightUnitPath x)) m (Intervals.orderedPair t [] .half) t := by
  rw [rightUnitPath, forward_pathIso, ModelsPath, transportPair_pathMap]
  exact (E.pathModel p q).right_representsSlide hx

lemma modelsPath_assocPath {h : TanglePresentation q r} {k : TanglePresentation r s}
    (hx : DiskModel.Realizes x m t) (hh : DiskModel.Realizes h n u)
      (hk : DiskModel.Realizes k l v) :
    E.ModelsPath (E.forward (E.assocPath x h k)) (m++n++l)
      (Intervals.orderedPair (Intervals.orderedPair t u .half) v .half)
      (Intervals.orderedPair t (Intervals.orderedPair u v .half) .half) := by
  rw [assocPath, forward_trans, forward_pathIso, forward_pathIso, ModelsPath, transportPair_mul,
      transportPair_pathMap, transportPair_pathMap]
  exact PathAction.assoc_representsSlide (e := unframedBoundary p q) (d := unframedBoundary q r)
    (c := unframedBoundary r s)
    (ed := rfl) (dc := rfl) (E.pathModel p s) hx hh hk

namespace ModelsPath
variable {E}

omit [E.RespectsLayouts] [IntervalOperations] in
lemma unique {a b : E.Hom x y} (f : E.ModelsPath a m t u)
    (g : E.ModelsPath b m t u) :
    a = b :=
  (E.transportPair x y).injective (PathAction.RepresentsSlide.unique f g)

omit [E.RespectsLayouts] in
lemma mul {a : E.Hom y z} {b : E.Hom x y} (f : E.ModelsPath a m u v)
    (g : E.ModelsPath b m t u) :
    E.ModelsPath (E.mul a b) m t v := by
  rw [ModelsPath, transportPair_mul]
  exact PathAction.RepresentsSlide.mul f g

lemma stackMaps {h k : TanglePresentation q r} {t' u' : Intervals}
    {a : E.Hom x y} {b : E.Hom h k}
    (f : E.ModelsPath a m t t') (g : E.ModelsPath b n u u') :
    E.ModelsPath (E.stackMaps a b) (m++n) (Intervals.orderedPair t u .half)
      (Intervals.orderedPair t' u' .half) := by
  let op :=
    fun a b => E.transportPair _ _ (E.stackMaps ((E.transportPair x y).symm a)
        ((E.transportPair h k).symm b))
  rw [ModelsPath]
  rw [show E.transportPair _ _ (E.stackMaps a b) = op (E.transportPair x y a)
      (E.transportPair h k b) from
    (by unfold op; rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply])]
  refine PathAction.join_representsSlide (B := E.pathModel p q) (C := E.pathModel q r) (ed := rfl)
    (E.pathModel p r) .half op ?_ f g
  intro j l
  rw [← E.transportPair_pathMap x y j, ← E.transportPair_pathMap h k l]
  unfold op
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, E.stackMaps_pathMap, E.transportPair_pathMap]

end ModelsPath

omit [HasMovieOperations] [E.HasTraces] [E.RespectsLayouts] [IntervalOperations] in
private lemma start (x : TanglePresentation p q) : ∃ d, DiskModel.Realizes x [d] [1] :=
  ⟨_, Realizes.singleton x.unframed⟩

omit [E.HasTraces] [E.RespectsLayouts] in
private lemma series {y : TanglePresentation q r} (hx : DiskModel.Realizes x m t)
    (hy : DiskModel.Realizes y n u) :
    DiskModel.Realizes (E.stack x y) (m++n) (Intervals.orderedPair t u .half) :=
  Realizes.concat hx hy rfl .half

omit [E.HasTraces] [E.RespectsLayouts] [IntervalOperations] in
private lemma blank (p : OrderedConfig) : DiskModel.Realizes (E.unitTangle p) [] [] :=
  Realizes.constantDecoration (unframedBoundary p p).src

lemma pentagon {w : OrderedConfig}
    (a : TanglePresentation p q) (b : TanglePresentation q r) (c : TanglePresentation r s)
      (d : TanglePresentation s w) :
    E.mul (E.forward (E.assocPath a b (E.stack c d)))
        (E.forward (E.assocPath (E.stack a b) c d)) =
      E.mul (E.stackMaps (E.one a) (E.forward (E.assocPath b c d))) (E.mul
        (E.forward (E.assocPath a (E.stack b c) d))
        (E.stackMaps (E.forward (E.assocPath a b c)) (E.one d))) := by
  obtain ⟨_, sa⟩ := start a
  obtain ⟨_, sb⟩ := start b
  obtain ⟨_, sc⟩ := start c
  obtain ⟨_, sd⟩ := start d
  have g1 := E.modelsPath_assocPath sa sb (E.series sc sd)
  have g2 := E.modelsPath_assocPath (E.series sa sb) sc sd
  have h1 := (E.modelsPath_one sa).stackMaps (E.modelsPath_assocPath sb sc sd)
  have h2 := E.modelsPath_assocPath sa (E.series sb sc) sd
  have h3 := (E.modelsPath_assocPath sa sb sc).stackMaps (E.modelsPath_one sd)
  have h := h1.mul (h2.mul h3)
  exact (g1.mul g2).unique h

lemma trimL (a : TanglePresentation p q) (b : TanglePresentation q r) :
    E.mul (E.forward (E.leftUnitPath (E.stack a b)))
      (E.forward (E.assocPath (E.unitTangle p) a b)) =
      E.stackMaps (E.forward (E.leftUnitPath a)) (E.one b) := by
  obtain ⟨_, sa⟩ := start a
  obtain ⟨_, sb⟩ := start b
  have f := E.modelsPath_assocPath (E.blank p) sa sb
  have g := (E.modelsPath_leftUnitPath sa).stackMaps (E.modelsPath_one sb)
  exact ((E.modelsPath_leftUnitPath (E.series sa sb)).mul f).unique g

lemma trimM (a : TanglePresentation p q) (b : TanglePresentation q r) :
    E.mul (E.stackMaps (E.one a) (E.forward (E.leftUnitPath b)))
      (E.forward (E.assocPath a (E.unitTangle q) b)) =
      E.stackMaps (E.forward (E.rightUnitPath a)) (E.one b) := by
  obtain ⟨_, sa⟩ := start a
  obtain ⟨_, sb⟩ := start b
  have f := E.modelsPath_assocPath sa (E.blank q) sb
  have g := (E.modelsPath_rightUnitPath sa).stackMaps (E.modelsPath_one sb)
  exact (((E.modelsPath_one sa).stackMaps (E.modelsPath_leftUnitPath sb)).mul f).unique g

lemma trimR (a : TanglePresentation p q) (b : TanglePresentation q r) :
    E.mul (E.stackMaps (E.one a) (E.forward (E.rightUnitPath b)))
      (E.forward (E.assocPath a b (E.unitTangle r))) =
      E.forward (E.rightUnitPath (E.stack a b)) := by
  obtain ⟨_, sa⟩ := start a
  obtain ⟨_, sb⟩ := start b
  have f := E.modelsPath_assocPath sa sb (E.blank r)
  have g := E.modelsPath_rightUnitPath (E.series sa sb)
  exact (((E.modelsPath_one sa).stackMaps (E.modelsPath_rightUnitPath sb)).mul f).unique g

omit [E.RespectsLayouts] in
lemma trim_id (p : OrderedConfig) :
    E.forward (E.leftUnitPath (E.unitTangle p)) = E.forward (E.rightUnitPath (E.unitTangle p)) :=
  (E.modelsPath_leftUnitPath (E.blank p)).unique (E.modelsPath_rightUnitPath (E.blank p))

omit [E.RespectsLayouts] in
lemma empty_moviePresentation (d : TangleCategory.UnlabelledFilm E.coefficients (E.unitTangle .nil).way
       (E.stack (E.unitTangle .nil) (E.unitTangle .nil)).way)
    (h : clearFrame d = 0) :
    E.categories.ofClearMovie d = E.inverse (E.leftUnitPath (E.unitTangle .nil)) := by
  rw [leftUnitPath, inverse_pathIso, pathMap, ofMovie]
  apply congrArg _
  apply clear_ext
  exact h.trans (moviePresentation_blank _ _ _ _ (fun _ => left_strand_stationary ..)
    (strand_nil_blank _)).symm

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Lee.Diagram (OrientedBoundary)

open ResolutionCube MovieMap OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {τ : WebSector.Base}

namespace RealizesTransport
variable {A B C : OrientedBoundary}

lemma fit_hold {q : ℝ → Subinterval} (d : Subinterval.plot q)
    {l r : Subinterval} (e : q (-1) = l) (h : q 1 = r)
    {a b : Tangle A B} {g : TransportIso τ a b}
    {x : Tangle A B} (ha : a = x.fit l) (hb : x.fit r = b)
    (t : RealizesTransport (fun s => x.fit (q s)) g) :
    (BaseChange.fit τ x l).trans ((align τ ha).symm.trans g) =
      (BaseChange.fit τ x r).trans (align τ hb) := by
  subst a b
  rw [align_self, align_self]
  erw [symm_refl, refl_trans, trans_refl]
  exact ((const τ x).fit d e h t).eqn.symm.trans (refl_trans _)

lemma fit_end {q : ℝ → Subinterval} (d : Subinterval.plot q)
    {l : Subinterval} (e : q (-1) = l) (h : q 1 = .one)
    {a x : Tangle A B} {g : TransportIso τ a x}
    (ha : a = x.fit l) (t : RealizesTransport (fun s => x.fit (q s)) g) :
    (BaseChange.fit τ x l).trans ((align τ ha).symm.trans g) = identityIso _ :=
  (t.fit_hold d e h ha x.fit_one).trans (BaseChange.fit_one ..)

lemma stack_hold {q : ℝ → AdjacentIntervals} (d : AdjacentIntervals.plot q)
    {l r : AdjacentIntervals} (e : q (-1) = l) (h : q 1 = r)
    {x : Tangle A B} {y : Tangle B C} {m : x.rightEnd = y.leftEnd}
    {b : Tangle A C} {g : TransportIso τ (x.stack y m l) b}
    (hb : x.stack y m r = b)
    (t : RealizesTransport (fun s => x.stack y m (q s)) g) :
    (BaseChange.stack τ x y m l).trans g =
      (BaseChange.stack τ x y m r).trans (align τ hb) := by
  subst b
  rw [align_self, ((const τ x).stack (const τ y) d e h (fun _ => m) t).eqn.symm,
      stackIsos_identityIso]
  exact (refl_trans _).trans (trans_refl _).symm

end RealizesTransport

open CylinderReparam SignedDisk CylinderMovie
variable [IntervalOperations] {p q r s : OrderedConfig}

section travel
variable {x y : TanglePresentation p q}

def transport (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    HomologyIso x.reducedComplex y.reducedComplex :=
  (walk x y j).isotopy.transportAtBase .special

lemma fit_transport {a : TanglePresentation p q} (j : ObjectPath a.unframed x.unframed)
    {l : Subinterval} (g : Interval) (d : intervalEquivSubinterval g = l)
    (path : j.curve = (rescalePath x.unframed g 1).curve)
    (ha : a.basedTangle.toTangle = x.basedTangle.toTangle.fit l)
    {u : WebComplexes .special (boundaryDegree p)
        (boundaryDegree q)}
    {layout : HomologyIso u a.reducedComplex} {target : HomologyIso u x.reducedComplex}
    (spec : layout.trans (MovieMap.align .special ha) =
      target.trans (BaseChange.fit _ x.basedTangle.toTangle l)) :
    layout.trans (transport a x j) = target := by
  have tk := RealizesTransport.of_transportAtBase .special (walk a x j).isotopy
  have h :
      RealizesTransport (fun s => x.basedTangle.toTangle.fit (sweep g 1 s)) (transport a x j) := by
    have e : (walk a x j).isotopy.step = fun s => x.basedTangle.toTangle.fit (sweep g 1 s) :=
      funext fun s => congrArg BasedTangle.toTangle (walk_fit x g 1 j path s)
    rw [← e]; exact tk
  have f := h.fit_end (sweep_plot g 1) ((sweep_start ..).trans d)
    ((sweep_finish ..).trans intervalEquivSubinterval_one) ha
  rw [← trans_symm_trans (MovieMap.align .special ha) (transport a x j),
    ← assoc, spec, assoc, f]
  exact trans_refl _

lemma stack_transport {g h : CylinderReparam.OrderedPair} (b : StackPlacement g)
    (c : StackPlacement h)
    (x : TanglePresentation p q) (y : TanglePresentation q r) {z : TanglePresentation p r}
    (j : ObjectPath (b.stack x y).unframed z.unframed)
    (path : j.curve = (concatPath x.unframed y.unframed rfl g h).curve)
    (e : (c.stack x y).basedTangle.toTangle = z.basedTangle.toTangle) :
    (b.placementHomologyIso x y).trans (transport (b.stack x y) z j) =
      (c.placementHomologyIso x y).trans (MovieMap.align _ e) := by
  apply RealizesTransport.stack_hold (sweep₂_plot g h)
    ((sweep₂_start ..).trans b.cut.symm)
    ((sweep₂_finish ..).trans c.cut.symm) e
  have e' : (walk (b.stack x y) z j).isotopy.step =
      fun s => x.basedTangle.toTangle.stack y.basedTangle.toTangle (x.basedTangle.rhs.trans y.basedTangle.lhs.symm)
        (sweep₂ g h s) :=
    funext fun s => congrArg BasedTangle.toTangle (walk_stack x y g h j path s)
  rw [← e']
  exact RealizesTransport.of_transportAtBase ..

lemma stackComparison_transport {g h : CylinderReparam.OrderedPair} (b : StackPlacement g)
    (c : StackPlacement h)
    (x : TanglePresentation p q) (y : TanglePresentation q r) :
    (b.placementHomologyIso x y).trans (transport (b.stack x y) (c.stack x y)
      (concatPath x.unframed y.unframed rfl g h)) = c.placementHomologyIso x y :=
  (stack_transport b c x y (concatPath x.unframed y.unframed rfl g h) rfl rfl
      (z := c.stack x y)).trans
    (trans_refl _)

end travel

variable [HasMovieOperations]

namespace DiskModel

variable (E : DiskModel)

def unitIso (p : OrderedConfig) :
    HomologyIso (unitComplex .special (boundaryDegree p))
      (E.unitTangle p).reducedComplex :=
  BaseChange.strand _ p.orderedDiagram.ends

def stackIsoL (x : TanglePresentation p q) :
    HomologyIso (ResolutionCube.stack (unitComplex .special _) x.reducedComplex)
      (E.stack (E.unitTangle p) x).reducedComplex :=
  (stackIsos (E.unitIso p) (identityIso _)).trans (E.stackPlacement.placementHomologyIso _ _)

def stackIsoR (x : TanglePresentation p q) :
    HomologyIso (ResolutionCube.stack x.reducedComplex (unitComplex .special _))
      (E.stack x (E.unitTangle q)).reducedComplex :=
  (stackIsos (identityIso _) (E.unitIso q)).trans (E.stackPlacement.placementHomologyIso _ _)

def stackIsoLL (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    HomologyIso (ResolutionCube.stack (ResolutionCube.stack x.reducedComplex y.reducedComplex)
        z.reducedComplex) (E.stack (E.stack x y) z).reducedComplex :=
  (stackIsos (E.stackPlacement.placementHomologyIso _ _) (identityIso _)).trans (E.stackPlacement.placementHomologyIso _ _)

def stackIsoRR (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    HomologyIso (ResolutionCube.stack x.reducedComplex (ResolutionCube.stack y.reducedComplex
          z.reducedComplex)) (E.stack x (E.stack y z)).reducedComplex :=
  (stackIsos (identityIso _) (E.stackPlacement.placementHomologyIso _ _)).trans (E.stackPlacement.placementHomologyIso _ _)

def reducedLeftUnit (x : TanglePresentation p q) :
    HomologyIso (E.stack (E.unitTangle p) x).reducedComplex x.reducedComplex :=
  (E.stackIsoL x).symm.trans (stackLeftUnitIso _)

def reducedRightUnit (x : TanglePresentation p q) :
    HomologyIso (E.stack x (E.unitTangle q)).reducedComplex x.reducedComplex :=
  (E.stackIsoR x).symm.trans (stackRightUnitIso _)

def reducedAssoc (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    HomologyIso (E.stack (E.stack x y) z).reducedComplex (E.stack x (E.stack y z)).reducedComplex :=
  (E.stackIsoLL x y z).symm.trans ((stackAssocIso _ _ _).trans (E.stackIsoRR x y z))

lemma transportL (x : TanglePresentation p q) :
    transport (E.stack (E.unitTangle p) x) x (unitorL x.unframed) = E.reducedLeftUnit x := by
  rw [← (E.stackIsoL x).cancel_left, reducedLeftUnit, trans_symm_trans]
  refine fit_transport (x := x) (a := E.stack (E.unitTangle p) x) (l := AdjacentIntervals.mid.right)
    (unitorL x.unframed) OrderedPair.half.r
    (congrArg AdjacentIntervals.right forkEquiv_half) rfl
    (Tangle.strand_stack x.basedTangle.toTangle p.orderedDiagram.ends x.basedTangle.lhs.symm .mid)
    ?_
  exact BaseChange.strand_stack .special x.basedTangle.toTangle p.orderedDiagram.ends
    x.basedTangle.lhs.symm .mid

lemma transportR (x : TanglePresentation p q) :
    transport (E.stack x (E.unitTangle q)) x (unitorR x.unframed) = E.reducedRightUnit x := by
  rw [← (E.stackIsoR x).cancel_left, reducedRightUnit, trans_symm_trans]
  refine fit_transport (x := x) (a := E.stack x (E.unitTangle q)) (l := AdjacentIntervals.mid.left)
    (unitorR x.unframed) OrderedPair.half.l (congrArg AdjacentIntervals.left forkEquiv_half) rfl
    (Tangle.stack_strand x.basedTangle.toTangle q.orderedDiagram.ends x.basedTangle.rhs .mid) ?_
  exact BaseChange.stack_strand .special x.basedTangle.toTangle q.orderedDiagram.ends
    x.basedTangle.rhs .mid

section
variable (x : TanglePresentation p q) (y : TanglePresentation q r) (z : TanglePresentation r s)

private lemma stack_assoc_on_tangles :
    (StackPlacement.late.stack (E.stack x y) z).basedTangle.toTangle =
      (E.rightAssociated x y z).basedTangle.toTangle :=
  x.basedTangle.toTangle.stack_assoc y.basedTangle.toTangle z.basedTangle.toTangle
    (x.basedTangle.rhs.trans y.basedTangle.lhs.symm)
    (y.basedTangle.rhs.trans z.basedTangle.lhs.symm)
    AdjacentIntervals.thirds

private lemma pivot :
    ((stackIsos (E.stackPlacement.placementHomologyIso x y) (identityIso _)).trans
        (StackPlacement.late.placementHomologyIso (E.stack x y) z)).trans
        (MovieMap.align _ (E.stack_assoc_on_tangles x y z)) =
      (stackAssocIso _ _ _).trans ((stackIsos (identityIso _) (E.stackPlacement.placementHomologyIso y z)).trans
        (StackPlacement.early.placementHomologyIso x (E.stack y z))) :=
  BaseChange.stack_assoc .special x.basedTangle.toTangle y.basedTangle.toTangle
    z.basedTangle.toTangle
    (x.basedTangle.rhs.trans y.basedTangle.lhs.symm)
    (y.basedTangle.rhs.trans z.basedTangle.lhs.symm)
    AdjacentIntervals.thirds

lemma transportLR :
    (transport (E.stack (E.stack x y) z) (E.rightAssociated x y z)
      (associateFirst x.unframed y.unframed z.unframed rfl rfl)).trans
      (transport (E.rightAssociated x y z) (E.stack x (E.stack y z))
        (associateLast x.unframed y.unframed z.unframed rfl rfl)) =
      E.reducedAssoc x y z := by
  rw [← (E.stackIsoLL x y z).cancel_left, reducedAssoc, trans_symm_trans]
  have r := stack_transport E.stackPlacement .late (E.stack x y) z (z := E.rightAssociated x y z)
    (associateFirst x.unframed y.unframed z.unframed rfl rfl) rfl (E.stack_assoc_on_tangles x y z)
  have s : (StackPlacement.early.placementHomologyIso x (E.stack y z)).trans
      (transport (E.rightAssociated x y z) (E.stack x (E.stack y z))
        (associateLast x.unframed y.unframed z.unframed rfl rfl)) =
      E.stackPlacement.placementHomologyIso x (E.stack y z) :=
    stackComparison_transport .early E.stackPlacement x (E.stack y z)
  rw [← assoc, stackIsoLL, stackIsoRR, assoc _ (E.stackPlacement.placementHomologyIso _ _), r,
    ← assoc _ (StackPlacement.late.placementHomologyIso _ _), E.pivot, assoc, assoc, s]

end

attribute [local instance] laws
variable [E.HasTraces]

omit [IntervalOperations] in
lemma p_forward_pathIso (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.reducedMap (E.forward (E.pathIso x y j)) = (transport x y j).val :=
  E.p_pathMap ..

lemma p_leftUnitPath (x : TanglePresentation p q) :
    E.reducedMap (E.forward (E.leftUnitPath x)) = (E.reducedLeftUnit x).val := by
  rw [leftUnitPath, p_forward_pathIso, E.transportL]

lemma p_rightUnitPath (x : TanglePresentation p q) :
    E.reducedMap (E.forward (E.rightUnitPath x)) = (E.reducedRightUnit x).val := by
  rw [rightUnitPath, p_forward_pathIso, E.transportR]

lemma p_assocPath [E.RespectsLayouts] (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    E.reducedMap (E.forward (E.assocPath x y z)) = (E.reducedAssoc x y z).val := by
  rw [assocPath, forward_trans, P_mul, p_forward_pathIso, p_forward_pathIso,
    ← trans_val, E.transportLR]

end DiskModel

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
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

namespace DiskModel

variable (E : DiskModel) {x y z : TanglePresentation p q}
attribute [local instance] laws
variable [E.HasTraces] [E.RespectsLayouts] [IntervalOperations]

omit [E.RespectsLayouts] in
lemma c_leftUnitPath (x : TanglePresentation p q) :
    E.ordinaryMap (E.forward (E.leftUnitPath x)) = (E.ordinary.leftUnit x.unframed).val := by
  rw [leftUnitPath, forward_pathIso, c_pathMap]; rfl

omit [E.RespectsLayouts] in
lemma c_rightUnitPath (x : TanglePresentation p q) :
    E.ordinaryMap (E.forward (E.rightUnitPath x)) = (E.ordinary.rightUnit x.unframed).val := by
  rw [rightUnitPath, forward_pathIso, c_pathMap]; rfl

lemma c_assocPath (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    E.ordinaryMap (E.forward (E.assocPath x y z)) =
      (E.ordinary.link x.unframed y.unframed z.unframed rfl rfl).val := by
  rw [assocPath, forward_trans, C_mul, forward_pathIso, forward_pathIso, c_pathMap, c_pathMap]; rfl

omit [E.HasTraces] [E.RespectsLayouts] [IntervalOperations] in
lemma line_square (p : OrderedConfig) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (E.unitIso p) (E.unitIso p)
      (identityMap _) (E.reducedMap (E.one (E.unitTangle p))) := by
  rw [P_one]; exact .one _

lemma leftUnitPath_natural (a : E.Hom x y) :
    E.Commutes (E.leftUnitPath x) (E.leftUnitPath y) (E.stackMaps (E.one _) a) a := by
  apply E.commutes
  · rw [c_leftUnitPath, c_leftUnitPath, c_stackMaps, C_one]
    exact E.ordinary.leftUnit_natural (E.ordinaryMap a)
  · rw [p_leftUnitPath, p_leftUnitPath]
    have box := (stackMaps_square (E.line_square p) (.refl (E.reducedMap a))).trans
      (RespectsLayouts.x_square (E.one _) a)
    exact box.symm.trans (xLeft_square (E.reducedMap a))

lemma rightUnitPath_natural (a : E.Hom x y) :
    E.Commutes (E.rightUnitPath x) (E.rightUnitPath y) (E.stackMaps a (E.one _)) a := by
  apply E.commutes
  · rw [c_rightUnitPath, c_rightUnitPath, c_stackMaps, C_one]
    exact E.ordinary.rightUnit_natural (E.ordinaryMap a)
  · rw [p_rightUnitPath, p_rightUnitPath]
    have box := (stackMaps_square (.refl (E.reducedMap a)) (E.line_square q)).trans
      (RespectsLayouts.x_square a (E.one _))
    exact box.symm.trans (xRight_square (E.reducedMap a))

lemma assocPath_natural {x x' : TanglePresentation p q} {y y' : TanglePresentation q r}
    {z z' : TanglePresentation r s}
    (a : E.Hom x x') (b : E.Hom y y') (c : E.Hom z z') :
    E.Commutes (E.assocPath x y z) (E.assocPath x' y' z')
      (E.stackMaps (E.stackMaps a b) c) (E.stackMaps a (E.stackMaps b c)) := by
  apply E.commutes
  · simp only [c_assocPath, c_stackMaps]
    exact E.ordinary.link_natural (E.ordinaryMap a) (E.ordinaryMap b) (E.ordinaryMap c) rfl rfl
  · rw [p_assocPath, p_assocPath]
    have l := (stackMaps_square (RespectsLayouts.x_square a b) (.refl (E.reducedMap c))).trans
      (RespectsLayouts.x_square (E.stackMaps a b) c)
    have r := (stackMaps_square (.refl (E.reducedMap a)) (RespectsLayouts.x_square b c)).trans
      (RespectsLayouts.x_square a (E.stackMaps b c))
    exact l.symm.trans ((xAssoc_square ..).trans r)

def assoc (x : DiskTangle p q) (y : DiskTangle q r) (z : DiskTangle r s) :
    E.categories.GeometricIso (E.categories.stack (E.categories.stack x y) z)
      (E.categories.stack x (E.categories.stack y z)) :=
  E.assocPath (.ofWay x) (.ofWay y) (.ofWay z)

def left (x : DiskTangle p q) :
    E.categories.GeometricIso (E.categories.stack (E.unitTangle p).way x) x :=
  E.leftUnitPath (.ofWay x)

def right (x : DiskTangle p q) :
    E.categories.GeometricIso (E.categories.stack x (E.unitTangle q).way) x :=
  E.rightUnitPath (.ofWay x)

lemma assoc_eq (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    E.assocPath x y z = E.assoc x.way y.way z.way := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  induction z using TanglePresentation.viaWay
  rfl

omit [E.RespectsLayouts] in
lemma left_eq (x : TanglePresentation p q) :
    E.leftUnitPath x = E.left x.way := by
  induction x using TanglePresentation.viaWay; rfl

omit [E.RespectsLayouts] in
lemma right_eq (x : TanglePresentation p q) :
    E.rightUnitPath x = E.right x.way := by
  induction x using TanglePresentation.viaWay; rfl

def stackCoherence : E.categories.StackCoherence where
  unit p := (E.unitTangle p).way
  assoc := E.assoc
  left := E.left
  right := E.right
  assoc_nat {p q r s a a' b b' c c'} f g h :=
    E.assocPath_natural (x := .ofWay a) (x' := .ofWay a')
      (y := .ofWay b) (y' := .ofWay b') (z := .ofWay c) (z' := .ofWay c') f g h
  left_nat {_ _ a b} := E.leftUnitPath_natural (x := .ofWay a) (y := .ofWay b)
  right_nat {_ _ a b} := E.rightUnitPath_natural (x := .ofWay a) (y := .ofWay b)
  pentagon a b c d := by
    have h := E.pentagon (.ofWay a) (.ofWay b) (.ofWay c) (.ofWay d)
    simp only [assoc_eq] at h
    exact h
  trimL a b := by
    have h := E.trimL (.ofWay a) (.ofWay b)
    simp only [assoc_eq, left_eq] at h
    exact h
  trimM a b := by
    have h := E.trimM (.ofWay a) (.ofWay b)
    simp only [assoc_eq, left_eq, right_eq] at h
    exact h
  trimR a b := by
    have h := E.trimR (.ofWay a) (.ofWay b)
    simp only [assoc_eq, right_eq] at h
    exact h
  trim_id p := by
    have h := E.trim_id p
    rw [left_eq, right_eq] at h
    exact h
  empty := strand_nil _
  empty_mapFamily d h := by
    have q := E.empty_moviePresentation d h
    rw [left_eq] at q
    exact q

lemma stackCoherence_left (x : TanglePresentation p q) :
    E.leftUnitPath x = E.stackCoherence.left x.way := E.left_eq x

lemma stackCoherence_right (x : TanglePresentation p q) :
    E.rightUnitPath x = E.stackCoherence.right x.way := E.right_eq x

lemma stackCoherence_assocPath (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    E.assocPath x y z = E.stackCoherence.assoc x.way y.way z.way := E.assoc_eq ..

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
