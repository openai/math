import OAI.Geometry.Skein.WeightedTangle.BareReflection
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction
import OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison
import OAI.Geometry.Skein.WeightedTangle.Realization.ConstantEmbedding
import OAI.Geometry.Skein.WeightedTangle.Realization.Transformations
import OAI.Geometry.Skein.WeightedTangle.SiteTransformations

/-!
Naturality of the bare comparison describes its action on integral arrows and its compatibility with
reflection and rescaling.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {X Y : Labels} {d : Prop}
variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {b : WeightedTangle.Boundary M} {s : WeightedTangle.Site M}
variable {L : Fin 0 → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

lemma opIso_bareValue (q : OperationEvaluation E d) {t : ∀ i, WeightedTangle.Site (L i)}
    (a : DecoratedTangle b) (eq : s = Site.weightZero b ⟨a⟩)
    (A : StationaryOp t s) (x : ∀ i, ClosedTerm X True (t i))
    (h : HEq (A.join x) (ClosedTerm.weightZero X (g := True) a))
    (e : S.LiftedObject (inputContext t)) (u) :
    HEq (q.opIso A x e u) (bareValue q a) := by
  cases eq
  exact heq_of_eq (opIso_nullaryValue q _ A (eq_of_heq h) e u)

namespace PartialComparison
variable {G : GlobalDiagram .bare} {f : BareToWeighted G S} (r : f.DefinedWithoutPorts)
  (q : OperationEvaluation E d)

abbrev transportComponent (ts : f.tested s) (x y : DecoratedTangle s.boundary)
    (u : (actual G s.boundary).cohomHom x y) (i : Grassmann.Support) : BundledGrassmannHom
      (categoryAt S s) :=
  (Coefficients.put (A := (actual G s.boundary).toCategory) (x := x) (y := y) u i).map
    (f.composite _ ts)

lemma recognize (eq : s = s.forgetWeights)
    (ts : f.tested s) (x y : DecoratedTangle s.boundary)
    (u : (actual G s.boundary).cohomHom x y)
    (z : Arrow E.interpretation s)
    (a : HEq z.src (ClosedTerm.weightZero X (g := True) x))
    (b : HEq z.tgt (ClosedTerm.weightZero X (g := True) y))
    {m n : BundledGrassmannHom (categoryAt S s)}
    (e : HEq m (bareValue q x)) (k : HEq n (bareValue q y))
    (w : ∀ i, CommSquare (transportComponent ts x y u i) (Coefficients.functorialAction z i) m n) :
    HEq z (PartialComparison.comparisonArrow r q u) := by
  revert ts x y u z m n
  rw [eq]
  intro ts x y u z a b m n e k w
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq k
  refine heq_of_eq (Coefficients.functorialAction_test (eq_of_heq a) (eq_of_heq b) ?_)
  intro i
  exact (w i).unique_bottom (mapHom_dot r q u i) (f.image q x ts).invertible

end PartialComparison

universe w'
variable {T : SectionSystem.{w'} SiteContexts} {F : TermEvaluation T Y}
  {q : OperationEvaluation E True} {p : OperationEvaluation F True}
  {g : SiteTransformation} {r : Bool} {c : SystemMap r g.move S T} {v : LabelAction g X Y}
  (m : EvaluationTransformation q p c v)

abbrev comparisonArrow (x : DecoratedTangle b) :
    BundledGrassmannHom (categoryAt T (g.site (.weightZero b ⟨x⟩))) :=
  (mapOrOpposite c (bareValue q x)).compTotal (m.mark (.weightZero X x))

lemma comparisonArrow_eq (x : DecoratedTangle b)
    (y : DecoratedTangle (g.site (.weightZero b ⟨x⟩)).boundary)
    (eq : g.site (.weightZero b ⟨x⟩) = (g.site (.weightZero b ⟨x⟩)).forgetWeights)
    (e : HEq (v.closedTerm (.weightZero X x)) (ClosedTerm.weightZero Y (g := True) y)) :
    HEq (comparisonArrow m x) (bareValue p y) := by
  have h := m.opIso (constantSweep voidInputContext _ (finite_at_weightZero x))
    (x := fun i => Fin.elim0 i) (e := blankEntry S voidInputContext)
    (u := fun i => Fin.elim0 i) nilUp
  rw [constantSweep_join] at h
  refine (heq_of_eq h).trans (opIso_bareValue p y eq _ _ ?_ _ _)
  rw [← v.closedTerm_join, constantSweep_join]
  exact e

lemma image_square (c : SystemMap r g.move S T) {j : SiteContexts}
    {u v m n : BundledGrassmannHom (S.dgFiber j)}
    (h : CommSquare u v m n) (bm : Invertible m) (bn : Invertible n) :
    CommSquare (imageHom c u) (imageHom c v)
      (chooseDirection r (mapOrOpposite c m) (mapOrOpposite c n))
      (chooseDirection r (mapOrOpposite c n) (mapOrOpposite c m)) := by
  have k :=
    ((h.transpose.pushforward (c.app j)).orient r (bm.pushforward _) (bn.pushforward _)).transpose
  cases r <;> exact k

lemma weightZero_hasFiniteFibers (x : DecoratedTangle b) :
    (ClosedTerm.weightZero X (g := True) x).HasFiniteFibers True :=
  fun _ => finite_at_weightZero x

def turn (F : TermEvaluation T Y) (r : Bool) :
    Arrow (F.chooseOpposite r) s → Arrow F.interpretation s :=
  match r with
  | false => id
  | true => Arrow.unop

namespace PartialComparison
variable {G H : GlobalDiagram .bare} {f : BareToWeighted G S} {j : BareToWeighted H T}
  (R : f.DefinedWithoutPorts) (K : j.DefinedWithoutPorts)
  {U : RestrictedHomMap E.interpretation (F.chooseOpposite r) v.termMap True}
  (h : m.Conjugates U)
  {x y : DecoratedTangle b} (u : (actual G b).cohomHom x y)

include h in
lemma wave (i) :
    CommSquare (imageHom c (transportComponent (R.weightZero x) x y u i))
      (Coefficients.functorialAction (turn F r (U.mapArrow
              (PartialComparison.comparisonArrow R q u))) i)
      (chooseDirection r (BareComparison.comparisonArrow m x) (BareComparison.comparisonArrow m y))
      (chooseDirection r (BareComparison.comparisonArrow m y)
          (BareComparison.comparisonArrow m x)) := by
  have top := image_square c (mapHom_dot R q u i)
    (f.image q x (R.weightZero x)).invertible (f.image q y (R.weightZero y)).invertible
  have bot :=
    h (weightZero_hasFiniteFibers x) (weightZero_hasFiniteFibers y)
      (Grassmann.monomial i (mapHom R q u))
  rw [GrassmannH.map_monomial] at bot
  have w := top.stack bot
  cases r <;> exact w

variable (l : Nonempty (DecoratedTangle b))

abbrev imageSite (g : SiteTransformation) {b : WeightedTangle.Boundary M}
    (l : Nonempty (DecoratedTangle b)) :=
  g.site (.weightZero b l)

section
variable (r : Bool) {A B : DGCat} (u : A ⟶ (variance r).obj B)

abbrev potentialConditions (x : A.Obj) := orientObj r (u.obj x)

variable {x y : A.Obj}

def cross (v : BarGluing.DGHom A x y) :
    BarGluing.DGHom B (potentialConditions r u (chooseDirection r x y))
      (potentialConditions r u (chooseDirection r y x)) :=
  match r with
  | false => pass u v
  | true => pass u v

lemma coefficients_cross (v : BarGluing.DGHom A x y) (i) :
    orientArrow r ((Coefficients.put v i).map u) = Coefficients.put (PartialComparison.cross r u v)
      i := by
  rw [Coefficients.put_run]
  cases r <;> rfl

end

variable (a : (actual G b).toCategory ⟶ (variance r).obj
    (actual H (imageSite g l).boundary).toCategory)
    (t : j.tested (imageSite g l))
    (w : f.composite _ (R.weightZero x) ≫ c.app _ =
      a ≫ (variance r).map (j.composite _ t))

include w in
lemma breaks (i) :
    imageHom c (transportComponent (R.weightZero x) x y u i) =
      transportComponent t _ _ (PartialComparison.cross r a (x := x) (y := y) u) i := by
  rw [imageHom, transportComponent, ← BundledGrassmannHom.map_comp, w,
      BundledGrassmannHom.map_comp,
    orientArrow_map, coefficients_cross]

include h w in
lemma naturality
    (eq : imageSite g l = (imageSite g l).forgetWeights)
    (e : ∀ z : DecoratedTangle b, HEq (v.closedTerm (.weightZero X z))
      (ClosedTerm.weightZero Y (g := True) (potentialConditions r a z))) :
    HEq (turn F r (U.mapArrow (PartialComparison.comparisonArrow R q u)))
      (PartialComparison.comparisonArrow K p (PartialComparison.cross r a (x := x)
            (y := y) u)) := by
  refine recognize K p eq t _ _ _ _ ?_ ?_
    (comparisonArrow_eq m _ _ eq (e (chooseDirection r x y)))
    (comparisonArrow_eq m _ _ eq (e (chooseDirection r y x))) ?_
  · cases r <;> exact e _
  · cases r <;> exact e _
  · intro i
    rw [← breaks R u l a t w]
    have k := wave m R (U := U) h u i
    cases r <;> exact k

end PartialComparison

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

namespace OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {X Y : Labels} {d : Prop}
variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {b : WeightedTangle.Boundary M} {s : WeightedTangle.Site M}
variable {L : Fin 0 → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

open OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  PartialComparison

variable {F G : GlobalDiagram .bare}
  (i : F ⟶ G)
  {g : SegalCondition (inversePower.obj G)}
  {B : TwistedSystem (sections g)}
  (w : TrivialWithoutPorts B)
variable {E : TermEvaluation B.twistSystem X} (q : OperationEvaluation E True)

abbrev integralArrow {x y : DecoratedTangle b} :=
  PartialComparison.comparisonArrow (x := x) (y := y) (twistedComparison_ready i w) q

namespace Naturality

variable {q}

lemma self {r : Bool} {H : WithPotential ⥤ WithPotential} {R : TwistComparison (variance r) H}
    (clear : PreservesZeroPotential R)
    {h : SiteTransformation} {v : LabelAction h X X}
    {f : TwistedSystem.Map r h.move R B B}
    {m : EvaluationTransformation q q f.twistMap v}
    {U : RestrictedHomMap E.interpretation (E.chooseOpposite r) v.termMap True}
    (conj : m.Conjugates U)
    {x y : DecoratedTangle b} (u : (actual F b).cohomHom x y)
    (l : Nonempty (DecoratedTangle b))
    (a : (actual F b).toCategory ⟶ (variance r).obj (actual F (imageSite h l).boundary).toCategory)
    (eq : imageSite h l = (imageSite h l).forgetWeights)
    (e : ∀ z : DecoratedTangle b, HEq (v.closedTerm (.weightZero X z))
      (ClosedTerm.weightZero X (g := True) (potentialConditions r a z)))

    (k : (actualInclusion F b ≫ i.app _) ≫ f.sourceMap.app (oneSite (.weightZero b l)) =
      a ≫ (variance r).map (actualInclusion F (imageSite h l).boundary ≫ i.app _)) :
    HEq (turn E r (U.mapArrow (integralArrow i w q u)))
      (integralArrow i w q (PartialComparison.cross r a (x := x) (y := y) u)) := by
  have n : (imageSite h l).count = 0 := by rw [eq]; rfl
  refine naturality m (twistedComparison_ready i w) (twistedComparison_ready i w)
    conj u l a (twistedComparison_ready i w _ (hasNoPorts_oneSite n)) ?_ eq e
  exact constantEmbedding_natural f clear _ (w.forgetWeights _ (hasNoPorts_oneSite
        (s := Site.weightZero b l) rfl))
    (w.forgetWeights _ (hasNoPorts_oneSite n)) _ _ a k

lemma mirror (s : IsLocal F) {mf : Mirror F} {mg : Mirror G}
    (ki : mf.Intertwines mg i)
    {f : TwistedSystem.Map true SiteTransformation.minus.move TwistComparison.opposite B B}
    (app : ∀ j, f.sourceMap.app j = mg.component (Realization.project.totalMap.obj j))
    {k : OppositeLabels X X} {m : EvaluationTransformation q q f.twistMap k.labelAction}
    {U : RestrictedHomMap E.interpretation E.interpretation.op k.labelAction.termMap True}
    (conj : m.Conjugates U)
    {x y : DecoratedTangle b} (u : (actual F b).cohomHom x y) :
    HEq (U.mapArrow (integralArrow i w q u)).unop
      (integralArrow i w q ((mirrorFlip s mf).map u)) := by
  refine self i w preservesZeroPotential_retro conj u ⟨x⟩ (mf.flip b)
    (Site.minus_weightZero ..) (fun z => k.weightZero _) ?_
  rw [app]
  change _ = mf.flip b ≫ DGCat.opp.map (actualInclusion F b.opposite ≫ i.app _)
  rw [DGCat.opp.map_comp, flip_actualInclusion_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((mf.equivariant_component_iff mg i).mp ki _)

lemma cross_id {A : DGCat} {x y : A.Obj} (u : BarGluing.DGHom A x y) :
    PartialComparison.cross false (B := A) (𝟙 A) u = u :=
  DFunLike.congr_fun (mapH_id (X := A.bundled.homComplex x y)) u

lemma scale {r : Reweighting} {K : ℂˣ}
    {f : TwistedSystem.Map false (SiteTransformation.reweighting r).move
        (TwistComparison.scale K) B B}
    (app : ∀ j, f.sourceMap.app j = 𝟙 _)
    {k : r.LabelAction X X} {m : EvaluationTransformation q q f.twistMap k.labelAction}
    {U : RestrictedHomMap E.interpretation E.interpretation k.labelAction.termMap True}
    (conj : m.Conjugates U)
    {x y : DecoratedTangle b} (u : (actual F b).cohomHom x y) :
    HEq (U.mapArrow (integralArrow i w q u)) (integralArrow i w q u) := by
  have z := self i w (preservesZeroPotential_scale K) conj u ⟨x⟩ (𝟙 _)
    (r.site_weightZero ..) (fun z => k.weightZero _) (by rw [app]; rfl)
  erw [cross_id] at z
  exact z

end Naturality

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison
