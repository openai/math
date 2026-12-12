import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations
import OAI.Geometry.ExoticSphere.Detection.MarkedPairing

/-!
Families of commuting denominators act on the cohomology of each module. The fraction criterion
controls their inverses, torsion and the lifting of classes.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace QuasiFunctor

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

variable {f g : I → J} (F : QuasiFunctor A B f) (G : QuasiFunctor A B g)

/-- Enhanced comparison, with specified components. -/
structure Comparison (s : ∀ i, B.cohomHom (f i) (g i)) where
  eqv : DerivedEquivalence F.bimodule G.bimodule
  app (i) : eqv.cohomMap (F.mark i) = G.mark i ◁ s i

lemma Comparison.nat {F : QuasiFunctor A B f} {G : QuasiFunctor A B g}
    {s : ∀ i, B.cohomHom (f i) (g i)} (v : F.Comparison G s)
    {i j} (x : A.cohomHom i j) : G.mapCohomology x ⋄ s i = s j ⋄ F.mapCohomology x := by
  apply (G.universal ..).injective
  dsimp only
  rw [← rightAction_assoc, lift_mark, actions_commute, ← v.app, ← rightAction_assoc, ← v.app,
      ← v.eqv.rightAction, ← v.eqv.leftAction, lift_mark]

abbrev mapCohomology₂ {p : I × J → K} (X : QuasiFunctor (A ⊠ B) C p)
    {i i' j j'} (x : A.cohomHom i i') (y : B.cohomHom j j') :
    C.cohomHom (p (i, j)) (p (i', j')) := X.mapCohomology (crossProduct x y)

end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! Beck-Chevalley test and span conversion. -/

open Function

variable {U X Y Z : Type} {A : IndexedCategory U} {B : IndexedCategory X} {C : IndexedCategory Y}
  {D : IndexedCategory Z}

/-- A right adjoint in kernels, via counit. -/
structure RightAdjoint {t : U → Y} (T : QuasiFunctor A C t) where
  bimodule : Morita.Bimodule C A
  counit : DerivedMap (bimodule ⊚ T.bimodule) C.diagonal
  counit_bijective (u y) :
    Bijective (fun w : bimodule.cohomology y u => counit.cohomMap (w ⋈ T.mark u))

def RightAdjoint.eval {t : U → Y} {T : QuasiFunctor A C t} (r : RightAdjoint T) {u y}
    (w : r.bimodule.cohomology y u) :
    C.cohomHom (t u) y :=
  r.counit.cohomMap (w ⋈ T.mark u)

def QuasiFunctor.column {j : Y → Z} (J : QuasiFunctor C D j) (y z) :
    CohomologyMap (D.homComplex z (j y)) (J.bimodule.c y z) :=
  .atLeft (J.bimodule.pairRight ..) (J.degree_mark y)

variable {s : U → X} {t : U → Y} {i : X → Z} {j : Y → Z}

set_option genInjectivity false

structure QuasiFunctorSquare (S : QuasiFunctor A B s) (T : QuasiFunctor A C t)
    (I : QuasiFunctor B D i) (J : QuasiFunctor C D j) where
  cell : ∀ u, D.cohomHom (i (s u)) (j (t u))
  via : (S.compose I).Comparison (T.compose J) cell

namespace QuasiFunctorSquare

variable {S : QuasiFunctor A B s} {T : QuasiFunctor A C t} {I : QuasiFunctor B D i}
  {J : QuasiFunctor C D j}
variable (k : QuasiFunctorSquare S T I J) (r : RightAdjoint T)

def compositeEquivalence :
    DerivedEquivalence (S.bimodule ⊚ I.bimodule) (T.bimodule ⊚ J.bimodule) := k.via.eqv

def comparison : DerivedMap ((r.bimodule ⊚ S.bimodule) ⊚ I.bimodule) (C.diagonal ⊚ J.bimodule) :=
  ((((barAssociator ..).symm.trans (k.compositeEquivalence.prepend _)).trans
        (barAssociator ..)).toDerivedMap).trans
    (r.counit.append J.bimodule)

def unitEvaluation (J : QuasiFunctor C D j) (y z) :
    CohomologyMap ((C.diagonal ⊚ J.bimodule).c y z) (D.homComplex z (j y)) :=
  ((C.identity.compose J).column y z).inv ((C.identity.compose J).universal ..)

def mateMap {x y} :
    CohomologyMap ((r.bimodule ⊚ S.bimodule).c y x) (D.homComplex (i x) (j y)) :=
  (unitEvaluation J y _).comp ((k.comparison r).cohomMap.comp
    (.atRight (Bimodule.insertPair ..) (I.degree_mark x)))

def Exact : Prop :=
  ∃ r : RightAdjoint T, ∀ x y, Bijective (k.mateMap r (x := x) (y := y))

lemma unitEvaluation_out (J : QuasiFunctor C D j) {y y' z}
    (v : C.diagonal.cohomology y y') (a : D.cohomHom z (j y')) :
    unitEvaluation J y z (v ⋈ J.mark y' ◁ a) = J.mapCohomology (i := y') (i' := y) v ⋄ a := by
  let g : C.cohomHom y' y := v
  have e : C.diagonalUnit y ◁ g = v := by
    change C.one y ⋄ g = g
    simp
  change unitEvaluation J y z (v ⋈ J.mark y' ◁ a) = J.mapCohomology g ⋄ a
  rw [← e, barPairing_balance, ←actions_commute, ← J.lift_mark, rightAction_assoc,
      ←barPairing_rightAction]
  exact CohomologyMap.inv_apply ((C.identity.compose J).column y z) _ _

end QuasiFunctorSquare

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
set_option genInjectivity false

/-- Lift an endomorphism at the second coordinate. -/
def tensorIdLeft {X Y : Type} (D : IndexedCategory X) (E : IndexedCategory Y)
    (x : X) {y} (a : E.cohomHom y y) : (D ⊠ E).cohomHom (x, y) (x, y) :=
  crossProduct (D.one x) a

structure ActionSquare
    {I X Y X' Y' Z : Type}
    {D : IndexedCategory X} {E : IndexedCategory Y} {D' : IndexedCategory X'}
      {E' : IndexedCategory Y'}
    {B : IndexedCategory Z} {A : IndexedCategory I}
    {i : X × Y → Z} {j : X' × Y' → Z} {s : I × Y' → Y}
    (L : QuasiFunctor (D ⊠ E) B i) (L' : QuasiFunctor (D' ⊠ E') B j)
    (act : QuasiFunctor (A ⊠ E') E s) where
  leftObj : X × (I × Y') → X'
  rightAction : QuasiFunctor (D ⊠ (A ⊠ E')) (D ⊠ E)
    (fun p => (p.1, s p.2))
  leftAction : QuasiFunctor (D ⊠ (A ⊠ E')) (D' ⊠ E')
    (fun p => (leftObj p, p.2.2))
  square : QuasiFunctorSquare rightAction leftAction L L'
  exact_square : square.Exact
  rightAction_tensorId (x a y) (b : E'.cohomHom y y) (g : Homogeneous 0 b) :
    rightAction.mapCohomology (tensorIdLeft D _ x (tensorIdLeft A E' a b)) =
      tensorIdLeft D E x (act.mapCohomology₂ (A.one a) b)
  leftAction_tensorId (x a y) (b : E'.cohomHom y y) (g : Homogeneous 0 b) :
    leftAction.mapCohomology (tensorIdLeft D _ x (tensorIdLeft A E' a b)) =
      tensorIdLeft D' E' (leftObj (x, a, y)) b

end

end OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {U V X Y Z : Type} {A : IndexedCategory U} {B : IndexedCategory V} {C : IndexedCategory X}
  {D : IndexedCategory Y}

lemma Homogeneous.quantumShift {P : Morita.Bimodule A B} {i j r} {x : P.cohomology i j}
    (hx : Homogeneous r x) (t : ℤ) :
    Homogeneous (r + (0, t)) (P.shiftQClass t x) := by
  change Homogeneous (_ - (0, t)) x
  rwa [add_sub_cancel_right]

variable {f : V → X} {F : QuasiFunctor B C f}

namespace RightAdjoint
variable (r : RightAdjoint F)

def evaluate {i j} : CohomologyMap (r.bimodule.c j i) (C.homComplex (f i) j) :=
  r.counit.cohomMap.comp (.atRight (Bimodule.insertPair ..) (F.degree_mark i))

lemma evaluate_eq {i j} (x : r.bimodule.cohomology j i) :
    r.evaluate x = r.counit.cohomMap (x ⋈ F.mark i) := rfl

lemma evaluate_bijective {i j} : Function.Bijective (r.evaluate (i := i) (j := j)) := by
  rw [funext (r.evaluate_eq (i := i) (j := j))]
  exact r.counit_bijective i j

def generator (i) : r.bimodule.cohomology (f i) i :=
  r.evaluate.inv r.evaluate_bijective (C.one _)

lemma generator_gr (i) : Homogeneous 0 (r.generator i) :=
  (r.evaluate.inv r.evaluate_bijective).map_degree (C.one_degree _)

lemma generator_contract (i) :
    r.counit.cohomMap (r.generator i ⋈ F.mark i) = C.diagonalUnit (f i) := by
  rw [← r.evaluate_eq]
  exact r.evaluate.apply_inv r.evaluate_bijective (C.one _)

lemma generator_turn {i j} (g : B.cohomHom i j) :
    F.mapCohomology g ▷ r.generator i = r.generator j ◁ g := by
  apply (r.counit_bijective ..).1
  dsimp only
  rw [barPairing_balance, ← F.lift_mark, ← barPairing_rightAction, ← barPairing_leftAction,
      Zigzag.leftAction, Zigzag.rightAction, generator_contract, generator_contract]
  change F.mapCohomology g ⋄ C.one _ = C.one _ ⋄ F.mapCohomology g
  simp

end RightAdjoint

/-- Assembly using comparison `DerivedEquivalence`. -/
structure ShiftedPairing (t : ℤ) (P : Morita.Bimodule A C) (r : RightAdjoint F)
    (Q : Morita.Bimodule B D) (H : Morita.Bimodule A D) where
  equivalence : DerivedEquivalence ((P ⊚ r.bimodule ⊚ Q).shiftQ t) H

namespace ShiftedPairing
variable {t : ℤ} {P : Morita.Bimodule A C} {Q : Morita.Bimodule B D} {H : Morita.Bimodule A D}
variable {r : RightAdjoint F} (b : ShiftedPairing t P r Q H)

def pair {i n j} (x : P.cohomology i (f n)) (y : Q.cohomology n j) : H.cohomology i j :=
  b.equivalence.cohomMap ((P ⊚ r.bimodule ⊚ Q).shiftQClass t (x ⋈ r.generator n ⋈ y))

lemma pair_degree {i n j} {x : P.cohomology i (f n)} {y : Q.cohomology n j} {g h}
    (gx : Homogeneous g x)
    (gy : Homogeneous h y) : Homogeneous (g + h + (0, t)) (b.pair x y) := by
  have m := (r.generator_gr n).barPairing gy
  rw [zero_add] at m
  exact b.equivalence.cohomMap.map_degree ((gx.barPairing m).quantumShift t)

lemma pair_turn {i m n j} (x : P.cohomology i (f n)) (y : Q.cohomology m j) (g : B.cohomHom m n) :
    b.pair (x ◁ F.mapCohomology g) y = b.pair x (g ▷ y) := by
  unfold pair
  rw [barPairing_balance, barPairing_leftAction, r.generator_turn, barPairing_balance]

end ShiftedPairing

variable {pair : U × V → X}
namespace QuasiFunctor
variable (a : QuasiFunctor (A ⊠ B) C pair) (h : Morita.LeftModule C)

def pullbackBimodule : Morita.Bimodule A B.op := (a.bimodule ⊚ h).split ()

def intoPullback {i j} :
    CohomologyMap (h.c (pair (i, j)) ()) ((a.pullbackBimodule h).c i j) := a.pull h

lemma intoPullback_bij {i j} : Function.Bijective (a.intoPullback h (i := i) (j := j)) :=
  a.pull_bij h (i, j) ()

def evalPullback {i j} : CohomologyMap ((a.pullbackBimodule h).c i j) (h.c (pair (i, j)) ()) :=
  (a.intoPullback h).inv (a.intoPullback_bij h)

@[simp] lemma intoPullback_evalPullback {i j} (x : (a.pullbackBimodule h).cohomology i j) :
    a.intoPullback h (a.evalPullback h x) = x :=
  (a.intoPullback h).apply_inv (a.intoPullback_bij h) x

@[simp] lemma evalPullback_intoPullback {i j} (x : h.cohomology (pair (i, j)) ()) :
    a.evalPullback h (a.intoPullback h x) = x :=
  (a.intoPullback h).inv_apply (a.intoPullback_bij h) x

end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C D : DGAlgebra}

abbrev QuasiFunctor.pointedBimodule (F : AlgebraMorphism A B) := F.pointedAt ()

abbrev RightAdjoint.pointedBimodule {F : AlgebraMorphism A B} (r : RightAdjoint F) :
    PointedBimodule B A () () :=
  ⟨_, r.generator (), r.generator_gr ()⟩

def UniversalPairingIso (P : PointedBimodule A B () ()) : Prop :=
  ∀ M : Morita.RightModule A, Function.Bijective (P.pairRight M)

lemma UniversalPairingIso.cofiberBound {P : PointedBimodule A B () ()} (p : UniversalPairingIso P)
    (n) :
    P.CofiberBound n := fun M _ _ => ConeBound.of_bij (p M)

lemma ConeBound.of_bijective_square {U V W X : Cochain} {n} {p : CohomologyMap U V}
    {u : CohomologyMap V W}
    {f : CohomologyMap X W} {g : CohomologyMap U X} (hp : ConeBound n p) (e : Function.Bijective u)
    (a : Function.Bijective f) (h : ∀ x, u (p x) = f (g x)) : ConeBound n g :=
  (hp.comp (ConeBound.of_bij e)).post (ConeBound.of_bij (f.inv_bijective a)) fun x =>
    (congrArg (f.inv a) (h x)).trans (f.inv_apply a _)

lemma UniversalPairingIso.cancel {P : PointedBimodule A B () ()} {Q : PointedBimodule B C () ()}
    (q : UniversalPairingIso Q)
    {n} (pq : (P.comp Q).CofiberBound n) :
    P.CofiberBound n := by
  intro M _ s
  exact (pq s).of_bijective_square ((barAssociator M P.bimodule Q.bimodule).bijective () ())
    (q _) fun x =>
    barAssociator_pair x P.point Q.point

/-- One-sided base change. -/
def OneSidedBaseChange (S : AlgebraMorphism A B) (T : AlgebraMorphism A C) (I : AlgebraMorphism B D)
    (J : AlgebraMorphism C D) :
    Prop :=
  ∃ (t : RightAdjoint T) (i : RightAdjoint I),
    UniversalPairingIso t.pointedBimodule ∧ UniversalPairingIso i.pointedBimodule ∧
      Nonempty (PointedEquivalence (t.pointedBimodule.comp S.pointedBimodule)
        (J.pointedBimodule.comp i.pointedBimodule))

theorem OneSidedBaseChange.strict {S : AlgebraMorphism A B} {T : AlgebraMorphism A C}
    {I : AlgebraMorphism B D} {J : AlgebraMorphism C D}
    (e : OneSidedBaseChange S T I J) (h : LeftStrict S) : LeftStrict J := by
  obtain ⟨t, i, a, b, ⟨p⟩⟩ := e
  exact b.cancel (((a.cofiberBound 1).comp h).equiv p)

/-- Square allowing both transports. -/
structure BaseChangeSquare (S : AlgebraMorphism A B) (T : AlgebraMorphism A C)
    (I : AlgebraMorphism B D) (J : AlgebraMorphism C D) :
    Prop where
  commutes : Nonempty ((S.compose I).MarkedIso (T.compose J))
  horizontal : OneSidedBaseChange S T I J
  vertical : OneSidedBaseChange T S J I

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable (A B : DGAlgebra)

scoped infixr:70 " ▪ " => DGAlgebra.tensor

def includeLeft : AlgebraMorphism A (A ▪ B) :=
  (toQuasiFunctor (A.leftFactor B ())).endAt ()

def includeRight : AlgebraMorphism B (A ▪ B) :=
  (toQuasiFunctor (A.rightFactor B ())).endAt ()

variable {A B} {C D : DGAlgebra}

abbrev PointedBimodule.left (p : PointedBimodule A B () ()) : PointedLeftModule A () :=
  p.restrict (.id _) (B.scalar ()) () ()

abbrev PointedBimodule.right (p : PointedBimodule A B () ()) : PointedRightModule B () :=
  p.restrict (A.scalar ()) (.id _) () ()

def PointedBimodule.tensor (p : PointedBimodule A C () ()) (q : PointedBimodule B D () ()) :
    PointedBimodule (A ▪ B) (C ▪ D) () () :=
  (p.externalTensor q).restrict ((A ⊠ B).inclusionFunctor _) ((C ⊠ D).inclusionFunctor _) () ()

def tensorLeftModules (p : PointedLeftModule A ()) (q : PointedLeftModule B ()) :
    PointedLeftModule (A ▪ B) () :=
  (p.tensor q).left

lemma RightAdjoint.basePoint {F : AlgebraMorphism A B} (r : RightAdjoint F)
    (x : r.bimodule.cohomology () ()) (y : A.cohomHom () ()) :
    r.evaluate (x ◁ y) = r.evaluate x ⋄ F.mapCohomology y := by
  rw [RightAdjoint.evaluate_eq, barPairing_balance, ← F.lift_mark, ← barPairing_rightAction, Zigzag.rightAction]; rfl

abbrev envelopingAlgebra (A : DGAlgebra) := A ▪ A.op

/-- Regular-diagonal checks at cohomology. -/
structure Diagonal (A : DGAlgebra) where
  module : PointedLeftModule (envelopingAlgebra A) ()
  action_bijective : Function.Bijective fun x : A.cohomHom () () =>
    (includeLeft A A.op).mapCohomology x ▷ module.point
  balance (x : A.cohomHom () ()) :
    (includeLeft A A.op).mapCohomology x ▷ module.point = (includeRight A A.op).mapCohomology (i := ()) (i' := ()) x ▷ module.point

variable {I : Type}

def tensorList (g : I → DGAlgebra) : List I → DGAlgebra
  | [] => scalarAlgebra
  | i::l => g i ▪ tensorList g l

def tensorMapList {g k : I → DGAlgebra} (F : ∀ i, AlgebraMorphism (g i) (k i)) :
    ∀ l, AlgebraMorphism (tensorList g l) (tensorList k l)
  | [] => scalarAlgebra.identity
  | i::l => AlgebraMorphism.prod (F i) (tensorMapList F l)

def includeFactorList (g : I → DGAlgebra) (i : I) :
    ∀ l, i ∈ l → AlgebraMorphism (g i) (tensorList g l)
  | [], h => by exfalso; cases h
  | j::l,h => by
    classical
    by_cases t : i = j
    · subst j
      exact includeLeft _ _
    exact (includeFactorList g i l ((List.mem_cons.mp h).resolve_left t)).compose (includeRight _ _)

variable [Fintype I]

def tensorFamily (g : I → DGAlgebra) := tensorList g Finset.univ.toList

def tensorMapFamily {g k : I → DGAlgebra} (F : ∀ i, AlgebraMorphism (g i) (k i)) :
    AlgebraMorphism (tensorFamily g) (tensorFamily k) := tensorMapList F _

def includeFactor (g : I → DGAlgebra) (i) : AlgebraMorphism (g i) (tensorFamily g) :=
  includeFactorList g i Finset.univ.toList (by simp)

abbrev tensorPower (A : DGAlgebra) (I : Type) [Fintype I] := tensorFamily fun _ : I => A

abbrev includePowerFactor (A : DGAlgebra) (i : I) : AlgebraMorphism A (tensorPower A I) :=
  includeFactor (fun _ => A) i

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita

open Function

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i : I}
  {f : I → J}

def CategoryTheory.BigradedDG.Morita.LocallyNilpotent {X : Type} [Zero X] (f : X → X) : Prop :=
  ∀ x : X, ∃ n, f^[n] x = 0

/-- Right action by a fixed element. -/
def CategoryTheory.BigradedDG.Morita.Bimodule.rightEndAction {I J : Type}
    {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    (P : Morita.Bimodule A B) (i) {j} (v : B.cohomHom j j) : P.cohomology i j → P.cohomology i j :=
  fun x => x ◁ v

def CategoryTheory.BigradedDG.Morita.IndexedCategory.LocallyNilpotentCommutator {I : Type}
    (A : Morita.IndexedCategory I) {i j} (u : A.cohomHom i i) (v : A.cohomHom j j) :
    Prop :=
  Morita.LocallyNilpotent (fun x : A.cohomHom i j => v ⋄ x - x ⋄ u)

set_option genInjectivity false
structure Geometry.ExoticSphere.Detection.PairingPullback (F : Morita.QuasiFunctor A B f)
    (S : Geometry.ExoticSphere.Detection.MarkedPairing A i)
    (T : Geometry.ExoticSphere.Detection.MarkedPairing B (f i)) where
  right : Morita.PointedEquivalence (S.east.comp (F.pointedAt i)) T.east
  left : Morita.PointedEquivalence S.west ((F.pointedAt i).comp T.west)
  map_trace : F.mapCohomology S.trace.val = T.trace.val

namespace Geometry.ExoticSphere.Detection.PairingPullback
variable {F : Morita.QuasiFunctor A B f} {S : MarkedPairing A i} {T : MarkedPairing B (f i)}
  (b : PairingPullback F S T)

def pairingMap : Morita.DerivedEquivalence S.bimodule T.bimodule :=
  (b.left.map.prepend _).trans ((Morita.barAssociator ..).trans (b.right.map.append _))

theorem pairingMap_apply (z : A.cohomHom i i) :
    b.pairingMap.cohomMap ((S.east.point ◁ z) ⋈ S.west.point) =
      (T.east.point ◁ F.mapCohomology z) ⋈ T.west.point := by
  rw [pairingMap, Morita.Zigzag.trans_cohomMap, Morita.Zigzag.trans_cohomMap,
      Morita.Zigzag.prepend_barPairing, b.left.map_point]
  dsimp only [Morita.PointedBimodule.comp, Morita.QuasiFunctor.pointedAt]
  rw [Morita.barAssociator_pair, Morita.Zigzag.append_barPairing, Morita.barPairing_balance,
      ← F.lift_mark, ← Morita.barPairing_rightAction,
      Morita.Zigzag.rightAction]
  congr 2
  exact congrArg (fun x => x ◁ F.mapCohomology z) b.right.map_point

def classMap : ClassMap T S where
  map := b.pairingMap.symm.cohomMap
  map_vacuum := by
    have e := b.pairingMap_apply (A.one i)
    rw [F.mapCohomology_one, Morita.rightAction_one, Morita.rightAction_one] at e
    change b.pairingMap.cohomMap S.vacuum = T.vacuum at e
    rw [← e, b.pairingMap.symm_apply]
  map_marked := by
    have e := b.pairingMap_apply S.trace.val
    rw [b.map_trace] at e
    change b.pairingMap.cohomMap S.marked = T.marked at e
    rw [← e, b.pairingMap.symm_apply]

end Geometry.ExoticSphere.Detection.PairingPullback

abbrev CategoryTheory.BigradedDG.Morita.restrictRight (f : I → J) (i)
    (P : Morita.PointedRightModule B (f i)) :
    Morita.PointedRightModule (B.restrict f) i :=
  Morita.PointedBimodule.restrict (.id _) (B.inclusionFunctor f) () i P

abbrev CategoryTheory.BigradedDG.Morita.restrictLeft (f : I → J) (i)
    (P : Morita.PointedLeftModule B (f i)) :
    Morita.PointedLeftModule (B.restrict f) i :=
  Morita.PointedBimodule.restrict (B.inclusionFunctor f) (.id _) i () P

abbrev CategoryTheory.BigradedDG.Morita.restrictClass (f : I → J) (i)
    (z : Morita.DegreeZeroClass B (f i)) :
    Morita.DegreeZeroClass (B.restrict f) i :=
  ⟨z.val, z.degree⟩

abbrev Geometry.ExoticSphere.Detection.MarkedPairing.restrict (f : I → J) (i)
    (S : Geometry.ExoticSphere.Detection.MarkedPairing B (f i)) :
    Geometry.ExoticSphere.Detection.MarkedPairing (B.restrict f) i :=
  ⟨Morita.restrictRight f i S.east, Morita.restrictLeft f i S.west,
      Morita.restrictClass f i S.trace⟩

structure CategoryTheory.BigradedDG.Morita.SupportedKernel (f : I → J)
    (P N : Morita.RightModule B) :
    Prop where
  vanishes_on_image i : Subsingleton (N.cohomology () (f i))
  inherits_nilpotence {j} (v : B.cohomHom j j) :
    Morita.LocallyNilpotent (P.rightEndAction () v) →
    (∀ i, B.LocallyNilpotentCommutator v (0 : B.cohomHom (f i) (f i))) →
    Morita.LocallyNilpotent (N.rightEndAction () v)

def CategoryTheory.BigradedDG.Morita.DetectsSupportedKernel (f : I → J) (P : Morita.RightModule B) :
    Prop :=
  ∀ (N) (_ : Morita.SupportedKernel f P N) (j), Subsingleton (N.cohomology () j)

structure CategoryTheory.BigradedDG.Morita.RightExtensionEquivalence (f : I → J) (i)
    (P : Morita.PointedRightModule B (f i)) where
  ext : Morita.PointedEquivalence ((Morita.restrictRight f i P).comp ((B.inclusion f).pointedAt i)) P
  app (a) (x : (Morita.restrictRight f i P).bimodule.cohomology () a) :
    ext.map.cohomMap (x ⋈ (B.inclusion f).mark a) = x

structure CategoryTheory.BigradedDG.Morita.LeftRestrictionEquivalence (f : I → J) (i)
    (P : Morita.PointedLeftModule B (f i)) where
  ext : Morita.PointedEquivalence (Morita.restrictLeft f i P) (((B.inclusion f).pointedAt i).comp P)
  app (a) (x : (Morita.restrictLeft f i P).bimodule.cohomology a ()) :
    ext.map.cohomMap x = (B.inclusion f).mark a ⋈ (show P.bimodule.cohomology (f a) () from x)

structure CategoryTheory.BigradedDG.Morita.RestrictionCalculus where
  extendRight {I J : Type} {B : Morita.IndexedCategory J} (f : I → J) (i) (P : Morita.PointedRightModule B (f i)) :
    Morita.DetectsSupportedKernel f P.bimodule → Morita.RightExtensionEquivalence f i P
  restrictLeft {I J : Type} {B : Morita.IndexedCategory J} (f : I → J) (i) (P : Morita.PointedLeftModule B (f i)) :
    Morita.LeftRestrictionEquivalence f i P

lemma CategoryTheory.BigradedDG.Morita.IndexedCategory.inclusion_apply
    (B : Morita.IndexedCategory J) (f : I → J) {i k} (x : (B.restrict f).cohomHom i k) :
    (B.inclusion f).mapCohomology x = x := by
  refine (Morita.toQuasiFunctor_cohomology (B.inclusionFunctor f) _ _ x).trans ?_
  obtain ⟨_, _, rfl⟩ := ((B.restrict f).homComplex ..).surj x
  rfl

def CategoryTheory.BigradedDG.Morita.RestrictionCalculus.pullback (p : Morita.RestrictionCalculus)
    (f : I → J) (i) (S : Geometry.ExoticSphere.Detection.MarkedPairing B (f i))
    (h : Morita.DetectsSupportedKernel f S.east.bimodule) :
    Geometry.ExoticSphere.Detection.PairingPullback (B.inclusion f) (S.restrict f i) S where
  right := (p.extendRight f i S.east h).ext
  left := (p.restrictLeft f i S.west).ext
  map_trace := B.inclusion_apply _ _

lemma CategoryTheory.BigradedDG.Morita.LocallyNilpotent.vanishes {X : Type} [Zero X] {f : X → X}
    (h : Morita.LocallyNilpotent f)
    (z : f 0 = 0) (i : Injective f) : Subsingleton X := by
  have : ∀ x, x = (0 : X) := by
    intro x
    obtain ⟨n, e⟩ := h x
    exact i.iterate n (e.trans (iterate_fixed z n).symm)
  exact ⟨fun a b => (this a).trans (this b).symm⟩

lemma CategoryTheory.BigradedDG.Morita.Bimodule.rightEndAction_zero (P : Morita.Bimodule A B) (i)
    {j} (v : B.cohomHom j j) :
    P.rightEndAction i v 0 = 0 := by
  rw [rightEndAction, map_zero]
  exact LinearMap.zero_apply _

lemma CategoryTheory.BigradedDG.Morita.CohomologyIso.subsingleton_of_iso (N : Morita.RightModule A)
    {k} (u : Morita.CohomologyIso A i k)
    (h : Subsingleton (N.cohomology () k)) : Subsingleton (N.cohomology () i) := by
  constructor
  intro x y
  have e : (x ◁ u.inv) ◁ u.val = (y ◁ u.inv) ◁ u.val :=
    congrArg (fun z => z ◁ u.val) (h.allEq _ _)
  rwa [Morita.rightAction_assoc, Morita.rightAction_assoc, u.inverse_laws.2, Morita.rightAction_one,
      Morita.rightAction_one] at e

end

end OAI

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

structure EvenCentralFamily (A : IndexedCategory I) (d : Degree) where
  val (i) : A.cohomHom i i
  degree i : Homogeneous d (val i)
  even : Even d.1
  comm {i j} (f : A.cohomHom i j) : val j ⋄ f = f ⋄ val i

structure ScalarAction (X : Cochain) where
  R : Type
  [ring : CommRing R]
  [alg : _root_.Algebra ℂ R]
  action : R →ₐ[ℂ] Module.End ℂ (Cohomology X)

attribute [instance] ScalarAction.ring ScalarAction.alg

variable {L : Type} {d : L → Degree}

structure ScalarRealization (v : ∀ a, EvenCentralFamily A (d a)) (P : Morita.RightModule A) (i : I)
    extends ScalarAction (P.c () i) where
  scalar : L → R
  action_eq a (x : P.cohomology () i) : action (scalar a) x = x ◁ (v a).val i

def ScalarRealization.CharacterTest {v : ∀ a, EvenCentralFamily A (d a)} {P : Morita.RightModule A}
    {i}
    (h : ScalarRealization v P i) (Q : Morita.Bimodule A B) (j : J) (z : L) : Prop :=
  ∀ {k : Type} [Field k] [_root_.Algebra ℂ k] (χ : h.R →ₐ[ℂ] k),
    (∀ r, LocallyNilpotent (h.action r) → χ r = 0) →
    (∀ a b, d a = d b →
      (∀ i (x : Q.cohomology i j), (v a).val i ▷ x = (v b).val i ▷ x) →
      χ (h.scalar a) = χ (h.scalar b)) →
    χ (h.scalar z) = 0

def BarNilpotenceCriterion : Prop :=
  ∀ {I J L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {d : L → Degree}
    (v : ∀ a, EvenCentralFamily A (d a))
    (P : Morita.RightModule A) (Q : Morita.Bimodule A B) (j) (z : L)
    (u : B.cohomHom j j),
    Homogeneous (d z) u →
    (∀ i (x : Q.cohomology i j), (v z).val i ▷ x = x ◁ u) →
    (∀ i, ∃ h : ScalarRealization v P i, h.CharacterTest Q j z) →
    LocallyNilpotent ((P ⊚ Q).rightEndAction () u)

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! Cohomology-level test for enhanced localization by families of denominators. We use even,
δ-zero denominators. -/

variable {I J : Type} {A B : IndexedCategory I} {C : IndexedCategory J}

abbrev EndFamily (A : IndexedCategory I) := ∀ i, CohomologyEnd A i

structure OreSystem (S : Set (EndFamily A)) : Prop where
  one_mem : 1 ∈ S
  mul_mem {s t} : s ∈ S → t ∈ S → s*t ∈ S
  comm {s t} : s ∈ S → t ∈ S → s*t = t*s
  degree {s} : s ∈ S → ∃ n : ℤ, ∀ i, Homogeneous (2*n, -(2*n)) (s i).val
  locallyNilpotent {s} : s ∈ S → ∀ i j, A.LocallyNilpotentCommutator (s i).val (s j).val

structure FractionCriterion {D X Y : Type} [Zero X] [Zero Y]
    (S : Set D) (act : D → X → X) (act' : D → Y → Y)
    (f : X → Y) : Prop where
  action_bijective (s) : s ∈ S → Function.Bijective (act' s)
  kernel_torsion (x) : f x = 0 → ∃ s ∈ S, act s x = 0
  clearsDenominators (y) : ∃ s ∈ S, ∃ x, act' s y = f x

def InvertsAll {f : I → J} (S : Set (EndFamily A)) (F : QuasiFunctor A C f) : Prop :=
  ∀ s ∈ S, ∀ i, IsUnit (F.onEnd i (s i))

structure IsLocalization (S : Set (EndFamily A)) (F : QuasiFunctor A B id) : Prop where
  ore : OreSystem S
  inverts : InvertsAll S F
  post (i j) : FractionCriterion S
    (fun s x => (s j).val ⋄ x)
    (fun s x => F.mapCohomology (s j).val ⋄ x)
    (fun x : A.cohomHom i j => F.mapCohomology x)

structure Localization {I : Type} {A : IndexedCategory I} (S : Set (EndFamily A)) where
  target : IndexedCategory I
  map : QuasiFunctor A target id
  isLocalization : IsLocalization S map

def constantFamilies {A : DGAlgebra} (s : Set (CohomologyEnd A ())) : Set (EndFamily A) :=
  {d | d () ∈ s}

attribute [local irreducible] QuasiFunctor.compose
set_option genInjectivity false

structure LocalizationLift (F : QuasiFunctor A B id) {g : I → J} (G : QuasiFunctor A C g) where
  lift : QuasiFunctor B C g
  commutes : (F.compose lift).MarkedIso G

structure BimoduleFractions {I : Type} {A B : IndexedCategory I} (S : Set (EndFamily A))
    (F : QuasiFunctor A B id) : Prop where
  pre (i j) : FractionCriterion S
    (fun s x => x ⋄ (s i).val)
    (fun s x => x ⋄ F.mapCohomology (s i).val)
    (fun x : A.cohomHom i j => F.mapCohomology x)
  left {J : Type} {C : IndexedCategory J} (P : Morita.Bimodule A C) (r : RightAdjoint F) (i j) :
    FractionCriterion S
      (fun s x => (s i).val ▷ x)
      (fun s x => F.mapCohomology (s i).val ▷ x)
      (fun x : P.cohomology i j => r.generator i ⋈ x)
  right {J : Type} {C : IndexedCategory J} (P : Morita.Bimodule C A) (j i) :
    FractionCriterion S
      (fun s x => x ◁ (s i).val)
      (fun s x => x ◁ F.mapCohomology (s i).val)
      (fun x : P.cohomology j i => x ⋈ F.mark i)

set_option genInjectivity false
structure FractionCalculus where
  localize {I : Type} {A : IndexedCategory I} (S : Set (EndFamily A)) (h : OreSystem S) : Localization S
  bimoduleFractions {I : Type} {A B : IndexedCategory I} {S : Set (EndFamily A)} {F : QuasiFunctor A B id} :
    IsLocalization S F → BimoduleFractions S F
  extendAlong {I J : Type} {A B : IndexedCategory I} {C : IndexedCategory J} {g : I → J}
    {S : Set (EndFamily A)} {F : QuasiFunctor A B id} (h : IsLocalization S F)
    (G : QuasiFunctor A C g) (inv : InvertsAll S G) :
    LocalizationLift F G

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

lemma locallyNilpotent_iff {V : Type} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) :
    BigradedDG.LocallyNilpotent f ↔ Morita.LocallyNilpotent f := by
  simp only [Morita.LocallyNilpotent, BigradedDG.LocallyNilpotent, Killed, Module.End.pow_apply]

lemma locallyNilpotent_neg {V : Type} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (h : Morita.LocallyNilpotent fun x => -f x) : Morita.LocallyNilpotent f := by
  apply (locallyNilpotent_iff f).mp
  have h := (locallyNilpotent_iff (-f)).mpr h
  intro x
  obtain ⟨n, e⟩ := h x
  refine ⟨n, ?_⟩
  rcases Nat.even_or_odd n with hn | hn
  · rwa [hn.neg_pow] at e
  · rwa [hn.neg_pow, LinearMap.neg_apply, neg_eq_zero] at e

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

/-- Near zero means precomposition itself locally nilpotent. -/
lemma locallyNilpotent_precomp {i j} {v : A.cohomHom i i}
    (n : A.LocallyNilpotentCommutator v (0 : A.cohomHom j j)) : Morita.LocallyNilpotent
      (fun x : A.cohomHom i j => x ⋄ v) := by
  apply locallyNilpotent_neg (A.mul.flip v)
  unfold IndexedCategory.LocallyNilpotentCommutator at n
  simp only [map_zero, LinearMap.zero_apply, zero_sub] at n
  exact n

lemma locallyNilpotent_bar (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i) {k}
    (v : C.cohomHom k k)
    (n : ∀ j, Morita.LocallyNilpotent (Q.rightEndAction j v)) :
    Morita.LocallyNilpotent ((P ⊚ Q).rightEndAction i v) :=
  (locallyNilpotent_iff ((P ⊚ Q).rightAction.flip v)).mp
    ((Q.underlying.terminalAct k k).nil v (fun j => (locallyNilpotent_iff _).mpr (n j))
        (P.underlying.right i))

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {X : Type} [AddCommGroup X] [Module ℂ X]

structure NilpotentDifference (p q : Module.End ℂ X) : Prop where
  comm : ∀ x, p (q x) = q (p x)
  gap : LocallyNilpotent (p - q : Module.End ℂ X)

variable {p q : Module.End ℂ X}

lemma NilpotentDifference.symm (h : NilpotentDifference p q) : NilpotentDifference q p where
  comm x := (h.comm x).symm
  gap x := by
    obtain ⟨n, m⟩ := h.gap x
    refine ⟨n, ?_⟩
    have : ∀ i : ℕ, ((q-p : Module.End ℂ X)^[i]) x = ((p-q : Module.End ℂ X)^[i]) x ∨
        ((q-p : Module.End ℂ X)^[i]) x = -((p-q : Module.End ℂ X)^[i]) x := by
      intro i
      induction i with
      | zero => exact Or.inl rfl
      | succ i ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        rcases ih with a|a
        · exact Or.inr (by rw [a, LinearMap.sub_apply, LinearMap.sub_apply, neg_sub])
        · exact Or.inl (by rw [a, map_neg, LinearMap.sub_apply, LinearMap.sub_apply, neg_sub])
    simpa [m] using this n

lemma NilpotentDifference.ker (h : NilpotentDifference p q) (x : X) (z : q x = 0) :
    ∃ n, p^[n] x = 0 := by
  obtain ⟨n, m⟩ := h.gap x
  refine ⟨n, ?_⟩
  induction n generalizing x with
  | zero => exact m
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih _ (by rw [← h.comm, z, map_zero])
      (by rwa [iterate_succ_apply, LinearMap.sub_apply, z, sub_zero] at m)

lemma NilpotentDifference.sur (h : NilpotentDifference p q) (x : X) :
    ∃ n y, p^[n] x = q y := by
  have a : ∀ i, ∃ y, p^[i] x = q y + (p-q : Module.End ℂ X)^[i] x := by
    intro i
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨y, m⟩ := ih
      refine ⟨p y + (p-q : Module.End ℂ X)^[i] x, ?_⟩
      rw [iterate_succ_apply', m, map_add, h.comm, map_add, iterate_succ_apply',
          LinearMap.sub_apply,
          add_assoc, add_sub_cancel]
  obtain ⟨n, m⟩ := h.gap x
  obtain ⟨y, e⟩ := a n
  exact ⟨n, y, by rwa [m, add_zero] at e⟩

lemma NilpotentDifference.bij (h : NilpotentDifference p q) (hp : Bijective p) : Bijective q where
  left := by
    intro x y e
    obtain ⟨n, m⟩ := h.ker (x-y) (by rw [map_sub, e, sub_self])
    exact sub_eq_zero.mp ((hp.injective.iterate n) (by rw [iterate_fixed (map_zero p), m]))
  right := by
    have hh : Function.Commute p q := h.comm
    intro x
    obtain ⟨n, y, m⟩ := h.sur x
    obtain ⟨y, rfl⟩ := (hp.surjective.iterate n) y
    exact ⟨y, hp.injective.iterate n (by rw [hh.iterate_left n y, m])⟩

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i j : I}

lemma actions_nilpotentDifference {u : A.cohomHom i i} {v : A.cohomHom j j}
    (h : A.LocallyNilpotentCommutator u v) :
    NilpotentDifference (A.mul v) (A.mul.flip u) where
  comm x := (cohomComp_assoc v x u).symm
  gap := h

lemma map_nilpotentDifference {g : I → J} (F : QuasiFunctor A B g)
    (onto : Surjective (F.mapCohomology (i := i) (i' := j)))
    {u : A.cohomHom i i} {v : A.cohomHom j j} (h : A.LocallyNilpotentCommutator u v) :
    B.LocallyNilpotentCommutator (F.mapCohomology u) (F.mapCohomology v) := by
  have step : Semiconj F.mapCohomology (fun x => v ⋄ x - x ⋄ u)
      (fun x => F.mapCohomology v ⋄ x - x ⋄ F.mapCohomology u) :=
    fun _ => by rw [map_sub,F.mapCohomology_mul,F.mapCohomology_mul]
  intro y
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨n, m⟩ := h x
  exact ⟨n, by rw [← step.iterate_right n x, m, map_zero]⟩

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation
