import OAI.CategoryTheory.DG.Height
import OAI.CategoryTheory.DG.MoritaTensor
import OAI.Geometry.ExoticSphere.MeridianTrace.DotOperators

/-!
A quasi-isomorphism comparing derived tensors over two bases transfers the dot action through a
projective resolution.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

open OAI.CategoryTheory.DG.DGModule

variable {A B : DGCat}

structure TensorComparison (T : Morita.DGAlgebra) (i : A ⟶ B) where
  sourceRight : DGModule (opp.obj A)
  targetRight : CommutingRightModule T B
  rightMap : sourceRight ⟶ restrict (opp.map i) targetRight.R
  sourceLeft : DGModule A
  targetLeft : DGModule B
  leftMap : sourceLeft ⟶ restrict i targetLeft

namespace TensorComparison
variable {T : Morita.DGAlgebra} {i : A ⟶ B} (S : TensorComparison T i)

structure ProjectiveResolution (X : DGModule A) where
  src : DGModule A
  augmentation : src ⟶ X
  hProjective : ProjectivelyCofibrant src
  we : WeakEq augmentation

structure ResolutionPair where
  a : ProjectiveResolution S.sourceLeft
  b : ProjectiveResolution S.targetLeft
  comparisonMap : a.src ⟶ restrict i b.src
  square : comparisonMap ≫ (pull i).map b.augmentation = a.augmentation ≫ S.leftMap
  liftingProperty : LiftingProperty i comparisonMap

structure TensorTest (l : S.ResolutionPair) : Prop where
  freeCohomology : (S.targetRight.onTensor l.b.src).FreeCohomology
  we : WeakEq (balancedTensor.over S.rightMap l.comparisonMap)

def PassesTest : Prop := ∀ (l : S.ResolutionPair), S.TensorTest l

lemma projectiveResolution (X : DGModule A) :
    ∃ l : ProjectiveResolution X, TrivialFibration l.augmentation :=
  ⟨⟨_, augment.app X, (free_iff _).mp (cofibrant_replacement X), weakEq_augment X⟩,
      (trivialFib_iff _).mp (trivialFib_augment X)⟩

lemma liftingProperty {P : DGModule A} {Q : DGModule B}
    (w : (push i).obj P ⟶ Q) (hw : cof _ w) :
    LiftingProperty i ((pushPullAdj i).homEquiv _ _ w) := by
  intro X Y p hp a b e
  let a' := ((pushPullAdj i).homEquiv _ _).symm a
  have ha : (pushPullAdj i).homEquiv _ _ a' = a := Equiv.apply_symm_apply _ _
  have sq : CommSq a' w p b := ⟨((pushPullAdj i).homEquiv _ _).injective (by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, ha]
    exact e)⟩
  have := hw p ((trivialFib_iff _).mpr hp)
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  change _ ≫ (pull i).map _ = _
  rw [← Adjunction.homEquiv_naturality_right, sq.fac_left, ha]

lemma hp_liftingProperty {P : DGModule A} {Q : DGModule B}
    {v : P ⟶ restrict i Q} (h : LiftingProperty i v) (f : ProjectivelyCofibrant P) :
      ProjectivelyCofibrant Q := by
  intro X Y p hp b
  obtain ⟨a, e⟩ := f _ (TrivialFibration.pull i hp) (v ≫ (pull i).map b)
  obtain ⟨l, _, t⟩ := h p hp a b e
  exact ⟨l, t⟩

lemma feed (a : ProjectiveResolution S.sourceLeft) :
    ∃ l : S.ResolutionPair, l.a = a ∧ TrivialFibration l.b.augmentation := by
  obtain ⟨X, w, j, e, hw, hj⟩ := MorphismProperty.factorizationData (cof _) (trivialFib _)
    (((pushPullAdj i).homEquiv _ S.targetLeft).symm (a.augmentation ≫ S.leftMap))
  refine ⟨⟨a, ⟨X, j, hp_liftingProperty (liftingProperty w hw) a.hProjective, trivialFib_weakEq hj⟩,
    (pushPullAdj i).homEquiv _ _ w, ?_, liftingProperty w hw⟩, rfl, (trivialFib_iff _).mp hj⟩
  change _ ≫ (pull i).map j = _
  rw [← Adjunction.homEquiv_naturality_right, e, Equiv.apply_symm_apply]

lemma resolutionPair :
    ∃ l : S.ResolutionPair, TrivialFibration l.a.augmentation ∧
      TrivialFibration l.b.augmentation := by
  obtain ⟨a, h⟩ := projectiveResolution S.sourceLeft
  obtain ⟨l, rfl, h'⟩ := S.feed a
  exact ⟨l, h, h'⟩

variable {A' B' : DGCat} {i' : A' ⟶ B'} (S' : TensorComparison T i')

structure MoritaComparison (f : A ⟶ A') (g : B ⟶ B') where
  source_equivalence : MoritaEquivalence f
  target_equivalence : MoritaEquivalence g
  commutes : f ≫ i' = i ≫ g
  sourceLeft : S.sourceLeft ⟶ restrict f S'.sourceLeft
  targetLeft : S.targetLeft ⟶ restrict g S'.targetLeft
  sourceRight : S.sourceRight ⟶ restrict (opp.map f) S'.sourceRight
  targetRight : S.targetRight.R ⟶ restrict (opp.map g) S'.targetRight.R
  sourceLeft_quasiIso : WeakEq sourceLeft
  targetLeft_quasiIso : WeakEq targetLeft
  sourceRight_quasiIso : WeakEq sourceRight
  targetRight_quasiIso : WeakEq targetRight
  carries : S.targetRight.Carries S'.targetRight targetRight
  left : overCast commutes (overComp sourceLeft S'.leftMap) = overComp S.leftMap targetLeft
  right : overCast (congrArg opp.map commutes) (overComp sourceRight S'.rightMap) = overComp S.rightMap targetRight

private lemma cast_pre {f g : A ⟶ B} (e : f = g) {X Y : DGModule A} {Z : DGModule B}
    (x : X ⟶ Y) (y : Y ⟶ restrict f Z) :
    overCast e (x ≫ y) = x ≫ overCast e y := by cases e; rfl

private lemma cast_post {f g : A ⟶ B} (e : f = g)
    {X : DGModule A} {Y Z : DGModule B}
    (x : X ⟶ restrict f Y) (y : Y ⟶ Z) :
    overCast e x ≫ (pull g).map y = overCast e (x ≫ (pull f).map y) := by cases e; rfl

private lemma cast_zip {f g : A ⟶ B} (e : f = g) {X : DGModule A} {Y : DGModule B}
    {U : DGModule (opp.obj A)} {V : DGModule (opp.obj B)}
    (x : U ⟶ restrict (opp.map f) V) (y : X ⟶ restrict f Y) :
    balancedTensor.over x y = balancedTensor.over (overCast (congrArg opp.map e) x) (overCast e y) := by cases e; rfl

lemma comp_on_pairs {f : A ⟶ B} {g : B ⟶ B'}
    {X : DGModule A} {Y : DGModule B} {Z : DGModule B'}
    {U : DGModule (opp.obj A)} {V : DGModule (opp.obj B)} {W : DGModule (opp.obj B')}
    (x : U ⟶ restrict (opp.map f) V) (y : X ⟶ restrict f Y)
    (z : V ⟶ restrict (opp.map g) W) (t : Y ⟶ restrict g Z) :
    balancedTensor.over x y ≫ balancedTensor.over z t = balancedTensor.over (overComp x z)
      (overComp y t) :=
  balancedTensor.ext fun _ _ _ => by
    rw [Grassmann.map_comp, balancedTensor.over_balancedPair, balancedTensor.over_balancedPair,
        balancedTensor.over_balancedPair]
    simp only [Grassmann.send]
    erw [← Grassmann.map_comp, ← Grassmann.map_comp]
    rfl

namespace MoritaComparison
variable {S S'} {f : A ⟶ A'} {g : B ⟶ B'}
  (m : MoritaComparison S S' f g) (x : S.ResolutionPair) (y : S'.ResolutionPair)

include m

lemma across
    (a : x.a.src ⟶ restrict f y.a.src) (b : x.b.src ⟶ restrict g y.b.src)
    (wa : WeakEq a) (wb : WeakEq b)
    (w : overCast m.commutes (overComp a y.comparisonMap) = overComp x.comparisonMap b) :
    S.TensorTest x ↔ S'.TensorTest y := by
  have ta :=
    balancedTensor.weakEq_over m.source_equivalence (.inr x.a.hProjective)
      (.inr y.a.hProjective) m.sourceRight_quasiIso wa
  have cb :=
    balancedTensor.weakEq_over m.target_equivalence (.inr x.b.hProjective)
      (.inr y.b.hProjective) m.targetRight_quasiIso wb
  have one := (S.targetRight.onTensor_over m.carries b).freeCohomology_iff cb
  have two :
      WeakEq (balancedTensor.over S'.rightMap y.comparisonMap) ↔
        WeakEq (balancedTensor.over S.rightMap x.comparisonMap) := by
    rw [← ta.right, comp_on_pairs, cast_zip m.commutes]
    rw [w]
    erw [m.right, ← comp_on_pairs]
    exact cb.left
  exact ⟨fun k => ⟨one.mp k.freeCohomology, two.mpr k.we⟩,
    fun k => ⟨one.mpr k.freeCohomology, two.mp k.we⟩⟩

lemma bridge (ta : TrivialFibration y.a.augmentation) (tb : TrivialFibration y.b.augmentation) :
    S.TensorTest x ↔ S'.TensorTest y := by
  obtain ⟨a, e⟩ := x.a.hProjective _ (TrivialFibration.pull f ta) (x.a.augmentation ≫ m.sourceLeft)
  let k := overCast m.commutes (overComp a y.comparisonMap)
  have r :
      k ≫ (pull (i ≫ g)).map y.b.augmentation = x.a.augmentation ≫
        overComp S.leftMap m.targetLeft := by
    rw [cast_post, ← m.left, ← cast_pre]
    congr 1
    change (a ≫ (pull f).map y.comparisonMap) ≫ (pull f).map ((pull i').map y.b.augmentation) =
      x.a.augmentation ≫ m.sourceLeft ≫ (pull f).map S'.leftMap
    rw [Category.assoc, ← Functor.map_comp, y.square, Functor.map_comp,
      ← Category.assoc, e, Category.assoc]
  obtain ⟨b, w, t⟩ :=
    x.liftingProperty _ (TrivialFibration.pull g tb) k (x.b.augmentation ≫ m.targetLeft) (by
    refine r.trans ?_
    change x.a.augmentation ≫ S.leftMap ≫ (pull i).map m.targetLeft =
      x.comparisonMap ≫ (pull i).map (x.b.augmentation ≫ m.targetLeft)
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, x.square])
  refine m.across x y a b ?_ ?_ w.symm
  · have ha : WeakEq ((pull f).map y.a.augmentation) := fun i => y.a.we _
    rw [← ha.left, e]; exact x.a.we.comp m.sourceLeft_quasiIso
  · have hb : WeakEq ((pull g).map y.b.augmentation) := fun i => y.b.we _
    rw [← hb.left, t]; exact x.b.we.comp m.targetLeft_quasiIso

end MoritaComparison

def MoritaComparison.refl : MoritaComparison S S (𝟙 A) (𝟙 B) where
  source_equivalence := WeakEq.id A
  target_equivalence := WeakEq.id B
  commutes := rfl
  sourceLeft := 𝟙 _
  targetLeft := 𝟙 _
  sourceRight := 𝟙 _
  targetRight := 𝟙 _
  sourceLeft_quasiIso := WeakEq.id _
  targetLeft_quasiIso := WeakEq.id _
  sourceRight_quasiIso := WeakEq.id _
  targetRight_quasiIso := WeakEq.id _
  carries _ := intertwines_id _
  left := rfl
  right := rfl

lemma passesTest_iff (x : S.ResolutionPair) : S.PassesTest ↔ S.TensorTest x := by
  obtain ⟨y, ta, tb⟩ := S.resolutionPair
  exact ⟨fun h => h x, fun h z =>
    ((MoritaComparison.refl S).bridge z y ta tb).mpr (((MoritaComparison.refl S).bridge x y ta tb).mp h)⟩

variable {S S'}

theorem MoritaComparison.passesTest {f : A ⟶ A'} {g : B ⟶ B'}
    (m : MoritaComparison S S' f g) :
    S.PassesTest ↔ S'.PassesTest := by
  obtain ⟨x, _, _⟩ := S.resolutionPair
  obtain ⟨y, ta, tb⟩ := S'.resolutionPair
  rw [S.passesTest_iff x, S'.passesTest_iff y]
  exact m.bridge x y ta tb

end TensorComparison
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

open OAI.CategoryTheory.DG.Massey
open OAI.CategoryTheory.DG.DGModule (restrict pull)
open TensorComparison

abbrev weight : Degree := inputDegree + step

structure CentralElement (A : DGCat) where
  value (a) : A.homComplex a a
  homogeneous (a) : value a ∈ (A.homComplex a a).G weight
  central {a b} (x : A.homComplex a b) :
    (A.comp _ _ _).e (value b) x = (A.comp _ _ _).e x (value a)

variable {A B : DGCat}

namespace CentralElement
variable (e : CentralElement A)

def gradedOperator (P : DGModule A) : GradedOperator P weight where
  app a := (P.act a a).e (e.value a)
  deg hp := add_comm weight _ ▸ (P.act _ _).deg (e.homogeneous _) hp
  linear x p := by rw [P.assoc', e.central, ← P.assoc']

def Annihilates (Y : DGModule A) : Prop :=
  ∀ a y, (Y.act a a).e (e.value a) y = 0

def MapsToZero (R : DGModule (opp.obj A)) : Prop :=
  ∀ (a : A.Obj) r, (R.act a a).e (e.value a) r = 0

def PreservesDot (i : A ⟶ B) (f : CentralElement B) : Prop :=
  ∀ a, i.map a a (e.value a) = f.value (i.obj a)

variable {P : DGModule A}

lemma cycle (dry : ConcentratedHoms A) : (e.gradedOperator P).Cycle :=
  fun _ _ => (dry _ _).diff ..

lemma annihilatedBy {Y} (u : P ⟶ Y) (h : e.Annihilates Y) :
    (e.gradedOperator P).AnnihilatedBy u :=
  fun _ _ => (u.linear _ _).trans (h ..)

lemma «over» {i : A ⟶ B} {f : CentralElement B} (h : e.PreservesDot i f)
    {Q : DGModule B} (v : P ⟶ restrict i Q) :
    (e.gradedOperator P).Over (f.gradedOperator Q) v := by
  intro a p
  refine (v.linear _ _).trans ?_
  change (Q.act _ _).e (i.map _ _ (e.value a)) _ = _
  rw [h]; rfl

lemma tensorOperator_mapsToZero {R} (dry : ConcentratedHoms A) (h : e.MapsToZero R) (z) :
    (e.gradedOperator P).tensorOperator R dry z = 0 := by
  induction z using tensorPairing_ind R P with
  | zero => rw [map_zero]
  | add => simp [*]
  | gr a _ _ p _ r =>
    rw [GradedOperator.tensorOperator_tensorPairing]
    exact (tensorPairing_balance R P dry (e.value a) p r).trans (by rw [h]; simp)

lemma sq_cycle {J : GradedOperator P inputDegree} (h : J.Bound (e.gradedOperator P)) :
    J.sq.Cycle := by
  intro a p
  change _ = J.app a (J.app a _)
  show (P.C a).d (J.app a (J.app a p)) = _
  rw [h, h, map_sub]
  change (P.act _ _).e (e.value a) _ - (J.app a ((P.act _ _).e (e.value a) p) - _) = _
  rw [J.linear]
  abel

end CentralElement

namespace GradedOperator
variable {P : DGModule A} {g : Degree}

lemma AnnihilatedBy.sq {Y} {u : P ⟶ Y} {J : GradedOperator P g} (h : J.AnnihilatedBy u) :
    J.sq.AnnihilatedBy u :=
  fun _ _ => h _ _

lemma annihilatedBy_zero {Y} (u : P ⟶ Y) : (zero P g).AnnihilatedBy u :=
  fun _ _ => CochainMap.map_zero _

lemma Over.sq {i : A ⟶ B} {Q : DGModule B} {v : P ⟶ restrict i Q}
    {J : GradedOperator P g} {K : GradedOperator Q g} (h : J.Over K v) :
    J.sq.Over K.sq v := by
  intro a p
  change v.app a (J.app a (J.app a p)) = _
  rw [h, h]; rfl

def SquareFree (J : GradedOperator P inputDegree) : Prop := ∀ a p, J.app a (J.app a p) = 0

lemma bound_zero {J : GradedOperator P inputDegree} (h : J.SquareFree) :
    (zero P primitiveDegree).Bound J.sq := by
  intro a p
  change (P.C a).d 0 = J.app a (J.app a p) - 0
  rw [map_zero, h, sub_zero]

end GradedOperator

def LiftedCycle {X : Cochain} (J : X →ₗ[ℂ] X) : Prop :=
  ∃ y ∈ X.G inputDegree, X.d y = 0 ∧ ∃ t ∈ X.G primitiveDegree, X.d t = J y ∧
    X.d (J t) = 0 ∧ ∀ m, X.d m ≠ J t

lemma LiftedCycle.liftsDifference {X Y : Cochain} {J} (flare : LiftedCycle (X := X) J)
    {b : NullSquare Y} (f : CategoryTheory.BigradedDG.Hom X Y) (we : f.QuasiIso)
    (j : ∀ x, f (J x) = b.oddOp (f x)) (k : ∀ x, b.squareHomotopy (f x) = 0) :
    Nonempty (ModuleWitness b) := by
  obtain ⟨y, gy, dy, t, gt, dt, c, a⟩ := flare
  refine ⟨⟨f y, f.preservesDegree gy, map_closed f dy, f t, f.preservesDegree gt,
    by rw [← f.commute_d,dt,j], fun m h => ?_⟩⟩
  have e : X.cl _ c = 0 := by
    apply ((quasi_iff_total _).mp we).injective
    rw [CochainMap.map_zero]
    exact (Y.cl_eq0 (map_closed f c)).mpr ⟨m, by rw [h, j, k, add_zero]⟩
  obtain ⟨l, q⟩ := (X.cl_eq0 c).mp e
  exact a l q

private lemma odd_d : sign ℂ inputDegree = -1 := by norm_num [sign, inputDegree]

private lemma odd_s : sign ℂ primitiveDegree = -1 := by norm_num [sign, primitiveDegree]

def GradedOperator.squareLift {P : DGModule A} {e : CentralElement A}
    (dry : ConcentratedHoms A) {J : GradedOperator P inputDegree}
      {K : GradedOperator P primitiveDegree}
    {R} (h : J.Bound (e.gradedOperator P)) (k : K.Bound J.sq) (mute : e.MapsToZero R) :
    NullSquare (balancedTensor R P) where
  oddOp := J.tensorOperator R dry
  squareHomotopy := K.tensorOperator R dry
  Jg _ := J.tensorOperator_deg R dry ‹_›
  Kg _ := K.tensorOperator_deg R dry ‹_›
  anticommutes z := by rw [tensorOperator_bound _ dry odd_d h,e.tensorOperator_mapsToZero dry mute,zero_sub]
  homotopy_square z := by rw [tensorOperator_bound _ dry odd_s k,tensorOperator_sq]

/-- Signal calculation over the small category, with a suitable resolution. -/
def AdmitsOperatorLift (dry : ConcentratedHoms A) (e : CentralElement A) (Y : DGModule A)
    (R : DGModule (opp.obj A)) : Prop :=
  ∃ (a : ProjectiveResolution Y) (J : GradedOperator a.src inputDegree),
    J.Bound (e.gradedOperator a.src) ∧
    J.AnnihilatedBy a.augmentation ∧ J.SquareFree ∧ LiftedCycle (J.tensorOperator R dry)

theorem nonempty_nonzeroTriple {T : Morita.DGAlgebra} {i : A ⟶ B} (S : TensorComparison T i)
    (lit : S.PassesTest)
    {da : ConcentratedHoms A} (db : ConcentratedHoms B)
    {e : CentralElement A} {f : CentralElement B} (spread : e.PreservesDot i f)
    (burn : f.Annihilates S.targetLeft) (mute : f.MapsToZero S.targetRight.R)
    (tinder : AdmitsOperatorLift da e S.sourceLeft S.sourceRight) :
    Nonempty (NonzeroTriple T) := by
  obtain ⟨a, J, h, sn, q, F⟩ := tinder
  obtain ⟨l, rfl, thin⟩ := S.feed a
  have inAsh : J.AnnihilatedBy (l.comparisonMap ≫ (pull i).map l.b.augmentation) := by
    rw [l.square]
    intro a p
    change S.leftMap.app a (l.a.augmentation.app a _) = 0
    rw [sn, CochainMap.map_zero]
  obtain ⟨K, dK, sK, jk⟩ := LiftingProperty.fire l.liftingProperty db thin (f.cycle db)
    (f.annihilatedBy _ burn) (e.over spread _) h inAsh
  obtain ⟨L, dL, _, zl⟩ := LiftingProperty.fire l.liftingProperty (g := primitiveDegree) db thin
    (f.sq_cycle dK) sK.sq jk.sq (GradedOperator.bound_zero q) (GradedOperator.annihilatedBy_zero _)
  let b := GradedOperator.squareLift db dK dL mute
  let W := S.targetRight.onTensor l.b.src
  have c : W.Supercommutes b :=
    ⟨fun hx z => S.targetRight.charge _ db odd_d K hx z,
     fun hx z => S.targetRight.charge _ db odd_s L hx z⟩
  have signal : Nonempty (ModuleWitness b) := by
    refine F.liftsDifference (Grassmann.chainHom (balancedTensor.over S.rightMap l.comparisonMap))
      (lit l).we
      (GradedOperator.tensorOperator_over _ da db _ jk) ?_
    intro x
    exact (GradedOperator.tensorOperator_over _ da db S.rightMap zl x).symm.trans
      (by rw [GradedOperator.tensorOperator_zero, CochainMap.map_zero])
  exact signal.elim (W.nonzeroTriple_of_moduleWitness b (lit l).freeCohomology c)

end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

open MonoidalCategory OAI.CategoryTheory.DG.DGModule

variable {D D' G G' B B' : DGCat} {T : Morita.DGAlgebra}

abbrev pullRepresentable (s : G ⟶ B) (x : B.Obj) := restrict s (corep x)

abbrev pullCorepresentable (t : G ⟶ B) (x : B.Obj) :=
  restrict (opp.map t) (corep x : DGModule (opp.obj B))

abbrev PullRepresentable (i : D ⟶ G) (s : G ⟶ B) (x : B.Obj) := pullRepresentable (i ≫ s) x

abbrev PullCorepresentable (i : D ⟶ G) (t : G ⟶ B) (x : B.Obj) := pullCorepresentable (i ≫ t) x

structure PointedBimodule (T : Morita.DGAlgebra) (x : B.Obj) where
  K : DGModule (T.toCategory ⊗ opp.obj B)
  mark : corep (A := opp.obj B) x ⟶ K.row ()

variable {x : B.Obj}

namespace PointedBimodule

def tensorComparison (M : PointedBimodule T x) (i : D ⟶ G) (s t : G ⟶ B) :
    TensorComparison T i where
  sourceRight := PullCorepresentable i t x
  targetRight := (CommutingRightModule.ofKernel M.K).pre t
  rightMap := (pull (opp.map (i ≫ t))).map M.mark
  sourceLeft := PullRepresentable i s x
  targetLeft := pullRepresentable s x
  leftMap := 𝟙 _

end PointedBimodule

def AdmitsComparison (T : Morita.DGAlgebra) (i : D ⟶ G) (s t : G ⟶ B) (x : B.Obj) : Prop :=
  ∃ M : PointedBimodule T x, (M.tensorComparison i s t).PassesTest

theorem admitsComparison_D {f : D ⟶ D'} (hf : MoritaEquivalence f) (i : D' ⟶ G) (s t : G ⟶ B) :
    AdmitsComparison T (f ≫ i) s t x ↔ AdmitsComparison T i s t x :=
  exists_congr fun _ => TensorComparison.MoritaComparison.passesTest (f := f) (g := 𝟙 G)
    { source_equivalence := hf, target_equivalence := WeakEq.id G, commutes := rfl, sourceLeft := 𝟙 _, targetLeft := 𝟙 _, sourceRight := 𝟙 _, targetRight := 𝟙 _
      sourceLeft_quasiIso := WeakEq.id _, targetLeft_quasiIso := WeakEq.id _,
        sourceRight_quasiIso := WeakEq.id _, targetRight_quasiIso := WeakEq.id _
      carries := fun _ => intertwines_id _, left := rfl, right := rfl }

theorem admitsComparison_G {g : G ⟶ G'} (hg : MoritaEquivalence g) (i : D ⟶ G) (s t : G' ⟶ B) :
    AdmitsComparison T i (g ≫ s) (g ≫ t) x ↔ AdmitsComparison T (i ≫ g) s t x :=
  exists_congr fun _ => TensorComparison.MoritaComparison.passesTest (f := 𝟙 D) (g := g)
    { source_equivalence := WeakEq.id D, target_equivalence := hg, commutes := rfl, sourceLeft := 𝟙 _, targetLeft := 𝟙 _, sourceRight := 𝟙 _, targetRight := 𝟙 _
      sourceLeft_quasiIso := WeakEq.id _, targetLeft_quasiIso := WeakEq.id _,
        sourceRight_quasiIso := WeakEq.id _, targetRight_quasiIso := WeakEq.id _
      carries := fun _ => intertwines_id _, left := rfl, right := rfl }

def shiftY (h : B ⟶ B') (x : B.Obj) :
    corep x ⟶ restrict h (corep (h.obj x)) where
  app a := h.map x a
  linear u p := h.map_comp u p

variable (i : D ⟶ G) (s t : G ⟶ B)

lemma PointedBimodule.compare {h : B ⟶ B'} (hh : QuasiFullyFaithful h) {M : PointedBimodule T x}
    {N : PointedBimodule T (h.obj x)}
    (r : M.K.row () ⟶ restrict (opp.map h) (N.K.row ())) (we : WeakEq r)
    (carries : (CommutingRightModule.ofKernel M.K).Carries (CommutingRightModule.ofKernel N.K) r)
    (mark : r.app x (yonedaEval M.mark) = yonedaEval N.mark) :
    (M.tensorComparison i s t).PassesTest ↔ (N.tensorComparison i (s ≫ h) (t ≫ h)).PassesTest := by
  have e : overComp (shiftY (opp.map h) x) N.mark = M.mark ≫ r := by
    apply yonedaEval_injective
    refine Eq.trans ?_ mark.symm
    change N.mark.app _ ((opp.map h).map _ _ ((opp.obj B).unit x)) = _
    rw [(opp.map h).map_unit]; rfl
  refine TensorComparison.MoritaComparison.passesTest (f := 𝟙 D) (g := 𝟙 G)
    { source_equivalence := WeakEq.id D, target_equivalence := WeakEq.id G, commutes := rfl
      sourceLeft := (pull (i ≫ s)).map (shiftY h x)
      targetLeft := (pull s).map (shiftY h x)
      sourceRight := (pull (opp.map (i ≫ t))).map (shiftY (opp.map h) x)
      targetRight := (pull (opp.map t)).map r
      sourceLeft_quasiIso := fun _ => hh _ _
      targetLeft_quasiIso := fun _ => hh _ _
      sourceRight_quasiIso := fun _ => hh _ _
      targetRight_quasiIso := fun _ => we _
      carries := fun _ => carries _
      left := rfl
      right := congrArg ((pull (opp.map (i ≫ t))).map) e }

namespace PointedBimodule
open OAI.CategoryTheory.DG.Grassmann

section
variable {K : DGModule (T.toCategory ⊗ opp.obj B)} {L : DGModule (T.toCategory ⊗ opp.obj B')}
  {h : B ⟶ B'}
  (f : K ⟶ restrict (T.toCategory ◁ opp.map h) L)

def rowOver :
    K.row () ⟶ restrict (opp.map h) (L.row ()) :=
  assemble (fun a => f.app ((), a)) (by
    intro a b y k
    change send f ((), b) (act (K.row ()) y k) = act (restrict (opp.map h) (L.row ())) y
      (send f ((), a) k)
    rw [act_restrict (opp.map h), act_row, act_row, send_over_act, via_whiskerLeft])

lemma rowOver_carries :
    (CommutingRightModule.ofKernel K).Carries (CommutingRightModule.ofKernel L) (rowOver f) := by
  intro a t k
  change send f ((), a) (act (K.column a) t k) =
    act (L.column _) t (send f ((), a) k)
  rw [act_column, act_column, send_over_act, via_whiskerLeft, via_ident]

end

variable {K L : DGModule (T.toCategory ⊗ opp.obj B)} (f : K ⟶ L)

abbrev rowChange : K.row () ⟶ L.row () :=
  (rowFunctor (A := T.toCategory) () _).map f

lemma rowChange_carries (a) :
    Intertwines ((CommutingRightModule.ofKernel K).moduleAction a)
      ((CommutingRightModule.ofKernel L).moduleAction a) ((rowChange f).app a) := by
  intro t k
  change send f ((), a) (act (K.column a) t k) =
    act (L.column a) t (send f ((), a) k)
  rw [act_column, act_column, send_act]

end PointedBimodule

open PointedBimodule

lemma AdmitsComparison.hp : AdmitsComparison T i s t x →
    ∃ M : PointedBimodule T x, (M.tensorComparison i s t).PassesTest ∧
      ProjectivelyCofibrant M.K := by
  rintro ⟨M, h⟩
  obtain ⟨l, thin⟩ := TensorComparison.projectiveResolution M.K
  obtain ⟨m, e⟩ := projCof_corep _ (rowChange l.augmentation) (fun a => thin _) M.mark
  let L : PointedBimodule T x := ⟨l.src, m⟩
  have cmp :=
    compare i s t (h := 𝟙 B) (show QuasiFullyFaithful _ from ((show MoritaEquivalence
            (𝟙 B) from WeakEq.id B).1))
    (M := L) (N := M) (rowChange l.augmentation) (fun a => l.we _) (rowChange_carries l.augmentation) (congrArg yonedaEval e)
  exact ⟨L, cmp.mpr h, l.hProjective⟩

lemma admitsComparison_B {h : B ⟶ B'} (hh : QuasiFullyFaithful h) :
    AdmitsComparison T i s t x ↔ AdmitsComparison T i (s ≫ h) (t ≫ h) (h.obj x) := by
  let j := T.toCategory ◁ opp.map h
  have hf : QuasiFullyFaithful j := by
    rw [show j = 𝟙 T.toCategory ⊗ₘ opp.map h by simp [j]]
    exact ((show MoritaEquivalence (𝟙 T.toCategory) from WeakEq.id T.toCategory).1).tensor
      (fun a b => hh b a)
  constructor
  · intro warm
    obtain ⟨M, m, hp⟩ := warm.hp i s t
    let L := (push j).obj M.K
    let u : M.K ⟶ restrict (T.toCategory ◁ opp.map h) L := (pushPullAdj j).unit.app M.K
    let p := M.mark ≫ rowOver u
    let r := yonedaEval p
    have c : r ∈ ((L.row ()).C (h.obj x)).cx.cycles 0 := cycle_yonedaEval p
    let N : PointedBimodule T (h.obj x) := ⟨L, fromCorep r c⟩
    exact ⟨N, (compare i s t hh (M := M) (N := N) (rowOver u)
      (fun _ => hp.weakEq_unit _ hf _) (rowOver_carries u) (yonedaEval_fromCorep (M := L.row ()) (x := h.obj x) r c).symm).mp m⟩
  · rintro ⟨N, n⟩
    let K := restrict j N.K
    let u : K ⟶ restrict (T.toCategory ◁ opp.map h) N.K := 𝟙 _
    let r := yonedaEval N.mark
    have c : r ∈ ((K.row ()).C x).cx.cycles 0 := cycle_yonedaEval N.mark
    let M : PointedBimodule T x := ⟨K, fromCorep r c⟩
    exact ⟨M, (compare i s t hh (M := M) (N := N) (rowOver u)
      (fun a => CochainMap.quasiIso_id ((K.row ()).C a).cx)
      (rowOver_carries u) (yonedaEval_fromCorep (M := K.row ()) (x := x) r c)).mpr n⟩

theorem admitsComparison_prism {i' : D' ⟶ G'} {s' t' : G' ⟶ B'}
    {f : D ⟶ D'} {g : G ⟶ G'} {h : B ⟶ B'}
    (hf : MoritaEquivalence f) (hg : MoritaEquivalence g) (hh : QuasiFullyFaithful h)
    (p : f ≫ i' = i ≫ g) (u : g ≫ s' = s ≫ h) (v : g ≫ t' = t ≫ h) :
    AdmitsComparison T i s t x ↔ AdmitsComparison T i' s' t' (h.obj x) := by
  rw [admitsComparison_B i s t hh, ← u, ← v, admitsComparison_G hg, ← p, admitsComparison_D hf]

theorem AdmitsComparison.exists_nonzeroTriple (warm : AdmitsComparison T i s t x)
    {da : ConcentratedHoms D} (dg : ConcentratedHoms G)
    {e : CentralElement D} {f : CentralElement G} (spread : e.PreservesDot i f)
    (burn : f.Annihilates (pullRepresentable s x)) (out : ∀ a, t.map a a (f.value a) = 0)
    (tinder : AdmitsOperatorLift da e (PullRepresentable i s x) (PullCorepresentable i t x)) :
    Nonempty (Massey.NonzeroTriple T) := by
  obtain ⟨M, w⟩ := warm
  refine DotAction.nonempty_nonzeroTriple _ w dg spread burn ?_ tinder
  intro a r
  change ((M.K.row ()).act _ _).e (t.map a a (f.value a)) _ = 0
  rw [out, map_zero]; rfl

lemma LiftedCycle.map {X Y : Cochain} {J : X →ₗ[ℂ] X} {K : Y →ₗ[ℂ] Y}
    (s : LiftedCycle J) (f : CategoryTheory.BigradedDG.Hom X Y) (we : f.QuasiIso)
    (e : ∀ x, f (J x) = K (f x)) :
    LiftedCycle K := by
  obtain ⟨y, gy, dy, t, gt, dt, c, k⟩ := s
  refine ⟨f y, f.preservesDegree gy, map_closed f dy, f t, f.preservesDegree gt,
    by rw [← f.commute_d,dt,e],by rw [← e]; exact map_closed f c,?_⟩
  intro m dm
  have z : X.cl _ c = 0 := by
    apply ((quasi_iff_total _).mp we).injective
    rw [CochainMap.map_zero]
    exact (Y.cl_eq0 (map_closed f c)).mpr ⟨m, by rw [dm, e]⟩
  obtain ⟨n, u⟩ := (X.cl_eq0 c).mp z
  exact k n u

lemma AdmitsOperatorLift.map {da : ConcentratedHoms D} {e : CentralElement D} {Y Y' : DGModule D}
    {R R' : DGModule (opp.obj D)}
    (t : AdmitsOperatorLift da e Y R) {f : Y ⟶ Y'} {g : R ⟶ R'} (wf : WeakEq f) (wg : WeakEq g) :
    AdmitsOperatorLift da e Y' R' := by
  obtain ⟨a, J, h, sn, sq, F⟩ := t
  refine ⟨⟨a.src, a.augmentation ≫ f, a.hProjective, a.we.comp wf⟩, J, h,
    fun b p => (congrArg (f.app b) (sn b p)).trans (f.app b).map_zero, sq, ?_⟩
  refine F.map (Grassmann.chainHom (balancedTensor.map g (𝟙 _)))
    (balancedTensor.weakEq_right a.hProjective wg) ?_
  exact GradedOperator.tensorOperator_over _ da (i := 𝟙 D) da (K := J) (v := 𝟙 _) g (fun _ _ => rfl)

end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

variable {A B : DGCat}

abbrev gauge : Height := ⟨Prod.fst, fun _ _ => rfl, rfl⟩

abbrev cohomologyCategory (A : DGCat) : DGCat :=
  (Morita.IndexedCategory.ofCategory A).cohomologyCategory.toCategory

def CohomologyInZero (A : DGCat) := ConcentratedHoms (cohomologyCategory A)

lemma hmap_mul (f : A ⟶ B) {a b c} (x : Morita.Cohomology (A.homComplex b c))
    (y : Morita.Cohomology (A.homComplex a b)) :
    Morita.CohomologyMap.ofMap (f.map _ _) ((A.comp _ _ _).H.e x y) =
      (B.comp _ _ _).H.e (Morita.CohomologyMap.ofMap (f.map _ _) x) (Morita.CohomologyMap.ofMap
          (f.map _ _) y) := by
  obtain ⟨x, hx, rfl⟩ := (A.homComplex b c).surj x
  obtain ⟨y, hy, rfl⟩ := (A.homComplex a b).surj y
  exact Cochain.cl_congr _ (f.map_comp x y)

lemma hmap_unit (f : A ⟶ B) (a) :
    Morita.CohomologyMap.ofMap (f.map a a) ((cohomologyCategory A).unit a) =
      (cohomologyCategory B).unit (f.obj a) :=
  Cochain.cl_congr _ (f.map_unit a)

def mapCohomology (f : A ⟶ B) : cohomologyCategory A ⟶ cohomologyCategory B where
  obj := f.obj
  map a b := {
    map := (Morita.CohomologyMap.ofMap (f.map a b)).toLinearMap
    preservesDegree := fun _ _ x => (Morita.CohomologyMap.ofMap (f.map a b)).map_degree x
    comm := fun _ => map_zero (Morita.CohomologyMap.ofMap (f.map a b))
  }
  map_comp x y := hmap_mul f x y
  map_unit := hmap_unit f

namespace TensorTransfer

abbrev truncation (A : DGCat) : DGCat :=
  (gauge.truncateCategory (Morita.IndexedCategory.ofCategory A)).toCategory

abbrev inc (A : DGCat) : truncation A ⟶ A := gauge.incl (Morita.IndexedCategory.ofCategory A)

abbrev cut (X : Cochain) := gauge.cut 0 X

variable {X Y : Cochain}

lemma mapsTo_nonpositive (f : Hom X Y) :
    ∀ x ∈ gauge.low 0 X, f x ∈ gauge.low 0 Y :=
  gauge.low_ind _ (by rw [CochainMap.map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h k => by rw [CochainMap.map_add]; exact Submodule.add_mem _ h k)
    (fun _ p _ h => gauge.low_mem (f.preservesDegree h) p)

lemma mapsTo_truncation (f : Hom X Y) {x} (h : x ∈ (cut X).sub) :
    f x ∈ (cut Y).sub :=
  ⟨mapsTo_nonpositive f _ h.1, show Y.d (f x) ∈ _ from f.commute_d x ▸ mapsTo_nonpositive f
      (X.d x) h.2⟩

def truncMap (f : A ⟶ B) : truncation A ⟶ truncation B where
  obj := f.obj
  map a b := (cut _).lift ((f.map a b).comp (cut _).inc)
    (fun x => mapsTo_truncation (f.map a b) x.property)
  map_comp _ _ := Subtype.ext (f.map_comp _ _)
  map_unit a := Subtype.ext (f.map_unit a)

lemma include_morita (ha : CohomologyInZero A) : MoritaEquivalence (inc A) :=
  ⟨fun a b => (quasi_iff_total _).mpr
    (gauge.class_bij fun _ p _ h => ha a b p.ne' h),
    ((show MoritaEquivalence (𝟙 A) from WeakEq.id A).2)⟩

abbrev record (A : DGCat) (a b) := Morita.CohomologyMap.ofMap ((inc A).map a b)

def toHomology (ha : CohomologyInZero A) : truncation A ⟶ cohomologyCategory A where
  obj := id
  map a b := (record A a b).liftToCohomology
  map_comp := Height.liftToCohomology_pair (gauge.nonpositiveSupport_cut _) (gauge.nonpositiveSupport_cut _)
    (fun _ p _ h => ha _ _ p.ne h)
    _ _ _ _ _ (hmap_mul (inc A))
  map_unit a := ((record A a a).liftToCohomology_on ((truncation A).unit_closed a)).trans (hmap_unit (inc A) a)

lemma cull_morita (ha : CohomologyInZero A) : MoritaEquivalence (toHomology ha) := by
  refine ⟨fun a b => (quasi_iff_total _).mpr ?_,
    ((show MoritaEquivalence (𝟙 (cohomologyCategory A)) from WeakEq.id (cohomologyCategory A)).2)⟩
  change Function.Bijective (Morita.CohomologyMap.ofMap (record A a b).liftToCohomology)
  rw [funext (record A a b).liftToCohomology_cohomology]
  exact (Morita.CohomologyMap.iteratedCohomology_bijective _).comp
    ((quasi_iff_total _).mp ((include_morita ha).1 a b))

lemma cull_nat (ha : CohomologyInZero A) (hb : CohomologyInZero B) (f : A ⟶ B) :
    toHomology ha ≫ mapCohomology f = truncMap f ≫ toHomology hb := by
  refine CategoryTheory.DGCat.DGFunctor.ext' rfl fun a b => heq_of_eq <| CochainMap.eq_of_apply_eq fun x => ?_
  induction x using ((truncation A).homComplex a b).cx.toGrading.induction with
  | H g x hx =>
    by_cases e : g.1 = 0
    · have c : ((truncation A).homComplex a b).d x = 0 :=
        (gauge.nonpositiveSupport_cut _).top hx e.ge
      change Morita.CohomologyMap.ofMap (f.map a b) ((record A a b).liftToCohomology x) =
        (record B _ _).liftToCohomology ((truncMap f).map a b x)
      rw [Morita.CohomologyMap.liftToCohomology_on _ c, Morita.CohomologyMap.liftToCohomology_on _
          (map_closed _ c)]
      rfl
    · exact (hb _ _ e (((toHomology ha ≫ mapCohomology f).map a b).preservesDegree hx)).trans
        (hb _ _ e (((truncMap f ≫ toHomology hb).map a b).preservesDegree hx)).symm
  | A _ _ h k => rw [CochainMap.map_add]; erw [CochainMap.map_add,h,k]; rfl

end TensorTransfer

open TensorTransfer

theorem admitsComparison_cohomologyCategory {D G : DGCat}
    (hd : CohomologyInZero D) (hg : CohomologyInZero G) (hb : CohomologyInZero B)
    (T : Morita.DGAlgebra) (i : D ⟶ G) (s t : G ⟶ B) (x : B.Obj) :
    AdmitsComparison T i s t x ↔ AdmitsComparison T (mapCohomology i) (mapCohomology s)
      (mapCohomology t) x :=
  calc
    _ ↔ AdmitsComparison T (truncMap i) (truncMap s) (truncMap t) x :=
      (admitsComparison_prism _ _ _ (include_morita hd) (include_morita hg) (include_morita hb).1
        (i' := i) (s' := s) (t' := t) rfl rfl rfl).symm
    _ ↔ _ := admitsComparison_prism _ _ _ (cull_morita hd) (cull_morita hg) (cull_morita hb).1
      (cull_nat ..) (cull_nat ..) (cull_nat ..)

end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
