import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArity
import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.UnaryLifts

/-!
Expressions in chosen generators give compatible object lifts under surjectivity on single slots.
-/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open _root_.CategoryTheory DG

universe v u w w'

variable {C : Type u} [SubstitutionSystem.{v} C]

structure ObjectLifts (X : SplitDiagram (TermContext C) Type) where
  obj : Contexts C → Type w
  root : obj Contexts.nil
  act {x y : Contexts C} : (x.env ⟶ y.env) → obj x → obj y
  pair {x y} : obj x → obj y → obj (x++y)
  id {x} (a : obj x) : act (𝟙 _) a = a
  comp {x y z : Contexts C} (f : x.env ⟶ y.env) (g : y.env ⟶ z.env)
      (a : obj x) : act (f ≫ g) a = act g (act f a)
  assoc {x y z} (a : obj x) (b : obj y) (c : obj z) :
    pair (pair a b) c = pair a (pair b c)
  left {x} (a : obj x) : pair root a = a
  right {x} (a : obj x) : pair a root = a
  tensorMap {x y x' y' : Contexts C} {f : x.env ⟶ x'.env} {g : y.env ⟶ y'.env}
      {h : (x++y).env ⟶ (x'++y').env} (z : Contexts.TensorSquare f g h)
      (a : obj x) (b : obj y) :
    act h (pair a b) = pair (act f a) (act g b)
  eval (x) : obj x → X.obj x.ctx
  eval_act {x y : Contexts C} (f : x.env ⟶ y.env) (a : obj x) :
    eval _ (act f a) = X.map f.active (eval _ a)
  eval_pair {x y} (a : obj x) (b : obj y) :
    X.split (Contexts.cuts x y) (eval _ (pair a b)) = (eval _ a, eval _ b)
  all (c : C) : Function.Surjective (eval (atom c))

def ObjectLifts.transport {X : SplitDiagram (TermContext C) Type}
    (O : ObjectLifts X) {f : Contexts C → Type w'} (e : ∀ x, O.obj x ≃ f x) :
    ObjectLifts X where
  obj := f
  root := e _ O.root
  act g a := e _ (O.act g ((e _).symm a))
  pair a b := e _ (O.pair ((e _).symm a) ((e _).symm b))
  id := by intros; rw [O.id, Equiv.apply_symm_apply]
  comp := by intros; rw [Equiv.symm_apply_apply,O.comp]
  assoc := by intros; rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,O.assoc]; rfl
  left := by intros; rw [Equiv.symm_apply_apply,O.left]; exact Eq.trans rfl (Equiv.apply_symm_apply _ _)
  right := by intros; rw [Equiv.symm_apply_apply,O.right]; exact Eq.trans rfl (Equiv.apply_symm_apply _ _)
  tensorMap := by
    intro x y u v g h i z a b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, O.tensorMap z]
  eval x a := O.eval x ((e x).symm a)
  eval_act := by intros; rw [Equiv.symm_apply_apply,O.eval_act]
  eval_pair := by intros; rw [Equiv.symm_apply_apply,O.eval_pair]
  all c := (O.all c).comp (e _).symm.surjective

structure Generators (C : Type u) [SubstitutionSystem.{v} C] where
  domains : Contexts C → Prop
  nil : domains Contexts.nil
  pair {x y} : domains x → domains y → domains (x++y)
  reaches (c : C) :
    ∃ d, domains (atom d) ∧ Nonempty ((atom d).env ≅ (atom c).env)
  small : Small.{0} {x // domains x}
  hom {x y : Contexts C} : domains x → Small.{0} (x.env ⟶ y.env)

namespace Generators
section
variable {I : Type} (c : I → C)

def port (l : List I) : Contexts C :=
  l.foldr (fun i t => atom (c i) ++ t) Contexts.nil

omit [SubstitutionSystem C] in
lemma port_append (l k : List I) :
    port c (l++k) = port c l ++ port c k := by
  induction l with
  | nil => rfl
  | cons i l ih =>
     change atom (c i) ++ port c (l++k) = _
     rw [ih]
     rfl

end

def ofColors {C : Type u} [SubstitutionSystem.{0} C] {I : Type}
    (c : I → C)
    (h : ∀ d, ∃ i, Nonempty ((atom (c i)).env ≅ (atom d).env)) :
    Generators C where
  domains := Set.range (port c)
  nil := ⟨[], rfl⟩
  pair := by rintro _ _ ⟨l,rfl⟩ ⟨k,rfl⟩; exact ⟨_,port_append c l k⟩
  reaches d := by
    obtain ⟨i, w⟩ := h d
    exact ⟨_, ⟨[i], rfl⟩, w⟩
  small := small_range _
  hom := fun _ => inferInstance

end Generators

variable {X : SplitDiagram (TermContext C) Type}

lemma arity_atom (c : C) : arity (atom c).ctx = 1 := by
  change Nat.card (Fin 1) = _
  simp

lemma arity_nil : arity (Contexts.nil (C := C)).ctx = 0 := by
  change Nat.card (Fin 0) = _
  simp

namespace UnaryData
variable {x y z : Contexts C}

abbrev cat (a : UnaryData X.obj x.ctx) (b : UnaryData X.obj y.ctx) :
    UnaryData X.obj (x++y).ctx :=
  pair (Contexts.cuts x y) a b

lemma res_chain {r s t u : TermContext C} {p : r ⟶ s} {q : s ⟶ t}
    {p' : r ⟶ u} {q' : u ⟶ t} (e : p ≫ q = p' ≫ q')
    (a : UnaryData X.obj r)
    (hp : Projects p) (hq : Projects q)
    (hp' : Projects p') (hq' : Projects q') :
    (a.restrict hp).restrict hq = (a.restrict hp').restrict hq' := by
  rw [← restrict_comp, ← restrict_comp]
  congr

lemma res_two {r s t : TermContext C} {p : r ⟶ s} {q : s ⟶ t} {l : r ⟶ t}
    (e : p ≫ q = l)
    (a : UnaryData X.obj r)
    (hp : Projects p) (hq : Projects q) (hl : Projects l) :
    (a.restrict hp).restrict hq = a.restrict hl := by
  subst e
  exact (restrict_comp ..).symm

lemma res_one {r : TermContext C} {p : r ⟶ r} (e : p = 𝟙 _)
    (a : UnaryData X.obj r) (hp : Projects p) :
    a.restrict hp = a := by subst e; exact restrict_id _

lemma cat_assoc (a : UnaryData X.obj x.ctx) (b : UnaryData X.obj y.ctx)
    (c : UnaryData X.obj z.ctx) :
    cat (cat a b) c = cat a (cat b c) := by
  unfold cat
  refine cut_ext (Contexts.cuts (x++y) z) (cut_ext (Contexts.cuts x y) ?_ ?_) ?_
  · rw [pair_fst, pair_fst,
      res_two (Contexts.fst_fst x y z) _ _ _ (Contexts.cuts ..).fst]
    exact (pair_fst ..).symm
  · rw [pair_fst, pair_snd,
      res_chain (Contexts.fst_snd x y z) _ _ _ (Contexts.cuts ..).snd (Contexts.cuts ..).fst]
    erw [pair_snd, pair_fst]
  · rw [pair_snd]
    erw [← res_two (Contexts.snd_snd x y z) _ (Contexts.cuts ..).snd (Contexts.cuts ..).snd,
      pair_snd, pair_snd]

lemma cat_left (a : UnaryData X.obj Contexts.nil.ctx) (b : UnaryData X.obj y.ctx) :
    cat a b = b :=
  (res_one (Contexts.snd_nil y) _ (Contexts.cuts ..).snd).symm.trans (pair_snd ..)

lemma cat_right (a : UnaryData X.obj x.ctx) (b : UnaryData X.obj Contexts.nil.ctx) :
    cat a b = a :=
  (res_one (Contexts.fst_nil x) _ (Contexts.cuts ..).fst).symm.trans (pair_fst ..)

end UnaryData

variable {K : Generators C} {x y : Contexts C}

structure Expression (K : Generators C) (X : SplitDiagram (TermContext C) Type)
    (x : Contexts C) where
  domain : Contexts C
  mem : K.domains domain
  unaryData : UnaryData X.obj domain.ctx
  arrow : domain.env ⟶ x.env

namespace Expression

instance : Small.{0} (Expression K X x) := by
  have := K.small
  have (p : {p // K.domains p}) : Small.{0} (p.val.env ⟶ x.env) := K.hom p.prop
  let f : (Σ p : {p // K.domains p}, UnaryData X.obj p.val.ctx × (p.val.env ⟶ x.env)) →
      Expression K X x :=
    fun ⟨p, r, l⟩ => ⟨p.val, p.prop, r, l⟩
  have surj : Function.Surjective f :=
    fun a => ⟨⟨⟨_, a.mem⟩, a.unaryData, a.arrow⟩, rfl⟩
  exact small_of_surjective surj

def root : Expression K X Contexts.nil :=
  ⟨_, K.nil, UnaryData.empty arity_nil, 𝟙 _⟩

def act (f : x.env ⟶ y.env) (a : Expression K X x) : Expression K X y :=
  ⟨a.domain, a.mem, a.unaryData, a.arrow ≫ f⟩

def pair (a : Expression K X x) (b : Expression K X y) :
    Expression K X (x++y) :=
  ⟨_, K.pair a.mem b.mem, UnaryData.cat a.unaryData b.unaryData, Contexts.tensorMap a.arrow b.arrow⟩

variable (K)

def objectLifts (S : UnaryLift X) : ObjectLifts X where
  obj := Expression K X
  root := root
  act := act
  pair := pair
  id := by intro x a; unfold act; rw [Category.comp_id]
  comp := by intros; dsimp only [act]; rw [Category.assoc]
  assoc := by
    intros
    dsimp only [pair]
    rw [UnaryData.cat_assoc, Contexts.tensorMap_assoc]
    rfl
  left := by intros; dsimp only [pair,root]; rw [UnaryData.cat_left,Contexts.nil_tensorMap]; rfl
  right := by intros; dsimp only [pair,root]; rw [UnaryData.cat_right,Contexts.tensorMap_nil]; rfl
  tensorMap := by
    intro x y u v f g h z a b
    dsimp only [pair, act]
    rw [Contexts.tensorMap_comp, z.unique (Contexts.tensorSquare f g)]
  eval _ a := X.map a.arrow.active (S.val a.unaryData)
  eval_act := by
    intro x y f a
    exact ConcreteCategory.congr_hom (X.activeCat.map_comp a.arrow f) _
  eval_pair := by
    intro x y a b
    let z := Contexts.tensorSquare a.arrow b.arrow
    have e := ConcreteCategory.congr_hom (X.natural
      (Contexts.cuts a.domain b.domain) (Contexts.cuts x y)
      (Contexts.tensorMap a.arrow b.arrow).active a.arrow.active b.arrow.active z.l z.r)
      (S.val (UnaryData.pair (Contexts.cuts a.domain b.domain) a.unaryData b.unaryData))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, S.cut,
      UnaryData.pair_fst, UnaryData.pair_snd] at e
    exact e
  all := by
    intro c v
    obtain ⟨d, hd, ⟨i⟩⟩ := K.reaches c
    obtain ⟨w, hw⟩ := (X.activeCat.mapIso i).toEquiv.surjective v
    refine ⟨⟨_, hd, UnaryData.singleton (arity_atom d) w, i.hom⟩, ?_⟩
    dsimp only
    erw [S.one (arity_atom d), UnaryData.singleton_get]
    exact hw

end Expression

def UnaryLift.objectLifts (S : UnaryLift X) (K : Generators C) : ObjectLifts.{v, u, 0} X :=
  (Expression.objectLifts K S).transport (fun x => equivShrink.{0} (Expression K X x))

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open _root_.CategoryTheory Limits MonoidalCategory DG

universe v u

def point (A : DG.DGCat) (a : A.Obj) : 𝟙_ DG.DGCat ⟶ A :=
  DGCat.TensorUnit.point A a

lemma point_post {A B : DG.DGCat} (a : A.Obj) (f : A ⟶ B) :
    point A a ≫ f = point B (f.obj a) := by
  refine DGCat.DGFunctor.ext' rfl ?_
  rintro ⟨⟩ ⟨⟩
  apply heq_of_eq
  apply DFunLike.ext
  intro (x : ℂ)
  change f.map a a ((x : ℂ) • A.unit a) = (x : ℂ) • B.unit (f.obj a)
  exact ((f.map a a).map.map_smul x _).trans (congrArg (x • ·) (f.map_unit a))

variable [HasLimitsOfSize.{0, 0} DG.DGCat]

lemma canLiftUnary_of_surj {J : Type u} [Category.{v} J] [HasProjections J]
    (F : SplitDiagram J DG.DGCat)
    (surj : ∀ (I : Type) [Finite I] (P : SubsetProbe I J), 2 ≤ arity P.root →
      Function.Surjective ((P.subsetDiagram F).toMatching Set.univ).obj) :
    CanLiftUnary ((SplitDiagram.objects J).obj F) := by
  intro I _ P hr v comp
  let R := P.subsetDiagram F
  change (∀ ⦃t a b : Set I⦄ (h : t ⊂ Set.univ) (p : ProperSplit t a b),
    (R.split p).obj (v t h) = (_, _)) at comp
  let fam : R.Family Set.univ (𝟙_ DG.DGCat) := {
    val := fun p => point _ (v _ p.left_ssub, v _ p.right_ssub)
    flip := by
      intros
      rw [point_post]
      rfl
    coassoc := by
      intro a b c ab bc p q r s
      rw [point_post, point_post]
      congr 1
      change (((R.split r).obj (v ab _)).1,
              ((R.split r).obj (v ab _)).2, v c _) =
              (v a _, (R.split s).obj (v bc _))
      rw [comp, comp]
      rfl
  }
  obtain ⟨u, hu⟩ := surj I P hr ((R.lift fam).obj ())
  refine ⟨u, ?_⟩
  intro a b p
  change (R.split p).obj u = _
  rw [← R.toMatching_leg]
  change (R.leg p).obj ((R.toMatching Set.univ).obj u) = _
  rw [hu]
  change (R.lift fam ≫ R.leg p).obj () = _
  rw [R.lift_leg]
  rfl

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open _root_.CategoryTheory DG

lemma relabel_essentiallySurjective {A : DG.DGCat} {I : Type} (u : I ⟶ objectsFunctor.obj A) :
    EssentiallySurjective (relabelMap u) := by
  intro C g p e
  exact ⟨relabelLift u g (↾p) (by ext; apply e), rfl, relabelLift_map ..⟩

universe v u

variable {C : Type u} [SubstitutionSystem.{v} C] {F : SplitDiagram (TermContext C) DG.DGCat}

namespace RelabeledAction
variable (O : ObjectLifts.{v, u, 0} ((SplitDiagram.objects _).obj F))

def label (x : Contexts C) : O.obj x ⟶ objectsFunctor.obj (F.obj x.ctx) :=
  ↾(O.eval x)

variable {x y z : Contexts C}

def actOnLabels (f : x.env ⟶ y.env) : relabel (label O x) ⟶ relabel (label O y) :=
  relabelLift _ (relabelMap (label O x) ≫ F.activeCat.map f)
    (↾(O.act f)) (by ext; exact O.eval_act ..)

lemma actOnLabels_via (f : x.env ⟶ y.env) :
    actOnLabels O f ≫ relabelMap (label O y) = relabelMap (label O x) ≫ F.activeCat.map f :=
  relabelLift_map ..

lemma actOnLabels_id : actOnLabels O (𝟙 x.env) = 𝟙 _ := by
  apply relabel_ext
  · ext; exact O.id _
  · erw [actOnLabels_via, F.activeCat.map_id, Category.comp_id]

lemma actOnLabels_comp (f : x.env ⟶ y.env) (g : y.env ⟶ z.env) :
    actOnLabels O (f ≫ g) = actOnLabels O f ≫ actOnLabels O g := by
  apply relabel_ext
  · ext; exact O.comp ..
  · erw [actOnLabels_via, F.activeCat.map_comp, Category.assoc, actOnLabels_via,
      ← Category.assoc (actOnLabels O f), actOnLabels_via, Category.assoc]
    rfl

def constructLift (rich : ∀ x y, FullyFaithful (split F x y)) : LiftedAction F where
  categories x := (relabel (label O x)).bundled
  inc x := relabelMap (label O x)
  fullyFaithful _ := fun _ _ => Algebra.BigradedComplex.CochainMap.quasiIso_id _
  essentiallySurjective _ := relabel_essentiallySurjective _
  all := O.all
  cutFullyFaithful := rich
  unitObj := O.root
  actOnLabels := actOnLabels O
  actOnLabels_id _ := actOnLabels_id O
  actOnLabels_comp := actOnLabels_comp O
  actOnLabels_inc := actOnLabels_via O
  tensorObj := O.pair
  assoc := O.assoc
  left := O.left
  right := O.right
  tensorMap := O.tensorMap
  tensorObj_inc := O.eval_pair

end RelabeledAction

def LiftedAction.ofUnaryData (K : Generators C)
    (rich : ∀ x y, FullyFaithful (split F x y))
    (buds : CanLiftUnary ((SplitDiagram.objects _).obj F)) :
    LiftedAction F :=
  RelabeledAction.constructLift ((UnaryLift.ofUnaryData buds).objectLifts K) rich

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
