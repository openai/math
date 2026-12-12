import OAI.Algebra.LaurentSeriesAtInfinity.Grading
import OAI.Geometry.Skein.WeightedTangle.LabelMaps
import OAI.Geometry.Skein.WeightedTangle.ParallelArrows

/-!
Ordinary and twisted interpretations are related by reduction, localization and a dense embedding of
unweighted tangles.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X Y : Labels} {C : Interpretation X} {s : WeightedTangle.Site M}

/-- Enhancement of unary action. -/
structure UnaryFunctor (W : FunctorialAction C) {t : WeightedTangle.Site N}
    (A : Context X True t s) where
  op : C.category t ⥤ₕ C.category s
  app (x : ClosedTerm X True t) : (C.category s).Iso (op.obj (C.eval x)) (C.eval (A.fill x))
  square {x y : ClosedTerm X True t} (u : C.homology x y) :
    W.act A u ⋄ (app x).val = (app y).val ⋄ op.mapCohomology u

section binary
variable {K : Bool → Manifold.Collars.CollaredPiece 2} {t : ∀ i, WeightedTangle.Site (K i)}
  {g : Prop}

def Term.binaryFunctor (A : Term X g t s)
    (x : ClosedTerm X g (t false)) (y : ClosedTerm X g (t true)) : ClosedTerm X g s :=
  A.plug (both x y)

def Term.high (A : Term X g t s) (x : ClosedTerm X g (t false)) :
    Context X g (t true) s :=
  A.partialSubstitution (both x (ClosedTerm.of X (t true).exists_regularTangle.some)) true

def Term.low (A : Term X g t s) (y : ClosedTerm X g (t true)) :
    Context X g (t false) s :=
  A.partialSubstitution (both (ClosedTerm.of X (t false).exists_regularTangle.some) y) false

lemma Term.fill_high (A : Term X g t s) (x y) : (A.high x).fill y = A.binaryFunctor x y :=
  A.fill_partialSubstitution_at _ true (both x y)
    (fun | false => fun _ => rfl | true => fun n => (n rfl).elim)

lemma Term.fill_low (A : Term X g t s) (x y) : (A.low y).fill x = A.binaryFunctor x y :=
  A.fill_partialSubstitution_at _ false (both x y)
    (fun | true => fun _ => rfl | false => fun n => (n rfl).elim)

/-- Enhancement of binary action. -/
structure BinaryFunctor (W : FunctorialAction C) (A : Term X True t s) where
  op : (C.category (t false)).tensorProduct (C.category (t true)) ⥤ₕ C.category s
  app (x : ClosedTerm X True (t false)) (y : ClosedTerm X True (t true)) :
    (C.category s).Iso (op.obj (C.eval x, C.eval y)) (C.eval (A.binaryFunctor x y))
  high (x : ClosedTerm X True (t false))
      {y z : ClosedTerm X True (t true)} (u : C.homology y z) :
    W.applyContext (A.high x) (C.arrow _ _ u) =
      C.arrow _ _ ((app x z).val ⋄ op.underlying.mapCohomology₂ (C.one x) u ⋄ (app x y).inv)
  low (y : ClosedTerm X True (t true))
      {x z : ClosedTerm X True (t false)} (u : C.homology x z) :
    W.applyContext (A.low y) (C.arrow _ _ u) =
      C.arrow _ _ ((app z y).val ⋄ op.underlying.mapCohomology₂ u (C.one y) ⋄ (app x y).inv)

end binary

/-- Labels (in particular unary atoms) hit all objects up to equivalence. -/
def LabelSurjective (C : Interpretation X) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (x : C.category s),
    ∃ y : X s, (C.category s).Isomorphic x (C.eval (ClosedTerm.atom X y))

structure OrdinaryTheory where
  labels : Labels
  interpretation : Interpretation labels
  action : FunctorialAction interpretation
  transport : Transport action True
  complete {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) : (interpretation.category s).IsComplete
  labelSurjective : LabelSurjective interpretation
  unary {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N}
      (A : Context labels True t s) : UnaryFunctor action A
  binary {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {K : Bool → Manifold.Collars.CollaredPiece 2}
      {t : ∀ i, WeightedTangle.Site (K i)}
      (A : Term labels True t s) : BinaryFunctor action A

variable {E : Interpretation Y} {g : Prop} {F : TermMap X Y g}

structure FunctorLift (H : InterpretationMap C E F) where
  op {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) : C.category s ⥤ₕ E.category (F.site s)
  app {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm X True s) :
    (E.category (F.site s)).Iso ((op s).obj (C.eval x)) (E.eval (F.mapRegular x))
  square {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm X True s} (u : C.homology x y) :
    H.map u ⋄ (app x).val = (app y).val ⋄ (op s).mapCohomology u

structure TheoryMap (A B : OrdinaryTheory) where
  label : LabelMap A.labels B.labels
  transportMap : TransportMap A.transport B.transport (label.relabel True)
  functorLift : FunctorLift transportMap.toInterpretationMap

variable {A B : OrdinaryTheory}

structure WeightGrading (R : TheoryMap B A) where
  weight {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} : ℤ → ClosedTerm B.labels True s → Prop
  plug {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {I : Type} [Fintype I] {L : I → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, WeightedTangle.Site (L i)} (P : RegularOp t s) (n : I → ℤ)
    {x : ∀ i, ClosedTerm B.labels True (t i)} (w : ∀ i, weight (n i) (x i)) :
    weight (∑ i, n i) ((Term.pure B.labels P).plug x)
  zero {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm B.labels True s} {m n : ℤ}
    (xm : weight m x) (yn : weight n y) (mn : m < n) (f : B.interpretation.homology x y) : f = 0
  lift_hom {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm B.labels True s} {m n : ℤ}
    (xm : weight m x) (yn : weight n y) (nm : n ≤ m) :
    Bijective (R.transportMap.map (x := x) (y := y))
  lift {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm A.labels True s) (m : ℤ) :
    ∃ y, weight m y ∧ (A.interpretation.category s).Isomorphic (A.interpretation.eval x) (A.interpretation.eval (R.label.apply y))
  gen {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) :
    (B.interpretation.category s).Generates
      (fun x : {x : ClosedTerm B.labels True s // ∃ m, weight m x} => B.interpretation.eval x.1)

lemma WeightGrading.weight_tangle {R : TheoryMap B A} (T : WeightGrading R) (z : RegularTangle s) :
    T.weight 0 (ClosedTerm.of B.labels z) := by
  let y i := (i : Empty).elim (C := ClosedTerm B.labels True (noSites i))
  have h := T.plug (.null noSites z) Empty.elim (x := y) (fun i => i.elim)
  change T.weight _ ((ClosedTerm.of B.labels z).plug y) at h
  rwa [Term.plug_empty, Fintype.sum_empty] at h

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {s : WeightedTangle.Boundary M} {t : ∀ i, WeightedTangle.Boundary (L i)} {X : Labels}
  {g : Prop}

abbrev ClosedTerm.weightZero (X : Labels) (a : DecoratedTangle s) :
    ClosedTerm X g (Site.weightZero s ⟨a⟩) :=
  .of X (.weightZero a)

abbrev Term.weightZero (X : Labels) [Finite I] (dom : ∀ i, Nonempty (DecoratedTangle (t i)))
    (cod : Nonempty (DecoratedTangle s)) (A : Insertion t s) (big : NondegenerateInputs L M) :
    Term X g (fun i => Site.weightZero (t i) (dom i)) (Site.weightZero s cod) :=
  .pure X (.weightZero dom cod A big)

lemma TermPlot.weightZero_term (X : Labels) {s : P → WeightedTangle.Boundary M}
    {a : ∀ p, DecoratedTangle (s p)} (h : DecoratedTanglePlot a) :
    TermPlot (fun p => ClosedTerm.weightZero X (g := g) (a p)) :=
  .of X (.weightZero h) (.weightZero h)

lemma Term.plug_ofColoredTangle [Finite I] {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)}
    (A : AdmissibleOp t s) (h : g → DisjointWeights A.profile) (x : ∀ i, ColoredTangle (t i))
      (k : ∀ i, g → DisjointWeights (x i).profile) :
    (Term.ofAdmissibleOp X A h).plug (fun i => ClosedTerm.ofColoredTangle X (x i) (k i)) =
      ClosedTerm.ofColoredTangle X (A.regularOp x) (fun r => A.toColoredOp.disjointWeights _ (h r)
          (fun i => k i r)) := by
  refine ClosedTerm.ext ?_ ?_
  · rw [plug_profile]
    symm
    apply paste_unique
    · exact fun c _ hy => A.exterior x c hy
    exact fun i c => A.see i x c
  rw [plug_marks]
  change ∅ ∪ (⋃ i : I, (fun z => Mark.post z (A.placements i)) '' (∅ : Set (Mark X (L i)))) = ∅
  simp only [image_empty, iUnion_empty, union_empty]

lemma Term.plug_of [Finite I] {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (A : RegularOp t s) (x : ∀ i, RegularTangle (t i)) :
    (Term.pure (g := g) X A).plug (fun i => ClosedTerm.of X (x i)) =
      ClosedTerm.of X (A.filled x) :=
  plug_ofColoredTangle ..

lemma Term.plug_weightZero [Finite I] (A : Insertion t s) (big : NondegenerateInputs L M)
    (x : ∀ i, DecoratedTangle (t i)) :
    (Term.weightZero (g := g) X (fun i => ⟨x i⟩) ⟨A.insert x⟩ A big).plug
      (fun i => ClosedTerm.weightZero X (x i)) =
      ClosedTerm.weightZero X (A.insert x) :=
  (plug_of ..).trans (congrArg (ClosedTerm.of X) (RegularOp.filled_weightZero ..))

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

structure BareTheory where
  dg {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Boundary M) : CategoryTheory.BigradedDG.Morita.IndexedCategory (DecoratedTangle s)
  unary {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} (p : Unary t s) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (dg t) (dg s) (fun x => p.insert (fun _ => x))
  binary {M : Manifold.Collars.CollaredPiece 2} {L : Bool → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : ∀ i, WeightedTangle.Boundary (L i)}
    (p : Insertion t s) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor ((dg (t false)) ⊠ dg (t true)) (dg s) (fun xy => p.insert (both xy.1 xy.2))
  move {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (s p)}
    (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y) (p q : P) :
    CategoryTheory.BigradedDG.Morita.CohomologyMap ((dg (s p)).homComplex (x p) (y p)) ((dg (s q)).homComplex (x q) (y q))

def ClosedPath.weightZero (X : Labels) {g : Prop}
    {s : P → WeightedTangle.Boundary M} {x : ∀ p, DecoratedTangle (s p)} (h : DecoratedTanglePlot x)
      (p q : P) :
    ClosedPath X g (fun p => Site.weightZero _ ⟨x p⟩) p q :=
  ⟨_, .weightZero_term X h, (RegularTangle.weightZero _).disjointWeights,
      (RegularTangle.weightZero _).disjointWeights⟩

variable {G : BareTheory} {A : OrdinaryTheory}

structure BareEmbedding (G : BareTheory) (A : OrdinaryTheory) where
  enter {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Boundary M) (h : Nonempty (DecoratedTangle s)) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (G.dg s) (A.interpretation.category (.weightZero s h)).underlying (fun x => A.interpretation.eval (ClosedTerm.weightZero A.labels x))

def BareEmbedding.map (R : BareEmbedding G A) {s : WeightedTangle.Boundary M}
    {x y : DecoratedTangle s} :
    CategoryTheory.BigradedDG.Morita.CohomologyMap ((G.dg s).homComplex x y)
      (A.interpretation.complex (ClosedTerm.weightZero A.labels x)
        (ClosedTerm.weightZero A.labels y)) :=
  (R.enter s ⟨x⟩).mapCohomology

def BareEmbedding.mapArrow (R : BareEmbedding G A) {s : WeightedTangle.Boundary M}
    {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y) :
    Arrow A.interpretation (Site.weightZero s ⟨x⟩) :=
  A.interpretation.arrow _ _ (R.map u)

/-- Ordinary comparison. Includes enhanced equivalence class comparison on placing arrows. -/
structure DenseEmbedding (G : BareTheory) (A : OrdinaryTheory) extends BareEmbedding G A where
  ff {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Boundary M) (h) : (enter s h).FullyFaithful
  gen {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Boundary M) (h) : (A.interpretation.category (Site.weightZero s h)).Generates
    (fun x => A.interpretation.eval (ClosedTerm.weightZero A.labels x))
  move {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (s p)}
    (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y) (p q : P) (u : (G.dg (s p)).cohomHom (x p) (y p)) :
    toBareEmbedding.map (G.move a b p q u) =
      A.transport.move (.weightZero A.labels a p q) (.weightZero A.labels b p q) (toBareEmbedding.map u)
  push {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} (p : Unary t s)
    (big : NondegenerateInputs (fun _ : Unit => N) M) {x y : DecoratedTangle t} (u : (G.dg t).cohomHom x y) :
    A.action.applyContext (Term.weightZero A.labels (fun _ => ⟨x⟩) ⟨p.insert (fun _ => x)⟩ p big) (toBareEmbedding.mapArrow u) =
      toBareEmbedding.mapArrow ((G.unary p).mapCohomology u)
  unary {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} (p : Unary t s)
    (big : NondegenerateInputs (fun _ : Unit => N) M) (dom : Nonempty (DecoratedTangle t)) (cod : Nonempty (DecoratedTangle s)) :
    Nonempty (CategoryTheory.BigradedDG.Morita.DerivedEquivalence ((G.unary p).bimodule ⊚ (enter s cod).bimodule)
      ((enter t dom).bimodule ⊚ (A.unary (Term.weightZero A.labels (fun _ => dom) cod p big)).op.underlying.bimodule))
  binary {M : Manifold.Collars.CollaredPiece 2} {L : Bool → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : ∀ i, WeightedTangle.Boundary (L i)}
    (p : Insertion t s) (big : NondegenerateInputs L M) (dom : ∀ i, Nonempty (DecoratedTangle (t i))) (cod : Nonempty (DecoratedTangle s)) :
    Nonempty (CategoryTheory.BigradedDG.Morita.DerivedEquivalence ((G.binary p).bimodule ⊚ (enter s cod).bimodule)
      (((enter _ (dom false)).bimodule.tensor (enter _ (dom true)).bimodule) ⊚
        (A.binary (Term.weightZero A.labels dom cod p big)).op.underlying.bimodule))

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

abbrev AllowedPole (l : Bool) (n : ℤ) := l = false → n ≤ 0

lemma AllowedPole.zero (l : Bool) : AllowedPole l 0 := fun _ => le_rfl

lemma AllowedPole.free (n) : AllowedPole true n := by simp [AllowedPole]

lemma AllowedPole.add {l n m} (a : AllowedPole l n) (b : AllowedPole l m) : AllowedPole l (n + m) :=
  fun h => add_nonpos (a h) (b h)

structure TwistSystem (A : OrdinaryTheory) where
  labels : Labels
  forgetfulLabels : ForgetfulLabels labels A.labels
  interpretations : Bool → Interpretation labels
  reduction : InterpretationMap (interpretations false) A.interpretation forgetfulLabels.termMap
  localization : InterpretationMap (interpretations false) (interpretations true) (.id labels True)
  inversePower (l : Bool) {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s)
      (n : ℤ) (hn : AllowedPole l n) : (interpretations l).homology x x
  grade (l : Bool) {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s)
      (n : ℤ) (hn : AllowedPole l n) :
    Morita.Homogeneous (-Algebra.LaurentSeriesAtInfinity.degreeShift n) (inversePower l x n hn)
  zero (l : Bool) {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s) :
    inversePower l x 0 (.zero _) = (interpretations l).one x
  add (l : Bool) {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s)
      {n m} (hn : AllowedPole l n) (hm : AllowedPole l m) :
    inversePower l x n hn ⋄ inversePower l x m hm = inversePower l x (n+m) (hn.add hm)
  comm (l : Bool) {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm labels True s}
      (u : (interpretations l).homology x y) {n} (hn : AllowedPole l n) :
    inversePower l y n hn ⋄ u = u ⋄ inversePower l x n hn
  positivePower_reduces {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s) {n : ℤ} (hn : n < 0) :
    reduction.map (inversePower false x n (fun _ => hn.le)) = 0
  localizesPower {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s) {n} (hn : AllowedPole false n) :
    localization.map (inversePower false x n hn) = inversePower true x n (.free _)

variable {A : OrdinaryTheory} {s : WeightedTangle.Site M}

namespace TwistSystem
variable (R : TwistSystem A)

abbrev integral := R.interpretations false

abbrev laurent := R.interpretations true

variable {x y z : ClosedTerm R.labels True s}

def reduceHom :
    Morita.CohomologyMap (R.integral.complex x y) (A.interpretation.complex
        (R.forgetfulLabels.closedTerm x) (R.forgetfulLabels.closedTerm y)) :=
  R.reduction.map

def localizeHom : Morita.CohomologyMap (R.integral.complex x y) (R.laurent.complex x y) :=
  R.localization.map

lemma reduceHom_mul (u : R.integral.homology y z) (v : R.integral.homology x y) :
    R.reduceHom (u ⋄ v) = R.reduceHom u ⋄ R.reduceHom v := R.reduction.map_mul u v

lemma localizeHom_mul (u : R.integral.homology y z) (v : R.integral.homology x y) :
    R.localizeHom (u ⋄ v) = R.localizeHom u ⋄ R.localizeHom v := R.localization.map_mul u v

lemma reduceHom_one (x : ClosedTerm R.labels True s) :
    R.reduceHom (R.integral.one x) = A.interpretation.one _ :=
  R.reduction.map_one x

lemma localizeHom_one (x : ClosedTerm R.labels True s) :
    R.localizeHom (R.integral.one x) = R.laurent.one _ :=
  R.localization.map_one x

abbrev laurentPower (x : ClosedTerm R.labels True s) (n : ℤ) : R.laurent.homology x x :=
  R.inversePower true x n (.free _)

lemma laurentPower_zero (x : ClosedTerm R.labels True s) : R.laurentPower x 0 = R.laurent.one _ :=
  R.zero true x

lemma laurentPower_add (x : ClosedTerm R.labels True s) (n m : ℤ) :
    R.laurentPower x n ⋄ R.laurentPower x m = R.laurentPower x (n+m) :=
  R.add true x _ _

lemma laurentPower_comm (u : R.laurent.homology x y) (n : ℤ) :
    R.laurentPower y n ⋄ u = u ⋄ R.laurentPower x n := R.comm true u _

lemma localizeHom_inversePower (x : ClosedTerm R.labels True s) {n} (h : AllowedPole false n) :
    R.localizeHom (R.inversePower false x n h) = R.laurentPower x n := R.localizesPower x h

/-- Witness in integral arrows for a Laurent arrow, shifted by n powers to clear pole. -/
def Clears (n : ℤ) (u : R.laurent.homology x y) (v : R.integral.homology x y) : Prop :=
  u = R.laurentPower y n ⋄ R.localizeHom v

end TwistSystem

structure TwistTransport (R : TwistSystem A) where
  action (l : Bool) : FunctorialAction (R.interpretations l)
  transport (l : Bool) : Transport (action l) True
  act_inversePower (l : Bool) {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N}
    (P : Context R.labels True t s) (x) {n} (hn : AllowedPole l n) :
    (action l).act P (R.inversePower l x n hn) = R.inversePower l _ n hn
  move_inversePower (l : Bool) {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Site M} {p q : P}
    (x : ClosedPath R.labels True s p q) {n} (hn : AllowedPole l n) :
    (transport l).move x x (R.inversePower l x.lo n hn) = R.inversePower l _ n hn
  action_red : PreservesAction R.reduction (action false) A.action
  closedPath_red : PreservesTransport R.reduction (transport false) A.transport
  action_localization : PreservesAction R.localization (action false) (action true)
  closedPath_localization : PreservesTransport R.localization (transport false) (transport true)

/-- Vanishing in specified degree. -/
def VanishesIn {I : Type} (S : Morita.IndexedCategory I) (x y : I) (d : Degree) : Prop :=
  ∀ f : S.cohomHom x y, Morita.Homogeneous d f → f = 0

namespace TwistSystem
variable (R : TwistSystem A)

abbrev vanishes (x y : ClosedTerm R.labels True s) :=
  VanishesIn (A.interpretation.category s.forgetWeights).underlying
    (A.interpretation.eval (R.forgetfulLabels.closedTerm x)) (A.interpretation.eval
      (R.forgetfulLabels.closedTerm y))

end TwistSystem

structure LiftingAxioms (R : TwistSystem A) : Prop where
  lift {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm R.labels True s} {d : Degree}
    (silent : ∀ n : ℤ, n < 0 → R.vanishes x y (d + step + Algebra.LaurentSeriesAtInfinity.degreeShift n))
    (f : A.interpretation.homology (R.forgetfulLabels.closedTerm x) (R.forgetfulLabels.closedTerm y)) (gr : Morita.Homogeneous d f) :
    ∃ u : R.integral.homology x y, Morita.Homogeneous d u ∧ R.reduceHom u = f
  detect {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm R.labels True s} {d : Degree}
    (silent : ∀ n : ℤ, n < 0 → R.vanishes x y (d + Algebra.LaurentSeriesAtInfinity.degreeShift n))
    (u : R.integral.homology x y) (gr : Morita.Homogeneous d u) (van : R.reduceHom u = 0) :
    u = 0
  reflectsIsos {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm R.labels True s}
    (u : R.integral.homology x y) (gr : Morita.Homogeneous 0 u) (i : Morita.IsInvertible (R.reduceHom u)) :
    Morita.IsInvertible u

structure TwistedTheory
    (A : OrdinaryTheory) extends TwistSystem A, TwistTransport toTwistSystem where
  liftingAxioms : LiftingAxioms toTwistSystem

namespace TwistedTheory
variable (T : TwistedTheory A)

def reductionMap : TransportMap (T.transport false) A.transport T.forgetfulLabels.termMap where
  toInterpretationMap := T.reduction
  action := T.action_red
  closedPath := T.closedPath_red

def localizationMap : TransportMap (T.transport false) (T.transport true) (.id T.labels True) where
  toInterpretationMap := T.localization
  action := T.action_localization
  closedPath := T.closedPath_localization

lemma reduceHom_move {s : P → WeightedTangle.Site M} {p q : P}
    (x y : ClosedPath T.labels True s p q)
    (u : T.integral.homology x.lo y.lo) :
    T.reduceHom ((T.transport false).move x y u) =
      A.transport.move (T.forgetfulLabels.termMap.closedPath x)
        (T.forgetfulLabels.termMap.closedPath y) (T.reduceHom u) :=
  T.reductionMap.closedPath x y u

lemma localizeHom_move {s : P → WeightedTangle.Site M} {p q : P}
    (x y : ClosedPath T.labels True s p q)
    (u : T.integral.homology x.lo y.lo) :
    T.localizeHom ((T.transport false).move x y u) = (T.transport true).move x y
      (T.localizeHom u) :=
  T.localizationMap.closedPath x y u

end TwistedTheory

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

variable {s : WeightedTangle.Boundary M} {G : BareTheory} {A : OrdinaryTheory}

namespace TwistedTheory

variable (T : TwistedTheory A)

abbrev integralHom (x y : DecoratedTangle s) :=
  T.integral.homology (ClosedTerm.weightZero T.labels x) (ClosedTerm.weightZero T.labels y)

abbrev laurentHom (x y : DecoratedTangle s) :=
  T.laurent.homology (ClosedTerm.weightZero T.labels x) (ClosedTerm.weightZero T.labels y)

abbrev arrow (x y : DecoratedTangle s) (u : T.laurentHom x y) :
    Arrow T.laurent (.weightZero s ⟨x⟩) :=
  T.laurent.arrow _ _ u

end TwistedTheory

structure LaurentExpansion (R : DenseEmbedding G A) (T : TwistedTheory A) where
  expand {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} :
    T.laurentHom x y →ₗ[ℂ] Algebra.LaurentSeriesAtInfinity ((G.dg s).cohomHom x y)
  grade {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s}
      {u : T.laurentHom x y} {d} (du : CategoryTheory.BigradedDG.Morita.Homogeneous d u) (n : ℤ) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (d + Algebra.LaurentSeriesAtInfinity.degreeShift n) (expand u n)
  laurentPower {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) (n : ℤ) :
    expand (T.laurentPower (ClosedTerm.weightZero T.labels x) n) = Algebra.LaurentSeriesAtInfinity.single n ((G.dg s).one x)
  expand_mul {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y z : DecoratedTangle s} (u : T.laurentHom y z) (v : T.laurentHom x y) :
    expand (u ⋄ v) = Algebra.LaurentSeriesAtInfinity.convolution (G.dg s).mul (expand u) (expand v)
  injective {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x y : DecoratedTangle s) :
    Injective (expand (x := x) (y := y))
  bound {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : T.integralHom x y) :
    (expand (T.localizeHom u)).Bound 0
  reduceHom {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : T.integralHom x y) :
    R.mapArrow (expand (T.localizeHom u) 0) = A.interpretation.arrow _ _ (T.reduceHom u)
  const {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} :
    CategoryTheory.BigradedDG.Morita.CohomologyMap ((G.dg s).homComplex x y) (T.laurent.complex (ClosedTerm.weightZero T.labels x) (ClosedTerm.weightZero T.labels y))
  single {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y) :
    expand (const u) = Algebra.LaurentSeriesAtInfinity.single 0 u
  move {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (s p)}
      (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y) (p q : P) (u : T.laurentHom (x p) (y p)) (n : ℤ) :
    expand ((T.transport true).move (.weightZero T.labels a p q) (.weightZero T.labels b p q) u) n =
      G.move a b p q (expand u n)
  push {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} (p : Unary t s)
      (big : NondegenerateInputs (fun _ : Unit => N) M) {x y : DecoratedTangle t} (u : T.laurentHom x y) :
    ∃ v : T.laurentHom (p.insert fun _ => x) (p.insert fun _ => y),
      (T.action true).applyContext (Term.weightZero T.labels (fun _ => ⟨x⟩) ⟨p.insert (fun _ => x)⟩ p big)
        (T.arrow _ _ u) = T.arrow _ _ v ∧
      ∀ n : ℤ, expand v n = (G.unary p).mapCohomology (expand u n)

namespace LaurentExpansion
variable {R : DenseEmbedding G A} {T : TwistedTheory A} (H : LaurentExpansion R T)
variable {x y : DecoratedTangle s} {n : ℤ}

lemma one (x : DecoratedTangle s) :
    H.expand (T.laurent.one (ClosedTerm.weightZero T.labels x)) =
      Algebra.LaurentSeriesAtInfinity.single 0 ((G.dg s).one x) :=
  T.laurentPower_zero _ ▸ H.laurentPower x 0

lemma clears {u : T.laurentHom x y} {v : T.integralHom x y} (c : T.Clears n u v) :
    (H.expand u).Bound n ∧
    R.mapArrow (H.expand u n) = A.interpretation.arrow _ _ (T.reduceHom v) := by
  rcases c with rfl
  rw [H.expand_mul, H.laurentPower]
  constructor
  · intro k i
    rw [Algebra.LaurentSeriesAtInfinity.single_convolution,
        CategoryTheory.BigradedDG.Morita.id_cohomComp]
    exact H.bound v (by omega)
  · rw [Algebra.LaurentSeriesAtInfinity.single_convolution,
        CategoryTheory.BigradedDG.Morita.id_cohomComp, sub_self, H.reduceHom]

end LaurentExpansion

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

lemma AllowedPole.w : AllowedPole false (-1) := fun _ => by decide

abbrev TwistSystem.w (S : TwistSystem A) {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
    (x : ClosedTerm S.labels True s) :=
  S.inversePower false x (-1) AllowedPole.w

/-- Class-level localization. Laws for the integral and Laurent actions are independent of the
specific chain-level model. This is our link between the two. -/
structure LocalizationAtW (S : TwistSystem A) : Prop where
  clears {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm S.labels True s} (f : S.laurent.homology x y) :
    ∃ n u, S.Clears n f u
  kernelTorsion {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm S.labels True s} (u : S.integral.homology x y) :
    S.localizeHom u = 0 → ∃ n hn, S.inversePower false y n hn ⋄ u = 0

/-- Lifting across vanishing leading coefficient. -/
def KernelDivisibleByW (S : TwistSystem A) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm S.labels True s}
    (u : S.integral.homology x y),
    S.reduceHom u = 0 → ∃ v, u = S.w y ⋄ v

structure SeparatedAtZero (S : TwistSystem A) : Prop where
  into {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x y : DecoratedTangle s) :
    Injective (fun u : S.integral.homology (ClosedTerm.weightZero S.labels x) (ClosedTerm.weightZero S.labels y) => S.localizeHom u)
  vanish {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s}
      (f : S.laurent.homology (ClosedTerm.weightZero S.labels x) (ClosedTerm.weightZero S.labels y)) :
    (∀ n, ∃ u, S.Clears n f u) → f = 0

structure IntegralTransport (S : TwistSystem A) where
  action : FunctorialAction S.integral
  integralTransport : Transport action True
  act_inversePower {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {t : Site N}
      (P : Context S.labels True t s) (x) {n} (hn : AllowedPole false n) :
    action.act P (S.inversePower false x n hn) = S.inversePower false _ n hn
  move_inversePower {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → Site M} {p q : P}
      (x : ClosedPath S.labels True s p q) {n} (hn : AllowedPole false n) :
    integralTransport.move x x (S.inversePower false x.lo n hn) = S.inversePower false _ n hn
  action_red : PreservesAction S.reduction action A.action
  closedPath_red : PreservesTransport S.reduction integralTransport A.transport

structure IntegralConstants (R : DenseEmbedding G A) (T : TwistedTheory A) where
  const {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} :
    Morita.CohomologyMap ((G.dg s).homComplex x y) (T.integral.complex (ClosedTerm.weightZero T.labels x) (ClosedTerm.weightZero T.labels y))
  reduceHom {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y) :
    R.mapArrow u = A.interpretation.arrow _ _ (T.reduceHom (const u))
  one {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    const ((G.dg s).one x) = T.integral.one _
  mul {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y z : DecoratedTangle s} (u : (G.dg s).cohomHom y z) (v : (G.dg s).cohomHom x y) :
    const (u ⋄ v) = const u ⋄ const v
  move {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (s p)}
      (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y) (p q : P) (u : (G.dg (s p)).cohomHom (x p) (y p)) :
    const (G.move a b p q u) =
      (T.transport false).move (.weightZero T.labels a p q) (.weightZero T.labels b p q) (const u)
  push {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} (p : Unary t s)
      (big : NondegenerateInputs (fun _ : Unit => N) M) {x y : DecoratedTangle t} (u : (G.dg t).cohomHom x y) :
    (T.action false).applyContext (Term.weightZero T.labels (fun _ => ⟨x⟩) ⟨p.insert (fun _ => x)⟩ p big)
      (T.integral.arrow _ _ (const u)) =
    T.integral.arrow _ _ (const ((G.unary p).mapCohomology u))

variable {R : DenseEmbedding G A} {T : TwistedTheory A} {U : TwistedTheory B}

def IntegralConstants.Align (I : IntegralConstants R T) (H : LaurentExpansion R T) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s}
    (u : (G.dg s).cohomHom x y),
    T.localizeHom (I.const u) = H.const u

variable {F : TermMap T.labels U.labels True}

def PreservesPower (p : TransportMap (T.transport false) (U.transport false) F) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm T.labels True s) {n}
    (hn : AllowedPole false n),
    p.map (T.inversePower false x n hn) = U.inversePower false _ n hn

/-- Laurent upper half of a scalar-preserving change. -/
structure LocalizationLift (p : TransportMap (T.transport false) (U.transport false) F) where
  map : TransportMap (T.transport true) (U.transport true) F
  localizeHom {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm T.labels True s} (u : T.integral.homology x y) :
    map.map (T.localizeHom u) = U.localizeHom (p.map u)
  laurentPower {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm T.labels True s) (n : ℤ) :
    map.map (T.laurentPower x n) = U.laurentPower _ n
  ff {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x y : ClosedTerm T.labels True s) :
    Bijective (p.map (x := x) (y := y)) → Bijective (map.map (x := x) (y := y))

end

end OAI.Geometry.Skein.WeightedTangle

/-! ## Enhanced constants -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

open PhasedTangle

variable {A : OrdinaryTheory}

namespace TwistSystem
variable (T : TwistSystem A) (G : BareTheory)

abbrev Constants :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
    {x y : DecoratedTangle s},
    (G.dg s).cohomHom x y → T.integral.homology (ClosedTerm.weightZero T.labels x)
      (ClosedTerm.weightZero T.labels y)

end TwistSystem

end

end OAI.Geometry.Skein.WeightedTangle

/-! ## Enhanced constants, as data -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

open PhasedTangle
variable {A : OrdinaryTheory}

def TwistSystem.EnhancedConstants (T : TwistSystem A) (G : BareTheory) (c : T.Constants G) :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Boundary M) (h),
    {C : CategoryTheory.BigradedDG.Morita.QuasiFunctor (G.dg s) (T.integral.category
          (Site.weightZero s h)).underlying
        (fun x => T.integral.eval (ClosedTerm.weightZero T.labels x)) //
      ∀ {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y), C.mapCohomology u = c u}

variable {G : BareTheory} {R : DenseEmbedding G A} {T : TwistedTheory A}

structure LaurentExpansion.EnhancedConstants (H : LaurentExpansion R T) where
  c : T.Constants G
  enhance : T.EnhancedConstants G (@c)
  localizeHom_ok : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y),
    T.localizeHom (c u) = H.const u

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {G : BareTheory}
  {A : OrdinaryTheory}
    {s : WeightedTangle.Boundary M} {x y z : DecoratedTangle s}

def BareTheory.transportId (G : BareTheory) {x : P → DecoratedTangle s} (h : DecoratedTanglePlot x)
    (p q : P) :
    (G.dg s).cohomHom (x p) (x q) :=
  G.move (DecoratedTanglePlot.const (x p)) h p q ((G.dg s).one (x p))

namespace BareEmbedding
variable (R : BareEmbedding G A)

lemma map_one (x : DecoratedTangle s) :
    R.map ((G.dg s).one x) = A.interpretation.one (ClosedTerm.weightZero A.labels x) :=
  (R.enter s ⟨x⟩).mapCohomology_one x

lemma map_mul (u : (G.dg s).cohomHom y z) (v : (G.dg s).cohomHom x y) :
    R.map (u ⋄ v) = R.map u ⋄ R.map v :=
  (R.enter s ⟨x⟩).mapCohomology_mul u v

lemma mapArrow_one (x : DecoratedTangle s) :
    R.mapArrow ((G.dg s).one x) = A.interpretation.idArrow (ClosedTerm.weightZero A.labels x) :=
  congrArg (A.interpretation.arrow _ _) (R.map_one x)

lemma mapArrow_mul (u : (G.dg s).cohomHom y z) (v : (G.dg s).cohomHom x y) :
    R.mapArrow (u ⋄ v) = R.mapArrow u * R.mapArrow v :=
  (congrArg (A.interpretation.arrow _ _) (R.map_mul u v)).trans (Interpretation.arrow_mul ..)

lemma mapArrow_smul (c : ℂ) (u : (G.dg s).cohomHom x y) :
    R.mapArrow (c • u) = c • R.mapArrow u :=
  congrArg (A.interpretation.arrow _ _) (map_smul R.map.toLinearMap c u)

lemma grade_mapArrow {u : (G.dg s).cohomHom x y} {d} (h : Morita.Homogeneous d u) :
    (R.mapArrow u).grade d :=
  R.map.map_degree h

lemma route_mapArrow (u : (G.dg s).cohomHom x y) :
    (R.mapArrow u).Route (ClosedTerm.weightZero A.labels x) (ClosedTerm.weightZero A.labels y) :=
  ⟨rfl, rfl⟩

end BareEmbedding

namespace DenseEmbedding

variable (T : DenseEmbedding G A)

lemma embedding_bij (x y : DecoratedTangle s) :
    Bijective (T.map (x := x) (y := y)) :=
  T.ff s ⟨x⟩ x y

lemma mapArrow_inj (x y : DecoratedTangle s) :
    Injective (T.toBareEmbedding.mapArrow (x := x) (y := y)) :=
  fun _ _ h => (T.embedding_bij x y).injective (A.interpretation.arrow_injective _ _ h)

lemma mapArrow_exists {u : Arrow A.interpretation (Site.weightZero s ⟨x⟩)}
    (h : u.Route (ClosedTerm.weightZero A.labels x) (ClosedTerm.weightZero A.labels y)) :
    ∃ v : (G.dg s).cohomHom x y, T.mapArrow v = u := by
  obtain ⟨w, rfl⟩ := h.write
  obtain ⟨v, rfl⟩ := (T.embedding_bij x y).surjective w
  exact ⟨v, rfl⟩

lemma parallel_move {s : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (s p)}
    (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y) (p q : P)
      (u : (G.dg (s p)).cohomHom (x p) (y p)) :
    A.transport.Parallel (ClosedPath.weightZero A.labels a p q)
      (ClosedPath.weightZero A.labels b p q)
      (T.mapArrow u) (T.mapArrow (G.move a b p q u)) :=
  ⟨T.map u, rfl, congrArg (A.interpretation.arrow _ _) (T.move a b p q u).symm⟩

private lemma weightZero_const (A : OrdinaryTheory) (x : DecoratedTangle s) (p q : P) :
    ClosedPath.weightZero A.labels (g := True) (.const x) p q =
      TermPath.const p q (ClosedTerm.weightZero A.labels x) :=
  TermPath.ext rfl

lemma mapArrow_transportId {x : P → DecoratedTangle s} (h : DecoratedTanglePlot x) (p q : P) :
    T.mapArrow (G.transportId h p q) = A.transport.transportId
      (ClosedPath.weightZero A.labels h p q) := by
  have b := T.parallel_move (.const (x p)) h p q ((G.dg s).one (x p))
  rw [BareEmbedding.mapArrow_one, weightZero_const] at b
  let t : ClosedPath A.labels True (fun _ => Site.weightZero s ⟨x p⟩) p q :=
    ClosedPath.weightZero A.labels h p q
  have e : ClosedTerm.weightZero A.labels (x p) = t.lo := rfl
  rw [e] at b
  exact b.unique (A.transport.transportId_parallel t)

end DenseEmbedding

end

end OAI.Geometry.Skein.WeightedTangle
