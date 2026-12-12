import OAI.CategoryTheory.FilteredDG.ColumnModule
import OAI.CategoryTheory.FilteredDG.TensorComparison
import OAI.Geometry.ExoticSphere.JetCharts.LocalizedBounds

/-!
Decomposing a tensor weight into pairs of weights propagates cohomological lower bounds and tensor
bounds for the corresponding modules.
-/

namespace OAI.CategoryTheory.FilteredDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory DG DG.DerivedBimodule
open OAI.Algebra.BigradedComplex BigradedDG

section

variable {K : Type} [Fintype K] {A B C : Morita.DGAlgebra}

structure ModuleSumRetract (M : K → Morita.Bimodule A B) (T : Morita.Bimodule A B) where
  incl (k : K) : M k ⟶ T
  project (k : K) : T ⟶ M k
  sum_eq (x : T.c () ()) :
    ∑ k, (incl k).app () () ((project k).app () () x) = x

variable {M : K → Morita.Bimodule A B} {T : Morita.Bimodule A B} (d : ModuleSumRetract M T)

namespace ModuleSumRetract

def sumRetract : SumRetract (fun k => (M k).c () ()) (T.c () ()) :=
  ⟨fun k => (d.project k).app () (), fun k => (d.incl k).app () (), d.sum_eq⟩

include d in
lemma lower {n} (h : ∀ k, (M k).VanishesBelow n) : T.VanishesBelow n :=
  fun _ _ => d.sumRetract.vanishesBelow (fun k => h k () ())

def prepend (R : Morita.Bimodule C A) : ModuleSumRetract (fun k => R ⊚ M k) (R ⊚ T) where
  incl k := Morita.Bimodule.barMap (𝟙 R) (d.incl k)
  project k := Morita.Bimodule.barMap (𝟙 R) (d.project k)
  sum_eq z := by
    induction z using Morita.Bimodule.wordInduction with
    | zero => simp
    | add _ _ a b => simp only [CochainMap.map_add, Finset.sum_add_distrib, a, b]
    | word =>
      rename_i n i j s x y
      simp only [Morita.Bimodule.barMap_word, Morita.Bimodule.id_app]
      rw [← map_sum, d.sum_eq]

include d in
lemma rel {n} (h : ∀ k, (M k).ShiftsBound n) : T.ShiftsBound n :=
  fun R _ hr => (d.prepend R).lower (fun k => h k hr)

def assemble {N : K → Morita.LeftModule A} {P : Morita.LeftModule A}
    (a : SumRetract (fun k => (N k).c () ()) (P.c () ()))
    (lin : ∀ k b x,
      a.incl k (((N k).pairLeft () () ()).e b x) = (P.pairLeft () () ()).e b (a.incl k x))
    (ret : ∀ k x, a.project k (a.incl k x) = x)
    (zero : ∀ k j, k ≠ j → ∀ x, a.project k (a.incl j x) = 0) :
    ModuleSumRetract N P where
  incl k := leftHom (fun _ => a.incl k) (fun _ _ => lin k)
  project k := leftHom (fun _ => a.project k) (by
    rintro ⟨⟩ ⟨⟩ b x
    change a.project k _ = ((N k).pairLeft _ _ _).e b (a.project k x)
    rw [← a.sum x, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lin]
    by_cases e : k = j
    · cases e; rw [ret, ret]
    · rw [zero _ _ e, zero _ _ e, map_zero])
  sum_eq := a.sum

end ModuleSumRetract
end

namespace PointedCat
open OAI.Geometry.ExoticSphere.JetCharts
open Functor.LaxMonoidal

variable (X Y : PointedCat .bigraded)

abbrev weightModule (w : Weight) : Morita.LeftModule (weightZero.obj X) :=
  X.column () w

abbrev tensorWeightModule (w : Weight) : Morita.LeftModule (weightZero.obj X ⊗ weightZero.obj Y) :=
  (weightModule (X⊗Y) w).res (μ weightZero X Y) (.id _)

abbrev tensorSummand {w : Weight} (i : WeightSplit w) :
    Morita.LeftModule (weightZero.obj X ⊗ weightZero.obj Y) :=
  tensorModule (weightModule X i.left) (weightModule Y i.right)

private abbrev weightIncl (w : Weight) :
    (weightModule X w).c () () ⟶ (total.obj X).homComplex () () :=
  ((X.filtration () ()).weight w).inclusion

private abbrev action (w : Weight) :=
  (weightModule X w).pairLeft () () ()

private abbrev multiplication := (total.obj X).compPair () () ()

private lemma action_weightIncl (w : Weight) (a x) :
    weightIncl X w ((action X w).e a x) = (multiplication X).e (weightIncl X 0 a)
      (weightIncl X w x) :=
  rfl

def moduleSumRetract (w : Weight) :
    ModuleSumRetract (tensorSummand X Y (w := w)) (tensorWeightModule X Y w) :=
  ModuleSumRetract.assemble (IndexedFiltered.sumRetract_tensor X Y () () w)
    (fun i a x => Subtype.ext <|
      DGModule.interchange _ _ _ _ _ _ (action_weightIncl X i.left) (action_weightIncl Y i.right) a x)
    (fun i => (X.filtration () ()).projectSummand_same (Y.filtration () ()) i)
    (fun _ _ => (X.filtration () ()).projectSummand_complementWeight (Y.filtration () ()))

end PointedCat

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory DG DG.DerivedBimodule
open OAI.Algebra.BigradedComplex BigradedDG OAI.Geometry.ExoticSphere.JetBounds
  OAI.Geometry.ExoticSphere.JetCharts

section

variable {A : Morita.DGAlgebra} {X : Morita.LeftModule A}

private def zeroModuleMap (X : Morita.LeftModule A) : X ⟶ X :=
  leftHom (fun i => (0 : X.c i () ⟶ X.c i ())) (fun _ _ b _ => (map_zero
        ((X.pairLeft _ _ _).e b)).symm)

private lemma barMap_zero (R : Morita.RightModule A) (X : Morita.LeftModule A)
    (z : (R ⊚ X).c () ()) :
    (Morita.Bimodule.barMap (𝟙 R) (zeroModuleMap X)).app () () z = 0 := by
  induction z using Morita.Bimodule.wordInduction with
  | zero => simp
  | add _ _ h k => rw [CochainMap.map_add,h,k,zero_add]
  | word =>
    rw [Morita.Bimodule.barMap_word]
    exact map_zero (Morita.Bimodule.word R X _ _)

lemma acyclic_bar (h : Chains.Acyclic (X.c () ())) (R : Morita.RightModule A) :
    Chains.Acyclic ((R ⊚ X).c () ()) := by
  have q : Morita.BimoduleMap.QuasiIso (Morita.Bimodule.barMap (𝟙 R) (zeroModuleMap X)) :=
    Morita.Bimodule.barMap_weakEquiv (WeakEq.id _) (fun _ _ => Chains.weakEq_of_acyclic _ h h)
  rw [Chains.acyclic_iff]
  have all (z : (R ⊚ X).cohomology () ()) : z = 0 := by
    obtain ⟨x, rfl⟩ := (Morita.BimoduleMap.bij _ q () ()).surjective z
    obtain ⟨_, _, rfl⟩ := ((R ⊚ X).c () ()).surj x
    rw [Morita.BimoduleMap.cl]
    exact (Cochain.cl_congr _ (barMap_zero ..)).trans (Cochain.cl_zero _ (map_zero _))
  exact ⟨fun x y => (all x).trans (all y).symm⟩

structure BoundedModule {A : Morita.DGAlgebra} (X : Morita.LeftModule A)
    (S : Set (Morita.AlgebraCohomology A)) (d : ℤ) :
    Prop where
  lower : X.VanishesBelow d
  tensorBound : TensorBound S X d

lemma boundedModule_acyclic (h : Chains.Acyclic (X.c () ())) (S d) :
    BoundedModule X S d where
  lower := fun _ _ _ _ _ _ => (Chains.acyclic_iff.mp h).elim _ _
  tensorBound := fun R _ _ _ _ _ _ _ _ _ =>
    (Chains.acyclic_iff.mp (acyclic_bar h R)).elim _ _

lemma BoundedModule.mono {d e S} (h : BoundedModule X S d) (l : e ≤ d) :
    BoundedModule X S e where
  lower := fun i j _ g => h.lower i j (g.trans_le l)
  tensorBound := fun _ a _ b i j _ g =>
    h.tensorBound _ a _ b i j (g.trans_le (by omega))

variable {B : Morita.DGAlgebra} {Y : Morita.LeftModule B} {S : Set (Morita.AlgebraCohomology A)}
  {T : Set (Morita.AlgebraCohomology B)}
variable {m n : ℤ}

lemma BoundedModule.tensor (b : Morita.FractionCalculus)
    (s : Morita.OreSystem (Morita.generatedFamilies S))
    (t : Morita.OreSystem (Morita.generatedFamilies T))
    (h : BoundedModule X S m) (k : BoundedModule Y T n) :
    BoundedModule (tensorModule X Y) (Morita.TensorFractions.factors S T) (m+n) where
  lower := fun _ _ => vanishesBelow_tensor (h.lower () ()) (k.lower () ())
  tensorBound := TensorBound.tensor b s t h.tensorBound k.tensorBound

lemma ModuleSumRetract.boundedModule {K : Type} [Fintype K] {F : K → Morita.LeftModule A}
    (d : ModuleSumRetract F X) (h : ∀ k, BoundedModule (F k) S m) : BoundedModule X S m where
  lower := d.lower (fun k => (h k).lower)
  tensorBound := fun R a _ b => (d.prepend R).lower (fun k => (h k).tensorBound _ a _ b)

lemma BoundedModule.via (h : BoundedModule X S m) (f : DerivedHom A B) [IsIso f]
    (e : X.zeroMark = graphClass f ⋈ₘ Y.zeroMark) :
    BoundedModule Y ((quasiFunctorClass f).algebraMap '' S) m := by
  have r : adjointClass f ⋈ₘ X.zeroMark = Y.zeroMark := by
    rw [e, ← MarkedClass.assoc, adjoint_graph_of_iso, MarkedClass.unit_compose]
  refine ⟨lower_iso h.lower r, ?_⟩
  rw [← (Represents.representative f).ring]
  exact h.tensorBound.returns (Represents.representative f) r

lemma BoundedModule.of_restriction (f : A ⟶ B) [IsIso f]
    (h : BoundedModule (Y.res f (.id _)) S m) :
    BoundedModule Y ((quasiFunctorClass (ho f)).algebraMap '' S) m := by
  have := (WeakEq.iso f).isIso
  exact h.via (ho f) (markedClass_resL ⟨Y, 0, Morita.Homogeneous.zero⟩ f)

end

namespace PointedCat

lemma weightModule_corep (X : PointedCat .bigraded) :
    Morita.Bimodule.RepresentsColumn (P := weightModule X 0) (i := ()) (j := ())
      ((weightZero.obj X).one ()) where
  gr := (weightZero.obj X).one_degree ()
  bij _ := by
    change Function.Bijective (fun x => x ⋄ (weightZero.obj X).one ())
    simp only [Morita.cohomComp_id]
    exact Function.bijective_id

lemma rel_weightModule_zero (X : PointedCat .bigraded) : (weightModule X 0).ShiftsBound 0 :=
  Morita.Bimodule.shiftsBound_representsColumn _ (fun _ => ⟨(), _, weightModule_corep X⟩)

lemma bounded_weightZero {X : PointedCat .bigraded}
    (h : Morita.VanishesBelow ((weightZero.obj X).homComplex () ()) 0) (S) :
    BoundedModule (weightModule X 0) S 0 :=
  ⟨fun _ _ => h, fun _ _ _ hr => rel_weightModule_zero X hr⟩

end PointedCat

structure WeightEstimates (X : PointedCat .bigraded)
    (S : Set (Morita.AlgebraCohomology (PointedCat.weightZero.obj X))) :
    Prop where
  verticallyAcyclic : IndexedFiltered.VerticallyAcyclic X
  vanishesBelow : Morita.VanishesBelow ((PointedCat.weightZero.obj X).homComplex () ()) 0
  lowerBounds (p n d) : layerBound p n d → (PointedCat.weightModule X (p+1, n)).VanishesBelow d
  tensorBounds (p n d) : layerBound p n d → TensorBound S (PointedCat.weightModule X (p+1, n)) d

def WeightBound (w : Weight) (d : ℤ) : Prop :=
  2*w.1 ≤ w.2 → d ≤ (w.2 : ℤ) - w.1

lemma WeightBound.split {w : Weight} {d} (l : WeightBound w d) (i : WeightSplit w) :
    ∃ m n, WeightBound i.left m ∧ WeightBound i.right n ∧ m + n = d := by
  have h : i.left.1 + i.right.1 = w.1 := congrArg Prod.fst i.add_eq
  have k : i.left.2 + i.right.2 = w.2 := congrArg Prod.snd i.add_eq
  unfold WeightBound at *
  by_cases e : 2*i.left.1 ≤ i.left.2
  · exact ⟨(i.left.2 : ℤ) - i.left.1, d-((i.left.2 : ℤ) - i.left.1),
        fun _ => le_rfl, by omega, by omega⟩
  · exact ⟨d-((i.right.2 : ℤ) - i.right.1), (i.right.2 : ℤ) - i.right.1, by omega, fun _ => le_rfl,
      by omega⟩

namespace WeightEstimates

variable {X Y : PointedCat .bigraded}
variable {S : Set (Morita.AlgebraCohomology (PointedCat.weightZero.obj X))}
  {T : Set (Morita.AlgebraCohomology (PointedCat.weightZero.obj Y))}

lemma weightBound (h : WeightEstimates X S) {w d} (l : WeightBound w d) :
    BoundedModule (PointedCat.weightModule X w) S d := by
  rcases w with ⟨(_|p),n⟩
  · cases n with
    | zero =>
      refine (PointedCat.bounded_weightZero h.vanishesBelow S).mono ?_
      exact l (by decide)
    | succ n =>
      exact boundedModule_acyclic (X := PointedCat.weightModule X (0, n+1))
        (h.verticallyAcyclic () () n) S d
  · exact ⟨h.lowerBounds p n d l, h.tensorBounds p n d l⟩

lemma apply_iff :
    WeightEstimates X S ↔ IndexedFiltered.VerticallyAcyclic X ∧
      ∀ w d, WeightBound w d → BoundedModule (PointedCat.weightModule X w) S d :=
  ⟨fun h => ⟨h.verticallyAcyclic, fun _ _ => h.weightBound⟩, fun ⟨w, h⟩ =>
    ⟨w, (h 0 0 (fun _ => le_rfl)).lower () (),
      fun p n _ h' => (h (p+1, n) _ h').lower,
      fun p n _ h' => (h (p+1, n) _ h').tensorBound⟩⟩

lemma via [HasCofModel (PointedCat .bigraded)] (h : WeightEstimates X S) (e : Ho.of X ≅ Ho.of Y) :
    WeightEstimates Y ((quasiFunctorClass (PointedCat.homotopical_weightZero.map
            e.hom)).algebraMap '' S) := by
  have : IsIso (PointedCat.homotopical_weightZero.map e.hom) :=
    inferInstanceAs (IsIso (PointedCat.homotopical_weightZero.lift.mapIso e).hom)
  exact apply_iff.mpr ⟨(IndexedFiltered.verticallyAcyclic_iff e).mp h.verticallyAcyclic,
      fun w _ l =>
    (h.weightBound l).via _ (PointedCat.columnClass_iso e w)⟩

open Functor.LaxMonoidal

lemma tensor (b : Morita.FractionCalculus) (s : Morita.OreSystem (Morita.generatedFamilies S))
    (t : Morita.OreSystem (Morita.generatedFamilies T))
    (h : WeightEstimates X S) (k : WeightEstimates Y T) :
    WeightEstimates (X ⊗ Y)
      ((quasiFunctorClass (ho (μ PointedCat.weightZero X Y))).algebraMap ''
          Morita.TensorFractions.factors S T) := by
  apply apply_iff.mpr
  refine ⟨h.verticallyAcyclic.tensor k.verticallyAcyclic, ?_⟩
  intro w d l
  have a :
      BoundedModule (PointedCat.tensorWeightModule X Y w) (Morita.TensorFractions.factors S T)
        d := by
    refine (PointedCat.moduleSumRetract X Y w).boundedModule ?_
    intro i
    obtain ⟨_, _, l', r, rfl⟩ := l.split i
    exact BoundedModule.tensor b s t (h.weightBound l') (k.weightBound r)
  exact BoundedModule.of_restriction (μ PointedCat.weightZero X Y) a

private lemma vanishesBelow_along {A B : Morita.DGAlgebra} (f : A ⟶ B) (we : WeakEq f)
    (h : Morita.VanishesBelow (A.homComplex () ()) 0) : Morita.VanishesBelow
      (B.homComplex () ()) 0 :=
  (Morita.ConeBound.of_bij (f := Morita.CohomologyMap.ofMap (f.map () ()))
      (mapH_bijective _ we)).vanishesBelow h

lemma unit (S) : WeightEstimates (𝟙_ _) S := by
  have z (p n : ℕ) (d) :
      BoundedModule (PointedCat.weightModule (𝟙_ _) (p+1, n)) S d :=
    boundedModule_acyclic (X := PointedCat.weightModule (𝟙_ _) (p+1, n))
      (Chains.acyclic_of_zero (IndexedFiltered.weight_unit_zero (w := (p+1, n)) .bigraded () () (by simp))) S d
  exact ⟨IndexedFiltered.verticallyAcyclic_unit,
    vanishesBelow_along (ε PointedCat.weightZero) (WeakEq.iso _) Morita.commutativeAntidiagonal_scalar.vanishesBelow,
    fun p n d _ => (z p n d).lower,
    fun p n d _ => (z p n d).tensorBound⟩

end WeightEstimates

end

end OAI.CategoryTheory.FilteredDG
