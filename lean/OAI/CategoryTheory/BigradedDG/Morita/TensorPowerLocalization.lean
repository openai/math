import OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

/-!
Central degree-zero classes in each tensor factor define a polynomial evaluation and a localization
of the tensor power.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG CentralFractions

attribute [local irreducible] QuasiFunctor.compose AlgebraMorphism.prod includeLeft includeRight

variable {I : Type} {A B C : Morita.DGAlgebra}

namespace TensorFractions

/-! ## Combining localizations -/

lemma generatedFamilies_mono {X Y : Set (AlgebraCohomology A)} (h : X ⊆ Y) :
    generatedFamilies X ⊆ generatedFamilies Y :=
  fun _ hx => Submonoid.closure_mono h hx

lemma push_generatedFamilies (F : AlgebraMorphism A B) (X : Set (AlgebraCohomology A)) :
    push F '' generatedFamilies X = generatedFamilies (F.ring '' X) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact of_closure (s ()) (X := X) hs F.ring (Set.Subset.rfl)
  · intro t ht
    suffices ∃ x ∈ Submonoid.closure X, F.ring x = t () by
      obtain ⟨x, hx, e⟩ := this
      exact ⟨fun _ => x, hx, funext fun _ => e⟩
    change t () ∈ Submonoid.closure (F.ring '' X) at ht
    generalize t () = v at *
    induction ht using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Submonoid.subset_closure hx, rfl⟩
    | one => exact ⟨1,Submonoid.one_mem _,map_one _⟩
    | mul _ _ _ _ l r =>
      obtain ⟨x, hx, rfl⟩ := l
      obtain ⟨y, hy, rfl⟩ := r
      exact ⟨x*y, Submonoid.mul_mem _ hx hy, map_mul ..⟩

lemma inverts_generatedFamilies {F : AlgebraMorphism A B} {X : Set (AlgebraCohomology A)}
    (h : ∀ x ∈ X, IsUnit (F.ring x)) : InvertsAll (generatedFamilies X) F := by
  rintro s hs ⟨⟩
  change IsUnit (F.ring (s ()))
  change s () ∈ Submonoid.closure X at hs
  generalize s () = v at *
  induction hs using Submonoid.closure_induction with
  | mem x hx => exact h x hx
  | one => rw [map_one]; exact isUnit_one
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul b

lemma generatedFamilies_empty : generatedFamilies (∅ : Set (AlgebraCohomology A)) = {1} := by
  refine Set.Subset.antisymm (generatedFamilies_le (empty_localization A).ore (by simp)) ?_
  rintro _ rfl
  exact Submonoid.one_mem _

end TensorFractions

open TensorFractions

lemma IsLocalization.comp_generated {X Y : Set (AlgebraCohomology A)} {F : AlgebraMorphism A B}
    {G : AlgebraMorphism B C}
    (l : IsLocalization (generatedFamilies X) F) (sub : X ⊆ Y) (ore :
        OreSystem (generatedFamilies Y))
    (m : IsLocalization (generatedFamilies (F.ring '' Y)) G) : IsLocalization (generatedFamilies Y)
      (F.compose G) :=
  l.comp (generatedFamilies_mono sub) ore (by rwa [push_generatedFamilies])

namespace TensorFractions

variable {g k : I → Morita.DGAlgebra}

def listDenominators (X : ∀ i, Set (AlgebraCohomology (g i))) (l : List I) :
    Set (AlgebraCohomology (tensorList g l)) :=
  {z | ∃ i h, ∃ x ∈ X i, (includeFactorList g i l h).ring x = z}

lemma includeFactor_head (i : I) (l : List I) :
    includeFactorList g i (i::l) List.mem_cons_self = includeLeft (g i) (tensorList g l) := by
  rw [includeFactorList]
  split
  · rfl
  · contradiction

lemma includeFactor_tail {i j : I} {l : List I} (ne : i ≠ j) (hi : i ∈ j::l) (h : i ∈ l) :
    includeFactorList g i (j::l) hi =
      (includeFactorList g i l h).compose (includeRight (g j) (tensorList g l)) := by
  rw [includeFactorList]
  split
  · contradiction
  · rfl

lemma factorDenominators_cons (X : ∀ i, Set (AlgebraCohomology (g i))) {j : I} {l : List I}
    (hj : j ∉ l) :
    listDenominators X (j::l) = factors (X j) (listDenominators X l) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, h, x, hx, rfl⟩
    by_cases t : i = j
    · subst i; rw [includeFactor_head]; exact .inl ⟨x, hx, rfl⟩
    have hi := (List.mem_cons.mp h).resolve_left t
    rw [includeFactor_tail t h hi]
    exact .inr ⟨_, ⟨i, hi, x, hx, rfl⟩, (comp_algebraMap _ _ x).symm⟩
  · rintro _ (⟨x,hx,rfl⟩ | ⟨_,⟨i,h,x,hx,rfl⟩,rfl⟩)
    · exact ⟨j, List.mem_cons_self, x, hx, by rw [includeFactor_head]; rfl⟩
    · have hi : i ∈ j::l := List.mem_cons.mpr (.inr h)
      have t : i ≠ j := by rintro rfl; contradiction
      exact ⟨i, hi, x, hx, by rw [includeFactor_tail t hi h]; exact comp_algebraMap ..⟩

lemma localization_tensorList {X : ∀ i, Set (AlgebraCohomology (g i))}
    {F : ∀ i, AlgebraMorphism (g i) (k i)}
    (h : ∀ i, IsLocalization (generatedFamilies (X i)) (F i)) (l : List I) (hl : l.Nodup) :
    IsLocalization (generatedFamilies (listDenominators X l)) (tensorMapList F l) := by
  induction l with
  | nil =>
    rw [show listDenominators X [] = ∅ by ext; simp [listDenominators], generatedFamilies_empty]
    exact empty_localization scalarAlgebra
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    rw [factorDenominators_cons X hj]
    exact (h j).tensor (ih hl)

variable [Fintype I]

def factorDenominators (X : ∀ i, Set (AlgebraCohomology (g i))) :
    Set (AlgebraCohomology (tensorFamily g)) :=
  {z | ∃ i, ∃ x ∈ X i, (includeFactor g i).ring x = z}

lemma localization_tensorFamily {X : ∀ i, Set (AlgebraCohomology (g i))}
    {F : ∀ i, AlgebraMorphism (g i) (k i)}
    (h : ∀ i, IsLocalization (generatedFamilies (X i)) (F i)) : IsLocalization
      (generatedFamilies (factorDenominators X)) (tensorMapFamily F) := by
  have e : factorDenominators X = listDenominators X Finset.univ.toList := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, x, hx, rfl⟩; exact ⟨i, by simp, x, hx, rfl⟩
    · rintro _ ⟨i, _, x, hx, rfl⟩; exact ⟨i, x, hx, rfl⟩
  rw [e]
  exact localization_tensorList h _ (Finset.nodup_toList _)

def powerDenominators (I : Type) [Fintype I] (X : Set (AlgebraCohomology A)) :
    Set (AlgebraCohomology (tensorPower A I)) :=
  {z | ∃ i, ∃ x ∈ X, (includePowerFactor A i).ring x = z}

end TensorFractions

lemma IsLocalization.tensorPower {X : Set (AlgebraCohomology A)} {F : AlgebraMorphism A B}
    (h : IsLocalization (generatedFamilies X) F) (I : Type) [Fintype I] :
    IsLocalization (generatedFamilies (powerDenominators I X)) (tensorPowerMap I F) :=
  localization_tensorFamily (g := fun _ => A) (k := fun _ => B) (fun _ => h)

/-! ## Central classes on factors -/

lemma TensorFractions.pureTensor_mul (x : AlgebraCohomology A) (y : AlgebraCohomology B)
    (z : AlgebraCohomology A) (w : AlgebraCohomology B)
    (h : EvenAntidiagonal y.val ∨ EvenAntidiagonal z.val) :
    Morita.tensorClass x y * Morita.tensorClass z w = Morita.tensorClass (x*z) (y*w) :=
  crossProduct_mul x.val y.val z.val w.val h

namespace CentralFractions

lemma CentralAntidiagonal.tensor {x : AlgebraCohomology A} {y : AlgebraCohomology B}
    (a : CentralAntidiagonal x) (b : CentralAntidiagonal y) :
    CentralAntidiagonal (Morita.tensorClass x y) where
  degree := by
    obtain ⟨n, gn⟩ := a.degree
    obtain ⟨m, gm⟩ := b.degree
    exact ⟨n+m, by rw [antidiagonal_add]; exact gn.crossProduct gm⟩
  comm t := by
    induction t using Kunneth.tensorClass_induction with
    | zero => exact Commute.zero_right _
    | add _ _ p q => exact p.add_right q
    | duo _ _ z w =>
      unfold Commute SemiconjBy
      rw [pureTensor_mul _ _ _ _ (.inl b.degree), pureTensor_mul _ _ _ _ (.inr a.degree),
        (a.comm z).eq, (b.comm w).eq]

lemma CentralAntidiagonal.includeLeft {x : AlgebraCohomology A} (h : CentralAntidiagonal x)
    (B : Morita.DGAlgebra) :
    CentralAntidiagonal ((includeLeft A B).ring x) := by rw [includeLeft_apply]; exact h.tensor centralAntidiagonal_one

lemma CentralAntidiagonal.includeRight {y : AlgebraCohomology B} (h : CentralAntidiagonal y)
    (A : Morita.DGAlgebra) :
    CentralAntidiagonal ((includeRight A B).ring y) := by rw [includeRight_apply]; exact centralAntidiagonal_one.tensor h

lemma CentralAntidiagonal.includeFactor [Fintype I] {g : I → Morita.DGAlgebra} {i : I}
    {x : AlgebraCohomology (g i)} (h : CentralAntidiagonal x) :
    CentralAntidiagonal ((includeFactor g i).ring x) := by
  suffices ∀ l (hi : i ∈ l), CentralAntidiagonal ((includeFactorList g i l hi).ring x) from this ..
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro hi
    by_cases e : i = j
    · subst j
      rw [includeFactor_head]
      exact h.includeLeft _
    · have hi' := (List.mem_cons.mp hi).resolve_left e
      rw [includeFactor_tail e hi hi']
      change CentralAntidiagonal (((includeFactorList g i l hi').compose
            (Morita.includeRight (g j) _)).ring x)
      rw [comp_algebraMap]
      exact (ih hi').includeRight _

end CentralFractions

namespace TensorFractions

structure CentralDegreeZero (x : AlgebraCohomology A) : Prop where
  degree : Homogeneous 0 x.val
  comm (y) : Commute x y

lemma CentralDegreeZero.centralAntidiagonal {x : AlgebraCohomology A} (h : CentralDegreeZero x) :
    CentralAntidiagonal x :=
  ⟨⟨0, h.degree⟩, h.comm⟩

lemma CentralDegreeZero.localize {S : Set (EndFamily A)} {F : AlgebraMorphism A B}
    (l : IsLocalization S F) {x} (h : CentralDegreeZero x) : CentralDegreeZero (F.ring x) :=
  ⟨F.mapCohomology.map_degree h.degree, (h.centralAntidiagonal.localize l).comm⟩

lemma CentralDegreeZero.includeFactor [Fintype I] {g : I → Morita.DGAlgebra} {i : I}
    {x : AlgebraCohomology (g i)} (h : CentralDegreeZero x) :
    CentralDegreeZero ((includeFactor g i).ring x) :=
  ⟨(Morita.includeFactor g i).mapCohomology.map_degree h.degree, h.centralAntidiagonal.includeFactor.comm⟩

lemma CentralDegreeZero.includePowerFactor [Fintype I] {x : AlgebraCohomology A}
    (h : CentralDegreeZero x) (i : I) :
    CentralDegreeZero ((includePowerFactor A i).ring x) :=
  h.includeFactor (g := fun _ => A)

lemma polynomial_centralDegreeZero (f : PolynomialRing I →ₐ[ℂ] AlgebraCohomology A)
    (h : ∀ i, CentralDegreeZero (f (MvPolynomial.X i))) (p : PolynomialRing I) :
      CentralDegreeZero (f p) where
  degree := polynomial_degree f (fun i => (h i).degree) p
  comm y := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show MvPolynomial.C (σ := I) c = algebraMap _ _ c from rfl,
        AlgHom.commutes]
      exact Algebra.commutes _ _
    | add _ _ a b => rw [map_add]; exact a.add_left b
    | mul_X _ i a => rw [map_mul]; exact a.mul_left ((h i).comm y)

lemma polynomial_ore (f : PolynomialRing I →ₐ[ℂ] AlgebraCohomology A)
    (h : ∀ i, CentralDegreeZero (f (MvPolynomial.X i))) (D : Set (PolynomialRing I)) :
    OreSystem (generatedFamilies (f '' D)) :=
  centralAntidiagonal_ore (by rintro _ ⟨p, -, rfl⟩; exact (polynomial_centralDegreeZero f h p).centralAntidiagonal)

/-! ## The `TensorPowerLocalization` and its localizations -/

variable [Fintype I] {t : AlgebraCohomology A}

def evalFactors (I : Type) [Fintype I] (h : CentralDegreeZero t) :
    PolynomialRing I →ₐ[ℂ] AlgebraCohomology (tensorPower A I) :=
  CentralFractions.eval (fun i => (includePowerFactor A i).ring t)
    (fun i _ => (h.includePowerFactor i).comm _)

lemma evalFactors_X (h : CentralDegreeZero t) (i : I) :
    evalFactors I h (MvPolynomial.X i) = (includePowerFactor A i).ring t :=
  CentralFractions.eval_X _ _ _

lemma evalFactors_ore (h : CentralDegreeZero t) (D : Set (PolynomialRing I)) :
    OreSystem (generatedFamilies (evalFactors I h '' D)) :=
  polynomial_ore _ (fun i => by rw [evalFactors_X]; exact h.includePowerFactor i) D

def tensorPowerLocalization (b : FractionCalculus) (h : CentralDegreeZero t)
    (D : Set (PolynomialRing I)) :
    TensorPowerLocalization t D where
  eval := evalFactors I h
  eval_X := evalFactors_X h
  localization := b.localize _ (evalFactors_ore h D)

end TensorFractions

variable [Fintype I]

/-- Composition of a market with single-factor localizations. -/
lemma TensorPowerLocalization.of_tensorPower (f : PolynomialRing Unit →ₐ[ℂ] AlgebraCohomology A)
    (h : CentralDegreeZero (f (MvPolynomial.X ())))
    {D : Set (PolynomialRing I)} {d : Set (PolynomialRing Unit)} {F : AlgebraMorphism A B}
    (l : IsLocalization (generatedFamilies (f '' d)) F)
    (m : TensorPowerLocalization (F.ring (f (MvPolynomial.X ()))) D)
    (sub : ∀ i : I, ∀ p ∈ d, MvPolynomial.rename (fun _ => i) p ∈ D) :
    IsLocalization (generatedFamilies (evalFactors I h '' D))
      ((tensorPowerMap I F).compose m.map) := by
  refine (l.tensorPower I).comp_generated ?_ (evalFactors_ore h D) ?_
  · rintro _ ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩
    have e : (evalFactors I h).comp (MvPolynomial.rename (fun _ => i)) =
        (includePowerFactor A i).ring.comp f := by
      apply MvPolynomial.algHom_ext
      rintro ⟨⟩
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, evalFactors_X]
      rfl

    exact ⟨_, sub i p hp, DFunLike.congr_fun e p⟩
  · rw [Set.image_image]
    change IsLocalization (generatedFamilies ((tensorPowerMap I F).ring.comp
          (evalFactors I h) '' D)) m.map
    have e : (tensorPowerMap I F).ring.comp (evalFactors I h) = m.eval := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, evalFactors_X, tensorPowerMap_include, m.eval_X]
    rw [e]
    exact m.localization.isLocalization

end

end OAI.CategoryTheory.BigradedDG.Morita
