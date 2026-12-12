import OAI.Geometry.ExoticSphere.JetCharts.JetPolynomials
import OAI.Geometry.ExoticSphere.JetCharts.TensorBases

/-!
Tensor products and renaming of variables assemble individual jet parameters and their allowed
denominators.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  Function MvPolynomial

variable {I : Type}

def parameterAlgebra (I : Type) : Morita.DGAlgebra := underlyingAlgebra (JetPolynomials.grade I)

namespace parameterAlgebra

def gradedInclusion : JetPolynomials.P I →ₐ[ℂ] Morita.AlgebraCohomology (parameterAlgebra I) :=
  ofGraded (JetPolynomials.grade I)

lemma gradedInclusion_bijective : Bijective (gradedInclusion (I := I)) := ofGraded_bijective _

lemma gradedInclusion_gr {d} {p} :
    Morita.Homogeneous d (gradedInclusion p).val ↔ p ∈ (JetPolynomials.grade I).component d :=
      ofGraded_gr

lemma gr_X (i : I × ℕ) : Morita.Homogeneous (Morita.jetDegree i.2) (gradedInclusion (X i)).val := by
  have : Morita.jetDegree i.2 = loopDegree i.2 := by simp [Morita.jetDegree, loopDegree,ofDiagonal]
  rw [this, gradedInclusion_gr]
  exact JetPolynomials.gr_X _

def jetCoordinate (i : I) : Morita.JetEvaluation (parameterAlgebra I) where
  eval := gradedInclusion.comp (rename (fun n => (i, n)))
  degree n := by
    rw [AlgHom.comp_apply, rename_X]
    exact gr_X (i, n)

lemma jetCoordinate_x (i : I) (n) : (jetCoordinate i).coefficient n = gradedInclusion (X (i, n)) :=
  congrArg gradedInclusion (rename_X _ n)

lemma jetCoordinate_injective (i : I) : Injective (jetCoordinate i).eval :=
  gradedInclusion_bijective.1.comp (rename_injective _ (fun _ _ e => congrArg Prod.snd e))

lemma jetCoordinate_free [Subsingleton I] (o : I) : Bijective (jetCoordinate o).eval :=
  ⟨jetCoordinate_injective _, gradedInclusion_bijective.2.comp
    (rename_surjective _ (by rintro ⟨i,n⟩; exact ⟨n,Prod.ext (Subsingleton.elim _ _) rfl⟩))⟩

lemma evenDiagonal (I : Type) : Morita.CommutativeAntidiagonal (parameterAlgebra I) where
  comm x y := by
    obtain ⟨x, rfl⟩ := gradedInclusion_bijective.2 x
    obtain ⟨y, rfl⟩ := gradedInclusion_bijective.2 y
    rw [←map_mul, ←map_mul, mul_comm]
  supported := by
    rintro d x h n
    obtain ⟨p, ep⟩ := gradedInclusion_bijective.2 (Morita.toEnd x)
    have hg : Morita.Homogeneous d (gradedInclusion p).val := ep.symm ▸ h
    rcases JetPolynomials.support (gradedInclusion_gr.mp hg) with rfl|⟨n,rfl⟩
    · exact (n (ep.symm.trans (map_zero _))).elim
    exact ⟨n, by simp [loopDegree, ofDiagonal]⟩

def base : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology (parameterAlgebra I) :=
  gradedInclusion.comp JetPolynomials.base

lemma base_X (i : I) : base (X i) = (jetCoordinate i).constantTerm := by
  rw [base, AlgHom.comp_apply, JetPolynomials.base_X, Morita.JetEvaluation.constantTerm,
      jetCoordinate_x]

lemma gr_base (p : Morita.PolynomialRing I) : Morita.Homogeneous 0 (base p).val :=
  gradedInclusion_gr.mpr (JetPolynomials.gr_base _)

lemma base_injective : Injective (base (I := I)) :=
  gradedInclusion_bijective.1.comp JetPolynomials.base_inj

lemma low [Subsingleton I] (o : I) {x : Morita.AlgebraCohomology (parameterAlgebra I)}
    (g : Morita.Homogeneous (Morita.jetDegree 1) x.val) :
    ∃ p, base p * (jetCoordinate o).linearTerm = x := by
  obtain ⟨p, rfl⟩ := gradedInclusion_bijective.2 x
  obtain ⟨q, rfl⟩ := (JetPolynomials.low o (gradedInclusion_gr.mp g)).2 rfl
  exact ⟨q, by rw [map_mul, Morita.JetEvaluation.linearTerm, jetCoordinate_x]; rfl⟩

end parameterAlgebra
end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Per-coordinate maps on jet parameters. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  Function MvPolynomial

variable {I J K : Type}

namespace parameterAlgebra

private lemma renD (f : I → J) :
    IsDGMap (JetPolynomials.grade I).zeroDifferential (JetPolynomials.grade J).zeroDifferential
      (rename (Prod.map f id)) :=
  JetPolynomials.dMap _ (fun i => by rw [rename_X]; exact JetPolynomials.gr_X (f i.1, i.2)) (by intros; rfl)

abbrev renameVariables (f : I → J) :
    Morita.AlgebraMorphism (parameterAlgebra I) (parameterAlgebra J) :=
  ofDGAlgebraArr (renD f)

lemma renameVariables_gradedInclusion (f : I → J) (p : JetPolynomials.P I) :
    (renameVariables f).ring (gradedInclusion p) = gradedInclusion (rename (Prod.map f id) p) :=
  ofDGAlgebraArr_cycleClass (renD f) (x := p) rfl

lemma renameVariables_x (f : I → J) (i : I) (n) :
    (renameVariables f).ring ((jetCoordinate i).coefficient n) =
      (jetCoordinate (f i)).coefficient n := by
  rw [jetCoordinate_x, renameVariables_gradedInclusion, rename_X, jetCoordinate_x]; rfl

lemma renameVariables_base (f : I → J) (p : Morita.PolynomialRing I) :
    (renameVariables f).ring (base p) = base (rename f p) := by
  suffices (renameVariables f).ring.comp base = base.comp (rename f) from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, base_X, Morita.JetEvaluation.constantTerm,
      renameVariables_x, rename_X, base_X]

lemma hom_ext {R : Type} [Ring R] [_root_.Algebra ℂ R]
    {f g : Morita.AlgebraCohomology (parameterAlgebra I) →ₐ[ℂ] R}
    (h : ∀ i n, f ((jetCoordinate i).coefficient n) = g ((jetCoordinate i).coefficient n)) :
    f = g := by
  have e : f.comp gradedInclusion = g.comp gradedInclusion :=
    MvPolynomial.algHom_ext (fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ←Prod.eta i, ←jetCoordinate_x, h])
  apply DFunLike.ext
  intro x
  obtain ⟨x, rfl⟩ := gradedInclusion_bijective.2 x
  exact DFunLike.congr_fun e x

lemma generic [Subsingleton I] (o : I) :
    (jetCoordinate o).constantDenominators = base '' {p | p ≠ 0} := by
  let f (_ : Unit) := o
  have e : (jetCoordinate o).eval.comp (rename (fun _ : Unit => 0)) = base.comp (rename f) :=
    MvPolynomial.algHom_ext (fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, rename_X, base_X])
  unfold Morita.JetEvaluation.constantDenominators
  rw [e]
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, (map_ne_zero_iff _ (rename_injective _ (injective_of_subsingleton f))).mpr hp, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨p, rfl⟩ :=
    rename_surjective _ (show Surjective f from fun _ => ⟨(), Subsingleton.elim _ _⟩) p
  refine ⟨p, ?_, rfl⟩
  rintro rfl
  exact hp (map_zero _)

end parameterAlgebra
open parameterAlgebra

/-- Denominators with optional first jets. -/
def degreeZeroDenominators (D : Set (Morita.PolynomialRing I)) (dia : Bool) :
    Set (Morita.AlgebraCohomology (parameterAlgebra I)) :=

  base '' D ∪ {u | dia = true ∧ ∃ i : I, u = (jetCoordinate i).linearTerm}

variable {D D' : Set (Morita.PolynomialRing I)} {dia dia' : Bool}

lemma degreeZeroDenominators_false (D : Set (Morita.PolynomialRing I)) :
    degreeZeroDenominators D false = base '' D := by
  simp [degreeZeroDenominators]

lemma degreeZeroDenominators_true (D : Set (Morita.PolynomialRing I)) :
    degreeZeroDenominators D true = base '' D ∪ Set.range
      (fun i => (jetCoordinate i).linearTerm) := by
  ext
  simp only [degreeZeroDenominators, Set.mem_union, Set.mem_ofPred, true_and, Set.mem_range,
      eq_comm]

lemma degreeZeroDenominators_mono (h : D ⊆ D') (w : dia ≤ dia') :
    degreeZeroDenominators D dia ⊆ degreeZeroDenominators D' dia' :=
  Set.union_subset_union (Set.image_mono h) (by cases dia <;> cases dia' <;> simp_all; exact ((by decide : ¬ true ≤ false) w).elim)

lemma degreeZeroDenominators_dew :
    ∀ x ∈ degreeZeroDenominators D dia, Morita.CentralFractions.CentralAntidiagonal x := by
  rintro _ (⟨p,-,rfl⟩|⟨-,i,rfl⟩)
  · exact (evenDiagonal I).centralAntidiagonal (gr_base p)
  · exact (evenDiagonal I).centralAntidiagonal ((jetCoordinate i).degree 1)

lemma degreeZeroDenominators_map {D' : Set (Morita.PolynomialRing J)} {f : I → J}
    (h : Set.MapsTo (rename f) D D') :
    Set.MapsTo (renameVariables f).ring (degreeZeroDenominators D dia)
      (degreeZeroDenominators D' dia) := by
  rintro _ (⟨p,hp,rfl⟩|⟨e,i,rfl⟩)
  · rw [renameVariables_base]
    exact .inl ⟨_, h hp, rfl⟩
  · rw [Morita.JetEvaluation.linearTerm, renameVariables_x]
    exact .inr ⟨e, _, rfl⟩

abbrev admissibleUnit (I : Type) := Morita.NonvanishingPolynomials (fun _ : I => ())

abbrev allowedDenominators (I : Type) := degreeZeroDenominators (admissibleUnit I)

lemma admissibleUnit_map (f : I → J) :
    Set.MapsTo (rename f) (admissibleUnit I) (admissibleUnit J) := by
  intro p hp
  change rename _ _ ≠ 0
  rw [rename_rename]
  exact hp

lemma admissibleUnit_subset (f : I → J) : admissibleUnit I ⊆ Morita.NonvanishingPolynomials f := by
  intro p hp e
  have : rename (fun _ : J => ()) (rename f p) ≠ 0 := admissibleUnit_map f hp
  exact this (by rw [e, map_zero])

lemma allowedDenominators_map (f : I → J) :
    Set.MapsTo (renameVariables f).ring (allowedDenominators I dia) (allowedDenominators J dia) :=
  degreeZeroDenominators_map (admissibleUnit_map f)

lemma allowedDenominators_generic [Subsingleton I] (o : I) :
    allowedDenominators I false = (jetCoordinate o).constantDenominators := by
  rw [allowedDenominators, degreeZeroDenominators_false, generic]
  congr 1
  ext p
  exact map_ne_zero_iff _ (rename_injective _ (injective_of_subsingleton _))

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions Function MvPolynomial

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.tensorFamily Morita.includeFactor

namespace parameterAlgebra

variable {L : Type}

lemma lift {A : Morita.DGAlgebra} (a : Morita.CommutativeAntidiagonal A)
    (x : L → ℕ → Morita.AlgebraCohomology A) :
    ∃ f : Morita.AlgebraCohomology (parameterAlgebra L) →ₐ[ℂ] Morita.AlgebraCohomology A, ∀ i n,
      f ((jetCoordinate i).coefficient n) = x i n := by
  let e := AlgEquiv.ofBijective (gradedInclusion (I := L)) gradedInclusion_bijective
  refine ⟨(Morita.CentralFractions.eval (fun i : L × ℕ => x i.1 i.2) (fun _ _ => a.comm _ _)).comp
    e.symm.toAlgHom, fun i n => ?_⟩
  rw [jetCoordinate_x]
  change Morita.CentralFractions.eval _ _ (e.symm (e (X (i, n)))) = _
  rw [AlgEquiv.symm_apply_apply, Morita.CentralFractions.eval_X]

variable {K : Type} [Fintype K] {I : K → Type}
  (e : Sigma I ≃ L)

abbrev tensorAlgebra (I : K → Type) := Morita.tensorFamily (fun i => parameterAlgebra (I i))

abbrev includeFactor (i) := Morita.includeFactor (fun i => parameterAlgebra (I i)) i

def sectionMap (i : K) (j : I i) := e ⟨i, j⟩

abbrev tensorVariable (I : K → Type) (v : Sigma I) (n : ℕ) :
    Morita.AlgebraCohomology (tensorAlgebra I) :=
  (includeFactor v.1).ring ((jetCoordinate v.2).coefficient n)

/-- The partition comparison. -/
def tensorMap :
    Morita.AlgebraCohomology (parameterAlgebra L) →ₐ[ℂ] Morita.AlgebraCohomology
      (tensorAlgebra I) :=
  (lift (Morita.commutativeAntidiagonal_tensor (fun _ => evenDiagonal _))
      (fun l => tensorVariable I (e.symm l))).choose

lemma tensorMap_x (i : K) (j : I i) (n) :
    tensorMap e ((jetCoordinate (e ⟨i, j⟩)).coefficient n) = (includeFactor i).ring
      ((jetCoordinate j).coefficient n) := by
  refine ((lift (Morita.commutativeAntidiagonal_tensor (fun _ => evenDiagonal _))
        (fun l => tensorVariable I (e.symm l))).choose_spec _ _).trans ?_
  rw [Equiv.symm_apply_apply]

lemma tensorMap_renameVariables (i : K) :
    (tensorMap e).comp (renameVariables (sectionMap e i)).ring = (includeFactor i).ring := by
  apply hom_ext
  intro j n
  rw [AlgHom.comp_apply, renameVariables_x]
  exact tensorMap_x _ _ _ _

lemma tensorMap_bijective : Bijective (tensorMap e) := by
  obtain ⟨p, h⟩ := exists_tensorProduct_lift (fun _ => evenDiagonal _) (evenDiagonal L)
    (fun i => (renameVariables (sectionMap e i)).ring)
  have h₁ : p.comp (tensorMap e) = AlgHom.id _ _ := by
    apply hom_ext
    intro l n
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective l
    rw [AlgHom.comp_apply, tensorMap_x]
    exact (DFunLike.congr_fun (h i) _).trans (renameVariables_x ..)

  have h₂ : (tensorMap e).comp p = AlgHom.id _ _ := by
    apply tensorProduct_hom_ext
    intro i
    rw [AlgHom.comp_assoc, h, tensorMap_renameVariables]
    rfl
  exact ⟨(show LeftInverse p (tensorMap e) from DFunLike.congr_fun h₁).injective,
    (show RightInverse p (tensorMap e) from DFunLike.congr_fun h₂).surjective⟩

lemma tensorMap_gr {d x} (hx : Morita.Homogeneous d x.val) :
    Morita.Homogeneous d (tensorMap e x).val := by
  obtain ⟨p, rfl⟩ := gradedInclusion_bijective.2 x
  refine JetPolynomials.gr_ind (R := fun d p => Morita.Homogeneous d
      (tensorMap e (gradedInclusion p)).val)
    ?_ ?_ ?_ ?_ (gradedInclusion_gr.mp hx)
  · intro d; rw [map_zero, map_zero]; exact Morita.Homogeneous.zero
  · intro d p q h k; rw [map_add, map_add]; exact h.add k
  · intro c
    rw [show C c = algebraMap ℂ _ c from rfl, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
    exact ((tensorAlgebra I).one_degree ()).smul c
  · rintro d p ⟨l, n⟩ h
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective l
    rw [map_mul, map_mul, ←jetCoordinate_x, tensorMap_x]
    change Morita.Homogeneous (d + RepresentationTheory.Graded.loopDegree n) _
    rw [show RepresentationTheory.Graded.loopDegree n =
        Morita.jetDegree
        n by simp [Morita.jetDegree, RepresentationTheory.Graded.loopDegree, RepresentationTheory.Graded.ofDiagonal]]
    exact h.mul (Morita.JetEvaluation.map_degree (includeFactor i) _ ((jetCoordinate j).degree n))

variable {Λ : Type} [Subsingleton Λ] (o : Λ)

def flat (o : Λ) (K : Type) : Sigma (fun _ : K => Λ) ≃ K where
  toFun := Sigma.fst
  invFun i := ⟨i, o⟩
  left_inv := by rintro ⟨i,j⟩; exact congrArg (Sigma.mk i) (Subsingleton.elim _ _)
  right_inv _ := rfl

end parameterAlgebra
end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! ## Separate and joint parameters -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace JetCharts

open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions parameterAlgebra Function MvPolynomial

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.tensorFamily
  CategoryTheory.BigradedDG.Morita.tensorMapFamily CategoryTheory.BigradedDG.Morita.includeFactor
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose

variable {K L : Type} [Fintype K] {I : K → Type}
  {g : K → CategoryTheory.BigradedDG.Morita.DGAlgebra}
  (e : Sigma I ≃ L) (F : ∀ i, CategoryTheory.BigradedDG.Morita.AlgebraMorphism
      (parameterAlgebra (I i)) (g i))

def parameterTensorMap :
    CategoryTheory.BigradedDG.Morita.AlgebraCohomology (parameterAlgebra L) →ₐ[ℂ]
      CategoryTheory.BigradedDG.Morita.AlgebraCohomology
      (CategoryTheory.BigradedDG.Morita.tensorFamily g) :=
  (CategoryTheory.BigradedDG.Morita.tensorMapFamily F).ring.comp (tensorMap e)

lemma parameterTensorMap_x (i : K) (j : I i) (n : ℕ) :
    parameterTensorMap e F ((jetCoordinate (e ⟨i, j⟩)).coefficient n) =
      (CategoryTheory.BigradedDG.Morita.includeFactor g i).ring
        ((F i).ring ((jetCoordinate j).coefficient n)) := by
  rw [parameterTensorMap, AlgHom.comp_apply, tensorMap_x]
  exact CategoryTheory.BigradedDG.Morita.tensorMap_includeFactor ..

def factorDenominators (S : ∀ i : K, Set (CategoryTheory.BigradedDG.Morita.AlgebraCohomology
        (parameterAlgebra (I i)))) :=
  ⋃ i, (renameVariables (sectionMap e i)).ring '' S i

lemma localizes_parameterTensorMap {S : ∀ i : K,
      Set (CategoryTheory.BigradedDG.Morita.AlgebraCohomology (parameterAlgebra (I i)))}
    (l : ∀ i, CategoryTheory.BigradedDG.Morita.IsLocalization
        (CategoryTheory.BigradedDG.Morita.generatedFamilies (S i)) (F i)) :
      Localizes (JetCharts.factorDenominators e S) (parameterTensorMap e F) := by
  apply (Localizes.of_bijective (tensorMap_bijective e)).comp (Set.empty_subset _)

  have h :
      tensorMap e '' JetCharts.factorDenominators e S =
        CategoryTheory.BigradedDG.Morita.TensorFractions.factorDenominators S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, y, hy, (DFunLike.congr_fun (tensorMap_renameVariables e i) y).symm⟩
    · rintro _ ⟨i, y, hy, rfl⟩
      exact ⟨_, Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩, DFunLike.congr_fun
          (tensorMap_renameVariables e i) y⟩
  rw [h]
  exact localizes (localization_tensorFamily l)

variable {d : ∀ i : K, Set (CategoryTheory.BigradedDG.Morita.PolynomialRing (I i))}
  {D : Set (CategoryTheory.BigradedDG.Morita.PolynomialRing L)} {dia : Bool}

/-- Localizing further at joint order-zero denominators. -/
lemma localizes_parameterTensorMap_joint
    (l : ∀ i, CategoryTheory.BigradedDG.Morita.IsLocalization
        (CategoryTheory.BigradedDG.Morita.generatedFamilies (degreeZeroDenominators (d i) dia))
        (F i))
    (sub : ∀ i, Set.MapsTo (rename (sectionMap e i)) (d i) D)
    {B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
      {G : CategoryTheory.BigradedDG.Morita.AlgebraMorphism
        (CategoryTheory.BigradedDG.Morita.tensorFamily g) B}
    (m : CategoryTheory.BigradedDG.Morita.IsLocalization
        (CategoryTheory.BigradedDG.Morita.generatedFamilies
          ((parameterTensorMap e F).comp base '' D)) G) :
    Localizes (degreeZeroDenominators D dia) (G.ring.comp (parameterTensorMap e F)) := by
  have k := localizes_parameterTensorMap e F l
  apply k.comp
  · apply Set.iUnion_subset; intro i; exact (degreeZeroDenominators_map (sub i)).image_subset
  apply (localizes m).widen
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, Or.inl ⟨p, hp, rfl⟩, rfl⟩

  rintro _ ⟨_,(⟨p,hp,rfl⟩|⟨hdia,i,rfl⟩),rfl⟩
  · exact (localizes m).inv _ ⟨p, hp, rfl⟩
  · obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective i
    refine (k.inv _ ?_).map _
    apply Set.mem_iUnion.mpr
    exact ⟨i, _, Or.inr ⟨hdia, j, rfl⟩, renameVariables_x (sectionMap e i) j 1⟩

variable {Λ : Type} [Subsingleton Λ] (o : Λ)
variable {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  (j : CategoryTheory.BigradedDG.Morita.AlgebraMorphism (parameterAlgebra Λ) A)
variable {D : Set (CategoryTheory.BigradedDG.Morita.PolynomialRing K)}

abbrev factorInclusion (o : Λ) (j : CategoryTheory.BigradedDG.Morita.AlgebraMorphism
      (parameterAlgebra Λ) A) (K : Type) [Fintype K] :
    CategoryTheory.BigradedDG.Morita.AlgebraCohomology (parameterAlgebra K) →ₐ[ℂ]
      CategoryTheory.BigradedDG.Morita.AlgebraCohomology
      (CategoryTheory.BigradedDG.Morita.tensorPower A K) :=
  parameterTensorMap (flat o K) (fun _ => j)

lemma factorInclusion_x (i : K) (n) :
    factorInclusion o j K ((jetCoordinate i).coefficient n) =
      (CategoryTheory.BigradedDG.Morita.includePowerFactor _ i).ring
      (j.ring ((jetCoordinate o).coefficient n)) :=
  parameterTensorMap_x (flat o K) (fun _ => j) i o n

end JetCharts

end

end OAI.Geometry.ExoticSphere
