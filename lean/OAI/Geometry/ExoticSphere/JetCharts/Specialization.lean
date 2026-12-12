import OAI.Geometry.ExoticSphere.JetCharts.InvariantBases
import OAI.Geometry.ExoticSphere.JetCharts.TrivialGauge

/-!
Specializing finite families of coefficients to points gives a joint injectivity test on a base with
trivial action.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open Function ModuleTests

lemma IdealHasZero.specialize {Z : Type} {O : CoordinateRing Z} (t : IdealHasZero O)
    {I : Type} [Fintype I] {K : Submodule O (I → O)} (h : K ≠ ⊤) :
    ∃ (z : Z) (c : I → ℂ), (∃ i, c i ≠ 0) ∧
      ∀ r ∈ K, (∑ i, c i * ev z (r i)) = 0 := by
  obtain ⟨L, a, k⟩ := (eq_top_or_exists_le_coatom K).resolve_left h
  obtain ⟨e, hne⟩ : ∃ e, e ∉ L := by
    by_contra! hx; exact a.1 (top_unique (fun _ _ => hx _))
  have full : L ⊔ Submodule.span O {e} = ⊤ := by
    apply (a.le_iff.mp le_sup_left).resolve_right
    intro eq
    have d : Submodule.span O {e} ≤ L := eq ▸ le_sup_right
    exact hne (d (Submodule.subset_span rfl))
  let b := Pi.basisFun O I
  have g (i) : ∃ p : O, b i - p • e ∈ L := by
    obtain ⟨y, hy, x, hx, r⟩ := Submodule.mem_sup.mp (full.symm ▸
      (show b i ∈ (⊤ : Submodule O _) from trivial))
    obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨p, by rw [← r, add_sub_cancel_right]; exact hy⟩
  choose q m using g

  have rel (r : I → O) : r - (∑ i, q i * r i) • e ∈ L := by
    have w := L.sum_mem (t := Finset.univ) (fun i _ => L.smul_mem (r i) (m i))
    have hr : (∑ i, r i • b i) = r := b.sum_repr r
    simp only [smul_sub, Finset.sum_sub_distrib, hr, ← mul_smul, ← Finset.sum_smul,
      mul_comm (r _)] at w
    exact w

  let J := L.comap (LinearMap.toSpanSingleton O _ e)
  have proper : J ≠ ⊤ := by
    intro eq
    have : (1 : O) ∈ J := eq.symm ▸ trivial
    exact hne ((one_smul O e) ▸ (show (1 : O) • e ∈ L from this))
  obtain ⟨z, hz⟩ := t J proper
  refine ⟨z, fun i => ev z (q i), ?_, ?_⟩
  · by_contra! n
    have s : ev z (1 - ∑ i, q i * e i) = 0 := hz (1 - ∑ i, q i * e i) (by
      change (1 - ∑ i, q i * e i) • e ∈ L; erw [sub_smul (1 : O) (∑ i, q i * e i) e, one_smul]; exact rel e)
    simp [n] at s
  · intro r hr
    have s : ev z (∑ i, q i * r i) = 0 :=
      hz _ (by
        change (∑ i, q i * r i) • e ∈ L
        simpa only [sub_sub_cancel] using! L.sub_mem (k hr) (rel r))
    simpa using s

namespace TrivialActionBasis
variable {X : ParameterSpace DilationGroup.unit} {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : DifferentialFamily X V}
  {M : Morita.RightModule (ceAlgebra SemidirectProduct.unit X)}

def coefficientMap (X : ParameterSpace DilationGroup.unit) :
    X.O →ₗ[ℂ] (ceAlgebra SemidirectProduct.unit X).cohomHom () () :=
  (TrivialGauge.low X).toLinearMap

lemma coefficientMap_mul (a b : X.O) :
    coefficientMap X (a*b) = coefficientMap X a ⋄ coefficientMap X b :=
  map_mul (TrivialGauge.low X) _ _

lemma coefficientMap_one :
    coefficientMap X 1 = (ceAlgebra SemidirectProduct.unit X).one () :=
  map_one (TrivialGauge.low X)

def relations {I : Type} [Fintype I] (x : I → M.cohomology () ()) :
    Submodule X.O (I → X.O) where
  carrier := {r | (∑ i, x i ◁ coefficientMap X (r i)) = 0}
  zero_mem' := by simp
  add_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, Finset.sum_add_distrib]
    exact fun a b => by rw [a,b,add_zero]
  smul_mem' := by
    intro a r t
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_comm a, coefficientMap_mul,
      ←Morita.rightAction_assoc, ← LinearMap.sum_apply, ← map_sum] at *
    rw [t, map_zero, LinearMap.zero_apply]

lemma coefficientMap_ext {I : Type} [Fintype I] {S : Type} [AddCommMonoid S] [One S]
    {A : Morita.DGAlgebra} {Q : Morita.RightModule A} {d : S → A.cohomHom () ()} (z : d 0 = 0)
      (u : d 1 = A.one ())
    {x : I → Q.cohomology () ()} (e : ∀ r : I → S, (∑ i, x i ◁ d (r i)) = 0) :
    ∀ i, x i = 0 := by
  intro i
  have v := e (fun j => if j = i then 1 else 0)
  rw [Fintype.sum_eq_single i] at v
  · simpa [u] using v
  · exact fun j h => by rw [ite_eq_right h,z,map_zero]

lemma relations_proper {I : Type} [Fintype I] (x : I → M.cohomology () ())
    (n : ∃ i, x i ≠ 0) : relations x ≠ ⊤ := by
  obtain ⟨i, h⟩ := n
  intro e
  exact h (coefficientMap_ext (map_zero (coefficientMap X)) coefficientMap_one (fun r =>
    show r ∈ relations x from e.symm ▸ trivial) i)

def restrictToInvariants (C : DifferentialFamily X V) :
    X.CoordinateRing ⊗[ℂ] V →ₗ[ℂ] Invariants C :=
  LinearMap.id.codRestrict _ fun _ => TrivialGauge.mem _ _

lemma restrictToInvariants_quill (h : ZeroDifferential C) (f : X.O) (v : V) :
    h.cycle SemidirectProduct.unit (restrictToInvariants C (X.toCoordinateRing f ⊗ₜ[ℂ] v)) =
      coefficientMap X f ▷ constantCycle h v := by
  let p : invariantAlgebra X := ⟨_, TrivialGauge.mem _ (X.toCoordinateRing f)⟩
  have w : (constantSection C v).val = 1 ⊗ₜ[ℂ] v := by
    change 1 ⊗ₜ[ℂ] (fixedVectorEquiv C v).val = _
    rw [fixedVectorEquiv_val]
  have e :
      HorizontalForms.hold SemidirectProduct.unit C.gauge (restrictToInvariants C
          (X.toCoordinateRing f ⊗ₜ[ℂ] v)) =
      sectionAction SemidirectProduct.unit C (invariantMap SemidirectProduct.unit X p)
        (HorizontalForms.hold SemidirectProduct.unit C.gauge (constantSection C v)) := Subtype.ext (by
    rw [sectionAction_invariantMap_val, HorizontalForms.hold_val, HorizontalForms.hold_val,
      LinearMap.lTensor_tmul, w, DifferentialFamily.scalar_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl)
  exact Cochain.cl_congr _ e

lemma exists_projection (M : Morita.RightModule (ceAlgebra SemidirectProduct.unit X))
    (h : ZeroDifferential C) (l : V →ₗ[ℂ] ℂ) :
    ∃ p : Morita.Cohomology (barComplex SemidirectProduct.unit C M) →ₗ[ℂ] M.cohomology () (),
      ∀ s : Invariants C, ∃ f : X.O, (∀ z, ev z f = l (evaluateInvariant C z s)) ∧
        ∀ x, p (x ⋈ h.cycle SemidirectProduct.unit s) = x ◁ coefficientMap X f := by
  obtain ⟨p, e⟩ := extraction M h l
  refine ⟨p, fun s => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ t, restrictToInvariants C t = s := ⟨_, rfl⟩
  induction s with
  | add s t a b =>
    obtain ⟨f, a, ea⟩ := a; obtain ⟨g, b, eb⟩ := b
    exact ⟨f+g, by simp [a, b, ea, eb]⟩
  | tmul f v =>
    obtain ⟨f, rfl⟩ := X.toCoordinateRing.surjective f
    refine ⟨l v • f, fun z => ?_, fun x => ?_⟩
    · change _ = l (X.evalTensor z (_ ⊗ₜ[ℂ] _))
      rw [map_smul, ParameterSpace.evalTensor_tmul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    · rw [restrictToInvariants_quill, ← Morita.barPairing_balance, e, map_smul, map_smul]

variable {I : Type} [Fintype I]

lemma exists_specialization_preserving_relations (t : IdealHasZero X.O) (x : I → M.cohomology () ()) (n : ∃ i, x i ≠ 0) :
    ∃ (z : X.X) (c : I → ℂ), (∃ i, c i ≠ 0) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {C : DifferentialFamily X V}
        (h : ZeroDifferential C)
        (s : I → Invariants C),
        (∑ i, x i ⋈ h.cycle SemidirectProduct.unit (s i)) = 0 →
        (∑ i, c i • evaluateInvariant C z (s i)) = 0 := by
  obtain ⟨z, c, n, u⟩ := t.specialize (relations_proper x n)
  refine ⟨z, c, n, ?_⟩
  intro V _ _ C h s e
  apply Module.forall_dual_apply_eq_zero_iff ℂ _ |>.mp
  intro l
  obtain ⟨p, e'⟩ := exists_projection M h l
  choose f w k using fun i => e' (s i)
  have rel : f ∈ relations x := by
    change (∑ i, x i ◁ coefficientMap X (f i)) = 0
    simp only [← k, ←map_sum, e, map_zero]
  simpa [w] using u f rel

end TrivialActionBasis
end JetCharts

end

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open Function ModuleTests

lemma tester_spans {I : Type} {A : Morita.DGAlgebra} {P : Morita.LeftModule A} {w : I → Degree}
    {s : I → P.cohomology () ()}
    (r : Morita.DerivedBasis P w s) (M : Morita.RightModule A) (x : (M ⊚ P).cohomology () ()) :
    ∃ (J : Type) (_ : Fintype J) (m : J → M.cohomology () ()) (f : J → I), Injective f ∧
      (∑ j : J, m j ⋈ s (f j)) = x := by
  obtain ⟨y, t, e⟩ := (tester_directSumBasis r M).spans x
  exact ⟨t, inferInstance, _, _, Subtype.val_injective,
    (Finset.sum_attach t (fun i => y i ⋈ s i)).trans e⟩

namespace TrivialActionBasis
variable {X : ParameterSpace DilationGroup.unit} {V W : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : DifferentialFamily X V} {D : DifferentialFamily X W} {M : Morita.RightModule
      (ceAlgebra SemidirectProduct.unit X)}

lemma exists_independent_expansion (h : ZeroDifferential C)
    (x : Morita.Cohomology (barComplex SemidirectProduct.unit C M)) :
    ∃ (J : Type) (_ : Fintype J) (m : J → M.cohomology () ()) (b : J → V), LinearIndependent ℂ b ∧
      (∑ j, m j ⋈ constantCycle h (b j)) = x := by
  obtain ⟨I, b, w, r⟩ := roll h
  obtain ⟨J, _, m, f, i, e⟩ := tester_spans r M x
  exact ⟨J, _, m, _, b.linearIndependent.comp f i, e⟩

def EvaluatedExpansion {J : Type} [Fintype J] (x : J → M.cohomology () ()) (z : X.X) (c : J → ℂ)
    (h : ZeroDifferential C) (y : Morita.Cohomology (barComplex SemidirectProduct.unit C M))
      (v : V) :=
  ∃ s : J → Invariants C,
    (∑ j, x j ⋈ h.cycle SemidirectProduct.unit (s j)) = y ∧
    (∑ j, c j • evaluateInvariant C z (s j)) = v

namespace EvaluatedExpansion

variable {J : Type} [Fintype J] {x : J → M.cohomology () ()} {z : X.X} {c : J → ℂ}
  {h : ZeroDifferential C} {y : Morita.Cohomology (barComplex SemidirectProduct.unit C M)} {v : V}

lemma map (e : EvaluatedExpansion x z c h y v) (F : C.Hom D) (k : ZeroDifferential D) :
    EvaluatedExpansion x z c k (applyToModule SemidirectProduct.unit F M y) (F.val z v) := by
  obtain ⟨s, rfl, rfl⟩ := e
  refine ⟨fun j => pullInvariants F (s j), ?_, by simp [evaluateInvariant_pullInvariants]; rfl⟩
  unfold applyToModule
  rw [map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [action_enter]
  exact congrArg _ (quill_pullInvariants (m := .id SemidirectProduct.unit) F h k _).symm

lemma sum {I : Type} [Fintype I] {y : I → Morita.Cohomology (barComplex SemidirectProduct.unit C M)}
    {v : I → V}
    (e : ∀ i, EvaluatedExpansion x z c h (y i) (v i)) :
    EvaluatedExpansion x z c h (∑ i, y i) (∑ i, v i) := by
  choose s w t using e
  refine ⟨fun j => ∑ i, s i j, ?_, ?_⟩
  · simp only [map_sum, ← w]; exact Finset.sum_comm
  · simp only [map_sum, Finset.smul_sum, ← t]; exact Finset.sum_comm

lemma piece {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    {x : Sigma K → M.cohomology () ()} {c : Sigma K → ℂ} (i : I) (b : K i → V) :
    EvaluatedExpansion x z c h
      (∑ j, x ⟨i, j⟩ ⋈ constantCycle h (b j))
      (∑ j, c ⟨i, j⟩ • b j) := by
  let s := Function.update (fun i' _ => (0 : Invariants C)) i
    (fun j => constantSection C (b j)) (β := fun i => K i → Invariants C)
  refine ⟨fun p => s p.1 p.2, ?_, ?_⟩
  · rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
    · simp [s]; rfl
    · intro i' n; simp [s, n]
  · rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
    · simp [s, constantSection_evaluateInvariant]
    · intro i' n; simp [s, n]

end EvaluatedExpansion

def PureEvaluatedExpansion {J : Type} [Fintype J] (x : J → M.cohomology () ()) (z : X.X)
    (c : J → ℂ) :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {C : DifferentialFamily X V} {h : ZeroDifferential C}
    {y v},
    EvaluatedExpansion x z c h y v → y = 0 → v = 0

variable {I : Type} [Fintype I]

lemma evaluatedExpansion_family (t : IdealHasZero X.O)
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    {C : ∀ i, DifferentialFamily X (U i)} (h : ∀ i, ZeroDifferential (C i))
    (y : ∀ i, Morita.Cohomology (barComplex SemidirectProduct.unit (C i) M)) (n : ∃ i, y i ≠ 0) :
    ∃ (z : X.X) (v : ∀ i, U i), (∃ i, v i ≠ 0) ∧
      ∃ (J : Type) (_ : Fintype J) (x : J → M.cohomology () ()) (c : J → ℂ),
        PureEvaluatedExpansion x z c ∧ (∀ i, EvaluatedExpansion x z c (h i) (y i) (v i)) := by
  choose K inst m b lin e using fun i => exists_independent_expansion (h i) (y i)
  let x (p : Sigma K) := m p.1 p.2
  have ne : ∃ p, x p ≠ 0 := by
    by_contra! s
    have d (i j) : m i j = 0 := s ⟨i, j⟩
    obtain ⟨i, a⟩ := n
    exact a (by simp [← e, d])
  obtain ⟨z, c, a, w⟩ := exists_specialization_preserving_relations t x ne
  refine ⟨z, fun i => ∑ j, c ⟨i, j⟩ • b i j, ?_, _, inferInstance, x, c, ?_, fun i => ?_⟩
  · obtain ⟨⟨i, j⟩, a⟩ := a
    exact ⟨i, fun f => a (Fintype.linearIndependent_iff.mp (lin i) _ f j)⟩
  · rintro V _ _ C h y v ⟨s, rfl, rfl⟩
    exact w h s
  · rw [← e]; exact EvaluatedExpansion.piece i _

lemma applyToModule_injective (t : IdealHasZero X.O) (h : ZeroDifferential C) (k : ZeroDifferential D)
    (F : C.Hom D)
    (inj : ∀ z, Injective (F.val z)) :
    Injective (applyToModule SemidirectProduct.unit F M) := by
  rw [injective_iff_map_eq_zero]
  intro y a
  by_contra ne
  obtain ⟨z, v, ⟨_, n⟩, _, _, _, _, p, e⟩ :=
    evaluatedExpansion_family t (fun _ : Unit => h) (fun _ => y) ⟨(), ne⟩
  exact n (inj z ((p ((e ()).map F k) a).trans (map_zero _).symm))

end TrivialActionBasis
end JetCharts

end

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open Function ModuleTests

variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}
  {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  {C : DifferentialFamily X V} {D : DifferentialFamily X W}

variable (m : B'.Map B) (f : Y.Map X m.p)

/-- A bundle map on the base change. -/
def trimMap (i : C.Hom D) :
    (C.base f m.arrow).Hom (D.base f m.arrow) where
  val y := i.val (f y)
  poly v := (i.poly v).comp f.reg
  scales z y v := by rw [f.ν]; exact i.scales _ _ _
  equiv g y v := by rw [f.act]; exact i.equiv _ _ _
  comm _ _ := i.comm _ _

lemma changeCoefficients_square (i : C.Hom D) :
    pairMap (changeCoefficients m f C) ≫ pairMap (evaluatePolynomialHom B' (trimMap m f i)) =
    pairMap (evaluatePolynomialHom B i) ≫ pairMap (changeCoefficients m f D) :=
  map_square m _ _ i (trimMap m f i) (fun _ _ => rfl)

abbrev mapCoefficientClasses (C : DifferentialFamily X V)
    (M : Morita.RightModule (ceAlgebra B' Y)) :
    Morita.CohomologyMap (barComplex B C (M.resR (ceAlgebraHom m f)))
      (barComplex B' (C.base f m.arrow) M) :=
  ModuleTests.read (changeCoefficients m f C) M

lemma mapCoefficientClasses_play (i : C.Hom D) (M : Morita.RightModule (ceAlgebra B' Y))
    (x : Morita.Cohomology (barComplex B C (M.resR (ceAlgebraHom m f)))) :
    applyToModule B' (trimMap m f i) M (mapCoefficientClasses m f C M x) =
    mapCoefficientClasses m f D M (applyToModule B i (M.resR (ceAlgebraHom m f)) x) :=
  read_square (changeCoefficients_square m f i) M x

lemma ZeroDifferential.trim (h : ZeroDifferential C) : ZeroDifferential (C.base f m.arrow) :=
  fun _ => h _

namespace TrivialActionBasis

variable {Z : ParameterSpace DilationGroup.unit} (m : SemidirectProduct.unit.Map B)
  (f : Z.Map X m.p)
  (M : Morita.RightModule (ceAlgebra SemidirectProduct.unit Z))

lemma mapCoefficientClasses_single (w : HasInvariantBasis B X) (t : IdealHasZero Z.O) {g}
    (s : PureDegree C.L g) :
    Injective (mapCoefficientClasses m f C M) := by
  have h : ZeroDifferential C := evaluate_zeroDifferential (pureDegree_evaluate s)
  obtain ⟨I, b, lin, r⟩ := w C s h
  rw [injective_iff_map_eq_zero]
  intro y a
  obtain ⟨J, inst, x, l, i, rfl⟩ := tester_spans r (M.resR (ceAlgebraHom m f)) y
  suffices ∀ j, x j = 0 by simp [this]
  by_contra! n
  obtain ⟨z, c, ⟨j, n⟩, e⟩ := exists_specialization_preserving_relations (M := M) t x n
  apply n
  have k := Fintype.linearIndependent_iff.mp ((lin (f z)).comp l i)
  refine k c ?_ j

  have a' : (∑ j, (show M.cohomology () () from x j) ⋈ (h.trim m f).cycle SemidirectProduct.unit
      (pullInvariants (C.toBase f m.arrow) (b (l j)))) = 0 := by
    unfold mapCoefficientClasses changeCoefficients at a
    simp only [map_sum, read_enter, quill_pullInvariants _ h (h.trim m f)] at a
    exact a
  have v := e _ _ a'
  simp only [evaluateInvariant_pullInvariants] at v
  exact v

lemma mapCoefficientClasses_sep (t : IdealHasZero Z.O) {d} (s : DegreeLayer C.L d)
    {K} (k : C.Slice K) (i : Injective (mapCoefficientClasses m f k.sub M))
    {x : Morita.Cohomology (barComplex B C (M.resR (ceAlgebraHom m f)))}
    (lift : ∃ y, applyToModule B k.inclusion (M.resR (ceAlgebraHom m f)) y = x)
    (zro : mapCoefficientClasses m f C M x = 0) :
    x = 0 := by
  have j := applyToModule_injective (M := M) t
    ((evaluate_zeroDifferential (evaluate_sub s k)).trim m f)
    ((evaluate_zeroDifferential s).trim m f) (trimMap m f k.inclusion) (fun _ => K.subtype_injective)
  obtain ⟨y, rfl⟩ := lift
  suffices y = 0 by rw [this,map_zero]
  apply i
  apply j
  rw [mapCoefficientClasses_play, zro, map_zero, map_zero]

lemma mapCoefficientClasses_injective (w : HasInvariantBasis B X) (t : IdealHasZero Z.O) {d}
    (s : DegreeLayer C.L d) :
    Injective (mapCoefficientClasses m f C M) := by
  refine evaluate_induction (fun C => Injective (mapCoefficientClasses m f C M))
    (fun _ _ _ => mapCoefficientClasses_single m f M w t) ?_ ?_ s
  · intro V _ _ C K k s i j
    rw [injective_iff_map_eq_zero]
    intro x e
    refine mapCoefficientClasses_sep m f M t s k i (walk_middle B k _ ?_) e
    apply j
    rw [← mapCoefficientClasses_play, e, map_zero, map_zero]
  · intro V _ _ C s fin
    rw [injective_iff_map_eq_zero]
    intro x e
    obtain ⟨s₀, lift⟩ := walk_support B (M.resR (ceAlgebraHom m f)) x
    obtain ⟨K, k, i, u⟩ := fin s₀
    exact mapCoefficientClasses_sep m f M t s k i (lift K k u) e

lemma entry (w : HasInvariantBasis B X) (t : IdealHasZero Z.O)
    {d n} (s : BoundedDegrees C.L d n) {b} (l : M.VanishesBelow b) :
    InjectiveBelow (changeCoefficients m f C) M (b+(d+1)) :=
  .of_square (changeCoefficients_square m f (truncateBelow C d))
    (fun _ lo _ gy => truncateBelow_monic B w.respectsLowerBound s (M.resR (ceAlgebraHom m f)) l lo
        gy)
    (.of_injective (mapCoefficientClasses_injective m f M w t
          (evaluate_bottom (boundedDegrees_boundedBelow s))))

end TrivialActionBasis
end JetCharts

end

end OAI.Geometry.ExoticSphere
