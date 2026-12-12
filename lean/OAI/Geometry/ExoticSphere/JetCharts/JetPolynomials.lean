import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations
import OAI.RepresentationTheory.Graded.AlgebraGenerators

/-!
Regard graded differential algebras as one-object categories and apply this description to the
polynomial jet coordinates.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  Function

variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
variable {D : DGAlgebra ℂ A} {E : DGAlgebra ℂ B}

def ofDGAlgebra (D : DGAlgebra ℂ A) : Morita.DGAlgebra where
  homComplex _ _ := Cochain.bundle D.toComplex
  compPair _ _ _ := (pair_mul D).pair
  assoc := fun x y z => (mul_assoc (G := A) x y z).symm
  id _ := (1 : A)
  id_degree _ := D.one_mem
  id_closed _ := (derives_d D).unit
  id_comp := fun _ _ x => one_mul (M := A) x
  comp_id := fun _ _ x => mul_one (M := A) x

abbrev underlyingAlgebra (G : AlgebraGrading A) : Morita.DGAlgebra := ofDGAlgebra G.zeroDifferential

def ofDGAlgebraFun {f : A →ₐ[ℂ] B} (h : IsDGMap D E f) :
    Morita.DGFunctor (ofDGAlgebra D) (ofDGAlgebra E) where
  obj := id
  map _ _ := h.chainCompatible.map
  map_comp := fun x y => map_mul f (show A from x) y
  map_unit := fun _ => map_one f

def ofDGAlgebraArr {f : A →ₐ[ℂ] B} (h : IsDGMap D E f) :
    Morita.AlgebraMorphism (ofDGAlgebra D) (ofDGAlgebra E) :=
  Morita.toQuasiFunctor (ofDGAlgebraFun h)

abbrev CohomologyAlgebra (D : DGAlgebra ℂ A) := Morita.CohomologyEnd (ofDGAlgebra D) ()

/-- Cycle as a class. -/
def cycleClass (D : DGAlgebra ℂ A) (x : A) (h : D.d x = 0) : CohomologyAlgebra D :=
  ((ofDGAlgebra D).homComplex () ()).cl x h

lemma cycleClass_one (D : DGAlgebra ℂ A) :
    cycleClass D _ (derives_d D).unit = 1 := rfl

variable {x y : A}

lemma cycleClass_add (h : D.d x = 0) (k : D.d y = 0) :
    cycleClass D (x+y) (by rw [map_add, h, k, add_zero]) = cycleClass D x h + cycleClass D y k :=
  ((ofDGAlgebra D).homComplex () ()).cl_add h k

lemma cycleClass_smul (h : D.d x = 0) (c : ℂ) :
    cycleClass D (c • x) (by rw [map_smul, h, smul_zero]) = c • cycleClass D x h :=
  ((ofDGAlgebra D).homComplex () ()).cl_smul h c

lemma cycleClass_mul (h : D.d x = 0) (k : D.d y = 0) :
    cycleClass D (x*y) (by rw [d_mul, h, k, zero_mul, mul_zero, add_zero]) = cycleClass D x h *
      cycleClass D y k :=
  (((ofDGAlgebra D).compPair () () ()).H_cl h k).symm

lemma cycleClass_gr {i} (h : D.d x = 0) (hx : x ∈ D.component i) :
    Morita.Homogeneous i (cycleClass D x h).val :=
  ((ofDGAlgebra D).homComplex () ()).cl_G _ hx

lemma ofDGAlgebraArr_cycleClass {f : A →ₐ[ℂ] B} (h : IsDGMap D E f) (hx : D.d x = 0) :
    (ofDGAlgebraArr h).onEnd () (cycleClass D x hx) =
      cycleClass E (f x) (by rw [←h.d, hx, map_zero]) := by
  change (Morita.toQuasiFunctor (ofDGAlgebraFun h)).mapCohomology _ = _
  erw [Morita.toQuasiFunctor_cohomology]
  exact mapH_cl ((ofDGAlgebraFun h).map () ()) hx

def ofGraded (G : AlgebraGrading A) : A →ₐ[ℂ] Morita.CohomologyEnd (underlyingAlgebra G) () :=
  AlgHom.ofLinearMap
    { toFun := fun x => cycleClass G.zeroDifferential x rfl
      map_add' := fun _ _ => cycleClass_add rfl rfl
      map_smul' := fun c _ => cycleClass_smul rfl c }
    (cycleClass_one _)
    (fun _ _ => cycleClass_mul rfl rfl)

lemma ofGraded_bijective (G : AlgebraGrading A) : Bijective (ofGraded G) := by
  constructor
  · intro x y e
    obtain ⟨_, h⟩ := (((underlyingAlgebra G).homComplex () ()).cl_eq _ _).mp e
    exact sub_eq_zero.mp h.symm
  · intro z
    obtain ⟨x, h, e⟩ := ((underlyingAlgebra G).homComplex () ()).surj z.val
    exact ⟨x, e⟩

lemma ofGraded_gr {G : AlgebraGrading A} {i} :
    Morita.Homogeneous i (ofGraded G x).val ↔ x ∈ G.component i := by
  refine ⟨fun h => ?_, fun h => cycleClass_gr _ h⟩
  obtain ⟨y, k, p, e⟩ := ((underlyingAlgebra G).homComplex () ()).surj_G h
  rw [←(ofGraded_bijective G).1 e]; exact k

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  MvPolynomial

namespace JetPolynomials

abbrev P (I : Type) := MvPolynomial (I × ℕ) ℂ

private def zoom (I : Type) (z : GradingTorus) : P I →ₐ[ℂ] P I :=
  aeval (fun i => character z (loopDegree i.2) • X i)

variable {I : Type}

private lemma zoom_X (i : I × ℕ) (z : GradingTorus) :
    zoom I z (X i) = character z (loopDegree i.2) • X i :=
  aeval_X _ _

private def act (I : Type) : RationalRep torusCoords (P I) where
  act z := (zoom I z).toLinearMap
  one p := by
    have h : zoom I 1 = AlgHom.id _ _ :=
      MvPolynomial.algHom_ext fun i => by rw [zoom_X,character_one,one_smul]; rfl
    exact DFunLike.congr_fun h p
  mul z w p := by
    have h : zoom I (z*w) = (zoom I z).comp (zoom I w) :=
      MvPolynomial.algHom_ext fun i => by
        rw [zoom_X, character_mul, AlgHom.comp_apply, zoom_X, map_smul, zoom_X, smul_smul, mul_comm]
    exact DFunLike.congr_fun h p
  poly p := by
    change IsPolynomial torusCoords (fun z => zoom I z p)
    induction p using MvPolynomial.induction_on with
    | C c =>
      change IsPolynomial torusCoords (fun z => zoom I z (algebraMap _ _ _))
      simp only [AlgHom.commutes]; exact IsPolynomial.const _
    | add _ _ h k => simp only [map_add]; exact h.add k
    | mul_X _ i h =>
      simp only [map_mul, zoom_X]; exact h.mul ((character_poly _).smul (IsPolynomial.const _))

/-- Jet grading. -/
def grade (I : Type) : AlgebraGrading (P I) :=
  AlgebraGrading.ofAct (act I) ⟨fun z => map_one (zoom I z), fun z => map_mul (zoom I z)⟩

lemma gr_X (i : I × ℕ) : X i ∈ (grade I).component (loopDegree i.2) :=
  (mem_install _).mpr (zoom_X i)

variable {A : Type} [Ring A] [_root_.Algebra ℂ A]

lemma maps {G : AlgebraGrading A} (f : P I →ₐ[ℂ] A) (h : ∀ i, f (X i) ∈
      G.component (loopDegree i.2)) :
    (grade I).PreservesGrading G f := by
  refine AlgebraGrading.maps_iff.mpr fun z => MvPolynomial.algHom_ext fun i => ?_
  change f (scale _ z _) = scale _ z (f _)
  rw [scale_on (gr_X _), map_smul, scale_on (h _)]

lemma dMap {D : DGAlgebra ℂ A} (f : P I →ₐ[ℂ] A) (h : ∀ i, f (X i) ∈ D.component (loopDegree i.2))
    (k : ∀ i, D.d (f (X i)) = 0) : IsDGMap (grade I).zeroDifferential D f := by
  refine IsDGMap.of_gen (maps f h) MvPolynomial.adjoin_range_X ?_
  rintro _ ⟨i, rfl⟩; change f 0 = _
  rw [map_zero, k]

def base : MvPolynomial I ℂ →ₐ[ℂ] P I := rename (fun i => (i, 0))

lemma base_X (i : I) : base (X i) = X (i, 0) := rename_X _ _

lemma base_inj : Function.Injective (base (I := I)) :=
  rename_injective _ (fun _ _ h => congrArg Prod.fst h)

lemma gr_base (p : MvPolynomial I ℂ) : base p ∈ (grade I).component 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = algebraMap ℂ (MvPolynomial I ℂ) c from rfl, AlgHom.commutes]
    exact (grade I).scalar _
  | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | mul_X p i h =>
    rw [map_mul, base_X]
    simpa using ((grade I).mul h (gr_X (i, 0)))

private lemma proj_mul_X (p : P I) (i : I × ℕ) (j : Degree) :
    (grade I).proj (j + loopDegree i.2) (p * X i) = (grade I).proj j p * X i := by
  induction p using (grade I).toGrading.induction with
  | A => simp only [add_mul,map_add, *]
  | H d p h =>
    have g := (grade I).mul h (gr_X i)
    by_cases e : j = d
    · subst j; rw [(grade I).mem_component.mp h, (grade I).mem_component.mp g]
    · rw [(grade I).proj_eq_zero_of_ne e h, zero_mul]
      exact (grade I).proj_eq_zero_of_ne (fun f => e (add_right_cancel f)) g

lemma gr_ind {R : Degree → P I → Prop}
    (zero : ∀ d, R d 0) (add : ∀ {d p q}, R d p → R d q → R d (p+q))
    (const : ∀ c, R 0 (C c)) (mul : ∀ d p i, R d p → R (d+loopDegree i.2) (p*X i))
    {d : Degree} {p : P I} (g : p ∈ (grade I).component d) : R d p := by
  rw [←(grade I).mem_component.mp g]
  clear g
  induction p using MvPolynomial.induction_on generalizing d with
  | C c =>
    have g : C c ∈ (grade I).component 0 := (grade I).scalar c
    by_cases e : d = 0
    · rw [e, (grade I).mem_component.mp g]
      exact const c
    · rw [(grade I).proj_eq_zero_of_ne e g]
      exact zero d
  | add _ _ h k => rw [map_add]; exact add h k
  | mul_X p i h =>
    rw [←sub_add_cancel d (loopDegree i.2), proj_mul_X]
    exact mul _ _ i h

lemma support {d : Degree} {p : P I} (g : p ∈ (grade I).component d) :
    p = 0 ∨ ∃ n : ℕ, d = loopDegree n := by
  refine gr_ind (R := fun d p => p = 0 ∨ ∃ n : ℕ, d = loopDegree n)
    (fun _ => .inl rfl) ?_ (fun _ => .inr ⟨0, rfl⟩) ?_ g
  · rintro d p q (rfl|h)
    · rw [zero_add]; exact id
    exact fun _ => .inr h
  · rintro d p i (rfl|⟨n,rfl⟩)
    · rw [zero_mul]; exact .inl rfl
    exact .inr ⟨n+i.2, by rw [Nat.cast_add, loop_add]⟩

lemma low [Subsingleton I] (o : I) {d : Degree} {p : P I} (g : p ∈ (grade I).component d) :
    (d = 0 → ∃ q, base q = p) ∧ (d = loopDegree 1 → ∃ q, base q * X (o, 1) = p) := by
  let At (n : ℕ) (p : P I) :=
    (n = 0 → ∃ q, base q = p) ∧ (n = 1 → ∃ q, base q * X (o, 1) = p)
  have L : Function.Injective (fun n : ℕ => loopDegree n) := by
    intro n m e
    have q := congrArg Prod.snd e
    rw [loop_Q, loop_Q] at q
    omega
  suffices p = 0 ∨ ∃ n : ℕ, d = loopDegree n ∧ At n p by
    rcases this with rfl|⟨n,rfl,a,b⟩
    · exact ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
    exact ⟨fun h => a (L h), fun h => b (L h)⟩
  refine gr_ind (R := fun d p => p = 0 ∨ ∃ n : ℕ, d = loopDegree n ∧ At n p)
    (fun _ => .inl rfl) ?_ ?_ ?_ g
  · rintro d x y (rfl|⟨n,rfl,a,b⟩)
    · rw [zero_add]; exact id
    rintro (rfl|⟨m,e,c,d⟩)
    · rw [add_zero]; exact .inr ⟨_, rfl, a, b⟩
    cases L e
    refine .inr ⟨_, rfl, ?_, ?_⟩

    · intro u; obtain ⟨x, rfl⟩ := a u; obtain ⟨y, rfl⟩ := c u
      exact ⟨x+y, map_add _ _ _⟩
    · intro u; obtain ⟨x, rfl⟩ := b u; obtain ⟨y, rfl⟩ := d u
      exact ⟨x+y, by rw [map_add, add_mul]⟩
  · intro c
    exact .inr ⟨0, rfl, fun _ => ⟨C c, rename_C _ _⟩, by simp⟩
  · rintro d x ⟨i',i⟩ (rfl|⟨n,rfl,a,b⟩)
    · rw [zero_mul]; exact .inl rfl
    obtain rfl : o = i' := Subsingleton.elim _ _
    refine .inr ⟨n+i, by rw [Nat.cast_add, loop_add], ?_, ?_⟩
    · intro e
      obtain ⟨y, rfl⟩ := a (by omega)
      obtain rfl : i = 0 := by omega
      exact ⟨y * X o, by rw [map_mul, base_X]⟩
    · intro e
      by_cases h : i = 0
      · obtain ⟨y, rfl⟩ := b (by omega)
        subst i
        exact ⟨y * X o, by rw [map_mul, base_X, mul_right_comm]⟩
      obtain ⟨y, rfl⟩ := a (by omega)
      exact ⟨y, by rw [show i = 1 by omega]⟩

end JetPolynomials
end JetCharts

end

end OAI.Geometry.ExoticSphere
