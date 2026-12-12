import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Basic.Complex.Basic
import OAI.Algebra.BigradedComplex.Complex

/-!
Homogeneous generators and their coordinate projections define a bigrading. An invariant submodule
and its quotient inherit the bigrading.
-/

/-! ## Linear maps on homogeneous components -/

namespace OAI.Algebra.BigradedComplex.Grading

open BigradedComplex
noncomputable section

open Finsupp

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Bilinear version. -/
def sumBilinearMaps {R : Type*} [AddCommGroup R] [Module k R] (P : Grading k M) (Q : Grading k N)
    (f : Degree → Degree → M →ₗ[k] N →ₗ[k] R) : M →ₗ[k] N →ₗ[k] R :=
  P.sumMaps (fun i => (Q.sumMaps (fun j => (f i j).flip)).flip)

lemma sumBilinearMaps_apply {R : Type*} [AddCommGroup R] [Module k R] (P : Grading k M)
    (Q : Grading k N)
    {i j x y} (hx : x ∈ P.component i) (hy : y ∈ Q.component j) (f : Degree → Degree →
        M →ₗ[k] N →ₗ[k] R) :
    P.sumBilinearMaps Q f x y = f i j x y := by
  rw [sumBilinearMaps, P.sumMaps_apply hx, LinearMap.flip_apply, Q.sumMaps_apply hy,
      LinearMap.flip_apply]

/-- Projections characterized on homogeneous generators. -/
structure Generators (k M : Type*) [Field k] [AddCommGroup M] [Module k M] where
  proj : Degree → M →ₗ[k] M
  IsGenerator : Degree → M → Prop
  spans : ∀ (p : M → Prop) (_zero : p 0)
    (_add : ∀ x y, p x → p y → p (x+y)) (_atom : ∀ i x, IsGenerator i x → p x), ∀ x, p x
  proj_eq_self : ∀ ⦃i x⦄, IsGenerator i x → proj i x = x
  proj_eq_zero : ∀ ⦃i j x⦄, IsGenerator i x → j ≠ i → proj j x = 0

namespace Generators
variable (D : Generators k M)

def grading : Grading k M where
  proj := D.proj
  proj_idempotent i := D.spans _ (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    fun r x h => by
      by_cases e : i = r
      · subst i; rw [D.proj_eq_self h, D.proj_eq_self h]
      rw [D.proj_eq_zero h e, map_zero]
  proj_orthogonal i j x w := by
    induction x using D.spans with
    | _zero => simp
    | _add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | _atom r x h =>
      by_cases e : j = r
      · subst j; rw [D.proj_eq_self h, D.proj_eq_zero h w]
      rw [D.proj_eq_zero h e, map_zero]
  spans p g h := D.spans p (h 0 0 (map_zero _)) @g fun r x hx => h r x (D.proj_eq_self hx)

lemma mem_component {i x} (h : D.IsGenerator i x) : x ∈ D.grading.component i :=
  D.grading.mem_component.mpr (D.proj_eq_self h)

/-- Induction on homogeneous generators of a fixed degree. -/
lemma induction_component {i} (p : M → Prop) (z : p 0) (a : ∀ x, D.IsGenerator i x → p x)
    (o : ∀ x y, p x → p y → p (x+y)) {x} (h : x ∈ D.grading.component i) : p x := by
  rw [← D.grading.mem_component.mp h]; change p (D.proj i x)
  refine D.spans (fun y => p (D.proj i y)) ?_ ?_ ?_ x
  · rwa [map_zero]
  · intros; rw [map_add]; apply o <;> assumption
  · intro r y hy; by_cases e : i = r
    · subst r; rw [D.proj_eq_self hy]; exact a y hy
    rwa [D.proj_eq_zero hy e]

end Generators

def translate (P : Grading k M) (j : Degree) : Grading k M where
  proj i := P.proj (i-j)
  proj_idempotent i := P.proj_idempotent _
  proj_orthogonal _ _ x w := P.proj_orthogonal _ _ x (sub_left_injective.ne w)
  spans p a h := P.spans p @a (fun i x hx => h (i+j) x (by rwa [add_sub_cancel_right]))

end

end OAI.Algebra.BigradedComplex.Grading

/-! ## Graded modules with homogeneous relations -/

namespace OAI.Algebra.BigradedComplex.Grading

open BigradedComplex
noncomputable section

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
variable (P : Grading k A)
open Finsupp

/-- Equivalent to the induction principle for `Grading`. -/
lemma eq_sum_proj (x : A) :
    x = ∑ i ∈ (P.components x).support, P.proj i x := by
  have e : x = lsum k (fun _ : Degree => (LinearMap.id : A →ₗ[k] A)) (P.components x) := by
    induction x using P.induction with
    | H i x hx => rw [P.components_single hx, lsum_single]; rfl
    | A x y hx hy => rw [map_add,map_add]; exact congrArg₂ (·+·) hx hy
  exact e

/-- Induction on the nonzero homogeneous components of an element. -/
lemma induction_proj (p : A → Prop) (z : p 0)
    (a : ∀ x y, p x → p y → p (x+y)) (x : A) (h : ∀ i, p (P.proj i x)) : p x := by
  rw [P.eq_sum_proj x]
  exact Finset.sum_induction _ _ (fun _ _ => a _ _) z (fun i _ => h i)

def IsGraded (p : Submodule k A) := ∀ i x, x ∈ p → P.proj i x ∈ p

variable {p : Submodule k A}

def restrict (s : P.IsGraded p) : Grading k p where
  proj i := (P.proj i).restrict (p := p) (q := p) (s i)
  proj_idempotent i x := Subtype.ext (P.proj_idempotent i x)
  proj_orthogonal i j x h := Subtype.ext (P.proj_orthogonal i j x h)
  spans q a h x := by
    let r := fun y : A => ∃ z : p, q z ∧ z.val = y
    have e : r x.val := P.induction_proj r ⟨0, h 0 0 (map_zero _), rfl⟩
      (by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨u+v, a hu hv, rfl⟩) x.val
      (fun i => ⟨⟨P.proj i x, s i _ x.property⟩, h i _ (Subtype.ext (P.proj_idempotent i x)), rfl⟩)
    obtain ⟨z, hz, he⟩ := e
    exact (Subtype.ext he) ▸ hz

lemma mem_restrict (s : P.IsGraded p) {x : p} {i} :
    x ∈ (P.restrict s).component i ↔ x.val ∈ P.component i := by
  rw [(P.restrict s).mem_component, P.mem_component]
  exact Subtype.ext_iff

def quotient (s : P.IsGraded p) : Grading k (A ⧸ p) where
  proj i := p.mapQ p (P.proj i) (fun x hx => s i x hx)
  proj_idempotent i x := by
    obtain ⟨x, rfl⟩ := p.mkQ_surjective x
    exact congrArg p.mkQ (P.proj_idempotent i x)
  proj_orthogonal i j x h := by
    obtain ⟨x, rfl⟩ := p.mkQ_surjective x
    exact congrArg p.mkQ (P.proj_orthogonal i j x h)
  spans q a t x := by
    obtain ⟨x, rfl⟩ := p.mkQ_surjective x
    induction x using P.induction with
    | A => rw [map_add]; exact a (by assumption) (by assumption)
    | H i x hx => exact t i _ (congrArg p.mkQ (P.mem_component.mp hx))

lemma mk_mem_quotient (s : P.IsGraded p) {i x} (h : x ∈ P.component i) :
    p.mkQ x ∈ (P.quotient s).component i :=
  (P.quotient s).mem_component.mpr (congrArg p.mkQ (P.mem_component.mp h))

lemma exists_homogeneous_lift (s : P.IsGraded p) {i x} (h : x ∈ (P.quotient s).component i) :
    ∃ a ∈ P.component i, p.mkQ a = x := by
  obtain ⟨y, rfl⟩ := p.mkQ_surjective x
  exact ⟨_, P.mem_component.mpr (P.proj_idempotent i y), (P.quotient s).mem_component.mp h⟩

variable {B : Type*} [AddCommGroup B] [Module k B]

lemma map_proj_of_shift (Q : Grading k B) (f : A →ₗ[k] B) (d)
    (h : ∀ i x, x ∈ P.component i → f x ∈ Q.component (i+d)) (i x) :
    f (P.proj i x) = Q.proj (i+d) (f x) := by
  induction x using P.induction with
  | A => simp [*]
  | H j x hx =>
    by_cases e : i = j
    · subst j; rw [P.mem_component.mp hx, Q.mem_component.mp (h _ _ hx)]
    rw [P.proj_eq_zero_of_ne e hx, Q.proj_eq_zero_of_ne (fun v => e (add_right_cancel v))
        (h _ _ hx), map_zero]

lemma map_proj (Q : Grading k B) (f : A →ₗ[k] B)
    (h : ∀ i x, x ∈ P.component i → f x ∈ Q.component i) (i x) :
    f (P.proj i x) = Q.proj i (f x) := by
  simpa using P.map_proj_of_shift Q f 0 (by simpa only [add_zero]) i x

end

end OAI.Algebra.BigradedComplex.Grading
