module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentiating polynomial formulas

Via dual numbers and `polyrel0`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map takes `x` to `y` and sends tangent `v` to `w` by its differential.
Within a set: if there's no uniqueness of differential, asserts existence. -/
def TangentAt (s : Set E) (x v : E) (f : E → F) (y w : F) : Prop :=
  f x = y ∧ ∃ A : E →L[ℝ] F, HasFDerivWithinAt f A s x ∧ A v = w

namespace TangentAt
variable {s : Set E} {x v : E} {f : E → F} {y w : F}

lemma of_fderiv (hf : DifferentiableAt ℝ f x) (dw : fderiv ℝ f x v = w) :
    TangentAt Set.univ x v f (f x) w :=
  ⟨rfl, _, hf.hasFDerivAt.hasFDerivWithinAt, dw⟩

lemma diff (h : TangentAt Set.univ x v f y w) : DifferentiableAt ℝ f x := by
  obtain ⟨-, A, h, -⟩ := h
  exact ⟨A, hasFDerivWithinAt_univ.mp h⟩

lemma fderiv_eq (h : TangentAt Set.univ x v f y w) :
    fderiv ℝ f x v = w := by
  obtain ⟨-, A, h, rfl⟩ := h
  rw [(hasFDerivWithinAt_univ.mp h).fderiv]

section
variable {I : Set ℝ} {t : ℝ} {u : ℝ → F}

lemma of_derivWithin (hu : HasDerivWithinAt u w I t) :
    TangentAt I t 1 u (u t) w :=
  ⟨rfl, _, hu.hasFDerivWithinAt, one_smul ℝ w⟩

lemma derivWithin (h : TangentAt I t 1 u y w) : HasDerivWithinAt u w I t := by
  obtain ⟨-, A, h, rfl⟩ := h
  exact h.hasDerivWithinAt

lemma of_deriv (hu : HasDerivAt u w t) : TangentAt Set.univ t 1 u (u t) w :=
  of_derivWithin hu.hasDerivWithinAt

lemma deriv (h : TangentAt Set.univ t 1 u y w) : HasDerivAt u w t :=
  hasDerivWithinAt_univ.mp h.derivWithin

end

lemma comp {g : F → G} {z b : G} (hg : TangentAt Set.univ y w g z b)
    (hf : TangentAt s x v f y w) :
    TangentAt s x v (fun x => g (f x)) z b := by
  obtain ⟨rfl, A, hf, rfl⟩ := hf
  obtain ⟨rfl, B, hg, rfl⟩ := hg
  exact ⟨rfl, _, hg.comp x hf (fun _ _ => trivial), rfl⟩

lemma clm (A : E →L[ℝ] F) :
    TangentAt s x v A (A x) (A v) :=
  ⟨rfl, A, A.hasFDerivAt.hasFDerivWithinAt, rfl⟩

lemma id : TangentAt s x v (fun x => x) x v :=
  clm (.id ℝ E)

lemma const (y : F) : TangentAt s x v (fun _ => y) y 0 :=
  ⟨rfl, 0, hasFDerivWithinAt_const .., rfl⟩

lemma add {g : E → F} {z b : F} (hf : TangentAt s x v f y w)
    (hg : TangentAt s x v g z b) :
    TangentAt s x v (fun x => f x + g x) (y+z) (w+b) := by
  obtain ⟨rfl, A, hf, rfl⟩ := hf
  obtain ⟨rfl, B, hg, rfl⟩ := hg
  exact ⟨rfl, _, hf.add hg, rfl⟩

lemma prodMk {g : E → G} {z b : G} (hf : TangentAt s x v f y w)
    (hg : TangentAt s x v g z b) :
    TangentAt s x v (fun x => (f x, g x)) (y, z) (w, b) := by
  obtain ⟨rfl, A, hf, rfl⟩ := hf
  obtain ⟨rfl, B, hg, rfl⟩ := hg
  exact ⟨rfl, _, hf.prodMk hg, rfl⟩

variable {ι : Type*} [Fintype ι] {p : E → ι → F} {q r : ι → F}

lemma pi (h : ∀ i, TangentAt s x v (fun x => p x i) (q i) (r i)) :
    TangentAt s x v p q r := by
  choose A hf hr using fun i => (h i).2
  exact ⟨funext (fun i => (h i).1), _, hasFDerivWithinAt_pi.mpr hf, funext hr⟩

lemma proj (h : TangentAt s x v p q r) (i : ι) :
    TangentAt s x v (fun x => p x i) (q i) (r i) :=
  (clm (.proj i)).comp h

end TangentAt

open DualNumber

variable (R : Type*) [NormedCommRing R] [NormedAlgebra ℝ R]
variable {s : Set E} {x v : E}

variable {R} in
lemma TangentAt.mul {f g : E → R} {y w z b : R} (hf : TangentAt s x v f y w)
    (hg : TangentAt s x v g z b) :
    TangentAt s x v (fun x => f x * g x) (y*z) (y*b + w*z) := by
  obtain ⟨rfl, A, hf, rfl⟩ := hf
  obtain ⟨rfl, B, hg, rfl⟩ := hg
  exact ⟨rfl, _, hf.mul' hg, rfl⟩

variable [Algebra ℚ R]

/-- Identify a function with its first-order data represented in
dual numbers (ignores degree). -/
def PolyRel.tangent (s : Set E) (x v : E) : PolyRel E R R[ε] where
  rel _ f a := TangentAt s x v f a.fst a.snd
  zero _ := TangentAt.const _
  rat _ := TangentAt.const _
  add hf hg := TangentAt.add hf hg
  mul hf hg := TangentAt.mul hf hg

namespace TangentAt

variable {R}

lemma of_rel {f : E → R} (a : R[ε])
    (h : (PolyRel.tangent R s x v).rel 0 f a) :
    TangentAt s x v f a.fst a.snd := h

lemma rel {f : E → R} {y w : R} (h : TangentAt s x v f y w) :
    (PolyRel.tangent R s x v).rel 0 f ⟨y, w⟩ := h

variable {ι : Type*} [Fintype ι] {f : E → ι → R}

lemma of_poly (a : ι → R[ε])
    (h : ∀ i, (PolyRel.tangent R s x v).rel 0 (fun x => f x i) (a i)) :
    TangentAt s x v f (fun i => (a i).fst) (getVar a) :=
  pi (fun i => h i)

lemma poly {y w : ι → R} (h : TangentAt s x v f y w) :
    ∀ i, (PolyRel.tangent R s x v).rel 0 (fun x => f x i) (withVar y w i) :=
  h.proj

end TangentAt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
