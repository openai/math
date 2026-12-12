module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Classes

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Patching

Filtration in the two sets of adapted coordinates on a LaurentComplex.
As with FlagInterpolation.std flags, but over the Laurent ring.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type}

def std (e : n → ℤ) (p : ℤ) : Submodule R (n → R) :=
  Submodule.pi {i | e i < p} ⊥

lemma mem_std {e : n → ℤ} {p : ℤ} {x : n → R} :
    x ∈ std e p ↔ ∀ i, e i < p → x i = 0 := by
  simp [std, Submodule.mem_pi]

lemma cut_mem_std {e : n → ℤ} {p : ℤ} {x : Col n R}
    (h : x ∈ std e p) (s : Set ℤ) : cut s x ∈ std e p :=
  mem_std.mpr fun i hi => by rw [cut_apply, mem_std.mp h i hi, map_zero]

/-- Filter projector. -/
def shade (e : n → ℤ) (p : ℤ) : (n → R) →ₗ[R] (n → R) :=
  LinearMap.pi fun i => if e i < p then 0 else LinearMap.proj i

lemma shade_apply (e : n → ℤ) (p : ℤ) (x : n → R) (i) :
    shade e p x i = if e i < p then 0 else x i := by
  by_cases h : e i < p <;> simp [shade, h]

lemma shade_mem (e : n → ℤ) (p : ℤ) (x : n → R) :
    shade e p x ∈ std e p :=
  mem_std.mpr fun _ h => by rw [shade_apply, ite_eq_left h]

lemma shade_fix {e : n → ℤ} {p : ℤ} {x : n → R} (h : x ∈ std e p) :
    shade e p x = x := by
  funext i; rw [shade_apply]; split
  · exact (mem_std.mp h i ‹_›).symm
  · rfl

@[simp] lemma carry_shade (φ : R →+* S) (e : n → ℤ) (p : ℤ) (x : n → R) :
    carry φ (shade e p x) = shade e p (carry φ x) := by
  funext i; simp [shade_apply, apply_ite φ]

lemma Caps.shade {d : Dir} {x : Col n R} {a}
    (h : Caps d x a) (e : n → ℤ) (p : ℤ) : Caps d (shade e p x) a := by
  intro i; rw [shade_apply]; split
  · exact Bound.zero
  · exact h i

namespace LaurentComplex
variable [DecidableEq n] [Fintype n] {d : ℕ} (U : LaurentComplex R d n)

def face : Col n R ≃ₗ[LP R] Col n R :=
  (GeneralLinearGroup.toLin U.s).toLinearEquiv

lemma face_eq (x) : U.face x = U.s.val *ᵥ x := rfl
lemma face_symm_eq (x) : U.face.symm x = (U.s⁻¹).val *ᵥ x := rfl

@[simp] lemma carry_face (φ : R →+* S) (x) :
    carry (lmap φ) (U.face x) = (U.map φ).face (carry (lmap φ) x) :=
  carry_mulVec (lmap φ) _ x

@[simp] lemma carry_face_symm (φ : R →+* S) (x) :
    carry (lmap φ) (U.face.symm x) = (U.map φ).face.symm (carry (lmap φ) x) :=
  carry_mulVec (lmap φ) _ x

def tail : Col n R ≃ₗ[LP R] Col n R :=
  (GeneralLinearGroup.toLin U.t).toLinearEquiv

lemma tail_eq (x) : U.tail x = U.t.val *ᵥ x := rfl
lemma tail_symm_eq (x) : U.tail.symm x = (U.t⁻¹).val *ᵥ x := rfl

@[simp] lemma carry_tail (φ : R →+* S) (x) :
    carry (lmap φ) (U.tail x) = (U.map φ).tail (carry (lmap φ) x) :=
  carry_mulVec (lmap φ) _ x

@[simp] lemma carry_tail_symm (φ : R →+* S) (x) :
    carry (lmap φ) (U.tail.symm x) = (U.map φ).tail.symm (carry (lmap φ) x) :=
  carry_mulVec (lmap φ) _ x

def step (p : ℤ) : Submodule (LP R) (Col n R) :=
  (std U.grade p).comap U.face.toLinearMap

lemma mem_step {p x} : x ∈ U.step p ↔ U.face x ∈ std U.grade p := Iff.rfl

lemma mem_step' {p x} : x ∈ U.step p ↔ ∀ i, U.grade i < p → U.face x i = 0 := mem_std

lemma face_mem {p x} :
    U.face.symm x ∈ U.step p ↔ x ∈ std U.grade p := by
  rw [mem_step, LinearEquiv.apply_symm_apply]

lemma step_anti : Antitone U.step :=
  fun _ _ h _ hx => U.mem_step'.mpr fun i hi => U.mem_step'.mp hx i (hi.trans_le h)

lemma step_all {p} (h : ∀ i, p ≤ U.grade i) (x) : x ∈ U.step p :=
  U.mem_step'.mpr fun i hi => ((h i).not_gt hi).elim

lemma step_zero {p} (h : ∀ i, U.grade i < p) {x} (hx : x ∈ U.step p) : x = 0 := by
  apply U.face.injective
  rw [map_zero]
  exact funext fun i => U.mem_step'.mp hx i (h i)

structure Patch : Prop where
  face_plus {x} : Plus (U.face x) ↔ Plus x
  tail_wt {x k} : UpTo (U.tail x) k ↔ Wt U.δ x k
  tail_step {x p} : U.tail x ∈ std U.grade p ↔ x ∈ U.step p

namespace Patch
variable {U} (h : U.Patch)
include h

lemma face_symm {x} : Plus (U.face.symm x) ↔ Plus x := by
  rw [← h.face_plus, LinearEquiv.apply_symm_apply]

lemma tail_symm {x k} : Wt U.δ (U.tail.symm x) k ↔ UpTo x k := by
  rw [← h.tail_wt, LinearEquiv.apply_symm_apply]

lemma tail_mem {x p} : U.tail.symm x ∈ U.step p ↔ x ∈ std U.grade p := by
  rw [← h.tail_step, LinearEquiv.apply_symm_apply]

lemma project_plus (p) :
    ∃ P : Col n R →ₗ[LP R] Col n R, (∀ x, P x ∈ U.step p) ∧
      (∀ x ∈ U.step p, P x = x) ∧ (∀ x, Plus x → Plus (P x)) := by
  let P := U.face.symm.toLinearMap.comp ((shade U.grade p).comp U.face.toLinearMap)
  refine ⟨P, fun x => U.face_mem.mpr (shade_mem _ _ _), fun x hx => ?_,
    fun x hx => h.face_symm.mpr ((h.face_plus.mpr hx).shade _ _)⟩
  simp [P, shade_fix (U.mem_step.mp hx)]

lemma project_minus (p k) :
    ∃ P : Col n R →ₗ[LP R] Col n R, (∀ x, P x ∈ U.step p) ∧
      (∀ x ∈ U.step p, P x = x) ∧ (∀ x, Wt U.δ x k → Wt U.δ (P x) k) := by
  let P := U.tail.symm.toLinearMap.comp ((shade U.grade p).comp U.tail.toLinearMap)
  refine ⟨P, fun x => h.tail_mem.mpr (shade_mem _ _ _), fun x hx => ?_,
    fun x hx => h.tail_symm.mpr ((h.tail_wt.mpr hx).shade _ _)⟩
  simp [P, shade_fix (h.tail_step.mpr hx)]
