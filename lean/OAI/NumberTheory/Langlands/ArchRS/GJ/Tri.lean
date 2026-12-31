module

public import OAI.NumberTheory.Langlands.LocalChar.Gamma
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.ArchRS.GJ.Basic
public import OAI.NumberTheory.Langlands.UnipMeasure

/-!
# Triangular integrals for evaluating GJ integrals on principal series

Integrate diagonal entries against Mellin characters times the multiplicative Haar
measure, and off-diagonal entries (above or below) against self-dual additive
measure. For use in the Iwasawa decomposition, this is parametrized by diagonal
times unipotent; thus we include a Jacobian.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Choice of upper or lower. -/
inductive Side | lo | up
open Side

/-- Off-diagonal index set. -/
abbrev Pairs (n : ℕ) := (Blocks.ones n).Upper

/-- Row index. -/
def Side.i : Side → Pairs n → Fin n
  | lo, p => p.1.2
  | up, p => p.1.1

/-- Column index. -/
def Side.j : Side → Pairs n → Fin n
  | lo, p => p.1.1
  | up, p => p.1.2

section
variable {M : Type*} [CommMonoid M]

lemma prod_pairs (f : Fin n → Fin n → M) :
    ∏ p : Pairs n, f p.1.1 p.1.2 = ∏ i, ∏ j, if i < j then f i j else 1 := by
  have : ∏ p : Pairs n, f p.1.1 p.1.2 =
      ∏ p : Fin n × Fin n with p.1 < p.2, f p.1 p.2 :=
    by symm; exact Finset.prod_subtype _ (by simp) (fun p : Fin n × Fin n => f p.1 p.2)
  rw [this, Finset.prod_filter, Fintype.prod_prod_type]

lemma prod_split (σ : Side) (f : Fin n → Fin n → M) :
    ∏ i, ∏ j, f i j = (∏ i, f i i) * (∏ p, f (σ.i p) (σ.j p)) * ∏ p, f (σ.j p) (σ.i p) := by
  suffices ∏ i, ∏ j, f i j = (∏ i, f i i) *
      (∏ p : Pairs n, f p.1.1 p.1.2) * ∏ p : Pairs n, f p.1.2 p.1.1 by
    cases σ with
    | up => exact this
    | lo => exact this.trans (mul_right_comm ..)
  have aux := (prod_pairs (fun i j => f j i)).trans Finset.prod_comm
  rw [aux, prod_pairs, show ∏ i, f i i = ∏ i, ∏ j, if i = j then f i j else 1 by simp]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h, h.not_gt, h.ne]
  · simp
  · simp [h, h.not_gt, h.ne']

end

section
variable {R : Type} [CommRing R] (σ : Side) (t : Fin n → Rˣ) (u : unip n R)

/-- Triangular matrix parametrization. -/
def elem : MGL n R :=
  diag t * match σ with
    | lo => transpose u
    | up => u

lemma elem_diag (i : Fin n) : (elem σ t u).val i i = t i := by
  cases σ <;> simp [elem, val_diag, mem_unip.mp u.prop le_rfl]

lemma elem_ij (p : Pairs n) : (elem σ t u).val (σ.i p) (σ.j p) =
    (t (σ.i p) : R) * (Blocks.ones n).unipotentEquiv u p := by
  cases σ <;> simp [elem, val_diag, Side.i, Side.j, Blocks.unipotentEquiv_apply]

lemma elem_ji (p : Pairs n) : (elem σ t u).val (σ.j p) (σ.i p) = 0 := by
  have h := (Blocks.ones n).upper_lt p
  cases σ <;>
    simp [elem, val_diag, Side.i, Side.j, mem_unip.mp u.prop h.le, h.ne']

end

/-- Jacobian from scaling off-diagonal entries. -/
def jac (σ : Side) (t : Fin n → Kˣ) : ℝ :=
  ∏ p : Pairs n, uvol (t (σ.i p))

/-- Weight on the diagonal entries. -/
def dWeight (ξ : Fin n → LocalChar K) (s : ℂ) (t : Fin n → Kˣ) : ℂ :=
  ∏ i, (ξ i (t i) : ℂ) * (LocalChar.normPow K s (t i) : ℂ)
variable [MeasurableSpace K] [BorelSpace K]

variable (n K) in
/-- Haar measure on the diagonal. -/
abbrev dt : Measure (Fin n → Kˣ) := Measure.pi (fun _ => Measure.haar)

variable (n K) in
/-- Haar measure on upper unipotent, from self-dual measure. -/
abbrev du : Measure (unip n K) := unipHaar n (stdCharacter K).haar

variable [IsArch K]

/-- Integrand. -/
def triFn (σ : Side) (ξ : Fin n → LocalChar K) (P : Test n K) (s : ℂ)
    (t : Fin n → Kˣ) (u : unip n K) : ℂ :=
  P (elem σ t u).val * dWeight ξ s t * jac σ t

/-- Existence and value of the triangular integral. -/
structure HasTri (σ : Side) (ξ : Fin n → LocalChar K) (P : Test n K) (s I : ℂ) : Prop where
  inner (t) : Integrable (triFn σ ξ P s t) (du n K)
  outer : Integrable (fun t => ∫ u, triFn σ ξ P s t u ∂du n K) (dt n K)
  eq : (∫ t, ∫ u, triFn σ ξ P s t u ∂du n K ∂dt n K) = I

variable {σ : Side} {ξ : Fin n → LocalChar K} {P Q : Test n K} {s I J : ℂ}

lemma HasTri.zero : HasTri σ ξ 0 s 0 := by
  constructor <;> unfold triFn <;> simp

lemma HasTri.add (hi : HasTri σ ξ P s I) (hj : HasTri σ ξ Q s J) :
    HasTri σ ξ (P+Q) s (I+J) := by
  have h : triFn σ ξ (P+Q) s =
      fun t u => triFn σ ξ P s t u + triFn σ ξ Q s t u := by
    ext; simp [triFn, add_mul]
  constructor <;> rw [h]
  · exact fun t => (hi.inner t).add (hj.inner t)
  · simp_rw [integral_add (hi.inner _) (hj.inner _)]
    exact hi.outer.add hj.outer
  · simp_rw [integral_add (hi.inner _) (hj.inner _)]
    rw [integral_add hi.outer hj.outer, hi.eq, hj.eq]

lemma HasTri.smul (hi : HasTri σ ξ P s I) (c : ℂ) : HasTri σ ξ (c • P) s (c * I) := by
  have h : triFn σ ξ (c • P) s = fun t u => c * triFn σ ξ P s t u := by
    ext; simp [triFn, mul_assoc]
  constructor <;> rw [h]
  · exact fun t => (hi.inner t).const_mul c
  · simp_rw [integral_const_mul]
    exact hi.outer.const_mul c
  · simp_rw [integral_const_mul, hi.eq]

lemma HasTri.sum {ι : Type*} {P : ι → Test n K} {I : ι → ℂ}
    (h : ∀ i, HasTri σ ξ (P i) s (I i)) (t : Finset ι) :
    HasTri σ ξ (∑ i ∈ t, P i) s (∑ i ∈ t, I i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using HasTri.zero
  | insert a _ ha ih => simpa [ha] using (h a).add ih

end OAI.NumberTheory.Langlands.ArchRS.GJ
