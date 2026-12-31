module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Tuning: changing coefficients

Small lemma kit to relate Arch solutions via their coordinates. This
file and the Duet calculations are just linear algebra.

* At each `s` (typically an (axis, prefix level)), a **scalar**
  voice module `V s`.
* With coefficient index `J`, the **chord** at `s` has type
  `J → V s`. Real matrices act (`mix`). `Tuning`: criterion
  for a solution map, that on these coordinates it acts
  by a specified matrix.
* Use this for matching complex structures (endomorphisms
  squaring to -1).
* Also assemble solutions from the modes genuinely by
  changing coefficients, `Ensemble`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Function

variable {R : Type} [Ring R]
  {I J : Type} [Fintype I]

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def mix (M : Matrix J I ℝ) (v : I → V) (j : J) : V := ∑ i, M j i • v i

def mixVec (M : Matrix J I ℝ) : (I → V) →+ (J → V) where
  toFun := mix M
  map_zero' := by ext; simp [mix]
  map_add' := by intro _ _; ext; simp [mix, Finset.sum_add_distrib]

theorem mix_zero (M : Matrix J I ℝ) : mix M (0 : I → V) = 0 :=
  map_zero (mixVec M)

theorem mix_add (M : Matrix J I ℝ) (u v : I → V) :
    mix M (u+v) = mix M u + mix M v :=
  map_add (mixVec M) u v

theorem mix_neg (M : Matrix J I ℝ) (v : I → V) : mix M (-v) = -mix M v :=
  map_neg (mixVec M) v

theorem mix_sum (M : Matrix J I ℝ) {P : Type} [Fintype P] (v : P → I → V) :
    mix M (∑ i, v i) = ∑ i, mix M (v i) :=
  map_sum (mixVec M) v Finset.univ

theorem mix_smul [Module R V] (h : ∀ (a : ℝ) (r : R) (u : V), a • r • u = r • a • u)
    (M : Matrix J I ℝ) (r : R) (u : I → V) :
    mix M (r • u) = r • mix M u := by
  ext; simp [mix, Finset.smul_sum, h]

theorem mix_map {W : Type} [AddCommGroup W] [Module ℝ W]
    [Module R V] [Module R W] (f : V →ₗ[R] W)
    (h : ∀ (r : ℝ) u, f (r • u) = r • f u)
    (M : Matrix J I ℝ) (u : I → V) :
    mix M (f ∘ u) = f ∘ mix M u := by
  ext; simp [mix, h]

theorem zero_mix (u : I → V) : mix (0 : Matrix J I ℝ) u = 0 := by ext; simp [mix]

theorem neg_mix (M : Matrix J I ℝ) (u : I → V) : mix (-M) u = -mix M u := by
  ext; simp [mix]

theorem sum_mix {P : Type} [Fintype P] (M : P → Matrix J I ℝ) (u : I → V) :
    mix (∑ i, M i) u = ∑ i, mix (M i) u := by
  ext; simp only [mix, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  rw [Finset.sum_comm]

theorem mul_mix [Fintype J] {K : Type} (M : Matrix K J ℝ) (N : Matrix J I ℝ) (u : I → V) :
    mix (M * N) u = mix M (mix N u) := by
  ext; simp only [mix, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem one_mix [DecidableEq I] (u : I → V) : mix (1 : Matrix I I ℝ) u = u := by
  ext; simp [mix, Matrix.one_apply]

theorem mix_square [DecidableEq I] {M : Matrix I I ℝ} (h : M * M = -1)
    (u : I → V) : mix M (mix M u) = -u := by rw [← mul_mix, h, neg_mix, one_mix]

end

variable {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {S : Type} {V : S → Type} [∀ s, AddCommGroup (V s)]
    [∀ s, Module ℝ (V s)] [∀ s, Module R (V s)]

/-- Matrix M acts on the chords, carrying X into Y. -/
def Tuning (a : X →ₗ[R] ∀ s, I → V s) (b : Y →ₗ[R] ∀ s, J → V s)
    (M : Matrix J I ℝ) (f : X →ₗ[R] Y) : Prop :=
  ∀ x s, b (f x) s = mix M (a x s)

/-- Action of M exists. -/
def Sounds (a : X →ₗ[R] ∀ s, I → V s) (b : Y →ₗ[R] ∀ s, J → V s) (M : Matrix J I ℝ) : Prop :=
  ∃ f, Tuning a b M f

variable {a : X →ₗ[R] ∀ s, I → V s} {b : Y →ₗ[R] ∀ s, J → V s}
    {M : Matrix J I ℝ}

theorem Tuning.unique (inj : Injective b) {f g : X →ₗ[R] Y}
    (h : Tuning a b M f) (k : Tuning a b M g) : f = g :=
  LinearMap.ext fun x ↦ inj (funext fun s ↦ (h x s).trans (k x s).symm)

theorem sounds (inj : Injective b)
    (sm : ∀ (s : S) (a : ℝ) (r : R) (u : V s), a • r • u = r • a • u)
    (mixes : ∀ x, ∃ y, ∀ s, b y s = mix M (a x s)) :
    Sounds a b M := by
  choose f hf using mixes
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, hf⟩
  · intro x y
    apply inj
    funext s; rw [hf, map_add, map_add, Pi.add_apply, Pi.add_apply, mix_add, hf, hf]
  · intro r x
    change f (r • x) = r • f x
    apply inj
    funext s; rw [hf, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, mix_smul (sm s), hf]

/-- Endomorphism giving scalar i. -/
def Rotation (f : X →ₗ[R] X) : Prop := ∀ x, f (f x) = -x

/-- Respect the complex structures. -/
def Rotates (j : X →ₗ[R] X) (k : Y →ₗ[R] Y) (f : X →ₗ[R] Y) : Prop :=
  ∀ x, f (j x) = k (f x)

theorem Tuning.rotation [DecidableEq I] (inj : Injective a)
    {M : Matrix I I ℝ} (sq : M * M = -1) {j : X →ₗ[R] X} (h : Tuning a a M j) :
    Rotation j := by
  intro x
  apply inj; funext s
  rw [h, h, mix_square sq, map_neg, Pi.neg_apply]

theorem Tuning.rotates [Fintype J] (inj : Injective b)
    {L : Matrix I I ℝ} {N : Matrix J J ℝ} {j : X →ₗ[R] X} {k : Y →ₗ[R] Y}
    (h : Tuning a a L j) (d : Tuning b b N k) {f : X →ₗ[R] Y} (g : Tuning a b M f)
    (e : M * L = N * M) : Rotates j k f := by
  intro x
  apply inj; funext s
  rw [g, h, ← mul_mix, e, mul_mix, d, g]

/-! ## Mode ensemble -/

variable {P : Type} [Fintype P]
  {U : P → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]

/-- Solution isomorphism by changing coefficients. -/
def Ensemble (q : ∀ i, U i →ₗ[R] ∀ s, I → V s) (b : Y →ₗ[R] ∀ s, J → V s)
    (M : P → Matrix J I ℝ) : Prop :=
  ∃ f : (∀ i, U i) ≃ₗ[R] Y, ∀ u s, b (f u) s = ∑ i, mix (M i) (q i (u i) s)

theorem ensemble [DecidableEq P] [Fintype J] [DecidableEq I] [DecidableEq J]
    {q : ∀ i, U i →ₗ[R] ∀ s, I → V s} (inj : Injective b) (inj' : ∀ i, Injective (q i))
    {M : P → Matrix J I ℝ} {N : P → Matrix I J ℝ}
    (read : ∀ i j, N i * M j = if i = j then 1 else 0)
    (fill : ∑ i, M i * N i = 1)
    (h : ∀ i, Sounds (q i) b (M i))
    (k : ∀ i, Sounds b (q i) (N i)) :
    Ensemble q b M := by
  choose u hu using h
  choose p hp using k
  let f : (∀ i, U i) →ₗ[R] Y := ∑ i, u i ∘ₗ LinearMap.proj i
  have hf x s : b (f x) s = ∑ i, mix (M i) (q i (x i) s) := by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Finset.sum_apply,
      show ∀ i v, b (u i v) s = _ from fun i v ↦ hu i v s, LinearMap.proj_apply]
  refine ⟨.ofLinearMap f (.pi p) ?_ ?_, hf⟩
  · refine LinearMap.ext fun v ↦ inj (funext fun s ↦ ?_)
    change b (f (fun i ↦ p i v)) s = b v s
    rw [hf]
    simp_rw [show ∀ i, q i (p i v) s = _ from fun i ↦ hp i v s, ← mul_mix]
    rw [← sum_mix, fill, one_mix]
  · refine LinearMap.ext fun x ↦ funext fun i ↦ inj' i (funext fun s ↦ ?_)
    change q i (p i (f x)) s = q i (x i) s
    rw [hp i, hf, mix_sum]
    simp_rw [← mul_mix, read]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, one_mix]
    · intro j _ ne; rw [ite_eq_right (Ne.symm ne), zero_mix]
    · simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
