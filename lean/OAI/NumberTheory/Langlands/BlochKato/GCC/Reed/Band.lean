module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Ring.Int

/-! An elementary permutation-lattice normalization.

Labels index the simple roots. Split the surjection from weights onto
integral labels by lifting each unit vector. To make the lifts equivariant,
use that the kernel (lines) already has a permutation basis. Normalize lifts
via the Weyl sum: translate it into a fundamental box in line coordinates.
By uniqueness this respects symmetries.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open scoped Classical

structure Band (X A D : Type) [AddCommGroup X] where
  label : X →ₗ[ℤ] (A → ℤ)
  tone : X →ₗ[ℤ] (D → ℤ)
  line : (D → ℤ) →ₗ[ℤ] X
  n : ℤ
  nz : n ≠ 0
  lift (a : A) : ∃ x, ∀ b, label x b = if b = a then 1 else 0
  label_zero (x : X) : label x = 0 ↔ ∃ v, line v = x
  tone_line (v : D → ℤ) (d) : tone (line v) d = n * v d

namespace Band

variable {X A D : Type} [AddCommGroup X] (B : Band X A D)

lemma label_line (v) : B.label (B.line v) = 0 := (B.label_zero _).mpr ⟨_,rfl⟩

lemma eq_of (x y : X) (h : B.label x = B.label y) (t : B.tone x = B.tone y) : x = y := by
  obtain ⟨v, e⟩ := (B.label_zero (x-y)).mp (by rw [map_sub, h, sub_self])
  have hv : B.tone (B.line v) = 0 := by rw [e, map_sub, t, sub_self]
  have : v = 0 := by
    ext d
    have z := B.tone_line v d
    rw [hv] at z
    exact (mul_eq_zero.mp z.symm).resolve_left B.nz
  exact sub_eq_zero.mp (by rw [← e, this, map_zero])

structure Standard (a : A) (x : X) : Prop where
  label (b) : B.label x b = if b = a then 1 else 0
  tone (d) : B.tone x d % B.n = B.tone x d

lemma unique {a : A} {x y} (hx : B.Standard a x) (hy : B.Standard a y) : x = y := by
  have h : B.label x = B.label y := funext fun b => by rw [hx.label, hy.label]
  obtain ⟨v,e⟩ := (B.label_zero (x-y)).mp (by rw [map_sub, h, sub_self])
  apply B.eq_of x y h
  ext d
  rw [← hx.tone, ← hy.tone]
  conv_lhs => rw [← sub_add_cancel x y, ← e, map_add, Pi.add_apply, B.tone_line, add_comm]
  rw [Int.add_mul_emod_self_left]

lemma exists_standard (a : A) : ∃ x, B.Standard a x := by
  obtain ⟨x,h⟩ := B.lift a
  refine ⟨x - B.line (fun d => B.tone x d / B.n), ⟨?_, ?_⟩⟩
  · rwa [map_sub, label_line, sub_zero]
  · intro d
    rw [map_sub, Pi.sub_apply, B.tone_line, ← Int.emod_def, Int.emod_emod]

def fundamental (a : A) := (B.exists_standard a).choose

lemma std (a) : B.Standard a (B.fundamental a) := (B.exists_standard a).choose_spec

variable [Fintype A]

def join : (A ⊕ D → ℤ) →ₗ[ℤ] X := AddMonoidHom.toIntLinearMap <|
  AddMonoidHom.mk' (fun v =>
    (∑ a, v (.inl a) • B.fundamental a) + B.line (fun d => v (.inr d))) fun v w => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      conv_rhs => rw [add_add_add_comm, ← map_add]
      rfl

lemma join_def (v) : B.join v =
    (∑ a, v (.inl a) • B.fundamental a) + B.line (fun d => v (.inr d)) := rfl

lemma label_sum (u : A → ℤ) (a : A) :
    B.label (∑ b, u b • B.fundamental b) a = u a := by
  rw [map_sum, Finset.sum_apply]
  simp [fun b => (B.std b).label]

lemma label_join (v) (a : A) : B.label (B.join v) a = v (.inl a) := by
  rw [join_def, map_add, label_line, add_zero]
  exact B.label_sum (fun a => v (.inl a)) _

lemma tone_join (v) (d : D) : B.tone (B.join v) d =
    (∑ a, v (.inl a) * B.tone (B.fundamental a) d) + B.n * v (.inr d) := by
  rw [join_def, map_add, Pi.add_apply, B.tone_line, map_sum, Finset.sum_apply]
  simp

lemma join_bijective : Function.Bijective B.join := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h (a) : v (.inl a) = 0 := by rw [← B.label_join v, hv, map_zero]; rfl
    funext i
    cases i with
    | inl a => exact h a
    | inr d =>
      have t := B.tone_join v d
      rw [hv, map_zero] at t
      simpa [h, B.nz] using t.symm
  · intro x
    obtain ⟨v,e⟩ := (B.label_zero (x - ∑ a, B.label x a • B.fundamental a)).mp
      (by rw [map_sub, sub_eq_zero]; ext a; rw [label_sum])
    exact ⟨Sum.elim (B.label x) v, (eq_sub_iff_add_eq'.mp e)⟩

def coords := (LinearEquiv.ofBijective B.join B.join_bijective).symm

lemma join_coords (x) : B.join (B.coords x) = x := B.coords.symm_apply_apply x

lemma coords_inl (x) (a) : B.coords x (.inl a) = B.label x a := by
  rw [← B.label_join (B.coords x), join_coords]

lemma equivariant (σ : Equiv.Perm A) (τ : Equiv.Perm D) (f : X → X)
    (hl : ∀ x a, B.label (f x) (σ a) = B.label x a)
    (ht : ∀ x d, B.tone (f x) (τ d) = B.tone x d) (x) (i) :
    B.coords (f x) (Equiv.sumCongr σ τ i) = B.coords x i := by
  have hf (a) : B.fundamental (σ a) = f (B.fundamental a) := by
    refine B.unique (B.std _) ⟨?_, ?_⟩
    · intro b
      obtain ⟨b,rfl⟩ := σ.surjective b
      rw [hl, (B.std a).label, σ.injective.eq_iff]
    · intro d
      obtain ⟨d,rfl⟩ := τ.surjective d
      rw [ht]
      exact (B.std a).tone d
  have hl' (a) : B.coords (f x) (.inl (σ a)) = B.coords x (.inl a) := by
    rw [coords_inl, coords_inl, hl]
  cases i with
  | inl a => exact hl' a
  | inr d =>
    change B.coords (f x) (.inr (τ d)) = _
    apply mul_left_cancel₀ B.nz
    have e := B.tone_join (B.coords (f x)) (τ d)
    have e' := B.tone_join (B.coords x) d
    rw [join_coords] at e'
    rw [join_coords, ht, e', ← Equiv.sum_comp σ (fun a =>
      B.coords (f x) (.inl a) * B.tone (B.fundamental a) (τ d))] at e
    simp_rw [hl', hf, ht] at e
    exact add_left_cancel e.symm

end Band
end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
