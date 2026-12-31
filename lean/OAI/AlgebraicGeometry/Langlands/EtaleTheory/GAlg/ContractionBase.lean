module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BaseChange
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic

/-! # Extending a diagonal over a larger field -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
open scoped TensorProduct
open Function

variable {K : Type} [Field K] (S : Type) [Field S] [Algebra K S]

variable {A B C : GAlg K} {n i j : ℕ}

lemma baseChange_injective {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : M →ₗ[K] N} (hf : Injective f) :
    Injective (f.baseChange S) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) f hf

lemma Hom.baseChange_injective {f : A.Hom B} (hf : Injective (f n)) :
    Injective (f.baseChange S n) :=
  GAlg.baseChange_injective S hf

lemma inc_injective : Injective (A.inc S (i := n)) :=
  Module.Flat.tensorProduct_mk_injective K (A n) S

lemma Connected.one_ne_zero (h : A.Connected) : A.one ≠ 0 :=
  fun e => (_root_.one_ne_zero : (1 : K) ≠ 0) (h.1 (by simp [e]))

lemma Connected.baseChange (h : A.Connected) : (A.baseChange S).Connected := by
  constructor
  · apply smul_left_injective
    rw [← inc_one, Ne, ← map_zero (A.inc S), (inc_injective S).eq_iff]
    exact h.one_ne_zero
  intro x
  induction x using baseChange_induction with
  | inc y =>
    obtain ⟨c, rfl⟩ := h.2 y
    rw [inc_smul, inc_one]
    exact ⟨_, rfl⟩
  | add _ _ hx hy =>
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    exact ⟨_, add_smul ..⟩
  | smul _ _ hx =>
    obtain ⟨_, rfl⟩ := hx
    exact ⟨_, mul_smul ..⟩

lemma bijective_tmul {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (g : S ⊗[K] M →ₗ[S] S ⊗[K] N)
    (f : M →ₗ[K] N) (hf : Bijective f)
    (h : ∀ x, g (1 ⊗ₜ x) = 1 ⊗ₜ f x) : Bijective g := by
  let e := LinearEquiv.baseChange K S M N (LinearEquiv.ofBijective f hf)
  suffices g = e.toLinearMap by rw [this]; exact e.bijective
  apply LinearMap.ext
  intro x
  induction x with
  | add _ _ a b => rw [map_add, map_add, a, b]
  | tmul c x =>
    rw [show c ⊗ₜ[K] x = c • (1 ⊗ₜ x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp [h, e]

open GMod

private abbrev ProdSpace (A B : GAlg K) (n : ℕ) :=
  (s : Split n) → A s.i ⊗[K] B s.j

private def distribute :
    S ⊗[K] ProdSpace A B n ≃ₗ[S] ProdSpace (A.baseChange S) (B.baseChange S) n :=
  TensorProduct.piRight K S S (fun s : Split n => A s.i ⊗[K] B s.j) ≪≫ₗ
    LinearEquiv.piCongrRight (fun s =>
      TensorProduct.AlgebraTensorModule.distribBaseChange K S (A s.i) (B s.j))

set_option backward.isDefEq.respectTransparency.types false in
private lemma distribute_tmul (e : i+j=n) (x : A i) (y : B j) :
    distribute S (1 ⊗ₜ tmul _ _ e x y) = tmul _ _ e (A.inc S x) (B.inc S y) := by
  change distribute S (1 ⊗ₜ (Pi.single (⟨i, j, e⟩ : Split n) (x ⊗ₜ y) : ProdSpace A B n)) =
    Pi.single (⟨i, j, e⟩ : Split n) (A.inc S x ⊗ₜ B.inc S y)
  funext s
  by_cases hs : s = ⟨i, j, e⟩
  · subst s
    simp [distribute]
    have h : TensorProduct.AlgebraTensorModule.distribBaseChange K S (A i) (B j)
          (1 ⊗ₜ (x ⊗ₜ y)) = (1 ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y) := by
      apply (TensorProduct.AlgebraTensorModule.distribBaseChange K S (A i) (B j)).symm.injective
      simp
    exact h
  · simp [distribute, hs]

variable {l : A.Hom C} {r : B.Hom C}

lemma baseChange_cross (e : i+j=n) (x : A i) (y : B j) :
    cross (l.baseChange S) (r.baseChange S) e (A.inc S x) (B.inc S y) =
      C.inc S (cross l r e x y) := by simp [cross_apply]

lemma kunneth_baseChange (h : Kunneth (cross l r)) :
    Kunneth (cross (l.baseChange S) (r.baseChange S)) := by
  intro n
  refine (Bijective.of_comp_iff _ (distribute S).bijective).mp ?_
  refine bijective_tmul S (LinearMap.comp ?_ (distribute S).toLinearMap) _ (h n) ?_
  intro t
  change lift (cross (l.baseChange S) (r.baseChange S) (k := n)) (distribute S (1 ⊗ₜ t)) =
    C.inc S (lift (cross l r (k := n)) t)
  induction t using tensor_induction with
  | zero => simp
  | add _ _ a b =>
    rw [TensorProduct.tmul_add, map_add, map_add, a, b, map_add, map_add]
  | tmul e x y =>
    rw [distribute_tmul, lift_tmul, lift_tmul, baseChange_cross]

namespace IsDiagonal

variable {r : A.Hom C} {p : C.Hom A} {z : C n} (h : IsDiagonal l r p z)

include h in
lemma baseChange :
    IsDiagonal (l.baseChange S) (r.baseChange S) (p.baseChange S) (C.inc S z) where
  connected := h.connected.baseChange S
  kunneth := kunneth_baseChange S h.kunneth
  central v := by
    induction v using baseChange_induction with
    | add _ _ a b => simpa using congrArg₂ (·+·) a b
    | smul _ _ a => simp [a]
    | inc x => simpa using congrArg (C.inc S) (h.central x)
  pl hi v := by
    induction v using baseChange_induction with
    | add _ _ a b => simp [a, b]
    | smul _ _ a => simp [a]
    | inc x => simp [h.pl hi]
  pr v := by
    induction v using baseChange_induction with
    | add _ _ a b => simp [a, b]
    | smul _ _ a => simp [a]
    | inc x => simp [h.pr]
  nonzero := by
    rw [Hom.baseChange_inc, Ne, ← map_zero (A.inc S), (inc_injective S).eq_iff]
    exact h.nonzero

lemma baseChange_orientation (x : A n) :
    (h.baseChange S).orientation (A.inc S x) = algebraMap K S (h.orientation x) := by
  obtain ⟨t, rfl⟩ := h.point_basis.2 x
  rw [inc_smul, ← p.baseChange_inc S]
  simp [orientation_pt, -Hom.baseChange_inc]

end IsDiagonal

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
