module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.Growth
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Rank equals degree

Compare the filtration to the standard blocks in any basis. Since
individual coordinates have bounded growth, we get a sandwich up to
constant shifts, hence the leading coefficients of the dimension formulas
must agree.
-/

noncomputable section
public section

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k I : Type*} [Field k]

section Block

variable {M : Type*} [AddCommGroup M] [Module k M] (e : M ≃ₗ[k] I → k[X])

/-- All coordinates in a degree interval starting at zero. -/
def block (d : ℕ) : Submodule k M :=
  (Submodule.pi Set.univ fun _ ↦ degreeLT k (d + 1)).comap e.toLinearMap

lemma mem_block {d} {x : M} :
    x ∈ block e d ↔ ∀ i, (e x i).natDegree ≤ d := by
  simp [block, Submodule.mem_pi, degreeLT_succ_eq_degreeLE,
    mem_degreeLE, natDegree_le_iff_degree_le]

private def blockEquiv (d : ℕ) :
    block e d ≃ₗ[k] (I → Fin (d + 1) → k) := by
  let S := degreeLT k (d + 1)
  let f : (Submodule.pi Set.univ fun _ : I ↦ S) ≃ₗ[k] (I → S) := {
    toEquiv := Equiv.Set.univPi (fun _ ↦ (S : Set k[X]))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact ((e.ofSubmodule' _).trans f).trans (.piCongrRight fun _ ↦ degreeLTEquiv ..)

instance [_root_.Finite I] (d : ℕ) : Module.Finite k (block e d) :=
  Module.Finite.equiv (blockEquiv e d).symm

lemma finrank_block [Fintype I] (d : ℕ) :
    finrank k (block e d) = Fintype.card I * (d + 1) := by
  rw [(blockEquiv e d).finrank_eq, finrank_pi_fintype]
  simp

end Block

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

lemma DegreeFiltration.bounded (h : DegreeFiltration V N g) [_root_.Finite I] (b : Basis I k[X] A) :
    ∀ᶠ s in atTop, (∀ i, b i ∈ V s) ∧ (∀ i, Growth V (b.coord i) s) :=
  (eventually_all.mpr fun _ ↦ h.eventually_mem _).and
    (eventually_all.mpr fun _ ↦ h.growth _)

private lemma slope {a b : ℕ} (c : ℕ) (h : ∀ᶠ d in atTop, a * d ≤ b * d + c) :
    a ≤ b := by
  obtain ⟨d, hd, hc⟩ := (h.and (eventually_gt_atTop c)).exists
  by_contra! hba
  have := Nat.mul_le_mul_right d (show b + 1 ≤ a by omega)
  rw [Nat.succ_mul] at this
  omega

lemma DegreeFiltration.card_basis (h : DegreeFiltration V N g) [Fintype I] (b : Basis I k[X] A) :
    Fintype.card I = N := by
  let e := b.equivFun.restrictScalars k
  obtain ⟨s, hb, hc⟩ := (h.bounded b).exists
  have low (d) : block e d ≤ V (d + s) := by
    intro x hx
    rw [← b.sum_equivFun x]
    exact Submodule.sum_mem _ fun i _ ↦ h.of_smul ((mem_block e).mp hx i) (hb i)
  have high (d) : V d ≤ block e (d + s) := by
    intro x hx
    refine (mem_block e).mpr fun i ↦ ?_
    unfold e
    rw [LinearEquiv.restrictScalars_apply, Basis.equivFun_apply]
    exact hc i d x hx
  apply le_antisymm
  · apply slope (N * s + 1)
    filter_upwards [eventually_forall_ge_atTop.mpr h.hilbert] with d hd
    specialize hd (d + s) (Nat.le_add_right ..)
    have := h.finite (d + s)
    have hle := Submodule.finrank_mono (low d)
    rw [finrank_block, Nat.mul_succ] at hle
    rw [Nat.mul_add] at hd
    omega
  · apply slope (Fintype.card I * (s + 1) + g)
    filter_upwards [h.hilbert] with d hd
    have hle := Submodule.finrank_mono (high d)
    rw [finrank_block, Nat.add_assoc, Nat.mul_add] at hle
    omega

end OAI.NumberTheory.ABC.Curve.Hurwitz
