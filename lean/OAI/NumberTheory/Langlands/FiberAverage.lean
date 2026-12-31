module

public import OAI.NumberTheory.Langlands.Slope
public import OAI.NumberTheory.Langlands.PComparison
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Averaging over fibers of embeddings
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped BigOperators

section Averaging

variable {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)} [Fintype G]

private lemma expect_move (h : ∀ x y : X, ∃ g : G, g.val x = y) (f : X → ℝ) (x : X) :
    𝔼 g : G, f (g.val x) = 𝔼 y, f y := by
  have inst : Nonempty X := ⟨x⟩
  calc
    _ = 𝔼 y : X, 𝔼 g : G, f (g.val x) := (Fintype.expect_const _).symm
    _ = 𝔼 y, 𝔼 g : G, f (g.val y) := by
      refine Finset.expect_congr rfl fun y _ ↦ ?_
      obtain ⟨k, rfl⟩ := h x y
      exact (Fintype.expect_equiv (Equiv.mulRight k) _ _ fun _ ↦ rfl).symm
    _ = 𝔼 g : G, 𝔼 y, f (g.val y) := Finset.expect_comm ..
    _ = 𝔼 _ : G, 𝔼 y, f y :=
      Finset.expect_congr rfl fun g _ ↦ Fintype.expect_equiv g.val _ _ fun _ ↦ rfl
    _ = _ := Fintype.expect_const _

end Averaging

variable {F : Type} [Field F] [NumberField F]
variable {A : Type} [Field A]

private def actEmb : (A ≃+* A) →* Equiv.Perm (F →+* A) where
  toFun g := {
    toFun := fun σ ↦ g.toRingHom.comp σ
    invFun := fun σ ↦ g.symm.toRingHom.comp σ
    left_inv := fun _ ↦ RingHom.ext fun _ ↦ g.symm_apply_apply _
    right_inv := fun _ ↦ RingHom.ext fun _ ↦ g.apply_symm_apply _ }
  map_one' := rfl
  map_mul' _ _ := rfl

variable [CharZero A] {K : Type} [NormedField K]

lemma expect_labelFiber_comp (v : FinPlace F) (P : A →+* K) (g : A ≃+* A) (f : (F →+* A) → ℝ) :
    𝔼 τ ∈ v.labelFiber (P.comp g.symm.toRingHom), f τ =
      𝔼 τ ∈ v.labelFiber P, f (g.toRingHom.comp τ) := by
  symm
  refine Finset.expect_equiv (actEmb g) (fun τ ↦ ?_) (fun τ _ ↦ rfl)
  rw [v.mem_labelFiber, v.mem_labelFiber]
  change _ ↔ ∀ x, ‖P (g.symm (g (τ x)))‖ = _
  simp only [g.symm_apply_apply]

variable {p : ℕ} [Fact p.Prime]

private lemma actEmb_transitive (x y : F →+* QpBar p) :
    ∃ g : (actEmb (A := QpBar p) (F := F)).range, g.val x = y := by
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  obtain ⟨g, hg⟩ := exists_padic_comparison x y
  exact ⟨⟨_, g, rfl⟩, RingHom.ext hg⟩

/-- If all fiber averages are bounded above by `C`, so is the total average,
with equality forcing equality at a given nonempty fiber.

Indeed, the total average can be taken by averaging over the fiber and its
translates by coefficient automorphisms. -/
lemma expect_le_of_fiber (v : FinPlace F) (P : QpBar p →+* K)
    (hne : (v.labelFiber P).Nonempty) (f : (F →+* QpBar p) → ℝ) (C : ℝ)
    (hf : ∀ Q : QpBar p →+* K, 𝔼 τ ∈ v.labelFiber Q, f τ ≤ C) :
    (𝔼 τ, f τ ≤ C) ∧ ((𝔼 τ, f τ) = C → (𝔼 τ ∈ v.labelFiber P, f τ) = C) := by
  classical
  let G := (actEmb (A := QpBar p) (F := F)).range
  let b (g : G) := 𝔼 τ ∈ v.labelFiber P, f (g.val τ)
  have hb (g : G) : b g ≤ C := by
    obtain ⟨_, g, rfl⟩ := g
    exact (expect_labelFiber_comp v P g f).symm.trans_le (hf _)
  have hm : 𝔼 g, b g = 𝔼 τ, f τ := by
    unfold b
    rw [Finset.expect_comm]
    simp_rw [expect_move (G := G) actEmb_transitive, Finset.expect_const hne]
  rw [← hm, ← Fintype.expect_const (ι := G) C]
  constructor
  · exact Finset.expect_le_expect (fun g _ ↦ hb g)
  · intro h
    rw [Fintype.expect_const]
    by_contra hn
    exact h.not_lt (Finset.expect_lt_expect (fun g _ ↦ hb g)
      ⟨1, Finset.mem_univ _, (hb 1).lt_of_ne hn⟩)

end OAI.NumberTheory.Langlands
