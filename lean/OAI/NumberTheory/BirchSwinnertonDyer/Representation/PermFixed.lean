module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.RepresentationTheory.Invariants

/-!
# Frobenius reciprocity on a permutation representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.Representation

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Representation

open scoped RepNotation
variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
variable (H : Subgroup G) (ρ : Representation R G V)

open MonoidAlgebra

/-- Evaluation on the trivial coset. -/
def permFixedMap :
    (perm R H →ᵣ ρ) →ₗ[R] (ρ.pull H.subtype).invariants where
  toFun f := ⟨f (single (↑(1:G)) 1), by
    intro g
    change ρ g (f _) = _
    rw [← f.comm, ofMulAction_single]
    have : (g:G) • (↑(1:G) : G ⧸ H) = ↑(1:G) := by
      change ↑((g:G)*1) = (↑(1:G) : G ⧸ H)
      simp [QuotientGroup.eq]
    rw [this]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem perm_single_eq (f : perm R H →ᵣ ρ) (g : G) (r : R) :
    f (single ↑g r) = r • ρ g (permFixedMap H ρ f) := by
  change _ = r • ρ g (f _)
  rw [← f.comm, ofMulAction_single, ← map_smul]
  simp

theorem bijective_permFixedMap : Function.Bijective (permFixedMap H ρ) := by
  constructor
  · intro f g he
    apply DFunLike.ext
    intro x
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single s r =>
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
      rw [perm_single_eq, perm_single_eq, he]
  · rintro ⟨v, hv⟩
    let e : G ⧸ H → V := Quotient.lift (fun s => ρ s v) (fun s t h => by
      have : ρ (s⁻¹ * t) v = v := hv ⟨_, QuotientGroup.leftRel_apply.mp h⟩
      calc ρ s v = ρ s (ρ (s⁻¹ * t) v) := by rw [this]
           _ = ρ t v := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])
    let f := Finsupp.linearCombination R e ∘ₗ (coeffLinearEquiv R).toLinearMap
    have hf (g : G) (r : R) : f (single ↑g r) = r • ρ g v := by
      change _ = r • e ↑g
      simp [f]
    refine ⟨.ofLinearMap f ?_, Subtype.ext ?_⟩
    · intro g x
      induction x using induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single s r =>
        obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
        rw [perm, ofMulAction_single, hf, map_smul]
        simpa using hf (g*s) r
    · change f _ = v
      rw [hf, one_smul]
      simp

/-- Frobenius reciprocity on a permutation representation. -/
def permFixed :
    (perm R H →ᵣ ρ) ≃ₗ[R] (ρ.pull H.subtype).invariants :=
  LinearEquiv.ofBijective _ (bijective_permFixedMap H ρ)

end OAI.NumberTheory.BirchSwinnertonDyer.Representation
