module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.ProjectedFlag

/-!
# Flag from the visibility theorem
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

open FlagInterpolation Op

variable {F W Y : Type} [Field F] [CharZero F]

abbrev exponent (q : JetAction F (Y → F)) (y : Y → F)
    {A : Type} [AddCommGroup A] [Module F A] (σ : Dir F →ₗ[F] A) :=
  Module.finrank F ((JetAction.write q y).ker.map σ)

def compatible {J T : Type} (e : Layout T J W Y)
    (p : JetAction F (W → F)) (q : JetAction F (Y → F)) (D : Dir F)
    (δ : Module.End ℚ (T → F)) : Prop :=
  ∀ x, leaf e (δ x) = Op.deriv p q D (leaf e x)

theorem burning [FiniteDimensional F (Dir F)]
    (p : JetAction F (W → F)) (q : JetAction F (Y → F))
    (z : W → F) (y : Y → F)
    {A : Type} [AddCommGroup A] [Module F A] (σ : Dir F →ₗ[F] A)
    (hz : ∀ D, σ D = 0 → p.X D z = 0)
    (n : ℕ) :
    ∃ h, ∀ {J T : Type} [Fintype J], h ≤ Fintype.card J →
      ∀ (e : Layout T J W Y) (L : ℕ),
        ∃ S : ModuleFlag F T, Fits (L+n) S ∧ S L = ⊤ ∧
          Lit e L n ((n+1) ^ exponent q y σ) S z y ∧
          ∀ D δ, compatible e p q D δ → S.Griff δ := by
  obtain ⟨h,f⟩ := visible p q z y σ hz n
  refine ⟨h,fun {J T} _ a e L => ?_⟩
  obtain ⟨g,m,d,⟨b,c⟩,U,-,u,v⟩ := f J a
  let S : ModuleFlag F T := fun i =>
    if i ≤ L then ⊤
    else if i ≤ L + n then (g (L+n-i).toNat).comap (leaf e)
    else ⊥
  refine ⟨S,⟨?_,?_,?_⟩,by simp [S], ⟨⟨b,?_⟩,U,u,?_⟩,?_⟩
  · intro i j ij
    unfold S
    split_ifs <;> try exact le_top
    all_goals try exact bot_le
    all_goals try omega
    exact Submodule.comap_mono (m (by omega))
  · exact ite_eq_left (by omega)
  · exact (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
  · unfold S
    split
    · trivial
    rw [ite_eq_left le_rfl, sub_self, Submodule.mem_comap,leaf_powerTerm]
    exact c
  · intro a w x
    apply v a w
    have le : S (L+1) ≤ (g n).comap (leaf e) := by
      unfold S
      rw [ite_eq_right (by omega)]
      split
      · exact Submodule.comap_mono (m (by omega))
      · exact bot_le
    rw [← leaf_powerTerm]
    exact le x
  · intro D δ ok i x hx
    by_cases a : i-1 ≤ L
    · simp [S,a]
    unfold S at hx
    rw [ite_eq_right (by omega)] at hx
    split at hx
    · unfold S
      rw [ite_eq_right a,ite_eq_left (by omega),Submodule.mem_comap,ok]
      rw [show (L+n-(i-1)).toNat = (L+n-i).toNat + 1 by omega]
      exact d _ D _ hx
    · rw [show x = 0 from hx,map_zero]
      exact Submodule.zero_mem _

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
