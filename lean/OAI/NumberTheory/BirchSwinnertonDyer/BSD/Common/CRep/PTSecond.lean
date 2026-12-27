module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTBoundsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LocalOne

/-!
# Perfectness of the degree two pairing

Euler counting. Let aᵢ, bᵢ be the global log sizes in degrees i
for M and M* respectively, uᵢ, vᵢ the corresponding log sizes of
the local products, sᵢ, tᵢ the logs of kernel sizes of localization.

* Global Euler and degree three duality yield
  hc² = u₀ + b₀ − a₀ + s₁.
* The localization sequence directly gives
  hc² = u₁ − a₁ + s₁ + s₂.
* Comparing and using local Euler u₁ = u₀ + v₀ yields
  a₁ = v₀ + a₀ − b₀ + s₂.
* Since t₁ ≤ s₂ by duality bounds, it follows hc²(M*) ≤ a₁.
* Applying to M* gives hc² ≤ b₁; this is sharp by duality bounds.

Below we work with natural numbers directly.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Function PTBoundsImpl

/-! ## The global count -/

private lemma pair {R : Type} [CommRing R] {A B C : ModuleCat R}
    {f : A ⟶ B} {g : B ⟶ C} (h : ExactPair f g) :
    Nat.card A = Nat.card g.hom.ker * Nat.card f.hom.ker := by
  rw [h.ex.linearMap_ker_eq, ← Nat.card_congr f.hom.quotKerEquivRange.toEquiv]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.hom.ker.toAddSubgroup

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (M : CRep ℤ (GalS K S)) (r : Ref K)

private lemma card_sequence (i : ℤ) :
    Nat.card (M.Hc r (i+1)) * Nat.card (M.H i) =
      Nat.card (M.localH r i) * Nat.card (M.locH r i).hom.ker *
        Nat.card (M.locH r (i+1)).hom.ker := by
  rw [pair (M.loc_exact₂ r (i+1)), pair (M.loc_exact₃ r i), pair (M.loc_exact₁ r i)]
  ac_rfl

variable [Finite M] [DiscreteTopology M]
    {n : ℕ} (hn : SupportedOn S n) (k : KilledBy n M)
include k

private lemma compact_two :
    Nat.card (M.Hc r 2) * Nat.card (M.H 0) =
      Nat.card (M.localH r 0) * Nat.card ((M.cartier (muS K n hn)).H 0) *
        Nat.card (M.locH r 1).hom.ker := by
  have h := card_sequence M r 0
  rw [(LinearMap.ker_eq_bot (f := (M.locH r 0).hom)).mpr (M.injective_locH_zero r)] at h
  simp only [Nat.card_unique,mul_one,zero_add] at h
  rw [← M.euler_compact r (k.admissible hn),global_three M r hn k,mul_right_comm,h,mul_right_comm]
  rfl

private lemma global_one :
    Nat.card (M.H 1) * Nat.card ((M.cartier (muS K n hn)).H 0) =
      Nat.card ((M.cartier (muS K n hn)).localH r 0) * Nat.card (M.H 0) *
        Nat.card (M.locH r 2).hom.ker := by
  have h := card_sequence M r 1
  rw [card_localH_one M r hn k,show (1:ℤ)+1=2 from rfl] at h
  have := M.finite_localH r 0
  have := M.finite_H_global (k.admissible hn) 1
  suffices ∀ {a₀ b₀ a₁ u v s t c : ℕ}, 0 < u → 0 < s →
      c * a₁ = u*v*s*t → c * a₀ = u*b₀*s → a₁*b₀ = v*a₀*t from
    this Nat.card_pos Nat.card_pos h (compact_two M r hn k)
  intro a₀ b₀ a₁ u v s t c hu hs h₁ h₀
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hs)
  calc
    u*s*(a₁*b₀) = u*b₀*s*a₁ := by ac_rfl
    _ = u*v*s*t*a₀ := by rw [← h₀,mul_right_comm,h₁]
    _ = _ := by ac_rfl

private lemma dual_le :
    Nat.card ((M.cartier (muS K n hn)).Hc r 2) ≤ Nat.card (M.H 1) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let Y := muS K n hn
  have hy : CyclicOf n Y := ⟨hn.ne_zero, inferInstance, muS.card ..⟩
  have e := (HFunctor ℤ _ 0).mapIso (M.cartierEvalIso Y hy k)
  have hc : Nat.card (M.H 0) = Nat.card (((M.cartier Y).cartier Y).H 0) :=
    Nat.card_congr e.toLinearEquiv.toEquiv
  have := (M.cartier Y).finite_H_global ((M.killed_cartier Y k).admissible hn) 0
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := (M.cartier Y).H 0))
  rw [global_one M r hn k, compact_two _ r hn (M.killed_cartier Y k),hc]
  exact Nat.mul_le_mul_left _ (ker_two M r hn k)

/-- Cardinality equality in duality. -/
lemma card_Hc_two :
    Nat.card (M.Hc r 2) = Nat.card ((M.cartier (muS K n hn)).H 1) := by
  refine le_antisymm ?_ (global_two M r hn k)
  have : NeZero n := ⟨hn.ne_zero⟩
  let Y := muS K n hn
  have hy : CyclicOf n Y := ⟨hn.ne_zero, inferInstance, muS.card ..⟩
  have e := (HcFunctor ℤ S r 2).mapIso (M.cartierEvalIso Y hy k)
  exact le_trans (Nat.card_congr e.toLinearEquiv.toEquiv).le
    (dual_le _ r hn (M.killed_cartier Y k))

namespace SecondDuality
open CocycleExt

theorem bijective_test : Bijective (test M r hn) := by
  have := M.finite_Hc r (k.admissible hn) 2
  rw [Nat.bijective_iff_injective_and_card,QModZ.card_dual,card_Hc_two M r hn k]
  exact ⟨injective_test M r hn k, rfl⟩

lemma detected (x : M.Hc r 2) (hx : x ≠ 0) :
    ∃ (X : CRep ℤ (GalS K S)), Finite X ∧ DiscreteTopology X ∧ KilledBy n X ∧
      ∃ (f : muS K n hn ⟶ X) (g : X ⟶ M) (e : StrictSES f g), e.δc r 2 x ≠ 0 := by
  obtain ⟨χ,hχ⟩ := not_forall.mp (mt QModZ.eq_zero hx)
  obtain ⟨c,rfl⟩ := (bijective_test M r hn k).2 χ
  obtain ⟨z,rfl⟩ := cls1_surj M hn c
  rw [test_cls1] at hχ
  have : NeZero n := ⟨hn.ne_zero⟩
  exact ⟨ext z, inferInstance, inferInstance, killedBy z k (muRep.killedBy K n),
    _, _, strict z, mt (fun h => (congrArg _ h).trans (map_zero _)) hχ⟩

end SecondDuality
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
