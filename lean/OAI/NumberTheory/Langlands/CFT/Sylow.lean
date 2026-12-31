module

public import Mathlib.Data.Nat.Prime.Defs
public import OAI.NumberTheory.Langlands.CFT.Bound
import OAI.NumberTheory.Langlands.CFT.Restriction
import Mathlib.GroupTheory.Sylow

/-! Reduction of the bound by Sylow subgroups. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {G A : Type} [Group G] [CommGroup A] [Finite G] (ρ : Act G A)

private theorem bound_family [Nontrivial G]
    (H : ↥(Nat.card G).primeFactors → Subgroup G)
    (hi : ∀ p : ↥(Nat.card G).primeFactors, ¬p.val ∣ (H p).index)
    (hc : ∀ p, Nat.card (H p) = p.val ^ (Nat.card G).factorization p.val)
    (hb : ∀ p, BoundedH (ρ.comp (H p).subtype)) :
    BoundedH ρ := by
  have hn : Nat.card G ≠ 1 := (Finite.one_lt_card).ne'
  have detect {M : Type} [Group M] (x : M)
      (hx : ∀ p, x ^ (H p).index = 1) : x = 1 := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn
    let i : ↥(Nat.card G).primeFactors :=
      ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, Nat.card_pos.ne'⟩⟩
    have hd (p) : orderOf x ∣ (H p).index := orderOf_dvd_iff_pow_eq_one.mpr (hx p)
    rw [← orderOf_eq_one_iff]
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    let j : ↥(Nat.card G).primeFactors :=
      ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (dvd_trans (hd i) (H i).index_dvd_card),
        Nat.card_pos.ne'⟩⟩
    exact hi j (dvd_trans hpd (hd j))
  constructor
  · intro x hx
    have hmem : x ∈ (principal ρ).range := by
      let f := QuotientGroup.mk' (principal ρ).range
      suffices f x = 1 from (QuotientGroup.eq_one_iff _).mp this
      refine detect _ (fun p => ?_)
      rw [← map_pow]
      obtain ⟨a, ha⟩ := (hb p).vanH1 (fun g => x g) (fun g k => hx g k)
      exact (QuotientGroup.eq_one_iff _).mpr
        (crossed_pow_index hx a (fun k hk => ha ⟨k,hk⟩))
    obtain ⟨a, rfl⟩ := hmem
    exact ⟨a, fun _ => rfl⟩
  · let r := MonoidHom.pi fun p => H2.pull ρ (H p).subtype
    have hr : Injective r := (injective_iff_map_eq_one r).mpr fun x hx =>
      detect _ fun p => h2_pow_index x (congrFun hx p)
    have prod : ∏ p, Nat.card (H p) = Nat.card G := by
      simp_rw [hc]
      exact ((Nat.card G).primeFactors.prod_attach
        (fun p => p ^ (Nat.card G).factorization p)).trans
          (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
    refine dvd_trans (Subgroup.card_dvd_of_injective _ hr) ?_
    rw [Nat.card_pi]
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => (hb p).dvd))
      (dvd_of_eq prod)

private theorem exists_normal {p : ℕ} [Fact (Nat.Prime p)] [Nontrivial G]
    (h : IsPGroup p G) (hn : ¬ Nat.Prime (Nat.card G)) :
    ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
  have := h.center_nontrivial
  let := Fintype.ofFinite (Subgroup.center G)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd
    (Fintype.one_lt_card (α := Subgroup.center G)).ne'
  let : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card q hqd
  let H := Subgroup.zpowers (z : G)
  have hc : Nat.card H = q := (Nat.card_zpowers _).trans
    ((orderOf_injective _ (Subgroup.subtype_injective _) z).trans hz)
  have hle : H ≤ Subgroup.center G := Subgroup.zpowers_le.mpr z.property
  refine ⟨H, ⟨fun n hn g => ?_⟩, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff.mp (hle hn) g, mul_inv_cancel_right]
    exact hn
  · intro he
    rw [he, Subgroup.card_bot] at hc
    exact hq.ne_one hc.symm
  · intro he
    rw [he, Subgroup.card_top] at hc
    exact hn (hc.symm ▸ hq)

/-- Bound by prime, subgroup and extension steps. The last hypothesis
is typically discharged via `IsInflation.boundedH`. -/
theorem boundedH_induction
    (prime : Nat.Prime (Nat.card G) → BoundedH ρ)
    (sub : ∀ H : Subgroup G, H ≠ ⊤ → BoundedH (ρ.comp H.subtype))
    (extension : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → H ≠ ⊤ →
      BoundedH (ρ.comp H.subtype) → BoundedH ρ) :
    BoundedH ρ := by
  cases subsingleton_or_nontrivial G
  · exact boundedH_subsingleton ρ
  by_cases hp : Nat.Prime (Nat.card G)
  · exact prime hp
  let S (p : ↥(Nat.card G).primeFactors) : Sylow p.val G := Classical.choice Sylow.nonempty
  let H p := (S p : Subgroup G)
  have primeFact (p : ↥(Nat.card G).primeFactors) : Fact (Nat.Prime p.val) :=
    ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  by_cases h : ∀ p, H p ≠ ⊤
  · exact bound_family ρ H (fun p => (S p).not_dvd_index)
      (fun p => (S p).card_eq_multiplicity) (fun p => sub _ (h p))
  obtain ⟨p, he⟩ := not_forall.mp h
  have hH : IsPGroup p.val (H p) := (S p).isPGroup'
  rw [not_not.mp he] at hH
  obtain ⟨K, hK, hb, ht⟩ := exists_normal (hH.of_equiv Subgroup.topEquiv) hp
  exact extension _ hK hb ht (sub K ht)

end OAI.NumberTheory.Langlands.CFT
