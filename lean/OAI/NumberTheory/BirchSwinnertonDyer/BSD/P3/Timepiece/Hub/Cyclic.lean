module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Level

/-!
# Cyclic steps in the inertia tower

Elementary group theory of the steps used to detect and match lower ramification numbers.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub

open Filter Topology
open WeilGroup Cyc

variable {p : Nat.Primes}

variable {H K U : Level p} {σ : J p}

/-- σ generates H over K. (Containments hypothesized separately.) -/
def Generates (H K : Level p) (σ : J p) : Prop :=
  ∀ τ ∈ H, ∃ n : ℕ, τ⁻¹ * σ^n ∈ K

lemma Under.pow (hu : Under H K) (hσ : σ ∈ H) : σ ^ rel H K ∈ K := by
  have := hu.normal
  exact Subgroup.pow_index_mem (K.toSubgroup.subgroupOf H.toSubgroup) ⟨σ,hσ⟩

lemma Generates.pow_mem_iff (h : Generates H K σ) (hσ : σ ∈ H) (hu : Under H K)
    (n : ℕ) : σ^n ∈ K ↔ rel H K ∣ n := by
  let M := K.toSubgroup.subgroupOf H.toSubgroup
  let s : H.toSubgroup := ⟨σ,hσ⟩
  have : M.Normal := hu.normal
  have he : orderOf (QuotientGroup.mk' M s) = rel H K := by
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro x
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective M x
    obtain ⟨n, hn⟩ := h τ.val τ.property
    refine ⟨n, ?_⟩
    change _ ^ (n:ℤ) = _
    rw [zpow_natCast, ← map_pow]
    exact (QuotientGroup.eq.mpr (show τ⁻¹ * s^n ∈ M from hn)).symm
  rw [← he, orderOf_dvd_iff_pow_eq_one, ← map_pow]
  exact (QuotientGroup.eq_one_iff (N := M) (s^n)).symm

lemma Generates.le (h : Generates H K σ) (le : K ≤ U) (hσ : σ ∈ U) : H ≤ U := by
  intro τ hτ
  obtain ⟨n, hn⟩ := h τ hτ
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    using mul_mem (pow_mem hσ n) (inv_mem (le hn))

lemma Stable.jpow (h : Stable K σ.val) (n : ℕ) : Stable K (σ^n).val := h.pow n

lemma exists_generates (h : Stable K σ.val) :
    ∃ H, Under H K ∧ σ ∈ H ∧ Generates H K σ := by
  let S : Submonoid (J p) :=
    { carrier := {τ | ∃ n : ℕ, τ⁻¹ * σ^n ∈ K}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        have hnm : (σ^m)⁻¹ * (a⁻¹ * σ^n) * σ^m ∈ K := by
          have e : Stable K ((σ^m)⁻¹).val := (h.jpow m).inv
          simpa only [adj_J, inv_inv] using e.mem.mpr hn
        refine ⟨n+m, ?_⟩
        rw [mul_inv_rev, pow_add]
        simpa only [← mul_assoc, mul_inv_cancel_right] using mul_mem hm hnm }
  have le : (K : Set (J p)) ⊆ S := fun _ ht => ⟨0, by simpa using inv_mem ht⟩
  let H : Subgroup (J p) :=
    { S with
      inv_mem' := by
        intro τ hτ
        obtain ⟨_ | n, hn, -, ht⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (idx_pos K).ne' τ
        · exact False.elim (lt_irrefl _ hn)
        rw [pow_succ'] at ht
        have := mul_mem (pow_mem hτ n) (le (inv_mem ht))
        simpa using this }
  have hop := H.isOpen_of_mem_nhds (mem_of_superset (K.isOpen.mem_nhds (one_mem K)) le)
  refine ⟨⟨H,hop⟩, under_of_stable le ?_, ⟨1,by simp⟩, fun _ ht => ht⟩
  rintro τ ⟨n,hn⟩
  have e : Stable K (σ^n * (τ⁻¹ * σ^n)⁻¹).val :=
    (h.jpow n).mul (stable_mem hn).inv
  simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using e

lemma rel_ne_one (hσ : σ ∈ H) (hn : σ ∉ K) : rel H K ≠ 1 :=
  fun e => hn ((Subgroup.relIndex_eq_one (H := K.toSubgroup)).mp e hσ)

lemma step_generates (h : Step H K) (hσ : σ ∈ H) (hn : σ ∉ K) : Generates H K σ := by
  obtain ⟨U, hu, hσu, hg⟩ := exists_generates ((under_step h).stable hσ)
  have le := hg.le h.le hσ
  have m := rel_mul_rel hu.le le
  have d : rel U K ∣ rel H K := ⟨_, m.symm⟩
  have e : rel U K = rel H K := ((Nat.dvd_prime h.prime).mp d).resolve_left (rel_ne_one hσu hn)
  have t : U = H := level_eq le <| mul_left_cancel₀ (rel_pos H K).ne' <| by
    rw [rel_mul_idx h.le, ← e, rel_mul_idx hu.le]
  rwa [t] at hg

lemma exists_step_of_prime (h : Stable K σ.val) (hn : σ ∉ K) {q : ℕ}
    (hq : q.Prime) (hp : σ^q ∈ K) :
    ∃ H, Step H K ∧ σ ∈ H ∧ rel H K = q := by
  obtain ⟨H, hu, hσ, hg⟩ := exists_generates h
  rw [hg.pow_mem_iff hσ hu] at hp
  have e := ((Nat.dvd_prime hq).mp hp).resolve_left (rel_ne_one hσ hn)
  exact ⟨_, ⟨hu.le, hu.normal, show (rel H K).Prime from e.symm ▸ hq⟩, hσ, e⟩

lemma Under.exists_pow_step (h : Under H K) (hσ : σ ∈ H) (hn : σ ∉ K) :
    ∃ U ≤ H, Step U K ∧ ∃ n : ℕ, 0 < n ∧ σ^n ∈ U ∧ σ^n ∉ K := by
  obtain ⟨V, hv, hσv, hg⟩ := exists_generates (h.stable hσ)
  obtain ⟨q, hq, n, e⟩ := Nat.exists_prime_and_dvd (rel_ne_one hσv hn)
  have hn' : 0 < n := Nat.pos_of_ne_zero <| by
    rintro rfl
    simpa [e] using rel_pos V K
  have lt : n < rel V K := by
    simpa [e] using mul_lt_mul_of_pos_right hq.one_lt hn'
  have hnσ : σ^n ∉ K := by
    rw [hg.pow_mem_iff hσv hv]
    exact fun he => lt.not_ge (Nat.le_of_dvd hn' he)
  have hp : (σ^n)^q ∈ K := by rw [← pow_mul, mul_comm, ← e]; exact hv.pow hσv
  obtain ⟨U, hu, hσu, -⟩ := exists_step_of_prime ((h.stable hσ).jpow n) hnσ hq hp
  exact ⟨_, (step_generates hu hσu hnσ).le h.le (pow_mem hσ n), hu, _, hn', hσu, hnσ⟩

/-- All intermediate levels are also normal in H. -/
lemma Generates.under (hg : Generates H K σ) (hσ : σ ∈ H) (hu : Under H K)
    (h₁ : K ≤ U) (h₂ : U ≤ H) : Under H U := by
  have st : Stable U σ.val := by
    apply stable_of_closed
    intro τ hτ
    obtain ⟨n, hn⟩ := hg τ (h₂ hτ)
    have hp : σ^n ∈ U := by simpa using mul_mem hτ (h₁ hn)
    have hq : adj σ.val τ = σ^n * (adj σ.val (τ⁻¹ * σ^n))⁻¹ := by
      rw [map_mul, map_inv, map_pow, show adj σ.val σ = σ by simp [adj_J]]
      simp
    rw [hq]
    exact mul_mem hp (inv_mem (h₁ ((hu.stable hσ).mem.mpr hn)))
  refine under_of_stable h₂ fun τ hτ => ?_
  obtain ⟨n, hn⟩ := hg τ hτ
  have e : Stable U (σ^n * (τ⁻¹ * σ^n)⁻¹).val :=
    (st.jpow n).mul (stable_mem (h₁ hn)).inv
  simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using e

/-- Enlarge a proper intermediate subgroup to a maximal one, giving a Step. -/
lemma Generates.maximal (hg : Generates H K σ) (hσ : σ ∈ H) (hu : Under H K)
    (M : Subgroup (J p)) (h₁ : K.toSubgroup ≤ M) (h₂ : M ≤ H.toSubgroup) (h₃ : σ ∉ M) :
    ∃ N, Step H N ∧ M ≤ N.toSubgroup ∧ σ ∉ N := by
  classical
  have hex : ∃ n, ∃ N ≤ H, M ≤ N.toSubgroup ∧ σ ∉ N ∧ idx N = n := by
    have hop := M.isOpen_of_mem_nhds (mem_of_superset (K.isOpen.mem_nhds (one_mem K)) h₁)
    exact ⟨_, ⟨M,hop⟩, h₂, le_rfl, h₃, rfl⟩
  obtain ⟨N, hN, hMN, hn, e⟩ := Nat.find_spec hex
  have hKN : K ≤ N := h₁.trans hMN
  obtain ⟨U, hU, hs, -⟩ := (hg.under hσ hu hKN hN).exists_pow_step hσ hn
  have hσu : σ ∈ U := by
    by_contra h
    have lt : idx U < Nat.find hex := by
      rw [← e, ← rel_mul_idx hs.le]
      simpa using mul_lt_mul_of_pos_right hs.prime.one_lt (idx_pos U)
    exact Nat.find_min hex lt ⟨U,hU,hMN.trans hs.le,h,rfl⟩
  have eq : U = H := le_antisymm hU (hg.le (hKN.trans hs.le) hσu)
  rw [eq] at hs
  exact ⟨_,hs,hMN,hn⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
