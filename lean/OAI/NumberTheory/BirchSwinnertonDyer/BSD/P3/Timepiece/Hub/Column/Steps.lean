module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Herbrand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Cyclic

/-!
# Cyclic steps and recovery from prime-step breaks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

namespace Column
open IsUltrametricDist
variable {H K : Level p} {C : Column p} {σ : J p} {b : ℕ} {t x : C.F}

lemma fixed_of_generator (hg : Generates H K σ) (hx : x ∈ C.layer K)
    (h : σ • x = x) : x ∈ C.layer H := by
  intro τ hτ
  obtain ⟨n, hn⟩ := hg τ hτ
  have he : ∀ i : ℕ, σ ^ i • x = x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_smul, h, ih]
  have := hx _ hn
  rw [mul_smul, he, inv_smul_eq_iff] at this
  exact this.symm

lemma not_parameter (hle : K ≤ H) (hne : rel H K ≠ 1)
    (hx : x ∈ C.layer H) : ‖x‖ ≠ ρ K := by
  intro he
  have h0 : x ≠ 0 := norm_pos_iff.mp (he.symm ▸ ρ_pos K)
  obtain ⟨z, hz⟩ := C.discrete H _ hx h0
  have h : (rel H K : ℤ) * z = 1 := by
    apply (ρ_zpow_strictAnti K).injective
    dsimp only
    rw [zpow_mul, zpow_natCast, ← ρ_eq_pow hle, ← hz, he, zpow_one]
  have hd : rel H K ∣ 1 := by
    exact_mod_cast (show (rel H K : ℤ) ∣ 1 from ⟨z, h.symm⟩)
  exact hne (Nat.eq_one_of_dvd_one hd)

lemma moves_parameter (hs : Stable K σ.val) (hne : σ ∉ K)
    (ht : t ∈ C.layer K) (hn : ‖t‖ = ρ K) : σ • t ≠ t := by
  obtain ⟨H, u, s, g⟩ := exists_generates hs
  exact fun e => not_parameter u.le (rel_ne_one s hne) (fixed_of_generator g ht e) hn

theorem exists_lower (C : Column p) (hs : Stable K σ.val) (hne : σ ∉ K) :
    ∃ b, C.Lower K σ b := by
  obtain ⟨t, ht, hn⟩ := C.parameter K
  obtain ⟨z, hz⟩ := C.discrete K _
    ((C.layer K).sub_mem (C.smul_mem_layer hs ht) ht)
    (sub_ne_zero.mpr (moves_parameter hs hne ht hn))
  have h : ρ K ^ z ≤ ρ K ^ (1 : ℤ) := by
    rw [← hz, norm_act_sub ht hn, zpow_one]
    exact mul_le_of_le_one_right (ρ_pos K).le (C.jump_le_one ..)
  have hz1 : 1 ≤ z := le_of_not_gt fun e => h.not_gt (ρ_zpow_strictAnti K e)
  let b := (z - 1).toNat
  exact ⟨b, t, ht, hn, by rw [hz, ← zpow_natCast, show ((b+1 : ℕ) : ℤ) = z by omega]⟩

lemma Lower.notMem (h : C.Lower K σ b) : σ ∉ K := fun he =>
  (pow_pos (ρ_pos K) _).ne' ((lower_iff_jump.mp h).symm.trans (C.jump_of_mem he))

lemma jump_gen (C : Column p) (hg : Generates H K σ) {τ : J p} (h : τ ∈ H) :
    C.jump K τ ≤ C.jump K σ := by
  obtain ⟨n, hn⟩ := hg τ h
  rw [← C.jump_eq_right hn, mul_inv_cancel_left]
  exact C.jump_pow K σ n

/-- Find a prime quotient retaining exactly the generator's break,
by quotienting out (at least) the strictly deeper subgroup. -/
private lemma detecting (hg : Generates H K σ) (hu : Under H K) (hσ : σ ∈ H)
    (hl : C.Lower K σ b) :
    ∃ N, K ≤ N ∧ Step H N ∧ C.Lower N σ b := by
  have he := lower_iff_jump.mp hl
  have hp := pow_pos (ρ_pos K) b
  let M : Subgroup (J p) :=
    { carrier := {τ | τ ∈ H ∧ C.jump K τ < ρ K ^ b}
      one_mem' := ⟨one_mem H, by rwa [C.jump_of_mem (one_mem K)]⟩
      mul_mem' := fun h h' =>
        ⟨mul_mem h.1 h'.1, (C.jump_mul ..).trans_lt (max_lt h.2 h'.2)⟩
      inv_mem' := fun h => ⟨inv_mem h.1, (C.jump_inv ..).trans_lt h.2⟩ }
  have le : K.toSubgroup ≤ M :=
    fun _ h => ⟨hu.le h, (C.jump_of_mem h).trans_lt hp⟩
  obtain ⟨N, hs, ge, hn⟩ := hg.maximal hσ hu M le (fun _ h => h.1)
    (fun h => he.not_lt h.2)
  have kn : K ≤ N := le.trans ge
  refine ⟨N, kn, hs, lower_of_lifts kn fun τ hτ => lower_iff_jump.mpr ?_⟩
  have hm : σ * τ ∈ H := mul_mem hσ (hs.le hτ)
  refine le_antisymm ((C.jump_gen hg hm).trans_eq he) (le_of_not_gt fun h => hn ?_)
  simpa using mul_mem (show σ * τ ∈ N from ge ⟨hm, h⟩) (inv_mem hτ)

variable {D : Column p}

lemma Match.symm (h : C.Match D) : D.Match C :=
  fun {_ _} hs {_} hσ hn {_} => (h hs hσ hn).symm

private lemma match_bound (h : C.Match D) (hs : Stable K σ.val) {c : ℕ}
    (hl : C.Lower K σ b) (hr : D.Lower K σ c) : c ≤ b := by
  obtain ⟨H, hu, hσ, hg⟩ := exists_generates hs
  obtain ⟨N, le, step, low⟩ := detecting hg hu hσ hl
  have low' := (h step hσ low.notMem).mp low
  have hle : ρ N ^ b ≤ ρ N ^ c := by
    rw [← lower_iff_jump.mp low']
    exact jump_le_of_lifts le fun τ hτ =>
      (D.jump_gen hg (mul_mem hσ (step.le hτ))).trans_eq (lower_iff_jump.mp hr)
  exact le_of_not_gt fun e => hle.not_gt
    (pow_right_strictAnti₀ (ρ_pos N) (ρ_lt_one N) e)

theorem Match.all (h : C.Match D) (hs : Stable K σ.val) :
    C.Lower K σ b ↔ D.Lower K σ b := by
  by_cases he : σ ∈ K
  · exact iff_of_false (fun hl => hl.notMem he) (fun hr => hr.notMem he)
  obtain ⟨d, hd⟩ := C.exists_lower hs he
  obtain ⟨c, hc⟩ := D.exists_lower hs he
  obtain rfl := le_antisymm (match_bound h hs hd hc) (match_bound h.symm hs hc hd)
  exact ⟨fun hb => (hd.unique hb) ▸ hc, fun hb => (hc.unique hb) ▸ hd⟩

/-- At prime-to-p index, a nontrivial generator cannot act trivially on
associated graded: add its successive displacements around an orbit. -/
theorem tame (C : Column p) (h : Step H K) (hrel : rel H K ≠ p)
    (hσ : σ ∈ H) (hn : σ ∉ K) : C.Lower K σ 0 := by
  rw [lower_iff_jump, pow_zero]
  refine le_antisymm (C.jump_le_one ..) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, ht, ht'⟩ := C.parameter K
  have hs := (under_step h).stable hσ
  let y := σ • t - t
  have hy : y ∈ C.layer K := (C.layer K).sub_mem (C.smul_mem_layer hs ht) ht
  have hp : 0 < ‖y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (moves_parameter hs hn ht ht'))
  have aux (n : ℕ) : ‖σ ^ n • t - t - (n : C.F) * y‖ < ‖y‖ := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
        rw [pow_succ, mul_smul, Nat.cast_succ, add_one_mul]
        have he :
            σ ^ n • σ • t - t - (n * y + y) =
              (σ ^ n • t - t - n * y) + (σ ^ n • y - y) := by
          dsimp only [y]
          rw [smul_sub]
          abel
        rw [he]
        refine (norm_add_le_max ..).trans_lt (max_lt ih ((norm_act_sub_le hy _).trans_lt ?_))
        exact mul_lt_of_lt_one_right hp ((C.jump_pow ..).trans_lt hlt)
  have hne : (rel H K : k0 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p, Nat.prime_dvd_prime_iff_eq p.2 h.prime]
    exact Ne.symm hrel
  have he : ‖(rel H K : C.F)‖ = 1 := by simpa using C.norm_κ hne
  specialize aux (rel H K)
  rw [ht _ ((under_step h).pow hσ), sub_self, zero_sub,
    norm_neg, norm_mul, he, one_mul] at aux
  exact lt_irrefl _ aux

end Column

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
