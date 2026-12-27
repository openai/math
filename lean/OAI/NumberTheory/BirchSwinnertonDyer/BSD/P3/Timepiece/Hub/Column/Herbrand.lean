module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Displacement

/-!
# Changes of level: the Herbrand formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

namespace Column
open IsUltrametricDist
variable {H K : Level p} {C : Column p} {σ : J p} {b : ℕ} {t x : C.F}

lemma norm_act_sub_integral (hx : x ∈ C.layer H) (h : ‖x‖ ≤ 1) (σ : J p) :
    ‖σ • x - x‖ ≤ ρ H * C.jump H σ := by
  obtain ⟨a, ha⟩ := C.residue h
  have hm := (C.layer H).sub_mem hx (C.κ_mem_layer a H)
  have hn := norm_act_sub_le hm σ
  rw [smul_sub, smul_κ, sub_sub_sub_cancel_right] at hn
  exact hn.trans <| mul_le_mul_of_nonneg_right (C.le_radius hm ha) (C.jump_nonneg ..)

section

open Polynomial

private lemma norm_coeff_prod {ι : Type} {f : ι → C.F} (hf : ∀ i, ‖f i‖ ≤ 1)
    (s : Finset ι) : ∀ n, ‖(∏ i ∈ s, (X - Polynomial.C (f i))).coeff n‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rintro (_|n) <;> simp [coeff_one]
  | @insert i s hi ih =>
    intro n
    rw [Finset.prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, sub_eq_add_neg]
    refine (norm_add_le_max ..).trans (max_le ?_ ?_)
    · cases n
      · simp
      · rw [coeff_X_mul]
        exact ih _
    · rw [norm_neg, norm_mul]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hf i)) (ih n)

private lemma norm_eval_small {f : C.F[X]} {r : ℝ}
    (h : ∀ n, ‖f.coeff n‖ ≤ r) (h0 : ‖f.coeff 0‖ = r) (hx : ‖x‖ < 1) :
    ‖f.eval x‖ = r := by
  rw [eval_eq_sum_range]
  generalize f.natDegree = m
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases ((norm_nonneg _).trans h0.le).eq_or_lt with he | hp
    · have hf : f.coeff (m+1) = 0 := norm_le_zero_iff.mp ((h _).trans he.ge)
      simpa [hf] using ih
    have hlt : ‖f.coeff (m+1) * x ^ (m+1)‖ < r := by
      rw [norm_mul, norm_pow]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h _) (by positivity)) ?_
      exact mul_lt_of_lt_one_right hp (pow_lt_one₀ (norm_nonneg _) hx (by simp))
    rw [norm_add_eq_max_of_norm_ne_norm (ne_of_gt (ih.symm ▸ hlt)), ih, max_eq_left hlt.le]

/-- For f(X) the orbit polynomial below, its displaced value at the parameter
is read off already on the constant term. -/
private lemma norm_eval_map (f : C.F[X]) (h : ∀ n, f.coeff n ∈ C.layer H)
    (hn : ∀ n, ‖f.coeff n‖ ≤ 1) (h0 : ‖f.coeff 0‖ = ρ H)
    (hx : ‖x‖ < 1) (hx0 : f.eval x = 0)
    (σ : J p) :
    ‖(f.map (MulSemiringAction.toRingHom (J p) C.F σ)).eval x‖ = ρ H * C.jump H σ := by
  conv_lhs => rw [← sub_zero ((f.map _).eval x), ← hx0, ← eval_sub]
  apply norm_eval_small _ _ hx
  · intro n
    rw [coeff_sub, coeff_map]
    exact norm_act_sub_integral (h n) (hn n) σ
  · rw [coeff_sub, coeff_map]
    exact norm_act_sub (h _) h0 σ

/-- Cosets H/K; we do not need K normal here. -/
abbrev Parts (H K : Level p) :=
  H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup

lemma parts_finite (H K : Level p) : Finite (Parts H K) := inferInstance

lemma parts_card [Fintype (Parts H K)] : Fintype.card (Parts H K) = rel H K :=
  Fintype.card_eq_nat_card

private lemma out_one : ∃ i : Parts H K, i.out.val ∈ K := by
  refine ⟨QuotientGroup.mk (1 : H.toSubgroup), ?_⟩
  have h := QuotientGroup.eq.mp
    (QuotientGroup.out_eq' (QuotientGroup.mk (1 : H.toSubgroup) : Parts H K)).symm
  rwa [inv_one, one_mul] at h

/-- Herbrand's formula, written multiplicatively for the relative displacements. -/
theorem jump_herbrand (C : Column p) (hle : K ≤ H) (σ : J p) [Fintype (Parts H K)] :
    C.jump H σ = ∏ i : Parts H K, C.jump K (σ * i.out.val) := by
  obtain ⟨t, ht, hnt⟩ := C.parameter K
  let y (i : Parts H K) := i.out.val • t
  have hy i : ‖y i‖ = ρ K := (norm_act ..).trans hnt
  let f : C.F[X] := ∏ i, (X - Polynomial.C (y i))
  have hmem (n) : f.coeff n ∈ C.layer H := by
    intro τ hτ
    let w := MulSemiringAction.toRingHom (J p) C.F τ
    change w _ = _
    rw [← coeff_map]
    suffices he : f.map w = f by rw [he]
    let a : H.toSubgroup := ⟨τ, hτ⟩
    unfold f
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm a) _ _ (fun i => ?_)
    rw [Polynomial.map_sub, map_X, map_C]
    have h : (a • i).out⁻¹ * (a * i.out) ∈ K.toSubgroup.subgroupOf H.toSubgroup := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      exact congrArg (a • ·) (QuotientGroup.out_eq' i).symm
    have he := ht ((a • i).out.val⁻¹ * (τ * i.out.val)) h
    rw [mul_smul, inv_smul_eq_iff, mul_smul] at he
    exact congrArg (fun z => X - Polynomial.C z) he
  have h0 : ‖f.coeff 0‖ = ρ H := by
    unfold f
    rw [coeff_zero_eq_eval_zero, eval_prod, norm_prod]
    simp [hy, parts_card, ρ_eq_pow hle]
  have hroot : f.eval t = 0 := by
    obtain ⟨i, hi⟩ := out_one (H := H) (K := K)
    have he : y i = t := ht _ hi
    unfold f
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [he])
  have hn (n) : ‖f.coeff n‖ ≤ 1 :=
    norm_coeff_prod (fun i => (hy i).trans_le (ρ_lt_one K).le) _ n
  apply mul_left_cancel₀ (ρ_pos H).ne'
  rw [← norm_eval_map f hmem hn h0 (hnt.trans_lt (ρ_lt_one K)) hroot σ]
  unfold f
  rw [Polynomial.map_prod, eval_prod, norm_prod]
  have hr : ρ H = ∏ _i : Parts H K, ρ K := by
    simp [parts_card, ρ_eq_pow hle]
  rw [hr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C]
  change ‖t - σ • (i.out.val • t)‖ = _
  rw [norm_sub_rev, ← mul_smul, norm_act_sub ht hnt]

end

private lemma radius_parts [Fintype (Parts H K)] (hle : K ≤ H) (b : ℕ) :
    ρ H ^ b = ∏ _i : Parts H K, ρ K ^ b := by
  rw [ρ_eq_pow hle, Finset.prod_const, Finset.card_univ, parts_card, pow_right_comm]

lemma jump_le_of_lifts (hle : K ≤ H)
    (h : ∀ τ ∈ H, C.jump K (σ * τ) ≤ ρ K ^ b) :
    C.jump H σ ≤ ρ H ^ b := by
  let := Fintype.ofFinite (Parts H K)
  rw [jump_herbrand C hle, radius_parts hle]
  exact Finset.prod_le_prod₀ (fun _ _ => C.jump_nonneg ..)
    fun i _ => h _ i.out.property

lemma jump_lt_of_lifts (hle : K ≤ H)
    (h : ∀ τ ∈ H, C.jump K (σ * τ) < ρ K ^ b) :
    C.jump H σ < ρ H ^ b := by
  let := Fintype.ofFinite (Parts H K)
  rw [jump_herbrand C hle, radius_parts hle]
  by_cases hp : ∀ i : Parts H K, 0 < C.jump K (σ * i.out.val)
  · exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hp i)
      (fun i _ => h _ i.out.property) Finset.univ_nonempty
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (C.jump_nonneg ..))]
    exact Finset.prod_pos (fun _ _ => pow_pos (ρ_pos K) _)

lemma jump_ge_of_lifts (hle : K ≤ H)
    (h : ∀ τ ∈ H, ρ K ^ b ≤ C.jump K (σ * τ)) :
    ρ H ^ b ≤ C.jump H σ := by
  let := Fintype.ofFinite (Parts H K)
  rw [jump_herbrand C hle, radius_parts hle]
  exact Finset.prod_le_prod₀ (fun _ _ => (pow_pos (ρ_pos K) _).le)
    fun i _ => h _ i.out.property

theorem lower_of_lifts (hle : K ≤ H)
    (h : ∀ τ ∈ H, C.Lower K (σ * τ) b) : C.Lower H σ b :=
  lower_iff_jump.mpr (le_antisymm
    (jump_le_of_lifts hle (fun τ hτ => (lower_iff_jump.mp (h τ hτ)).le))
    (jump_ge_of_lifts hle (fun τ hτ => (lower_iff_jump.mp (h τ hτ)).ge)))

lemma jump_eq_right (C : Column p) {τ : J p} (h : τ ∈ K) :
    C.jump K (σ * τ) = C.jump K σ := by
  obtain ⟨t, ht, hn⟩ := C.parameter K
  apply mul_left_cancel₀ (ρ_pos K).ne'
  rw [← norm_act_sub ht hn, ← norm_act_sub ht hn, mul_smul, ht τ h]

lemma Lower.up (h : C.Lower H σ b) (hle : K ≤ H)
    (hmax : ∀ τ ∈ H, ρ K ^ b ≤ C.jump K (σ * τ)) : C.Lower K σ b := by
  rw [lower_iff_jump]
  refine le_antisymm ?_ (by simpa using hmax 1 H.one_mem)
  by_contra! hgt
  let := Fintype.ofFinite (Parts H K)
  apply (lower_iff_jump.mp h).symm.not_lt
  rw [jump_herbrand C hle, radius_parts hle]
  obtain ⟨i, hi⟩ := out_one (H := H) (K := K)
  exact Finset.prod_lt_prod₀ (fun _ _ => pow_pos (ρ_pos K) _)
    (fun j _ => hmax _ j.out.property)
    ⟨i, Finset.mem_univ _, by rwa [C.jump_eq_right hi]⟩

end Column
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
