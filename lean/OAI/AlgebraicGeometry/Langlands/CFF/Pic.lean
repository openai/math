module

public import OAI.AlgebraicGeometry.Langlands.CFF.Orbit

/-! # Torsion of degree-zero divisors over a locally finite field -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

/-- There is a function with a unique pole at any prescribed place. -/
theorem single_pole (w : Place k F) :
    ∃ x : F, ∀ v : Place k F, v.ord x < 0 ↔ v = w := by
  classical
  obtain ⟨C, h⟩ := high_sections w
  let D := Finsupp.single w (max 0 (C + 2))
  have hd : ¬ sections D ≤ sections 0 := by
    intro hle
    have hf : h0 D ≤ h0 0 := Submodule.finrank_mono hle
    rw [h0_zero] at hf
    have h' := h D ⟨_, le_rfl⟩
    rw [show deg D = _ from deg_single ..] at h'
    omega
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.mp hd
  have hn : x ≠ 0 := by rintro rfl; exact hx' (zero_mem _)
  simp [mem_sections, Place.Has, hn] at hx hx'
  have eq (v) (hv : (v : Place k F).ord x < 0) : v = w := by
    by_contra hne
    have := hx v
    simp [D, Ne.symm hne] at this
    omega
  obtain ⟨v, hv⟩ := hx'
  obtain rfl := eq v hv
  exact ⟨x, fun _ ↦ ⟨eq _, by rintro rfl; exact hv⟩⟩


theorem h0_pos {D : Divisor k F} : 0 < h0 D ↔ ∃ x, EffectiveVia D x := by
  rw [Nat.pos_iff_ne_zero, h0, Ne, Submodule.finrank_eq_zero]
  constructor
  · intro h
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨x, effectiveVia_iff.mpr ⟨hn, hx⟩⟩
  · rintro ⟨x, hx⟩ he
    obtain ⟨hn, hx⟩ := effectiveVia_iff.mp hx
    rw [he] at hx
    exact hn hx

open Finsupp

/-- Minimal step giving a unique-section divisor. -/
private theorem unique_step (w : Place k F) {D : Divisor k F}
    (hd : deg D = 0) {C : ℕ} (h : 0 < h0 (D + single w (C : ℤ))) :
    ∃ i ≤ C, h0 (D + single w (i : ℤ)) = 1 := by
  classical
  have hex : ∃ i : ℕ, 0 < h0 (D + single w (i : ℤ)) := ⟨_, h⟩
  let i := Nat.find hex
  let j : ℤ := i - 1
  refine ⟨i, Nat.find_min' _ h, ?_⟩
  have hj : h0 (D + single w j) = 0 := by
    by_contra hh
    have hp := Nat.pos_of_ne_zero hh
    obtain ⟨_, hx⟩ := h0_pos.mp hp
    have hj0 : 0 ≤ j := by simpa [hd] using hx.deg_nonneg
    have hl : j.toNat < i := by omega
    exact Nat.find_min hex hl (by rw [Int.toNat_of_nonneg hj0]; exact hp)
  have e := h0_le (show D + single w j ≤ D + single w (i : ℤ) by
    intro v
    simp [single_apply]; split <;> omega)
  simp [hj, hd] at e
  have h' : 0 < h0 (D + single w (i : ℤ)) := Nat.find_spec hex
  omega

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Any difference of two places has finite order in Pic. -/
theorem pic_pair (h : LocalFinite p k) (w v : Place k F) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : F, x ≠ 0 ∧ principal k x = single w (n : ℤ) - single v (n : ℤ) := by
  classical
  obtain ⟨t, ht⟩ := single_pole w
  obtain ⟨s, hs⟩ := single_pole v
  obtain ⟨d, hd, σ, hσ, hfix⟩ := twist p h {t, s}
  have ht' := hfix t (by simp)
  have hs' := hfix s (by simp)
  obtain ⟨φ, hφ⟩ := pull_places σ (fun a ↦ ⟨_, hσ a⟩)
  have hw (u) : φ u = w ↔ u = w := by rw [← ht, ← ht, ← hφ, ht']
  have hv (u) : φ u = v ↔ u = v := by rw [← hs, ← hs, ← hφ, hs']
  have hi : Function.Injective φ := by
    intro a b he
    apply Place.ext
    ext x
    obtain ⟨x, rfl⟩ := σ.surjective x
    rw [a.mem, b.mem, hφ, hφ, he]
  obtain ⟨C, hC⟩ := high_effective w
  let S := {D : Divisor k F | 0 ≤ D ∧ deg D ≤ C ∧ ∀ u, D (φ u) = D u}
  have : _root_.Finite S := by
    rw [finite_coe_iff]
    apply finite_invariant hi
    apply finite_periodic (one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hd.ne')
      (t := t) _ _
    · intro u a; rw [← hφ, map_sub, ht', hσ]
    · intro a he; simpa [he] using (ht w).mpr rfl
  let D (i : ℕ) := single w (i : ℤ) - single v (i : ℤ)
  have hz (i) : deg (D i) = 0 := by simp [D]
  have ex (i) : ∃ x : F, x ≠ 0 ∧ (D i + single w (C : ℤ)) + principal k x ∈ S := by
    have e : 0 < h0 (D i + single w (C : ℤ)) := by
      refine h0_pos.mpr (hC _ ⟨i + C, fun u ↦ ?_⟩ (by simp [hz]))
      simp [D, single_apply]
      split <;> omega
    obtain ⟨j, hj, he⟩ := unique_step w (hz i) e
    let E := D i + single w (j : ℤ)
    have hE (u) : E (φ u) = E u := by
      simp [E, D, single_apply, eq_comm (a := w), eq_comm (a := v), hw, hv]
    obtain ⟨x, hx⟩ := h0_pos.mp (show 0 < h0 E from he.symm ▸ Nat.zero_lt_one)
    obtain ⟨hn, hm⟩ := effectiveVia_iff.mp hx
    have hmem : σ x ∈ sections E := by
      intro u
      right
      rw [hφ, ← hE u]
      exact (hm _).le hn
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, hm⟩ : sections E)
        (fun e ↦ hn (congrArg Subtype.val e))).mp he ⟨_, hmem⟩
    have hax : algebraMap k F a * x = σ x := by
      rw [← Algebra.smul_def]; exact congrArg Subtype.val ha
    have ha' : algebraMap k F a ≠ 0 :=
      left_ne_zero_of_mul (hax.symm ▸ (map_ne_zero σ).mpr hn)
    refine ⟨x, hn, le_trans hx.2 (by
      intro u
      simp [E, single_apply]; split <;> omega), by simp [hz], ?_⟩
    intro u
    simp [D, single_apply, eq_comm (a := w), eq_comm (a := v), hw, hv, ← hφ,
      ← hax, u.ord_mul ha' hn]
  choose x hn hm using ex
  let f (i : ℕ) := (⟨_, hm i⟩ : S)
  have : ∃ i j, i < j ∧ f i = f j := by
    by_contra! hi
    have : Function.Injective f := fun i j e ↦ le_antisymm
      (not_lt.mp fun h ↦ hi _ _ h e.symm) (not_lt.mp fun h ↦ hi _ _ h e)
    have := Finite.of_injective f this
    exact _root_.not_finite ℕ
  obtain ⟨i, j, hij, e⟩ := this
  refine ⟨j - i, by omega, x i / x j, div_ne_zero (hn i) (hn j), ?_⟩
  ext u
  have h : (_ + principal k (x i)) u = (_ + principal k (x j)) u :=
    congrArg (fun z : S ↦ z.val u) e
  simp [D, single_apply] at h
  simp [single_apply, u.ord_div (hn i) (hn j)]
  by_cases hw : w = u <;> by_cases hv : v = u <;> simp only [↓reduceIte, hw, hv] at h ⊢ <;> omega

end OAI.AlgebraicGeometry.Langlands.CFF
