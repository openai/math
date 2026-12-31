module

public import OAI.AlgebraicGeometry.Langlands.CFF.Div

import Mathlib.Algebra.Polynomial.Basis

/-! # Riemann inequalities -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

/-- Riemann space. -/
def sections (D : Divisor k F) : Submodule k F where
  carrier := {x | ∀ w, Place.Has w x (-D w)}
  zero_mem' _ := .inl rfl
  add_mem' hx hy w := (hx w).add (hy w)
  smul_mem' c _ hx w := (hx w).smul c

abbrev h0 (D : Divisor k F) := Module.finrank k (sections D)

variable {D E : Divisor k F} {x y : F}

theorem mem_sections : x ∈ sections D ↔ ∀ w, Place.Has w x (-D w) := Iff.rfl

theorem sections_mono (h : D ≤ E) : sections D ≤ sections E :=
  fun _ hx w ↦ (hx w).mono (neg_le_neg (h w))

theorem sections_mul (hx : x ∈ sections D) (hy : y ∈ sections E) :
    x * y ∈ sections (D + E) := fun w ↦ by
  rw [Finsupp.add_apply, neg_add]
  exact (hx w).mul (hy w)

theorem mem_sections_poles (x : F) : x ∈ sections (poles k x) :=
  fun w ↦ .inr (by rw [poles_apply]; omega)

theorem sections_zero : sections (0 : Divisor k F) = (Algebra.linearMap k F).range := by
  ext x
  rw [mem_sections]
  simp_rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, Place.has_zero]
  exact ⟨const_of_regular, by rintro ⟨_, rfl⟩ w; exact w.ring.algebraMap_mem _⟩

theorem h0_zero : h0 (0 : Divisor k F) = 1 := by
  unfold h0
  rw [sections_zero, LinearMap.finrank_range_of_inj, Module.finrank_self]
  exact (algebraMap k F).injective

private theorem step (D : Divisor k F) (w : Place k F) :
    let A := sections (D - Finsupp.single w 1)
    Module.Finite k A → Module.Finite k (sections D) ∧ h0 D ≤ Module.finrank k A + 1 := by
  classical
  intro A hf
  let l' : sections D →ₗ[k] w.ring :=
    { toFun := fun x ↦ ⟨(x : F) / (w.param : F) ^ (-D w), w.has_iff.mp (x.property w)⟩
      map_add' := fun x y ↦ Subtype.ext (add_div ..)
      map_smul' := fun c x ↦ Subtype.ext (smul_div_assoc ..) }
  let l := w.residue.toLinearMap.comp l'
  have hk (x : l.ker) : x.val.val ∈ A := by
    intro v
    obtain rfl | hne := eq_or_ne w v
    · have h := (w.residue_zero (l' x.val)).mp x.property
      convert h.mul (w.has_ord ((w.param : F) ^ (-D w))) using 1
      · exact (div_mul_cancel₀ _ (zpow_ne_zero _ w.coe_param_ne_zero)).symm
      · simp; omega
    · simpa [hne] using x.val.property v
  let f : l.ker →ₗ[k] A := ((sections D).subtype.comp l.ker.subtype).codRestrict A hk
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg A.subtype he))
  have := Module.Finite.of_injective f hi
  have := Module.Finite.of_injective l.quotKerEquivRange.toLinearMap l.quotKerEquivRange.injective
  have := Module.Finite.of_submodule_quotient l.ker
  refine ⟨this, ?_⟩
  rw [h0, ← l.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add (LinearMap.finrank_le_finrank_of_injective hi)
    (by simpa using l.range.finrank_le)

private theorem grow (hf : Module.Finite k (sections D)) (h : D ≤ E) :
    Module.Finite k (sections E) ∧ (h0 E : ℤ) ≤ h0 D + (deg E - deg D) := by
  classical
  induction hgap : (deg E - deg D).toNat using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hg : E ≤ D
    · obtain rfl := h.antisymm hg
      exact ⟨hf, by omega⟩
    change ¬ ∀ w, _ at hg
    push Not at hg
    obtain ⟨w, hw⟩ := hg
    let C := E - Finsupp.single w 1
    have hc : D ≤ C := by
      intro v
      obtain rfl | hne := eq_or_ne w v
      · simp [C]; omega
      · simpa [C, hne] using h v
    have he : deg C = deg E - 1 := by simp [C]
    obtain ⟨ff, fg⟩ := ih _ (by have := deg_mono hc; omega) hc rfl
    obtain ⟨f, le : h0 E ≤ h0 C + 1⟩ := step E w ff
    exact ⟨f, by omega⟩

instance (D : Divisor k F) : Module.Finite k (sections D) := by
  have h : (0 : Divisor k F) ≤ D ⊔ 0 := le_sup_right
  have := (grow (by rw [sections_zero]; infer_instance) h).1
  exact Submodule.finiteDimensional_of_le (sections_mono (show D ≤ D ⊔ 0 from le_sup_left))

theorem h0_le (h : D ≤ E) : (h0 E : ℤ) ≤ h0 D + (deg E - deg D) :=
  (grow (by infer_instance) h).2

theorem sections_pow (hx : x ∈ sections D) (n : ℕ) : x ^ n ∈ sections (n • D) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, sections_zero]; exact ⟨1, map_one (algebraMap k F)⟩
  | succ n ih =>
    rw [pow_succ, succ_nsmul]; exact sections_mul ih hx

private theorem lower {t : F} (ht : Transcendental k t) :
    ∃ C : ℤ, ∀ n : ℕ,
      (Module.finrank k⟮t⟯ F : ℤ) * n ≤ h0 (n • poles k t) + C := by
  have := finite_gen ht
  let b := Module.finBasis k⟮t⟯ F
  let A := ∑ i, poles k (b i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ poles_nonneg _
  use deg A
  intro n
  let D := n • poles k t + A
  let T : k⟮t⟯ := AdjoinSimple.gen k t
  let ι := Fin (Module.finrank k⟮t⟯ F)
  let v (ij : ι × Fin n) : sections D :=
    ⟨T ^ ij.2.val • b ij.1, by
      change t ^ _ * _ ∈ _
      apply sections_mul
      · exact sections_mono (nsmul_le_nsmul_left (poles_nonneg _) ij.2.isLt.le)
          (sections_pow (mem_sections_poles _) _)
      · exact sections_mono (Finset.single_le_sum (fun _ _ ↦ poles_nonneg _)
          (Finset.mem_univ ij.1)) (mem_sections_poles _)⟩
  have hp : LinearIndependent k (fun j : Fin n ↦ T ^ j.val) := by
    apply LinearIndependent.of_comp (k⟮t⟯.val.toLinearMap)
    change LinearIndependent k ((fun j : ℕ ↦ t ^ j) ∘ (Fin.val : Fin n → ℕ))
    refine LinearIndependent.comp ?_ _ Fin.val_injective
    simpa [Function.comp_def, Polynomial.coe_basisMonomials] using
      ((Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval t).toLinearMap
        (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht)))
  have li : LinearIndependent k v := by
    apply LinearIndependent.of_comp (sections D).subtype
    rw [Fintype.linearIndependent_iff]
    rintro g hg ⟨i, j⟩
    rw [Fintype.sum_prod_type] at hg
    apply Fintype.linearIndependent_iff.mp hp (fun l ↦ g (i, l)) _ j
    apply Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun h ↦ ∑ l : Fin n, g (h, l) • T ^ l.val) _ i
    simp only [Finset.sum_smul, smul_assoc]
    exact hg
  have hh : Module.finrank k⟮t⟯ F * n ≤ h0 D :=
    by simpa [ι] using li.fintype_card_le_finrank
  apply le_trans (by exact_mod_cast hh) (b := (h0 D : ℤ))
  simpa [D] using h0_le (show n • poles k t ≤ D from le_add_of_nonneg_right hA)

theorem deg_poles {t : F} (ht : Transcendental k t) :
    deg (poles k t) = Module.finrank k⟮t⟯ F := by
  obtain ⟨C, hC⟩ := lower ht
  refine le_antisymm (deg_poles_le ht) ?_
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 1)
  have h₁ := h0_le (nsmul_nonneg (poles_nonneg (k := k) t) n)
  rw [h0_zero, map_nsmul, nsmul_eq_mul, map_zero] at h₁
  have h₂ : (deg (poles k t) + 1) * n ≤ (Module.finrank k⟮t⟯ F : ℤ) * n :=
    mul_le_mul_of_nonneg_right h (by omega)
  rw [add_mul, mul_comm (deg _), one_mul] at h₂
  have := hC n; omega

@[simp] theorem deg_principal (x : F) : deg (principal k x) = 0 := by
  by_cases h : ∃ a : k, algebraMap k F a = x
  · obtain ⟨a, rfl⟩ := h
    rw [show principal k (algebraMap k F a) = 0 by ext; simp, map_zero]
  push Not at h
  have ht := transcendental_of_not_const h
  have hi : Transcendental k x⁻¹ := by intro h; exact ht (by simpa using h.inv)
  have he : k⟮x⁻¹⟯ = k⟮x⟯ := by
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact inv_mem (mem_adjoin_simple_self k x)
    · simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)
  rw [principal_eq, map_sub, deg_poles hi, deg_poles ht, he, sub_self]

theorem high_sections (w : Place k F) :
    ∃ C : ℤ, ∀ D : Divisor k F, (∃ m : ℤ, D ≤ Finsupp.single w m) →
      deg D ≤ h0 D + C := by
  classical
  let t := (w.param : F)⁻¹
  have he : w.ord t = -1 := by simp [t]
  have ht : Transcendental k t := transcendental_of_not_const fun a h ↦ by
    rw [← h, w.ord_algebraMap] at he
    contradiction
  obtain ⟨C, hC⟩ := lower ht
  use C
  rintro D ⟨m, hm⟩
  let n := m.toNat
  have h : Finsupp.single w m ≤ n • poles k t := by
    intro v
    obtain rfl | hn := eq_or_ne w v
    · simp [he, n]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hn)]
      exact nsmul_nonneg (poles_nonneg (k := k) t) n v
  have hh := h0_le (hm.trans h)
  rw [map_nsmul, nsmul_eq_mul, deg_poles ht, mul_comm] at hh
  have := hC n
  omega

def EffectiveVia (D : Divisor k F) (x : F) : Prop :=
  x ≠ 0 ∧ 0 ≤ D + principal k x

theorem effectiveVia_iff : EffectiveVia D x ↔ x ≠ 0 ∧ x ∈ sections D :=
  and_congr_right fun hx ↦ by
    change (∀ w, 0 ≤ D w + w.ord x) ↔ _
    simp [mem_sections, Place.Has, hx, neg_le_iff_add_nonneg, add_comm]

theorem EffectiveVia.deg_nonneg (h : EffectiveVia D x) : 0 ≤ deg D := by
  simpa using CFF.deg_nonneg h.2

theorem high_effective (w : Place k F) :
    ∃ C : ℕ, ∀ D : Divisor k F, (∃ m : ℤ, D ≤ Finsupp.single w m) → C ≤ deg D →
      ∃ x, EffectiveVia D x := by
  obtain ⟨C, hC⟩ := high_sections w
  refine ⟨C.toNat + 1, ?_⟩
  intro D h hdeg
  have hi : sections D ≠ ⊥ := by
    have := hC D h
    intro he
    rw [h0, he, finrank_bot] at this
    omega
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  exact ⟨x, effectiveVia_iff.mpr ⟨hx', hx⟩⟩

end OAI.AlgebraicGeometry.Langlands.CFF
