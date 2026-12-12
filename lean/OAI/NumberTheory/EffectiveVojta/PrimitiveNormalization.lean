module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousCoordinates

/-!
# Primitive normalization and reduction of homogeneous equations

This file proves the elementary valuation-theoretic facts for interpreting
the homogeneous contact test of the statement.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

variable {F : Type} [Field F] {ι : Type} {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-! ### Existence -/

/-- Normalize a finite-support vector at an entry of maximal valuation. -/
private lemma normalize (v : Valuation F Γ) {u : ι → F} (s : Finset ι)
    (hs : Function.support u ⊆ s) (hn : (Function.support u).Nonempty) :
    ∃ i, u i ≠ 0 ∧ Primitive v (fun j => (u i)⁻¹ * u j) := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨i, -, hi⟩ := s.exists_max_image (v ∘ u) ⟨j, hs hj⟩
  have hpos : 0 < v (u i) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hj)) (hi j (hs hj))
  have hne : u i ≠ 0 := (map_ne_zero v).mp hpos.ne'
  refine ⟨i, hne, fun k => ?_, i, by simp only [inv_mul_cancel₀ hne, map_one]⟩
  rw [map_mul, map_inv₀, inv_mul_le_one₀ hpos]
  by_cases h : u k = 0
  · rw [h, map_zero]
    exact hpos.le
  · exact hi k (hs h)

theorem exists_primitive_rep (v : Valuation F Γ) (e : ProjectiveEmbedding π)
    (x : X.pt F) : ∃ u, e.Rep x u ∧ Primitive v u := by
  obtain ⟨u, hu⟩ := e.exists_rep x
  obtain ⟨j, hj⟩ := hu.exists_isUnit
  obtain ⟨i, hi, hi'⟩ := normalize v (u := u) Finset.univ (by simp) ⟨j, hj.ne_zero⟩
  exact ⟨_, hu.unit_smul (Units.mk0 _ (inv_ne_zero hi)), hi'⟩

/-- Can normalize coefficient vectors even with scalars from the ground field. -/
theorem exists_primitiveScale (v : Valuation F Γ) (r : K →+* F)
    {p : MvPolynomial ι K} (hp : p ≠ 0) : ∃ a : K, PrimitiveScale v r p (r a) := by
  let u (m : ι →₀ ℕ) := r (p.coeff m)
  have hs : Function.support u = p.support := by
    ext m
    simp [u, MvPolynomial.mem_support_iff]
  have hne : (Function.support u).Nonempty := by
    rw [hs, Finset.coe_nonempty, MvPolynomial.support_nonempty]
    exact hp
  obtain ⟨m, -, hm⟩ := normalize v _ hs.subset hne
  exact ⟨(p.coeff m)⁻¹, by rw [map_inv₀]; exact hm⟩

/-! ### Independence of choices -/

variable {v : Valuation F Γ}

private lemma val_le {u : ι → F} {a b : F}
    (ha : Primitive v (fun i => a * u i)) (hb : Primitive v (fun i => b * u i)) :
    v a ≤ v b := by
  obtain ⟨i, hi : v (b * u i) = 1⟩ := hb.2
  calc
    v a = v a * v (b * u i) := by rw [hi, mul_one]
    _ = v b * v (a * u i) := by rw [map_mul, map_mul, mul_left_comm]
    _ ≤ v b := mul_le_of_le_one_right zero_le (ha.1 i)

private lemma val_eq {u : ι → F} {a b : F}
    (ha : Primitive v (fun i => a * u i)) (hb : Primitive v (fun i => b * u i)) :
    v a = v b :=
  le_antisymm (val_le ha hb) (val_le hb ha)

variable {r : K →+* F} {p : MvPolynomial ι K} {a b : F}

lemma PrimitiveScale.val_eq (ha : PrimitiveScale v r p a)
    (hb : PrimitiveScale v r p b) : v a = v b :=
  HomogContact.val_eq ha hb

lemma primitive_eval_val_eq {e : ProjectiveEmbedding π} {x : X.pt F}
    {u u' : Fin e.n → F}
    (hr : e.Rep x u) (hr' : e.Rep x u') (h : Primitive v u) (h' : Primitive v u')
    {p : MvPolynomial (Fin e.n) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    v (p.eval₂ r u) = v (p.eval₂ r u') := by
  obtain ⟨c, rfl⟩ := hr.exists_unit_smul hr'
  have hc : v c = 1 :=
    (val_eq (u := u) (b := 1) h' (by simpa using h)).trans (map_one v)
  have hs : p.eval₂ r (c • u) = (c : F) ^ d * p.eval₂ r u :=
    PSpace.hom_eval_scale hp (MvPolynomial.eval₂Hom _ _) (MvPolynomial.eval₂Hom _ _) _
      (by simp) (by simp [Units.smul_def])
  rw [hs, map_mul, map_pow, hc, one_pow, one_mul]

/-! ### Literal reduction -/

open MvPolynomial IsLocalRing

/-- The primitive coefficient-normalized equation has integral coefficients. -/
theorem PrimitiveScale.exists_lift (h : PrimitiveScale v r p a) :
    ∃ q : MvPolynomial ι v.valuationSubring, map v.valuationSubring.subtype q = C a * map r p := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_C_mul, coeff_map]
  exact ⟨⟨_, h.1 m⟩, rfl⟩

variable {q : MvPolynomial ι v.valuationSubring}

lemma eval_lift (hq : map v.valuationSubring.subtype q = C a * map r p)
    (u : ι → v.valuationSubring) :
    v.valuationSubring.subtype (eval u q) = a * p.eval₂ r (v.valuationSubring.subtype ∘ u) := by
  rw [map_eval, hq, map_mul, eval_C, eval_map]

/-- Thus the valuation test for primitive choices says exactly that
the reduced coordinates solve the reduced equation. -/
theorem eval_reduction_eq_zero_iff (hq : map v.valuationSubring.subtype q = C a * map r p)
    (u : ι → v.valuationSubring) :
    eval (residue v.valuationSubring ∘ u) (map (residue v.valuationSubring) q) = 0 ↔
      v (a * p.eval₂ r (v.valuationSubring.subtype ∘ u)) < 1 := by
  rw [← map_eval, residue_eq_zero_iff, ← eval_lift hq]
  exact v.mem_maximalIdeal_iff _

lemma PrimitiveScale.eval_le_one (h : PrimitiveScale v r p a) {u : ι → F}
    (hu : ∀ i, v (u i) ≤ 1) : v (a * p.eval₂ r u) ≤ 1 := by
  obtain ⟨q, hq⟩ := h.exists_lift
  let u' (i : ι) : v.valuationSubring := ⟨u i, hu i⟩
  change v (a * p.eval₂ r (v.valuationSubring.subtype ∘ u')) ≤ 1
  rw [← eval_lift hq]
  exact (eval u' q).property

end HomogContact

end OAI.NumberTheory.EffectiveVojta
