module

public import OAI.Analysis.Nonarchimedean.MvTate.Map
import OAI.Analysis.Nonarchimedean.ContractiveHom.Completion

/-!
# Evaluation on a closed polydisc

A contractive coefficient map to a complete target and a tuple in the closed
polydisc determine a unique contractive homomorphism. The proof extends
polynomial evaluation by continuity.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvTate

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S]
  [NormedCommRing T]

variable {r : σ → Radius}

theorem coeff_mul_monomial (d e : σ →₀ ℕ) (f : MvTate R r) (a : R) :
    coeff d (f * monomial e a) = if e ≤ d then coeff (d - e) f * a else 0 := by
  rw [coeff_def, toSeries_mul, toSeries_monomial, MvPowerSeries.coeff_mul_monomial, coeff_def]

theorem norm_mul_monomial_one (e : σ →₀ ℕ) (f : MvTate R r) :
    ‖f * monomial e 1‖ = ‖f‖ * weight r e := by
  classical
  apply le_antisymm
  · rw [norm_le_iff]
    intro d
    rw [coeff_mul_monomial]
    split
    next h =>
      obtain ⟨d, rfl⟩ := exists_add_of_le h
      rw [add_comm, add_tsub_cancel_right, mul_one, weight_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_coeff_le ..) (weight_pos ..).le
    next =>
      rw [norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (weight_pos ..).le
  · obtain ⟨d, hd⟩ := f.exists_norm_coeff_mul_weight_eq
    have h := norm_coeff_le (f * monomial e 1) (d + e)
    rw [coeff_mul_monomial, ite_eq_left le_add_self, add_tsub_cancel_right,
      mul_one, weight_add, ← mul_assoc, hd] at h
    exact h

@[simp] theorem norm_mul_X (i : σ) (f : MvTate R r) :
    ‖f * X i‖ = ‖f‖ * (r i : ℝ) := by simp [X, norm_mul_monomial_one]

theorem norm_monomial_add (d : σ →₀ ℕ) (a : R) (f : MvTate R r) (h : coeff d f = 0) :
    ‖monomial d a + f‖ = max ‖(monomial d a : MvTate R r)‖ ‖f‖ := by
  classical
  apply le_antisymm (isNonarchimedean_norm _ _)
  have hm : ‖(monomial d a : MvTate R r)‖ ≤ ‖monomial d a + f‖ := by
    rw [norm_monomial]
    have h' := norm_coeff_le (monomial d a + f) d
    rw [map_add, h, add_zero, coeff_monomial, ite_eq_left rfl] at h'
    exact h'
  refine max_le hm ?_
  have h' := isNonarchimedean_norm (-monomial d a) (monomial d a + f)
  rw [neg_add_cancel_left, norm_neg, max_eq_right hm] at h'
  exact h'

/-- Polynomial induction keeping exact Gauss norm control. -/
@[elab_as_elim] theorem induction_polynomial (r : σ → Radius)
    {motive : MvPolynomial σ R → Prop} (p : MvPolynomial σ R)
    (C : ∀ a, motive (MvPolynomial.C a))
    (add : ∀ p q,
      ‖ofMvPolynomial r (p + q)‖ = max ‖ofMvPolynomial r p‖ ‖ofMvPolynomial r q‖ →
      motive p → motive q → motive (p + q))
    (mul_X : ∀ p i, motive p → motive (p * MvPolynomial.X i)) :
    motive p := by
  induction p using MvPolynomial.induction_on'' with
  | C a => exact C a
  | monomial_add d a p hd _ hp hm =>
    refine add _ _ ?_ hm hp
    rw [map_add, ofMvPolynomial_monomial]
    apply norm_monomial_add
    rw [coeff_ofMvPolynomial]
    exact not_not.mp (mt MvPolynomial.mem_support_iff.mpr hd)
  | mul_X p i hp => exact mul_X p i hp

/-- Closed induction, with no loss on Gauss norm at the addition step. -/
@[elab_as_elim] theorem induction_on {motive : MvTate R r → Prop} (f : MvTate R r)
    (closed : IsClosed {f | motive f})
    (C : ∀ a, motive (C a))
    (add : ∀ f g, ‖f + g‖ = max ‖f‖ ‖g‖ → motive f → motive g → motive (f + g))
    (mul_X : ∀ f i, motive f → motive (f * X i)) : motive f := by
  refine denseRange_ofMvPolynomial.induction_on f closed fun p => ?_
  induction p using induction_polynomial (R := R) r with
  | C a => rw [ofMvPolynomial_C]; exact C a
  | add p q h hp hq => rw [map_add] at h ⊢; exact add _ _ h hp hq
  | mul_X p i hp => rw [map_mul, ofMvPolynomial_X]; exact mul_X _ _ hp

/-- Equality criterion. -/
theorem hom_ext {D : Type*} [NormedRing D] {f g : MvTate R r →+*₁ D}
    (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply ContractiveHom.ext
  intro t
  induction t using induction_on with
  | closed => exact isClosed_eq f.continuous g.continuous
  | C a => exact hC a
  | add _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul_X _ _ hx => rw [map_mul, map_mul, hx, hX]

variable [IsUltrametricDist S] (φ : R →+*₁ S) (x : σ → S) (hx : ∀ i, ‖x i‖ ≤ (r i : ℝ))

include hx in
theorem norm_eval₂Hom_le (p : MvPolynomial σ R) :
    ‖MvPolynomial.eval₂Hom φ.toRingHom x p‖ ≤ ‖ofMvPolynomial r p‖ := by
  induction p using induction_polynomial (R := R) r with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, ofMvPolynomial_C, norm_C]
    exact φ.norm_le a
  | add p q h hp hq =>
    rw [map_add, h]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max hp hq)
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, ofMvPolynomial_X, norm_mul_X]
    exact (norm_mul_le ..).trans (mul_le_mul hp (hx i) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace S]

include hx in
theorem exists_eval₂ :
    ∃ f : MvTate R r →+*₁ S,
      ∀ p, f (ofMvPolynomial r p) = MvPolynomial.eval₂Hom φ.toRingHom x p := by
  let : SeminormedRing (MvPolynomial σ R) :=
    .induced _ _ (ofMvPolynomial r)
  let i : MvPolynomial σ R →+*₁ MvTate R r :=
    ⟨(ofMvPolynomial r).toRingHom, fun _ => le_rfl⟩
  let f : MvPolynomial σ R →+*₁ S :=
    ⟨MvPolynomial.eval₂Hom φ.toRingHom x, norm_eval₂Hom_le φ x hx⟩
  have hi : Isometry i := fun _ _ => rfl
  exact ⟨_, f.extendOfDense_apply i hi denseRange_ofMvPolynomial⟩

/-- Evaluate on a closed disc. -/
def eval₂ : MvTate R r →+*₁ S :=
  (exists_eval₂ φ x hx).choose

@[simp] theorem eval₂_ofMvPolynomial (p : MvPolynomial σ R) :
    eval₂ φ x hx (ofMvPolynomial r p) = MvPolynomial.eval₂Hom φ.toRingHom x p :=
  (exists_eval₂ φ x hx).choose_spec p

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a := by
  rw [← ofMvPolynomial_C, eval₂_ofMvPolynomial, MvPolynomial.eval₂Hom_C]
  rfl

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C φ x hx _

@[simp] theorem eval₂_X (i : σ) : eval₂ φ x hx (X i) = x i := by
  rw [← ofMvPolynomial_X, eval₂_ofMvPolynomial, MvPolynomial.eval₂Hom_X']

theorem eval₂_monomial (d) (a : R) :
    eval₂ φ x hx (monomial d a) = φ a * ∏ i ∈ d.support, x i ^ d i := by
  simp [monomial_eq]

theorem hasSum_eval₂ (f : MvTate R r) :
    HasSum (fun d => φ (coeff d f) * ∏ i ∈ d.support, x i ^ d i) (eval₂ φ x hx f) := by
  simpa only [Function.comp_def, eval₂_monomial] using f.hasSum.map (eval₂ φ x hx) (map_continuous _)

theorem comp_eval₂ [IsUltrametricDist T] [CompleteSpace T] (ψ : S →+*₁ T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (fun i => ψ (x i)) (fun i => (ψ.norm_le _).trans (hx i)) := by
  apply hom_ext <;> simp

theorem eval₂_comp_restrict {s} (hrs : r ≤ s) :
    (eval₂ φ x hx).comp (restrict hrs) =
      eval₂ φ x (fun i => (hx i).trans (hrs i)) := by
  apply hom_ext <;> simp

theorem eval₂_comp_map [IsUltrametricDist T] (ψ : T →+*₁ R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_zero (h) :
    eval₂ (r := r) φ (fun _ => 0) h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_C_X [CompleteSpace R] (h) :
    eval₂ (C : R →+*₁ MvTate R r) X h = ContractiveHom.id (MvTate R r) := by
  apply hom_ext <;> simp

end OAI.Analysis.Nonarchimedean.MvTate
