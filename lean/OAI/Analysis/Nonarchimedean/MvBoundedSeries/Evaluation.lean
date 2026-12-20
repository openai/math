module

public import OAI.Analysis.Nonarchimedean.MvBoundedSeries.Restriction
public import OAI.Analysis.Nonarchimedean.MvTate.Evaluation

/-!
# Evaluation of bounded series on the open unit polydisc

A finite tuple of elements with norm strictly below one gives an evaluation
map by restriction to a smaller closed polydisc. Decomposition into a constant
and multiples of the variables gives uniqueness among contractive maps.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem coeff_mul_X (d) (f : MvBoundedSeries σ R) (i : σ) :
    coeff d (f * X i) =
      if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) f else 0 := by
  rw [coeff_def, toSeries_mul, X, toSeries_monomial, MvPowerSeries.coeff_mul_monomial]
  simp [coeff_def]

theorem decompose [Fintype σ] (f : MvBoundedSeries σ R) :
    ∃ g : σ → MvBoundedSeries σ R, (∀ i, ‖g i‖ ≤ ‖f‖) ∧
      f = C (constantCoeff f) + ∑ i, g i * X i := by
  classical
  have h (d : σ →₀ ℕ) :
      ∃ j : Option σ, d ≠ 0 → ∃ i, j = some i ∧ Finsupp.single i 1 ≤ d := by
    by_cases hd : d = 0
    · exact ⟨none, fun h => (h hd).elim⟩
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      exact ⟨some i, fun _ => ⟨i, rfl,
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩⟩
  choose j hj using h
  let a i d := if j (d + Finsupp.single i 1) = some i then coeff (d + Finsupp.single i 1) f else 0
  have ha i d : ‖a i d‖ ≤ ‖f‖ := by
    unfold a; split
    · exact norm_coeff_le ..
    · simp
  refine ⟨fun i => ofCoeff _ ⟨_, ha i⟩, fun i => norm_le_iff.mpr (ha i), ?_⟩
  ext d
  rw [map_add, coeff_C, map_sum]
  split
  · subst d; simp [coeff_zero_eq]
  next hd =>
    obtain ⟨i, hi, hle⟩ := hj d hd
    rw [zero_add, Finset.sum_eq_single i, coeff_mul_X, ite_eq_left hle, coeff_ofCoeff]
    · simp [a, tsub_add_cancel_of_le hle, hi]
    · intro k _ hk
      rw [coeff_mul_X]
      split
      next hk' =>
        rw [coeff_ofCoeff]
        simp [a, tsub_add_cancel_of_le hk', hi, Ne.symm hk]
      rfl
    · simp

variable [Finite σ]

open IsUltrametricDist

private theorem norm_step (f g : MvBoundedSeries σ R →+*₁ S)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hC : ∀ a, ‖f (C a) - g (C a)‖ ≤ c * ‖a‖)
    (hX : ∀ i, ‖f (X i) - g (X i)‖ ≤ c)
    (t : Radius) (ht : ∀ i, ‖f (X i)‖ ≤ t)
    (h : ∀ s, ‖f s - g s‖ ≤ b * ‖s‖)
    (s : MvBoundedSeries σ R) :
    ‖f s - g s‖ ≤ max c (b * t) * ‖s‖ := by
  let := Fintype.ofFinite σ
  obtain ⟨a, ha, hs⟩ := s.decompose
  conv_lhs => rw [hs]
  rw [map_add, map_add, map_sum, map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (hC _).trans (mul_le_mul (le_max_left ..) (constantCoeff.norm_le _)
      (norm_nonneg _) (le_max_of_le_left hc))
  · apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (le_max_of_le_left hc) (norm_nonneg _))
    intro i _
    rw [map_mul, map_mul, ← sub_add_sub_cancel (f (a i) * _) (g (a i) * f (X i)) _,
      ← sub_mul, ← mul_sub]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))

    · calc
        _ ≤ (b * ‖s‖) * t := mul_le_mul
          ((h _).trans (mul_le_mul_of_nonneg_left (ha _) hb)) (ht _)
          (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
        _ ≤ _ := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul ((hX i).trans (le_max_left ..)) ((g.norm_le _).trans (ha _))
        (norm_nonneg _) (le_max_of_le_left hc)

/-- Two maps are close provided they are close on constants and variables
and the first sends variables to elements of norm strictly less than one. -/
theorem norm_sub_le_of_lt (f g : MvBoundedSeries σ R →+*₁ S)
    (hf : ∀ i, ‖f (X i)‖ < 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ a, ‖f (C a) - g (C a)‖ ≤ c * ‖a‖)
    (hX : ∀ i, ‖f (X i) - g (X i)‖ ≤ c)
    (s : MvBoundedSeries σ R) :
    ‖f s - g s‖ ≤ c * ‖s‖ := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hf
  have h (n : ℕ) (a) : ‖f a - g a‖ ≤ max c ((t : ℝ)^n) * ‖a‖ := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, sub_eq_add_neg]
      exact ((norm_add_le_max ..).trans (max_le (f.norm_le _) ((norm_neg _).trans_le (g.norm_le _)))).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_right ..))
    | succ n ih =>
      apply (norm_step f g hc (le_max_of_le_left hc) hC hX t ht' ih a).trans
      rw [pow_succ, max_mul_of_nonneg _ _ t.2.le, ← max_assoc,
        max_eq_left (mul_le_of_le_one_right hc ht.le)]
  have m := ((tendsto_const_nhds (x := c)).max
    (tendsto_pow_atTop_nhds_zero_of_lt_one t.2.le ht)).mul_const ‖s‖
  rw [max_eq_left hc] at m
  exact ge_of_tendsto m (Filter.Eventually.of_forall fun n => h n s)

theorem hom_ext {f g : MvBoundedSeries σ R →+*₁ S}
    (hf : ∀ i, ‖f (X i)‖ < 1)
    (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply ContractiveHom.ext
  intro s
  have h := norm_sub_le_of_lt f g hf le_rfl (by simp [hC]) (by simp [hX]) s
  simpa [sub_eq_zero] using h

variable [CompleteSpace S] (φ : R →+*₁ S) (x : σ → S) (hx : ∀ i, ‖x i‖ < 1)

include hx in
theorem exists_eval₂ :
    ∃ f : MvBoundedSeries σ R →+*₁ S, (∀ a, f (C a) = φ a) ∧ (∀ i, f (X i) = x i) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hx
  refine ⟨(MvTate.eval₂ (r := fun _ => t) φ x ht').comp (restrict (fun _ => ht)), ?_⟩
  simp

/-- Map coefficients by `φ` and evaluate the resulting series at `x`. -/
def eval₂ : MvBoundedSeries σ R →+*₁ S := (exists_eval₂ φ x hx).choose

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  (exists_eval₂ φ x hx).choose_spec.1 a

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C ..

@[simp] theorem eval₂_X (i : σ) : eval₂ φ x hx (X i) = x i :=
  (exists_eval₂ φ x hx).choose_spec.2 i

theorem eval₂_comp_restrict {r : σ → Radius} (hr : ∀ i, r i < 1)
    (h : ∀ i, ‖x i‖ ≤ (r i : ℝ)) :
    (MvTate.eval₂ φ x h).comp (restrict hr) = eval₂ φ x (fun i => (h i).trans_lt (hr i)) := by
  apply hom_ext
  · intro i; simp; exact (h i).trans_lt (hr i)
  · simp
  · simp

theorem eval₂_comp_ofTate :
    (eval₂ φ x hx).comp ofTate = MvTate.eval₂ φ x (fun i => (hx i).le) := by
  apply MvTate.hom_ext <;> simp

@[simp] theorem eval₂_ofTate (f : MvTate R 1) :
    eval₂ φ x hx (ofTate f) = MvTate.eval₂ φ x (fun i => (hx i).le) f :=
  DFunLike.congr_fun (eval₂_comp_ofTate φ x hx) f

theorem eval₂_monomial (d) (a : R) :
    eval₂ φ x hx (monomial d a) = φ a * ∏ i ∈ d.support, x i ^ d i := by
  rw [← ofTate_monomial, eval₂_ofTate, MvTate.eval₂_monomial]

theorem hasSum_eval₂ (f : MvBoundedSeries σ R) :
    HasSum (fun d => φ (coeff d f) * ∏ i ∈ d.support, x i ^ d i) (eval₂ φ x hx f) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hx
  rw [← eval₂_comp_restrict φ x (r := fun _ => t) (fun _ => ht) ht', ContractiveHom.comp_apply]
  simpa only [coeff_restrict] using
    MvTate.hasSum_eval₂ (r := fun _ => t) φ x ht' (restrict (fun _ => ht) f)

theorem comp_eval₂ [CompleteSpace T] (ψ : S →+*₁ T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (fun i => ψ (x i)) (fun i => (ψ.norm_le _).trans_lt (hx i)) := by
  apply hom_ext
  · intro i; simp; exact (ψ.norm_le _).trans_lt (hx i)
  · simp
  · simp

theorem eval₂_comp_map (ψ : T →+*₁ R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp [hx]

@[simp] theorem eval₂_zero (h) :
    eval₂ (σ := σ) φ (fun _ => 0) h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
