module

public import OAI.ArithmeticGeometry.Langlands.NA.Ultra
public import OAI.AlgebraicGeometry.Langlands.TateAlg.Tate
public import Mathlib.Data.Finsupp.MonomialOrder

/-!
# Last maximal coefficient of a strict series
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

open Filter Topology IsUltrametricDist
open scoped MonomialOrder

variable {σ A : Type*} [NormedCommRing A] [IsUltrametricDist A]

lemma finite_coeff_ge (x : TateAlg σ A) {r : ℝ} (hr : 0 < r) :
    {d | r ≤ ‖coeff d x‖}.Finite := by
  have h : ∀ᶠ d in cofinite, ‖coeff d x‖ < r :=
    x.tendsto_coeff.norm.eventually (gt_mem_nhds (by simpa using hr))
  simpa [Filter.Eventually, mem_cofinite, Set.compl_ofPred] using h

lemma exists_norm_coeff_eq (x : TateAlg σ A) : ∃ d, ‖coeff d x‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : {d | ‖x‖ / 2 ≤ ‖coeff d x‖}.Nonempty := by
    obtain ⟨d, hd⟩ := not_forall.mp (mt norm_le_iff.mpr (half_lt_self hn).not_ge)
    exact ⟨d, (not_le.mp hd).le⟩
  obtain ⟨d, hd, hd'⟩ := Set.exists_max_image _ (fun i => ‖coeff i x‖)
    (x.finite_coeff_ge (half_pos hn)) hs
  refine ⟨d, le_antisymm (norm_coeff_le ..) (norm_le_iff.mpr fun i => ?_)⟩
  rcases le_total (‖x‖ / 2) ‖coeff i x‖ with h | h
  · exact hd' i h
  · exact h.trans hd

lemma norm_lt_iff {x : TateAlg σ A} {r : ℝ} : ‖x‖ < r ↔ ∀ d, ‖coeff d x‖ < r := by
  refine ⟨fun h d => (norm_coeff_le x d).trans_lt h, fun h => ?_⟩
  obtain ⟨d, he⟩ := x.exists_norm_coeff_eq
  exact he ▸ h d

variable (m : MonomialOrder σ)

/-- `i` is the last exponent attaining the norm in `x`. -/
structure Last (x : TateAlg σ A) (i : σ →₀ ℕ) : Prop where
  pos : 0 < ‖x‖
  eq : ‖coeff i x‖ = ‖x‖
  lt : ∀ d, i ≺[m] d → ‖coeff d x‖ < ‖x‖

lemma exists_last {x : TateAlg σ A} (hx : x ≠ 0) : ∃ i, Last m x i := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨d, hd⟩ := x.exists_norm_coeff_eq
  obtain ⟨i, hi, hi'⟩ := Set.exists_max_image _ m.toSyn (x.finite_coeff_ge hp) ⟨d, hd.ge⟩
  exact ⟨i, hp, le_antisymm (norm_coeff_le ..) hi, fun j hj =>
    lt_of_not_ge fun h => hj.not_ge (hi' j h)⟩

namespace Last

open ArithmeticGeometry.Langlands

variable {m} {x y : TateAlg σ A} {i j : σ →₀ ℕ}

private lemma coeff_mul_lt (hx : Last m x i) (hy : Last m y j)
    (a b : σ →₀ ℕ) (hab : i + j ≼[m] a + b) (hne : (a, b) ≠ (i, j)) :
    ‖coeff a x * coeff b y‖ < ‖x‖ * ‖y‖ := by
  refine (norm_mul_le ..).trans_lt ?_
  by_cases ha : i ≺[m] a
  · exact (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (hx.lt a ha) hy.pos)
  have hb : j ≺[m] b := by
    rw [map_add, map_add] at hab
    by_contra! h
    replace ha := not_lt.mp ha
    have ha' := ha.eq_or_lt.resolve_right fun hh => hab.not_gt (add_lt_add_of_lt_of_le hh h)
    have hb' := h.eq_or_lt.resolve_right fun hh => hab.not_gt (add_lt_add_of_le_of_lt ha hh)
    exact hne (Prod.ext (m.toSyn.injective ha') (m.toSyn.injective hb'))
  exact (mul_le_mul_of_nonneg_right (norm_coeff_le ..) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left (hy.lt b hb) hx.pos)

lemma coeff_mul_sub_lt (hx : Last m x i) (hy : Last m y j) :
    ‖coeff (i + j) (x * y) - coeff i x * coeff j y‖ < ‖x‖ * ‖y‖ := by
  classical
  rw [coeff_mul]
  refine NA.sum_sub_single_lt (i := (i,j)) (mul_pos hx.pos hy.pos)
    (Finset.mem_antidiagonal.mpr rfl) fun a ha hne => ?_
  exact coeff_mul_lt hx hy _ _ (by rw [Finset.mem_antidiagonal.mp ha]) hne

lemma mul (hx : Last m x i) (hy : Last m y j)
    (h : ‖coeff i x * coeff j y‖ = ‖x‖ * ‖y‖) :
    ‖x * y‖ = ‖x‖ * ‖y‖ ∧ Last m (x * y) (i + j) := by
  classical
  have he : ‖coeff (i + j) (x * y)‖ = ‖x‖ * ‖y‖ :=
    (NA.norm_eq ((hx.coeff_mul_sub_lt hy).trans_eq h.symm)).trans h
  have hn := le_antisymm (norm_mul_le x y) (he.ge.trans (norm_coeff_le ..))
  refine ⟨hn, hn.symm ▸ mul_pos hx.pos hy.pos, he.trans hn.symm, fun d hd => ?_⟩
  rw [coeff_mul, hn]
  refine NA.sum_lt (mul_pos hx.pos hy.pos) ?_
  intro a ha
  replace ha := Finset.mem_antidiagonal.mp ha
  exact coeff_mul_lt hx hy _ _ (ha.symm ▸ hd.le) (by
    change a ≠ _
    rintro rfl
    exact hd.ne (congrArg _ ha))

end Last

instance [NormMulClass A] : NormMulClass (TateAlg σ A) where
  norm_mul x y := by
    obtain rfl | hx := eq_or_ne x 0
    · simp
    obtain rfl | hy := eq_or_ne y 0
    · simp
    let : LinearOrder σ := by
      letI := IsWellOrder.linearOrder (@WellOrderingRel σ)
      exact (inferInstance : LinearOrder σᵒᵈ)
    have : WellFoundedGT σ := IsWellOrder.wf (r := @WellOrderingRel σ)
    obtain ⟨i, hi⟩ := exists_last MonomialOrder.lex hx
    obtain ⟨j, hj⟩ := exists_last MonomialOrder.lex hy
    exact (hi.mul hj (by rw [norm_mul, hi.eq, hj.eq])).1

end OAI.AlgebraicGeometry.Langlands.TateAlg
