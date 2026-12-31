module

public import OAI.AlgebraicGeometry.Langlands.CFF.Frame.Spec
import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness

/-! # Building a model by bounded completion -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

local notation "O" => affine (S : Set (Place k F))
open Real

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem Branch.eval_bounded (R : Place k F → ℝ) (f : O) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Branch K k F, b.InStar S R → ‖b.eval f‖ ≤ C := by
  obtain ⟨D, hD⟩ := (S.finite_toSet.image
    (fun w => exp (-R w) ^ w.ord f)).bddAbove
  refine ⟨max 1 D, le_max_left .., fun b hb => ?_⟩
  by_cases hf : (f : F) ∈ b.w.ring
  · rw [b.eval_of_mem hf]
    exact le_max_of_le_left (b.le_one _)
  have hw : b.w ∈ S := by_contra fun h => hf (mem_affine.mp f.2 _ h)
  have hn : (f : F) ≠ 0 := fun h => hf (h ▸ zero_mem _)
  rw [b.norm_eval hn]
  refine le_max_of_le_right ((?_ : _ ≤ exp (-R b.w) ^ b.w.ord f).trans
    (hD (mem_image_of_mem _ hw)))
  have he : exp (-R b.w) ≤ b.paramNorm :=
    (le_log_iff_exp_le (hb.1 hw)).mp (by
      simpa [Branch.length] using neg_le_neg (hb.2 hw))
  rw [b.w.mem, not_le] at hf
  rw [← neg_neg (b.w.ord f), zpow_neg, zpow_neg (exp _)]
  exact inv_anti₀ (by positivity)
    (zpow_le_zpow_left₀ (neg_nonneg.mpr hf.le) (exp_pos _).le he)

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A] in
private theorem pole_cap (Γ : Frame K S A) (x : Berk A) (w : Place k F) (hw : w ∈ S)
    {r : ℝ} (hr : 0 < r) (c : K) (hc : ‖c‖ = (exp (r * w.poleDegree))⁻¹) :
    (x (c • Γ.eval ⟨w.pole, w.pole_mem hw⟩) ≤ 1 ↔ Γ.leg w x ≤ r) ∧
    (x (c • Γ.eval ⟨w.pole, w.pole_mem hw⟩) < 1 ↔ Γ.leg w x < r) := by
  have hn : (0 : ℝ) < w.poleDegree := by exact_mod_cast w.poleDegree_pos
  have hx : 0 < max 1 (x (Γ.pole w)) := zero_lt_one.trans_le (le_max_left ..)
  have hs := one_lt_exp_iff.mpr (mul_pos hr hn)
  rw [Algebra.smul_def, map_mul, Berk.apply_algebraMap, hc,
    inv_mul_le_iff₀ (exp_pos _), inv_mul_lt_iff₀ (exp_pos _), mul_one,
    Frame.leg, div_le_iff₀ hn, div_lt_iff₀ hn, log_le_iff_le_exp hx,
    log_lt_iff_lt_exp hx, max_le_iff, max_lt_iff, and_iff_right hs.le, and_iff_right hs,
    Frame.pole, dite_eq_left hw]
  trivial

variable [IsAlgClosed K]

private def Small (S : Finset (Place k F)) (R : Place k F → ℝ) (c : K) (f : affine (S : Set (Place k F))) :
    Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A] (Γ : Frame K S A), Γ.star R = univ →
      ∀ x : Berk A, x (c • Γ.eval f) < 1

private theorem small (h : Strict K S R) (f : O) :
    ∃ c : K, c ≠ 0 ∧ Small S R c f := by
  obtain ⟨C, hC, he⟩ := Branch.eval_bounded (K := K) R f
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm K C
  have hp := (zero_lt_one.trans_le hC).trans hd
  refine ⟨d⁻¹, inv_ne_zero (norm_pos_iff.mp hp), ?_⟩
  intro A _ _ _ _ _ Γ hs x
  rw [Algebra.smul_def, map_mul, Berk.apply_algebraMap, norm_inv, inv_mul_lt_iff₀ hp, mul_one]
  have : x (Γ.eval f) ≤ C := by
    induction x using (Berk.denseRange_pt (K := K) (A := A)).induction_on
    · exact isClosed_le (Berk.continuous_eval _) continuous_const
    · rw [Berk.pt_apply, Γ.eval_branch]
      apply he
      rw [← Γ.pt_mem_star h, hs]
      trivial
  exact this.trans_lt hd

theorem exists_model (hr : Stability.Represents k K) (hs : S.Nonempty) (h : Strict K S R) :
    ∃ (A : AffinoidAlg K) (Γ : Frame K S A), Γ.Model R := by
  obtain ⟨t, ht⟩ := (finiteType_affine S.finite_toSet).out
  let x : S ⊕ t → O := Sum.elim
    (fun w => ⟨w.val.pole, w.val.pole_mem w.2⟩) Subtype.val
  have hx : Algebra.adjoin k (range x) = ⊤ :=
    top_unique (ht ▸ Algebra.adjoin_mono (fun f hf => ⟨.inr ⟨f, hf⟩, rfl⟩))
  choose c₁ hc₁ using show ∀ w : S, ∃ c : K,
      ‖c‖ = (exp (R w * w.val.poleDegree))⁻¹ by
    intro w
    obtain ⟨a, ha⟩ := (h _ w.2).2
    refine ⟨a ^ w.val.poleDegree, ?_⟩
    rw [norm_zpow, ha]
    apply (log_injOn_pos (by exact zpow_pos (exp_pos _) _) (by exact inv_pos.mpr (exp_pos _)))
    rw [log_zpow, log_exp, log_inv, log_exp]
    ring
  choose c₂ hne hc₂ using fun f : t => small h f.1
  obtain ⟨A, e, he⟩ := completes x hx (Sum.elim c₁ c₂) (by
    rintro (w|f)
    · rw [← norm_ne_zero_iff, Sum.elim_inl, hc₁]
      positivity
    · exact hne f)
  obtain ⟨Γ, rfl⟩ := Frame.of_eval e he.commutes hr hs
  have hstar : Γ.star R = univ := by
    refine eq_univ_of_forall (fun y w hw => ?_)
    rw [← (pole_cap Γ y w hw (h w hw).1 _ (hc₁ ⟨w, hw⟩)).1]
    exact (Affinoid.powerBounded_iff K _).mp (he.generates.power (.inl ⟨_, hw⟩)) y
  refine ⟨A, Γ, hr, hs, h, ?_, hstar, ?_, ?_⟩
  · exact he.generates.dense_of_subalgebra Γ.alg
      Γ.alg.algebraMap_mem (fun _ => Γ.alg.smul_mem (Γ.eval_mem _) _)
  · intro y hy
    apply Berk.mem_inner_of_gen he.generates
    rintro (w|f)
    · exact (pole_cap Γ y _ w.2 (h _ w.2).1 _ (hc₁ w)).2.mpr (hy _ w.2)
    · exact hc₂ f Γ hstar y
  intro B _ _ _ _ _ Δ hΔ
  refine he.lift _ Δ.commutes ?_
  intro i
  refine (Affinoid.powerBounded_iff K _).mpr fun y => ?_
  have hy : y ∈ Δ.star R := by rw [hΔ]; trivial
  cases i with
  | inl w => exact (pole_cap Δ y _ w.2 (h _ w.2).1 _ (hc₁ w)).1.mpr (hy _ w.2)
  | inr f => exact (hc₂ f Δ hΔ y).le

end OAI.AlgebraicGeometry.Langlands.CFF
