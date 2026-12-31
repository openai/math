module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction

/-!
# Recurrence implies invariance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action

open scoped Ac


open TimeGroup Filter Topology

variable {R : Arith} [R.Coherent] {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {s : Sample P G} (hs : s.Action) {A : R.Bundle} {X Y : A.Cut}

include hs

theorem clear_of_limit {I : Type*} {l : Filter I} [l.NeBot] {z : I → TimeGroup G}
    (hx : s.Core A X) (hz : Tendsto (fun i => (z i).1.toAdd) l atBot)
    (hy : Tendsto (fun i => s.act A (z i) X) l (𝓝 Y)) : A.Clear X := by
  have hY : s.Core A Y := (hs.closed A).mem_of_tendsto hy (.of_forall fun _ => hx.act_core _)
  have hr : rk Y = rk X := tendsto_nhds_unique ((continuous_rk.tendsto _).comp hy) <| by
    simpa only [Function.comp_def, hs.rk_act hx] using tendsto_const_nhds
  let f z := rk (s.act A z X ⊓ Y)
  have hz' : Tendsto z l (comap scale (𝓝 0)) :=
    tendsto_comap_iff.mpr (Real.tendsto_exp_atBot.comp hz)
  have h : (⨅ z, f z) = rk Y := by
    simpa only [inf_idem] using tendsto_nhds_unique ((hs.tendsto_rk_inf hx hY.visible).comp hz')
      ((continuous_rk.tendsto _).comp ((lipschitz_rk_inf.continuous.tendsto (Y,Y)).comp
        (hy.prodMk_nhds tendsto_const_nhds)))
  have hall z : s.act A z X = Y := by
    have hl : rk Y ≤ f z := by
      rw [← h]
      exact ciInf_le ⟨0,by rintro _ ⟨z,rfl⟩; exact rk_nonneg (s.act A z X ⊓ Y)⟩ _
    refine Eq.trans ?_ (eq_of_le_of_rk_ge inf_le_right hl)
    exact (eq_of_le_of_rk_ge inf_le_left ((hs.rk_act hx z).le.trans (hr.ge.trans hl))).symm
  exact hs.clear_of_fixed hx fun w => (hall w).trans ((hall 1).symm.trans hx.act_one)

theorem clear_of_fixed_nonzero (hx : s.Core A X) {z : TimeGroup G} (hn : z.1 ≠ 1)
    (hf : s.act A z X = X) : A.Clear X := by
  obtain ⟨y,hy,h⟩ : ∃ y : TimeGroup G, y.1.toAdd < 0 ∧ s.act A y X = X := by
    rcases lt_or_gt_of_ne (show z.1.toAdd ≠ 0 from hn) with hz|hz
    · exact ⟨z,hz,hf⟩
    · refine ⟨z⁻¹,neg_neg_of_pos hz,?_⟩
      simpa only [mul_inv_cancel,hx.act_one,hf] using (hs.act_mul hx z z⁻¹).symm
  have hpow (n : ℕ) : s.act A (y^n) X = X := by
    induction n with
    | zero => simpa only [pow_zero] using hx.act_one
    | succ n ih => rw [pow_succ,hs.act_mul hx,ih,h]
  have ht : Tendsto (fun n : ℕ => (y ^ n).1.toAdd) atTop atBot := by
    simpa using tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hy
  exact hs.clear_of_limit hx ht (by simp only [hpow]; exact tendsto_const_nhds)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action
