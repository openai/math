module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Ordinary shape and growth near the axis

Within a single world we also get `Axis` locally, using compactness on a
unit annulus and polynomial dependence on the logarithm. Consequently,
pointwise symbol estimates, all orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℝ}

theorem Axis.of_smooth {k : ℕ} {f : V 4 → E} (g : ℝ × V 4 → ℝ → E)
    (sm : ∀ x ∈ axisDom d, ∀ L, ContDiffAt ℝ ∞ (fun y => g y L) x)
    (poly : ∀ x ∈ axisDom d, P1 k (g x))
    (rep : ∀ p z, (p, z) ∈ axisDom d → 0 < p → f (sh p z) = g (p, z) (Real.log p))
    {d' : ℝ} (hd : d' < d) :
    Axis .base d' f := by
  let K := {x : ℝ × V 4 | 0 ≤ x.1 ∧ rz x.2 = 1 ∧
    |sh x.1 x.2 0| + 2 * rz (sh x.1 x.2) ≤ d'}
  have sub : K ⊆ axisDom d := by
    intro x hx
    exact ⟨hx.1, ann_zero_iff.mpr (by rw [hx.2.1]; norm_num), hx.2.2.trans_lt hd⟩
  have compact : IsCompact K := by
    refine (isCompact_closedBall 0 (max d 2)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_eq (continuous_rz.comp continuous_snd) continuous_const).inter
          (isClosed_le (((continuous_apply 0).comp continuous_sh).abs.add
            (continuous_const.mul (continuous_rz.comp continuous_sh))) continuous_const))
    · intro x hx
      simpa [Metric.mem_closedBall] using axisDom_norm (sub hx)
  have mem {p z} (hx : (p, z) ∈ axisDom d') : (p * rz z, sh (rz z)⁻¹ z) ∈ K := by
    obtain ⟨hp, _, ht⟩ := axisDom_normalize hx
    exact ⟨hp, by simpa [rz_sh_abs, abs_of_pos hx.2.1.rz_pos] using
      inv_mul_cancel₀ hx.2.1.rz_pos.ne', le_of_lt ht⟩
  let Q (x : (ℝ × V 4) × ℝ) := ∑ i ∈ Finset.range (k+1), P1.pw k i x.2 • g x.1 i
  have eqQ (x) (hx : x ∈ K) (L) : Q (x, L) = g x L := ((poly x (sub hx)).interp L).symm
  have chart : LogChart .base K Q := by
    apply LogChart.sum
    intro i hi
    refine (LogChart.coord.p1 (P1.pw_poly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).smul ?_
    exact LogChart.of_base fun _ hx =>
      .of_compact compact (fun _ hx => sm _ (sub hx) _) hx
  refine ⟨_, chart.pull (fun x =>
    let r := rz x.1.2
    ((x.1.1 * r, sh r⁻¹ x.1.2), x.2 + Real.log r)) ?_ ?_, ?_⟩
  · exact .of_forall (by
      intro i x hx u v
      exact ⟨_, mem hx, u + Real.log (rz x.2), v, fun t => Prod.ext rfl (add_right_comm u _ _)⟩)
  · intro γ _ x hx u hu
    have hp : TameAt γ (fun p => p) (x, u) := .id_prod (axis_bound hx) hu
    have hb : 1 ≲[γ] rz x.2 := ann_rz_bound (hx.mono fun h => h.2.1)
    have hr := hp.fst.snd.rz1 hb
    exact ((hp.fst.fst.mul1 hr).prodMk ((hr.inv1 hb).sh1 hp.fst.snd)).prodMk
      (hp.snd.add (hr.log1 hb))
  · exact .of_forall (by
      intro i p z hx hp
      have hr : 0 < rz z := hx.2.1.rz_pos
      rw [eqQ _ (mem hx), ← Real.log_mul hp.ne' hr.ne',
        ← rep _ _ (sub (mem hx)) (mul_pos hp hr), sh_sh, mul_inv_cancel_right₀ hr.ne'])

def AxisShape (d : ℝ) (f : V 4 → E) : Prop :=
  ∀ d' < d, Axis .base d' f

theorem Axis.world {β : Budget} {f : Hy (V 4 → E)} (hf : Axis β d f) :
    Ev (AxisShape d f) := by
  obtain ⟨g, hg, hr⟩ := hf
  obtain ⟨k, hp⟩ := hg.poly
  filter_upwards [hg.smooth, hp, hr] with i hs hp hr d' hd
  exact Axis.of_smooth _ (fun x hx L =>
    (hs x hx L).comp x (contDiffAt_id.prodMk contDiffAt_const)) hp hr hd

private theorem undo {s : ℝ} (hs : 0 < s) (hi : 1 ≤ s⁻¹)
    {f : V 4 → E} {n : ℕ} {z : V 4}
    (h : ContDiffAt ℝ n (fun y => f (sh s y)) (sh s⁻¹ z)) :
    jnorm n f z ≤ s⁻¹ ^ n * jnorm n (fun y => f (sh s y)) (sh s⁻¹ z) := by
  have hm : ‖shCLM s⁻¹‖ ≤ s⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [shCLM_apply, sh, norm_tx, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹)]
    exact max_le ((norm_le_pi_norm ..).trans (le_mul_of_one_le_left (norm_nonneg _) hi))
      (mul_le_mul_of_nonneg_left (norm_sp_le _) (by positivity))
  have := jnorm_comp_clm (shCLM s⁻¹) (y := z) h
  simp_rw [shCLM_apply, sh_sh_inv hs.ne'] at this
  exact this.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (max_le hi hm) _) (jnorm_nonneg ..))

theorem Axis.symbol {f : Hy (V 4 → E)} (hf : Axis .base d f) {ε : ℝ} (he : 0 < ε) (n : ℕ)
    {z : Hy (V 4)} (hz : Ev (punct d z)) :
    jnorm n f z ≲ rz z ^ (-(n : ℝ) - ε) := by
  have hp := hz.mono fun h => h.2
  by_cases hi : 1 ≲ rz z
  · have hj := ((hf.tame hz (Budget.base.of_bound hi)).jet n).bound
    have hc := hz.mono fun h => Real.rpow_le_rpow_of_nonpos h.2 h.1.rz.le
      (show -(n : ℝ) - ε ≤ 0 by linarith)
    have hp' : 0 < d := ev_const.mp (hz.mono fun h => h.1.pos)
    have hp'' : 0 < (d/2) ^ (-(n : ℝ) - ε) := by positivity
    ugrow [hj, hc, hp'']
  have hi' : rz z ≺ 1 := hi
  have huge : Huge 0 (rz z)⁻¹ := by
    intro c hc
    obtain ⟨a, ha⟩ := std_zero_iff.mp hc
    ugrow [ha, hp, hi']

  let b := Budget.subpow 0 (rz z)⁻¹
  have hl : Real.log (rz z) ≲[b] 1 := by simpa [Real.log_inv] using huge.log_subpow.neg
  have hj := ((hf.mono_budget b.base_le).eval (hz.mono fun h => axisDom_canon h) hp hl).jet n
  have less := Ev.and hp ((huge.one_lt).and hj.cd) |>.mono fun h =>
    undo h.1 h.2.1.le h.2.2
  have high := (huge.rpow_lt_rpow (.const (n : ℝ)) (.const (n + ε))).mpr
    (.of_forall (lt_add_of_pos_right _ he))
  have eq := hp.mono fun h => Real.inv_rpow h.le (n + ε)
  have high' : (rz z)⁻¹ ^ n ≺[b] rz z ^ (-(n : ℝ) - ε) := by
    simp only [Real.rpow_natCast] at high
    rw [show -(n : ℝ) - ε = -(n + ε) from by ring]
    have eq' := hp.mono fun h => Real.rpow_neg h.le (n + ε)
    ugrow [high, eq, eq']
  ugrow [less, hj.bound, high', Ev.of_forall (jnorm_nonneg n f z)]

theorem Axis.growth {f : V 4 → E} (hf : Axis .base d f) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∃ C > 0, ∀ z, punct d z → jnorm n f z ≤ C * rz z ^ (-(n : ℝ) - ε) := by
  obtain ⟨C, _, hp, hu⟩ := Budget.base.uniform (punct d) (jnorm n f)
    (fun z => rz z ^ (-(n : ℝ) - ε))
    (fun _ hz => Budget.base.of_bound (hf.symbol he n hz))
  obtain ⟨i, hp, hu⟩ := (hp.and hu).exists_point
  refine ⟨_, hp, fun z hz => (le_abs_self _).trans ?_⟩
  simpa only [abs_of_pos (Real.rpow_pos_of_pos hz.2 _)] using hu z hz

theorem AxisShape.growth {f : V 4 → E} (hf : AxisShape d f) {d' ε : ℝ}
    (hd : d' < d) (he : 0 < ε) (n : ℕ) :
    ∃ C > 0, ∀ z, punct d' z → jnorm n f z ≤ C * rz z ^ (-(n : ℝ) - ε) :=
  (hf d' hd).growth he n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
