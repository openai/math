module

public import OAI.NumberTheory.BSD.C02.Compare.Bench
public import OAI.NumberTheory.BSD.C02.Mark.Canvas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter Topology
open scoped RankCircuits

variable {B : Bench} {R : Run B} {v : B.V} {l : Gear} {I : Type 1}

@[implicit_reducible]
def Trial.cv (T : Trial R v l I) : Canvas I (B.K v) where
  U := T.uf
  tariff i := B.tariff v l (T.time i)
  na _ := not_false
  price i := R.price v l (T.atIdx i)

abbrev Run.cv (R : Run B) (v : B.V) (l : Gear) (s : R.sample v) :=
  (R.trial v l s).cv

private theorem approxLog {K : Type} [NormedField K]
    (x : K) (hx : 1 < ‖x‖) (s r : ℝ) (hr : 0 < r) :
    ∃ y : Kˣ, r * Real.log ‖(y:K)‖ ≤ s ∧
      r * Real.log ‖((y⁻¹ : Kˣ):K)‖ ≤ -s + r * Real.log ‖x‖ := by
  let z := r * Real.log ‖x‖
  have hz : 0 < z := mul_pos hr (Real.log_pos hx)
  let n := ⌊s / z⌋
  refine ⟨Units.mk0 (x ^ n) (zpow_ne_zero _ (norm_pos_iff.mp (one_pos.trans hx))), ?_⟩
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv, norm_zpow, Real.log_inv, Real.log_zpow]
  rw [mul_neg, mul_left_comm]
  exact ⟨(le_div_iff₀ hz).mp (Int.floor_le _), by
    linarith [(div_lt_iff₀ hz).mp (Int.lt_floor_add_one (s/z))]⟩

namespace Trial

variable (T : Trial R v l I)

theorem tendsto_lam : Tendsto (fun i => (T.cv.tariff i).lam) T.uf (𝓝 0) :=
  tendsto_const_nhds.div_atTop (B.tendsto_rate.comp T.tendsto_time)

/-- Scalars have negligible weight for each fixed element. -/
theorem weigh_const (x : B.K v) : T.cv.Weigh (fun _ => x) 0 := by
  by_cases hx : x = 0
  · subst x; exact T.cv.weigh_zero 0
  intro d hd
  filter_upwards [(T.tendsto_lam.mul_const (Real.log ‖x‖)).eventually_le_const
    (by simpa using hd)] with i hi
  rw [HeckeWeil.T.Tariff.scalar_of_ne _ hx]
  exact WithBot.coe_le_coe.mpr hi

instance : T.cv.toAtmos.Air where
  rat _ := T.weigh_const _
  rich s := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm (B.K v)
    choose y hy hz using fun i => approxLog x hx s _ (T.cv.tariff i).pos
    refine ⟨y, ?_, ?_⟩
    · intro d hd
      apply Eventually.of_forall
      intro i
      rw [HeckeWeil.T.Tariff.scalar_of_ne _ (Units.ne_zero _)]
      exact WithBot.coe_le_coe.mpr ((hy i).trans hd.le)
    · intro d hd
      filter_upwards [((T.tendsto_lam.mul_const (Real.log ‖x‖)).const_add (-s)).eventually_le_const
        (by simpa using hd)] with i hi
      rw [HeckeWeil.T.Tariff.scalar_of_ne _ (Units.ne_zero _)]
      exact WithBot.coe_le_coe.mpr ((hz i).trans hi)

end Trial
end OAI.NumberTheory.BSD.C02
