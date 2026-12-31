module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Persistence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight

/-!
# Landing persistent statements

Across the compact iteration, persistent statements give us the
optical legacy and exterior shelter even at arbitrarily late steps.
We contribute a scheduling request and an environment test; for late
use this test includes bounds on a list of costs (e.g. to ensure
tameness of fixed real functions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open Stage Desk

variable [Request] [Design] [Forecast] [Block]

omit [Block] in
/-- If each standard power fits under the current frequency, the cost
has subpower growth on the stage scale. -/
private theorem subpower [Zoom] [Desk] (x : Hy ℝ)
    (h : ∀ k : ℕ, Ev (|x| ^ k ≤ here.X)) : x ≲[thin] 1 := by
  suffices x ≲[thin] stepR 0 by simpa only [stepR_zero] using this
  apply thin_close
  intro q hq
  obtain ⟨k, hk⟩ := exists_nat_gt (xw 0 / -q)
  have hk0 : (0 : ℝ) < k := (div_pos (xw_pos _) (neg_pos.mpr hq)).trans hk
  have qk : q < -xw 0 / k := by
    rw [lt_div_iff₀ hk0, ← neg_lt_neg_iff, neg_neg, ← neg_mul, mul_comm]
    exact (div_lt_iff₀ (neg_pos.mpr hq)).mp hk
  refine Budget.Bound.trans ?_ (stepR_thin_iff.mpr qk.le)
  refine Budget.Bound.of_abs_le ?_
  filter_upwards [X_eq, h k] with u eq le
  rw [abs_of_pos (stepR_pos _)]
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (stepR_pos _).le
    (Nat.cast_pos.mp hk0).ne').mp ?_
  rw [eq] at le
  rwa [stepR_eq, ← Real.rpow_mul_natCast Zoom.pos.le,
    div_mul_cancel₀ _ hk0.ne', ← stepR_eq]

/-- One reserve and one environment test suffice for a persistent statement. -/
theorem Persists.request {P : [Zoom] → Port → Prop} (h : Persists P) :
    ∃ r : Reserve, ∃ t : EnvTest,
      (∀ [Play], r.Honored → ∀ l e, Play.AllOK t l e) ∧
      (∀ [Script] [Zoom] [Desk] [Compact] [Scenario], Ev (t Scenario.point) → P scenario) := by
  obtain ⟨test, ht, c, hc⟩ := h.later
  choose a ha using fun n => moderate_iff.mp (c.moderate n)
  let b (n : ℕ) : Hy ℝ := c.cost n / d ^ a n
  let wear (j : ℕ) : Hy ℝ := |b j.unpair.1| ^ j.unpair.2
  let r : Reserve :=
    { bound := fun [_] _ _ j => wear j
      startup := by
        intro l j
        filter_upwards [ha j.unpair.1] with u h
        refine (pow_le_one₀ (abs_nonneg (b j.unpair.1)) ?_).trans l.one_lt_start.le
        have pos := Real.rpow_pos_of_pos d_pos (a j.unpair.1)
        unfold b
        rw [abs_div, abs_of_pos pos, div_le_one pos]
        rw [stepR_eq] at h
        exact h }
  let ok : EnvTest := fun p => @test p.world ∧
    ∀ j ≤ p.mark.ready, @wear j p.world ≤ p.mark.X
  refine ⟨r, ok, ?_, ?_⟩
  · intro _ honored l e
    filter_upwards [ht, honored] with u yes all i hi
    exact ⟨yes, all l i hi⟩
  intro _ z _ _ _ good
  by_cases hl : Late
  case neg =>
    have e := Scenario.zoom hl
    subst z
    have : scenario = standard := by
      unfold scenario standard
      rw [ite_eq_right hl]
      congr
      funext u
      exact Scenario.actual hl
    rw [this]
    exact h.early
  let := Scenario.calendar
  apply hc
  · constructor
    · exact ite_eq_left hl
    · have hs := Calendar.scale_read.exactPrice_iff.mp Calendar.stamp_scale.exactPrice
      rw [Calendar.dw_late hl] at hs
      simpa only [stepR_zero] using! hs
  · exact good.mono (fun h => h.1)
  intro n
  have pwr (k : ℕ) : Ev (|Calendar.visit (b n)| ^ k ≤ here.X) := by
    filter_upwards [rich (n.pair k), good] with u hr ho
    simpa only [wear, Nat.unpair_pair] using! ho.2 (n.pair k) hr
  have sub := subpower _ pwr
  have hd : Calendar.visit d ^ a n ≲[thin] 1 := by
    obtain ⟨rd, stamp⟩ := Calendar.read_power (a n)
    have hp := rd.price_iff.mp stamp.price
    simpa only [Calendar.dw_late hl, zero_mul, stepR_zero] using hp
  have le := sub.mul hd
  simp only [mul_one] at le
  refine Budget.Bound.trans ?_ le
  refine .of_abs_le (.of_forall (fun [_] => ?_))
  exact le_of_eq (congrArg abs
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos Calendar.visit_d_pos (a n)).ne').symm)

/-! ## Our specific request -/

variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

/-- Persistence of all three parts of the legacy. -/
class Estate : Prop where
  persists : Persists (fun p => p.Safe ∧ p.OpticSafe ∧ p.Recorded)

namespace Estate
variable [Estate]

def reserve : Reserve := persists.request.choose
def test : EnvTest := persists.request.choose_spec.choose

stage_reserve reserve
stage_ok test

variable [Script]

theorem available [test.Read] [Zoom] [Desk] [Compact] [Scenario] :
    scenario.Safe ∧ scenario.OpticSafe ∧ scenario.Recorded :=
  persists.request.choose_spec.choose_spec.2
    (Scenario.point_good.mono (fun h => test.Read.get _ h))

theorem stable [test.Read] : Stable where
  safe _ := available.1
  optic _ := available.2.1

theorem stableBook [test.Read] : Legacy.StableBook where
  recorded _ := available.2.2

variable [Agenda] [reserve.Filed] [Play] [Grants]

omit [Script] in
private theorem ok : ∀ l e, Play.AllOK test l e :=
  persists.request.choose_spec.choose_spec.1
    (Grants.reserve reserve reserve.Filed.mem)

theorem main [MainEnv] : test.Main := ⟨ok _ _⟩

theorem disk [DiskEnv] : test.Disk := ⟨fun _ => ok _ _⟩

end Estate

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.Estate.stable
  SmoothBranching.ADS.Ext.Harbor.Estate.stableBook
  SmoothBranching.ADS.Ext.Harbor.Estate.main
  SmoothBranching.ADS.Ext.Harbor.Estate.disk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
