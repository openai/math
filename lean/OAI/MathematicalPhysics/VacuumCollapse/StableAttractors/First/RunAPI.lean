module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The diagonal equivalence and elementary scale estimates

The converse to transfer (`of_run`) uses that our chosen ultrafilter has
a sequence of slots each outrunning any function of the previous slots.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Filter

attribute [local instance] Run.curr

/-! ## Running D suffices -/

private def fill {X : Type} {n : ℕ} (f : (Fin n → ℕ) → X) : ℋ X :=
  f (fun i => Growth.slot i Cur.n)

/-- Any frequent property P on this filter can be realized using finitely many
slots, by a sequence tending to the filter. -/
private def Rich {X : Type} (l : Filter X) : Prop :=
  ∀ (P : X → Prop), (∃ᶠ x in l, P x) →
    ∃ (n : ℕ) (f : (Fin n → ℕ) → X), Ev (P (fill f)) ∧
      ∀ (Q : X → Prop), (∀ᶠ x in l, Q x) → Ev (Q (fill f))

private theorem rich_pure {X : Type} (x : X) : Rich (pure x) :=
  fun _ h => ⟨0, fun _ => x, Ev.all (frequently_pure.mp h),
    fun _ h => Ev.all (eventually_pure.mp h)⟩

-- Add an atTop: the new slot lets us specialize each function
-- at a sufficiently late index (for transfer) still chosen from
-- an arbitrary cofinal set of indices (for realizing P).

private theorem Rich.stage {X A : Type} [Semiring A] [LinearOrder A]
    [IsStrictOrderedRing A] [FloorSemiring A] {l : Filter (A → X)} (r : Rich l) :
    Rich (l.bind fun x => atTop.map x) := by
  classical
  intro P h
  simp only [frequently_bind, frequently_map, frequently_atTop] at h
  obtain ⟨n, f, hp, hf⟩ := r _ h
  let pick (x : A → X) (k : A) := Classical.epsilon fun j => k ≤ j ∧ P (x j)
  have good : Ev (∀ k, k ≤ pick (fill f) k ∧ P (fill f (pick (fill f) k))) :=
    hp.mono fun h k => Classical.epsilon_spec (h k)

  refine ⟨n+1, fun z => let x := f (z ∘ Fin.castSucc); x (pick x (z (Fin.last n))), ?_, ?_⟩
  · exact good.mono fun h => (h (Growth.slot n Cur.n)).2
  intro Q hQ
  simp only [eventually_bind, eventually_map, eventually_atTop] at hQ
  let b (x : A → X) := Classical.epsilon fun k => ∀ j ≥ k, Q (x j)
  have hb : Ev (∀ j ≥ b (fill f), Q (fill f j)) :=
    (hf _ hQ).mono fun h => Classical.epsilon_spec h
  have slot : Ev (⌈b (fill f)⌉₊ ≤ Growth.slot n Cur.n) := by
    unfold Ev curU
    exact Growth.le_slot n (fun z => ⌈b (f z)⌉₊)
  evt [hb, good, slot]
  exact hb _ ((Nat.ceil_le.mp slot).trans (good _).1)

private theorem rich_trial : Rich Trial.tails :=
  -- Filter binds associate definitionally.
  (rich_pure Trial.mk).stage.stage.stage.stage.stage.stage

/-- If the property is eventual along every run, it is usual. -/
public theorem of_run {P : [Trial] → Prop}
    (h : ∀ [Run], Ev (fun [Cur] => @P Run.curr)) : UsuallyT P := by
  by_contra hn
  have hh : ∃ᶠ i in Trial.tails, ¬@P i := not_eventually.mp hn
  obtain ⟨_, f, hp, hf⟩ := rich_trial _ hh
  let : Run := ⟨fill f, hf _⟩
  exact Ev.not_iff.mp hp h

/-! ## Sizes -/

public section

section
variable [Trial]

theorem depth_pos : 0 < depth := Nat.succ_pos _
theorem alpha_pos : 0 < alpha := by unfold alpha; positivity
theorem one_le_bank : 1 ≤ bank := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem bank_pos : 0 < bank := lt_of_lt_of_le zero_lt_one one_le_bank

theorem exp_period : Real.exp period = 2 ^ per := by
  rw [period, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem freq_pos : 0 < freq := zero_lt_one.trans one_lt_freq

theorem period_eq : period = Real.log freq ^ 3 := by
  rw [freq, Real.log_exp, ← Real.rpow_mul_natCast period_pos.le]
  norm_num

end

theorem le_depth (k : ℕ) : UsuallyT (k ≤ depth) := by
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map]
  refine (eventually_ge_atTop k).mono fun _ h => ?_
  iterate 5
    refine Eventually.of_forall fun _ => ?_
  exact Nat.le_succ_of_le h

theorem le_bank_fun (f : Trial → ℝ) :
    UsuallyT (fun [t : Trial] => f {t with b := 0, p := 0} ≤ bank) := by
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map]
  refine Eventually.of_forall fun d => Eventually.of_forall fun c =>
    Eventually.of_forall fun a => Eventually.of_forall fun j => ?_
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (h.eventually (eventually_ge_atTop (f ⟨d, c, a, j, 0, 0⟩))).mono fun _ h =>
    Eventually.of_forall fun _ => h

theorem le_bank (r : ℝ) : UsuallyT (r ≤ bank) := le_bank_fun fun _ => r

theorem depth_le_bank : UsuallyT (↑depth ≤ bank) := le_bank_fun fun t => @depth t

variable [Run]

theorem depth_large (k : ℕ) : Ev (k ≤ depth) :=
  Run.ap (P := k ≤ depth) (le_depth k)

theorem bank_large (r : ℝ) : Ev (r ≤ bank) :=
  Run.ap (P := r ≤ bank) (le_bank r)

theorem bank_fun_le_log (f : ℝ → ℝ) : Ev (f bank ≤ Real.log freq) :=
  log_freq_big fun t => f (@bank t)

theorem N_log : N.Mag 0 (Real.log freq) := by
  constructor
  · intro c hc
    have h : Tendsto (fun i : Cur => @freq (@Run.curr _ i)) curU atTop :=
      tendsto_atTop.mpr freq_large
    have h' : Ev (‖Real.log freq‖ ≤ 1 * ‖freq ^ c‖) :=
      h.eventually ((isLittleO_log_rpow_atTop hc).bound zero_lt_one)
    evt [h']
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg freq_pos.le c)] at h'
  · apply Scale.Lo.of_ge
    evt [log_freq_big (fun _ => 1)] with h
    rw [Real.rpow_zero]
    exact h.trans (le_abs_self _)

/-- Anything determined before the last choice of the trial is automatically
subpower. -/
theorem N_prev {E : Type*} [Norm E] (f : Trial → E) :
    N.Bd 0 (f {Run.curr with p := 0}) :=
  N_log.1.mono_left ((log_freq_big (fun t => ‖f t‖)).mono fun h => h.trans (le_abs_self _))

theorem N_bank_fun {E : Type*} [Norm E] (f : ℝ → E) : N.Bd 0 (f bank) :=
  N_prev fun t => f (@bank t)

theorem N_bank : N.Mag 0 bank := by
  refine ⟨N_bank_fun id, Scale.Lo.of_ge (Ev.all ?_)⟩
  intro
  rw [Real.rpow_zero]
  exact one_le_bank.trans (le_abs_self _)

theorem N_depth : N.Mag 0 (Nat.cast (R := ℝ) depth) := by
  refine ⟨N_prev fun t => (@depth t : ℝ), Scale.Lo.of_ge (Ev.all ?_)⟩
  intro
  rw [Real.rpow_zero]
  exact (Nat.one_le_cast.mpr depth_pos).trans (le_abs_self _)

theorem N_period : N.Mag 0 period := by
  have h := N_log.pow 3
  rw [zero_mul] at h
  exact h.congr (Ev.all period_eq.symm)

theorem N_per : N.Mag 0 (Nat.cast (R := ℝ) per) := by
  have h2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h := N_period.div (N.const_mag h2)
  rw [sub_zero] at h
  exact h.congr (Ev.all (mul_div_cancel_right₀ _ h2))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
