module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Motor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVFrozen

/-!
# The temporal frequency

Combine the bounded intertwining error of the frames with freezing of
the spatial generator to obtain a reading of the time derivative on
the packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Ultra.Auction

open RM Micro Ultra Action WGeo
open scoped Matrix ComplexConjugate Real

section

variable {r : Rake} {t R tc p : ℝ}

theorem trims (hr : r.Tight p) (hp : 0 < p) (X : SOp WaveIx WaveIx) :
    r.matrix t ⊚ veil 45 p ⊚ X = r.matrix t ⊚ X := by
  have e : r.matrix t ⊚ MatOp.diag (shadeVal 45 p) = r.matrix t :=
    MatOp.ext fun j k => by
      rw [MatOp.mul_diag_get]
      by_cases h : (r.matrix t).get j k = 0
      · rw [h,zero_mul]
      rw [shadeVal_one hp (belt_mono hp _ (hr.matrix_support t j k h)), mul_one]
      decide
  rw [veil_eq, ← MatOp.mul_diag_assoc, e]

variable [StagePt]

abbrev chart (t p : ℝ) : Page.space.Sym WaveIx WaveIx :=
  ringSym (visor 45) p (fun x => Harness.ham (t,x))

theorem chart_sep (t p x ξ) {j i : WaveIx} (hne : j ≠ i) : chart t p x ξ j i = 0 := by
  rw [chart, ringSym, Matrix.smul_apply, Harness.ham, senseDiag,
    Matrix.diagonal_apply_ne _ hne, smul_zero]

/-- The reading at every packet frequency. -/
theorem chart_display (hr : r.Structured p R tc) (hp : 0 < p)
    (ht : |t - tc| ≤ 0.003 * R) :
    r.display t Prod.fst p (chart t p) =
      MatOp.diag (fun j : r.Label =>
        (hroot (bothMetric (t,r.center t j)) (r.side j) (r.mom t j) : ℂ)) := by
  refine MatOp.ext fun ⟨k,j⟩ ⟨l,i⟩ => ?_
  simp only [Rake.display_get, MatOp.diag_get]
  by_cases he : k = l
  · subst k
    by_cases hi : j = i
    · subst i
      simp only [unit_apply, ite_true, mul_one]
      rw [chart, ringSym, visor_one _, smul_inv_smul₀ hp.ne', one_smul,
        Harness.ham, senseDiag, Matrix.diagonal_apply_eq]
      rw [rad_smul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
      exact (belt_ratio hp).mp (radial_in (hr.freq_band _ ht _ _))
    · simp [hi, chart_sep _ _ _ _ hi]
  · simp [he]

end

variable [Request] [Design] [Scene]

section
variable [Yard] [UIdx]

/-- The difference in phase recovery, in analysis form. -/
def delay (r : Rake) (t : ℝ) {I : Type} (sg : I → Sense) :=
  (-Complex.I) • r.readDeriv t sg -
    MatOp.diag (fun j => (r.rayTau t (sg j.2) j.1 : ℂ)) ⊚ r.readFiber t sg

variable {r : Rake} {t : ℝ} {I : Type}

theorem synthesis_delay (sg : I → Sense) :
    (delay r t sg)† = Complex.I • (r.readDeriv t sg)† -
      (r.readFiber t sg)† ⊚ MatOp.diag (fun j => (r.rayTau t (sg j.2) j.1 : ℂ)) := by
  rw [delay, MatOp.dag_sub, MatOp.dag_smul, map_neg, Complex.conj_I, neg_neg, MatOp.dag_mul,
    MatOp.dag_diag]
  congr with j
  simp

theorem entry_delay_off (sg : I → Sense) {i j} (h : i ≠ j) :
    (delay r t sg).entry i j = 0 := by
  refine MatOp.ext fun _ _ => ?_
  simp only [delay, MatOp.entry_get, MatOp.sub_get, MatOp.smul_get, MatOp.diag_mul_get,
    Rake.readDeriv_get, Rake.readFiber_get, ite_eq_right h, deriv_const, MatOp.zero_get]
  simp

theorem entry_delay (sg : I → Sense) (i) :
    (delay r t sg).entry i i = (delay r t (Prod.fst : WaveIx → Sense)).entry (sg i,default)
      (sg i,default) := by
  refine MatOp.ext fun _ _ => ?_
  simp only [delay, MatOp.entry_get, MatOp.sub_get, MatOp.smul_get, MatOp.diag_mul_get,
    Rake.readDeriv_get, Rake.readFiber_get, ite_true]

variable [Stage] [Kit] {p R tc : ℝ}

abbrev reverseSides (r : Rake) :=
  MatOp.diag (fun j : r.Label => -((r.side j).val : ℂ))

theorem phase_delay (hr : r.Structured p R tc) (hp : 0 < p) (ht : |t - tc| ≤ 0.003 * R)
    (hg : ∀ z, bothMetric z = Yard.dome z) :
    delay r t (Prod.fst : WaveIx → Sense) =
      reverseSides r ⊚ (r.residual t -
        (r.matrix t ⊚ veil 45 p ⊚ sliceH t -
          r.display t Prod.fst p (chart t p) ⊚ r.matrix t)) := by
  rw [trims hr.toTight hp, Rake.residual, add_sub_assoc, sub_sub_cancel,
    chart_display hr hp ht, delay]
  refine MatOp.ext fun j k => ?_
  rw [MatOp.sub_get, MatOp.smul_get, MatOp.diag_mul_get, MatOp.diag_mul_get, MatOp.add_get,
    MatOp.diag_mul_get, MatOp.diag_mul_get, hg]
  change _ - (Ray.Ham Yard.dome (r.side j) t (r.center t j, r.mom t j) : ℂ) *
      (r.matrix t).get j k = _
  simp only [Ray.Ham, Rake.iSign, smul_eq_mul]
  cases r.side j <;> simp [Sense.val]
  ring

end

variable [Yard] {p R tc t : Hy ℝ}

theorem extend_delay {r : Hy Rake} {b : Budget} {d : Hy ℝ}
    (h : OMB b 1 1 (delay r t (Prod.fst : WaveIx → Sense)) d)
    {I : Type} [Fintype I] (sg : Hy (I → Sense)) :
    OMB b 1 1 (delay r t sg) d := by
  refine RMB.of_entry (w := 1) (z := 1) (fun i j => ?_)
  by_cases e : i = j
  · subst i
    exact (RMB.entry (w := 1) (z := 1) h (sg j,default) (sg j,default)).congr
      (.of_forall (entry_delay _ _).symm)
  exact RMB.zero.congr (.of_forall (entry_delay_off _ e).symm)

variable [Stage] [Kit] [RakeData] [SnapAPI] [Harness.Path]
  [Soft.Geo.Match] [RakeBasic] [RakeDynamics] [FreezeAPI]

theorem wave_delay (hp : RakeScale p R) (ht : Ev (|t - tc| ≤ 0.003 * R)) :
    OMB faint 1 1 (delay (rake p R tc) t (Prod.fst : WaveIx → Sense))
      ((rakeWidth p R)⁻¹) := by
  have pg := (taut hp).1
  have sx : Snap .space faint p p 1 128 1 (veil 45 p ⊚ sliceH t) (chart t p) := by
    have h := (Harness.Path.tension.roll t).left (visor_ring 45) pg 128
    simp only [one_mul, Real.rpow_one] at h
    exact (h.adjust pg .rfl .rfl le_rfl (by decide : 1 ≤ 2)).mono_budget (Budget.base_le _)
  have f := (FreezeAPI.snap hp ht (hp.p_pos.mono le_of_lt) pg
    (.of_forall le_rfl) (by aprice [pg]) sx Prod.fst Prod.fst
    (.of_forall (fun x ξ j i hn => congrArg Prod.fst (by_contra fun h => hn
      (chart_sep _ _ x ξ h))))).1
  have g : OMB faint 1 1 (reverseSides (rake p R tc)) 1 :=
    .of_mbd (.of_forall (MBd.diag zero_le_one (fun _ => by simp [Sense.abs_val])))
  have k : OMB faint 1 1 ((rake p R tc).residual t) ((rakeWidth p R)⁻¹) :=
    (RakeDynamics.residual hp tc t).trans (by aprice [pg, hp.R_pos, hp.R_le])
  refine RMB.congr ((g.mul (k.sub (f.trans ?_))).trans (by aprice [])) ?_
  · aprice [pg,hp.R_pos,hp.R_le]
  filter_upwards [RakeBasic.structured hp tc, hp.p_pos, ht, Soft.Geo.Match.both]
    with _ hr hp ht hg
  exact (phase_delay hr hp ht hg).symm

theorem providePhase : RakePhase where
  approx hp ht _ _ sg :=
    (extend_delay (wave_delay hp ht) sg).dag_one.congr (.of_forall (synthesis_delay _))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Loom.providePhase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
