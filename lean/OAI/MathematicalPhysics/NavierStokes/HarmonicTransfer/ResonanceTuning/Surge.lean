module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Seed
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coupling.Spec
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wave
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Active surge

In the mismatch through quadratic degree, noncritical components of
the error pressure are negligible *as inputs to the quad*. Thus we may
use an active leading pressure. For narrow pressure we can also discard
all nonresonant error pressure. The quality of approximation requires
both bounds in the error pressure box.

This reduction is what enables detailed coupling calculations:
* active support severely limits the pairs contributing on critical lines
* at controllers we have exactly the seeded waves
* we have small linear mismatch
* we know the resonance samples
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField Binding Time
open Frozen (disp)
open scoped FastPack

variable [Capacity] {w : Width} {l : Label}

/-- Labels of the surge that may be leading. -/
def Kept : Width → Label → Prop
  | .wide => trios.Critical
  | .narrow => trios.Resonant

lemma Kept.critical (h : Kept w l) : trios.Critical l := by
  cases w
  · exact (show trios.Resonant _ from h).selected.critical
  · exact h

lemma Kept.resonant (h : trios.Resonant l) : Kept w l := by
  cases w
  · exact h
  · exact h.selected.critical

lemma kept_neg (w) (l) : Kept w (-l) ↔ Kept w l := by
  cases w
  · exact FrequencyGraph.resonant_neg
  · exact FrequencyGraph.critical_neg

lemma Kept.live (h : Kept w l) : Coupling.live trios w l := by
  cases w
  · exact Or.inl h
  · exact h.critical.active

variable [Scale]

namespace Beam

variable {p : Skt}

lemma keep (hp : Beam w p) : Beam w (p.part (Kept w)) := by
  exact ⟨hp.good.part (kept_neg w), Coupling.kp_of_off (fun l hn =>
    Pack.part_neg _ _ (fun h => hn h.critical.active.isK))⟩

variable [Frozen.Data] [Data] [Inverse]

lemma disp_keep (hp : Beam w p) :
    Frozen.disp (p.part (Kept w)) = (Frozen.disp p).part (Kept w) := by
  classical
  refine Pack.ext (fun l => ?_)
  rw [hp.keep.disp_coeff, Pack.part_apply, Pack.part_apply, hp.disp_coeff]
  split
  · rfl
  · exact (push l).map_zero

variable [Law]

lemma recover (hp : Beam w p) (l) : back l (Frozen.disp p l) = p l := by
  rw [← Law.undo_apply, Inverse.undo_disp hp.good.macro hp.kp]

/-- Dispersion-bound squeeze away from `Kept`. -/
lemma cheap [Frozen.Moves] (hp : Beam w p) (hd : Fee (Frozen.disp p) budgetD)
    (hl : ¬Kept w l) {t} (ht : t ∈ timeTile.dom) : Fair l t (p l) small := by
  by_cases hk : Label.isK l
  · intro z
    have hb := Law.bounds ht (fair hd l ht) z
    rw [← hp.recover]
    suffices ‖back l (Frozen.disp p l) (t, z)‖ ≤
        Real.exp (2 * Ex.b) * ((rampWeight t).eval l * budgetD) from
      this.trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by tfast) (Wt.nonneg_eval ..))
    cases w
    · exact hb.cheap hl (hp.disp.pulse hk)
    · exact hb.regular hl
  · rw [Packet.kp_off hp.kp hk]
    exact .zero (by tfast)

lemma omit_fee [Frozen.Moves] (hp : Beam w p) (hd : Fee (Frozen.disp p) budgetD) :
    Fee (p - p.part (Kept w)) small := by
  classical
  rw [fee_iff]
  intro l t ht
  rw [Pack.sub_apply, Pack.part_apply]
  split
  · rw [sub_self]
    exact .zero (by tfast)
  · rw [sub_zero]
    exact hp.cheap hd ‹_› ht

end Beam

lemma weight_critical (hl : trios.Critical l) {t} (ht : t ∈ timeTile.dom) :
    (rampWeight t).eval l = ‖alpha t‖ := by
  have hn : Label.charge l ≠ 0 := abs_ne_zero.mp (hl.charge.trans_ne one_ne_zero)
  rw [Wt.charged _ hn, norm_alpha_eq ht]

namespace Plan

variable [Data] [Division] {i j : trios.Idx}

/-- Active leading pressure. -/
def pa (r : Plan) (w : Width) : Skt := r.seed + r.surge.part (Kept w)

lemma pa_kept (r : Plan) (h : Kept w l) : r.pa w l = r.p l := by
  rw [pa, p, Pack.add_apply, Pack.add_apply, Pack.part_pos _ _ h]

lemma pa_other (r : Plan) (h : ¬Kept w l) : r.pa w l = r.seed l := by
  rw [pa, Pack.add_apply, Pack.part_neg _ _ h, add_zero]

lemma pa_ctrl (r : Plan) (w) (i j) :
    r.pa w (trios.ctrl i j) = r.seed (trios.ctrl i j) :=
  r.pa_other (fun h => FrequencyGraph.not_critical_ctrl h.critical)

variable [Law]

/-- Strike component at the target. -/
abbrev strike (r : Plan) (w) (i) (n σ) (j) :=
  Coupling.strike (r.pa w) i n σ j (trios.atLabel i n σ)

/-- The field to be seen via the rank-one mechanism: product of edge
adjustment (a time coefficient) with neighbor at corresponding mode and
shift, in that neighbor's primary envelope frame. -/
def envIn (r : Plan) (w) (i j) (n σ) :=
  TrigonometricField.fst (Mix.edge r.x i j) * demod (trios.primary j) (r.pa w (trios.atLabel j n σ))

lemma strike_eq (r : Plan) (w) (h : trios.Adj i j) (n σ) :
    demod (trios.primary i) (r.strike w i n σ j) =
      jump • (θ i * r.envIn w i j n σ) := by
  have e : trios.primary i = trios.bent i j + trios.primary j :=
    (sub_add_cancel ..).symm
  rw [strike, Coupling.strike_apply, ContinuousLinearMap.map_smul_of_tower,
    mul_comm (r.pa w _), e, demod_mul, pa_ctrl, r.ctrl_eq h, control, smul_mul_assoc,
    smul_smul, mul_pref h, mul_comm _ (θ i), mul_assoc, envIn]

namespace Ready

variable [DivisionLaw] [Frozen.Data] {r : Plan} (hr : Ready w r)
include hr

lemma beam_pa : Beam w (r.pa w) :=
  hr.script_seed.beam.add hr.beam_surge.keep

lemma fee_pa : Fee (r.pa w) seedBudget :=
  hr.script_seed.fee.add_same ((loosen hr.fee_surge (by tfast)).part _)

lemma active : Coupling.ActiveField trios w (r.pa w) where
  field := hr.beam_pa.good.macro
  waves l hn := by
    by_cases h : Kept w l
    · exact h.live
    · rw [r.pa_other h] at hn
      exact Coupling.live_pure (hr.script_seed.pureWave hn) w

lemma active_b [Frozen.Moves] [Inverse] : Coupling.ActiveField trios w r.b where
  field := hr.script_b.beam.good.macro
  waves _ hn := Coupling.live_pure (hr.script_b.pureWave hn) w

lemma pa_selected (h : trios.Selected l) :
    r.pa w l = r.surge.part (Kept w) l := by
  rw [pa, Pack.add_apply, hr.script_seed.dark h, zero_add]

/-- Samples unchanged from `surge`: the effective resonance channel. -/
lemma sample_pa (a : Slot) (σ : ℚ) :
    sample (r.pa w) a σ =
      if σ = 0 then As • (Mix.emit r.x a.i a.n + r.x a.i a.n) else 0 := by
  classical
  have hs : sample (r.pa w) a σ = sample r.surge a σ := by
    rw [sample_apply, hr.pa_selected (Slot.selected _), Pack.part_apply]
    split
    · rfl
    · rename_i hn
      cases w with
      | wide => exact (hn (Slot.selected _).critical).elim
      | narrow =>
        rw [ContinuousLinearMap.map_zero]
        refine (sample_narrow hr.beam_surge a σ (fun e => hn ?_)).symm
        rw [e]
        exact a.spin.resonant
  rw [hs, surge, sample, ContinuousLinearMap.map_add, Pack.add_apply]
  change sample (sing r.table) a σ + sample r.Y a σ = _
  rw [sample_sing, table_slot, hr.sample_Y]
  split
  · rw [smul_add]
  · exact zero_add _

variable [Inverse] [Frozen.Moves]

lemma close : Fee (r.p - r.pa w) small := by
  rw [p, pa, add_sub_add_left_eq_sub]
  exact hr.beam_surge.omit_fee hr.fee_disp_surge

lemma linear : Fee (disp (r.pa w) + K • r.b) budgetD := by
  rw [pa, disp.map_add, cancel, add_right_comm, add_neg_cancel, zero_add,
      hr.beam_surge.disp_keep]
  exact hr.fee_disp_surge.part _

variable {t : 𝓡}

private lemma charge (ht : t ∈ timeTile.dom) {m : ℝ}
    (hp : Fair l t (r.pa w l) m)
    (hb : Fair l t ((K • r.b : Skt) l) m)
    (h : budgetD ≤ m / ‖D‖) :
    Coupling.Charge (r.pa w) r.b t l ((rampWeight t).eval l * m) where
  pres := hp
  grat z := by
    rw [← norm_smul]
    exact hb z
  mismatch z := by
    rw [mul_div_assoc]
    exact (fair hr.linear l ht).mono h z

lemma critical (hl : trios.Critical l) (ht : t ∈ timeTile.dom) :
    Coupling.Charge (r.pa w) r.b t l (‖alpha t‖ * seedBudget) := by
  rw [← weight_critical hl ht]
  exact hr.charge ht (fair hr.fee_pa l ht) (fair hr.fee_Kb l ht) (by tfast)

lemma selected (hl : trios.Selected l) (ht : t ∈ timeTile.dom) :
    Coupling.Charge (r.pa w) r.b t l ‖amp t‖ := by
  rw [norm_amp ht, mul_comm, ← weight_critical hl.critical ht]
  refine hr.charge ht ?_ ?_ (by tfast)
  · rw [hr.pa_selected hl]
    exact fair (hr.fee_surge.part _) l ht
  · rw [Pack.smul_apply, hr.script_b.dark hl, smul_zero]
    exact .zero (norm_nonneg _)

lemma controller (h : trios.Adj i j) (ht : t ∈ timeTile.dom) :
    Coupling.Charge (r.pa w) r.b t (trios.ctrl i j) ‖drive‖ := by
  rw [← one_mul ‖drive‖, ← Wt.neutral (rampWeight t) (trios.charge_ctrl i j)]
  refine hr.charge ht ?_ ?_ (by tfast)
  · rw [pa_ctrl]
    exact (hr.ctrl_motif h).fair ht
  · rw [cancel, Pack.neg_apply, hr.script_seed.beam.disp_coeff]
    intro z
    rw [TrigonometricField.neg_apply, norm_neg]
    exact (hr.ctrl_motif h).push.fair ht z

/-- Sets up coupling at each line of interest, at each time. -/
lemma charged (ht : t ∈ timeTile.dom) (i : trios.Idx) (n σ) :
    Coupling.Charged (r.pa w) r.b t i n σ (‖alpha t‖ * seedBudget) ‖drive‖ where
  time := ht
  s_nonneg := mul_nonneg (norm_nonneg _) (by tfast)
  m_nonneg := norm_nonneg _
  wing j h := hr.critical ((trios.critical_at ..).mpr h.symm.spin) ht
  ctrl _ h := hr.controller h ht

end HarmonicTransfer.ResonanceTuning.Plan.Ready

/-!
# Reading off the trial

We have almost prescribed the spinning envelope: it's the intended
impulse up to small error. Collect the matches required later (for
rectification, jet prescription), and the certificate for spin.
The trial still has not solved the mismatch equation. Also for one
estimate (the small tail) we will rely on the final solution.
-/

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField Time Binding
open scoped FastPack

variable [Scale]

def faint := ‖A‖ * Real.exp (-0.1 * Ex.d0)

/-- Small tail condition on the error pressure. -/
def Faint (y : Skt) : Prop :=
  ∀ l t, t ∈ timeTile.dom → ∀ z, ‖X‖ < ‖z‖ → ‖y l (t, z)‖ ≤ faint

variable [Capacity] [Data] [Law]

lemma Faint.project {y : Skt} (hy : Faint y) : Faint (project y) := by
  intro l t ht z hz
  rw [ResonanceTuning.project, gauge, Pack.sub_apply,
    TrigonometricField.sub_apply, short_sing _ ht hz, sub_zero]
  exact hy l t ht z hz

namespace Plan.Ready

variable [Division] [DivisionLaw] [Frozen.Data]
  {w : Width} {r : Plan} (hr : Ready w r)
  {i : trios.Idx} {l : Label} {t : 𝓡}
include hr

lemma off_surge (h : ¬trios.Resonant l) : ‖r.surge l‖ ≤ err := by
  rw [surge, Pack.add_apply]
  exact um_add ((hr.off_impulse l h).trans (by tfast))
    ((Pack.norm_apply_le ..).trans (hr.box.fee.norm_const.trans (by tfast)))

private lemma note (ha : Label.m l = 0) {v}
    (h : demod l (r.seed l) = A • (TrigonometricField.fst alpha * v))
    (ht : t ∈ timeTile.dom) (z) :
    ‖env r.p l (t, z) - (A : 𝓒) * alpha t * v (t, z)‖ ≤ err := by
  rw [env, p, Pack.add_apply, ContinuousLinearMap.map_add, h, TrigonometricField.add_apply,
      TrigonometricField.smul_apply, TrigonometricField.mul_apply, time_value ht, Algebra.smul_def,
      ← mul_assoc, add_sub_cancel_left, norm_demod_apply]
  refine (TrigonometricField.norm_apply_le ..).trans (hr.off_surge ?_)
  exact fun hl => hl.selected.m_ne ha

lemma rest (h : ∀ i, l ≠ trios.primary i ∧ l ≠ -(trios.primary i) ∧
    l ≠ trios.partner i ∧ l ≠ -(trios.partner i)) : ‖r.p l‖ ≤ err := by
  have hn : ¬trios.Resonant l := by
    rintro ⟨i, -, e⟩
    exact e.elim (h i).1 (h i).2.1
  rw [p, Pack.add_apply]
  refine um_add ?_ (hr.off_surge hn)
  by_cases hz : r.seed l = 0
  · rw [hz, norm_zero]
    tfast
  have hc : ∃ i j, trios.Adj i j ∧ l = trios.ctrl i j := by
    obtain ⟨a, e⟩ := hr.script_seed.cases hz
    cases a with
    | prim i => exact False.elim (e.elim (h i).1 (h i).2.1)
    | mate i => exact False.elim (e.elim (h i).2.2.1 (h i).2.2.2)
    | edge a =>
      rw [FrequencyGraph.seed, trios.neg_ctrl] at e
      exact e.elim (fun e => ⟨_, _, (trios.arrow a).adj, e⟩)
        (fun e => ⟨_, _, (trios.arrow a).adj.symm, e⟩)
  obtain ⟨i, j, ha, rfl⟩ := hc
  apply TrigonometricField.norm_le
  rintro ⟨t, z⟩ ht
  apply ((hr.ctrl_motif ha).fair ht.1 z).trans
  rw [Wt.neutral _ (trios.charge_ctrl ..), one_mul]
  tfast

lemma p_spin (hi : trios.Spin i) :
    r.p (trios.primary i) = r.surge (trios.primary i) := by
  rw [p, Pack.add_apply, hr.script_seed.dark hi.resonant.selected, zero_add]

/-- Actual deviation has an `alpha` factor: control even at startup. -/
lemma spin_profile (hi : trios.Spin i) (ht : t ∈ timeTile.dom) (z) :
    ‖env r.p (trios.primary i) (t, z) - amp t • g i (t, z)‖ ≤ ‖amp t‖ * wobble := by
  rw [env, hr.p_spin hi, surge, Pack.add_apply,
      ContinuousLinearMap.map_add, TrigonometricField.add_apply, add_sub_right_comm]
  refine um_add (hr.main_impulse hi ht z) ?_
  rw [norm_demod_apply]
  apply (fair hr.box.fee _ ht z).trans
  rw [weight_critical hi.resonant.selected.critical ht, norm_amp ht, mul_right_comm,
    mul_comm _ ‖alpha t‖]
  exact mul_le_mul_of_nonneg_left (by tfast) (norm_nonneg _)

lemma spin_osc (hi : trios.Spin i) (ht : t ∈ timeTile.dom) {z z' : 𝓡}
    (hz : ‖z - z'‖ ≤ Real.exp (0.1 * Ex.x)) :
    ‖env r.p (trios.primary i) (t, z) - env r.p (trios.primary i) (t, z')‖ ≤ ‖amp t‖ * wobble := by
  apply um_trans (hr.spin_profile hi ht z)
  refine um_trans' ?_ (hr.spin_profile hi ht z')
  rw [← smul_sub]
  exact norm_smul_le_of_le le_rfl (((Law.wave hi).g_lip ht z z').trans
    ((div_le_div_of_nonneg_right hz (norm_nonneg _)).trans (by tfast)))

lemma spin_center (hi : trios.Spin i) (ht : t ∈ timeTile.dom) {z : 𝓡}
    (hz : ‖z‖ ≤ Real.exp (0.1 * Ex.x)) :
    ‖env r.p (trios.primary i) (t, z) - amp t‖ ≤ ‖amp t‖ * wobble := by
  have h : ‖z - 0‖ ≤ Real.exp (0.1 * Ex.x) := by rwa [sub_zero]
  apply um_trans (hr.spin_osc hi ht h)
  apply um_trans (hr.spin_profile hi ht 0)
  rw [Algebra.smul_def, ← mul_sub_one, norm_mul, norm_algebraMap']
  exact mul_le_mul_of_nonneg_left
    (((Law.wave hi).g_near ht (norm_zero.trans_le (norm_nonneg _))).trans (by tfast))
    (norm_nonneg _)

omit [Capacity] [Data] [Law] [Division] [DivisionLaw] [Frozen.Data] hr in
private lemma tiny (t) : ‖amp t‖ * wobble ≤ err :=
  (mul_le_mul_of_nonneg_right (norm_amp_le _) (by tfast)).trans (by tfast)

lemma meets (htail : Faint r.Y) : Matches r.score r.p where
  main i hi _ ht z := hr.note
    (show Label.m (trios.primary i) = 0 from trios.m_seed (.prim ⟨i, hi⟩)) (r.primary_eq hi) ht z
  aux i _ ht z := hr.note (trios.m_partner i) (r.partner_eq i) ht z
  rest _ h := hr.rest h
  spin i hi t ht z hz := by
    rw [mul_right_comm, ← map_mul, ← Algebra.smul_def, ← As, ← amp_eq ht]
    exact (hr.spin_center hi ht hz).trans (tiny t)
  spin_size i hi := by
    rw [hr.p_spin hi, ← norm_As]
    exact (Pack.norm_apply_le ..).trans hr.fee_surge.norm_const
  spin_osc i hi t ht _ _ hz := (hr.spin_osc hi ht hz).trans (tiny t)
  tail l t ht z hz := by
    have hz' : ‖X‖ < ‖z‖ := lt_of_le_of_lt (by tfast) hz
    rw [p, surge, Pack.add_apply, TrigonometricField.add_apply, hr.script_seed.short ht hz', zero_add,
      Pack.add_apply, TrigonometricField.add_apply, impulse, short_sing _ ht hz', zero_add]
    exact htail l t ht z hz'

/-- On the unshifted primary, the strike input looks like
amplitude × chord near center, and that's all the strike will see. -/
private lemma nearCenter (hw : w = .narrow) (ht : t ∈ timeTile.dom) {j}
    (h : trios.Adj i j) {z} (hz : ‖z‖ ≤ ‖C‖) :
    ‖r.envIn w i j (trios.m i.1) 0 (t, z) - trios.chord i j * amp t‖ ≤
      ‖amp t‖ * wobble := by
  rw [envIn]
  by_cases he : i.1 = j.1
  swap
  · rw [Mix.edge_narrow (hr.mix.narrow hw) (mt h.m_eq.mp he), map_zero, zero_mul,
      TrigonometricField.zero_apply, FrequencyGraph.chord_zero he, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (by tfast)
  rw [he, ← FrequencyGraph.primary, pa_kept _ (Kept.resonant h.symm.spin.resonant), ← env,
    TrigonometricField.mul_apply, time_value ht]
  refine um_trans (y := Mix.edge r.x i j t * amp t) ?_ ?_
  · rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((TrigonometricField.norm_apply_le ..).trans (hr.mix.edge_norm ..))).trans
        (hr.spin_center h.symm.spin ht (hz.trans (by tfast)))
  · rw [← sub_mul, norm_mul, norm_algebraMap', mul_comm]
    by_cases ha : alpha t = 0
    · rw [norm_amp ht, ha, norm_zero, mul_zero, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hr.mix.edge_near ht ha i j) (norm_nonneg _)

variable [Inverse] [Frozen.Moves]

lemma wave (hw : w = .narrow) : Wave r.p r.b (r.pa .narrow) := by
  subst w
  refine {
    active := hr.active
    grating := hr.active_b
    close := hr.close
    exact := fun hl => (r.pa_kept (Kept.resonant hl)).symm
    calibrated := ?_
    selected := fun ht hl => hr.selected hl ht
    cost := fun ht h => hr.controller h ht
    dark := hr.script_b.dark
  }
  intro t i j ht h z
  change ‖demod _ (r.strike .narrow i (trios.m i.1) 0 j) (t, z) - _‖ ≤ _
  rw [strike_eq _ _ h, knock, TrigonometricField.smul_apply,
    TrigonometricField.mul_apply, Algebra.smul_def]
  rcases lt_or_ge ‖C‖ ‖z‖ with hz | hz
  · simp [(Law.wave h.spin).θ_short ht hz]
  rw [show ∀ x y : 𝓒, jump * (y * x) - trios.chord i j * ((amp t : 𝓒) * jump * y) =
        (x - trios.chord i j * amp t) * (jump * y) by intros; ring]
  rw [norm_mul, mul_assoc _ (jump : 𝓒), norm_mul (amp t : 𝓒), norm_algebraMap',
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hr.nearCenter rfl ht h hz).trans ?_) (norm_nonneg _)
  rw [mul_comm ‖FrequencyGraph.breaker‖, FrequencyGraph.norm_breaker]
  exact mul_le_mul_of_nonneg_left (by tfast) (norm_nonneg _)

end HarmonicTransfer.ResonanceTuning.Plan.Ready

end

end OAI.MathematicalPhysics.NavierStokes
