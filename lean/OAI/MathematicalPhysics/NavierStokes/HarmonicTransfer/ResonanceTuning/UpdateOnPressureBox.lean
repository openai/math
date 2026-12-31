module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Surge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Statement
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField Binding Time
open Frozen (disp quad)
open scoped FastPack

/-!
## The direct strike

At a critical line, pass the active quadratic mismatch through
inverse dispersion. By the detailed coupling calculation, the result
is well approximated by just passing the sum of direct strikes
(controller times neighbor) through the same inverse:

* There's also a dispersion-of-pressure-product term, but it doesn't
  survive this passage to leading order.
* On the residual mismatch, pay for inverse dispersion, even in
  the worst case. This still leaves a very good approximation.

The strike is localized to the axial core. This will give a good tail
bound even *before* studying the net effect of the controller
interaction. And if the line isn't selected, the inversion cost for
this strike is easily acceptable.
-/

section

variable [Scale]

/-- A line bound in charged units. -/
def Thin (t : 𝓡) (u : TrigonometricField slab) (m : ℝ) :=
  ∀ z, ‖u (t, z)‖ ≤ ‖alpha t‖ * m

variable {t : 𝓡} {m : ℝ}

namespace Thin

variable {u v : TrigonometricField slab}

lemma mono (hu : Thin t u m) {m'} (hm : m ≤ m') : Thin t u m' :=
  fun z => (hu z).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))

lemma add (hu : Thin t u m) (hv : Thin t v m) : Thin t (u + v) m :=
  fun z => um_add (hu z) (hv z)

lemma sub (hu : Thin t u m) (hv : Thin t v m) : Thin t (u - v) m :=
  fun z => um_sub (hu z) (hv z)

lemma sum {ι : Type} {s : Finset ι} {f : ι → TrigonometricField slab}
    (hm : 0 ≤ m) (h : ∀ i ∈ s, Thin t (f i) m) :
    Thin t (∑ i ∈ s, f i) m :=
  Finset.sum_induction f (fun v => Thin t v m) (fun _ _ => add)
    (fun _ => norm_zero.trans_le (mul_nonneg (norm_nonneg _) hm)) h

lemma scale {a : 𝓡} {b : ℝ} (hu : Thin t u m) (ha : ‖a‖ ≤ b) : Thin t (a • u) (b * m) := by
  intro z
  rw [TrigonometricField.smul_apply, mul_left_comm]
  exact norm_smul_le_of_le ha (hu z)

variable [Capacity] {l : Label}

lemma fair_iff (hl : trios.Critical l) (ht : t ∈ timeTile.dom) :
    Fair l t u m ↔ Thin t u m := by rw [Fair, weight_critical hl ht]; rfl

lemma of_fee {p : Skt} (hp : Fee p m) (hl : trios.Critical l) (ht : t ∈ timeTile.dom) :
    Thin t (p l) m :=
  (fair_iff hl ht).mp (fair hp _ ht)

variable [Data] [Binding.Law]

lemma invert (hu : Thin t u m) (ht : t ∈ timeTile.dom) (l) :
    Thin t (back l u) (‖delta‖⁻¹ * m) := by
  intro z
  rw [mul_left_comm]
  exact (Law.bounds ht hu z).back l

lemma unselected (hu : Thin t u m) (ht : t ∈ timeTile.dom) (hl : ¬trios.Selected l) :
    Thin t (back l u) ((‖K‖ ^ 2 * Real.exp (2 * Ex.b)) * m) := by
  intro z
  rw [mul_left_comm]
  exact (Law.bounds ht hu z).unselected hl

end Thin

variable [Capacity] {w : Width} {i j : trios.Idx}

namespace Plan

variable [Data] [Division]

open Coupling (cue)

/-- The response to direct strikes, at one positive-side label. -/
def echo (r : Plan) (w) (i) (n σ) :=
  let I := trios.atLabel i n σ
  back I (cue (r.pa w) i n σ I)

namespace Ready

variable [Frozen.Data] [Binding.Law] [DivisionLaw] {r : Plan} (hr : Ready w r)
include hr

private lemma env_thin (ht : t ∈ timeTile.dom) (h : trios.Adj i j) (n σ) :
    Thin t (r.envIn w i j n σ) seedBudget := by
  intro z
  rw [envIn, TrigonometricField.mul_apply, norm_mul, time_value ht, norm_demod_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((TrigonometricField.norm_apply_le ..).trans (hr.mix.edge_norm ..))).trans
      (Thin.of_fee hr.fee_pa ((trios.critical_at ..).mpr h.symm.spin) ht z)

variable (n : ℤ) (σ : ℚ)

lemma short_echo (ht : t ∈ timeTile.dom) (i : trios.Idx)
    {z : 𝓡} (hz : ‖X‖ < ‖z‖) : r.echo w i n σ (t, z) = 0 := by
  refine Law.moves_back.localizes _ ht (fun y hy => ?_)
  have hy' : ‖X‖ < ‖y‖ := by
    by_contra! he
    exact hz.not_ge (um_pass (um_symm hy) he)
  rw [cue, Pack.sum_apply, TrigonometricField.sum_apply]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [Coupling.strike_apply, pa_ctrl, TrigonometricField.smul_apply, TrigonometricField.mul_apply,
    hr.script_seed.short ht hy', mul_zero, smul_zero]

local notation "I" => trios.atLabel i n σ
local notation "f" => cue (r.pa w) i n σ

lemma cue_thin (ht : t ∈ timeTile.dom) : Thin t (f I) (‖jump‖ * seedBudget) := by
  rw [cue, Pack.sum_apply]
  refine Thin.sum (by tfast) (fun j hj z => ?_)
  have h := FrequencyGraph.mem_neighbors.mp hj
  change ‖r.strike w i n σ j (t, z)‖ ≤ _
  rw [← norm_demod_apply (trios.primary i), strike_eq _ _ h,
    TrigonometricField.smul_apply, norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [TrigonometricField.mul_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((TrigonometricField.norm_apply_le ..).trans (Law.wave h.spin).bound_θ)).trans
      (hr.env_thin ht h n σ z)

lemma unselected (ht : t ∈ timeTile.dom) (h : ¬trios.Selected I) :
    Thin t (r.echo w i n σ) faint :=
  ((hr.cue_thin n σ ht).unselected ht h).mono (by tfast)

variable [Inverse] [Frozen.Moves] [Coupling.Theory]

/-- All but the echo is very small. -/
lemma strike_approx (ht : t ∈ timeTile.dom) :
    Thin t (back I (quad (r.pa w) r.b I) - r.echo w i n σ) faint := by
  have h := Coupling.formulas hr.active.wide hr.active_b.wide (hr.charged ht i n σ)
  have h₁ : Thin t (quad (r.pa w) r.b I - (f I - absFreq I • disp f I))
      (Coupling.cost seedBudget ‖drive‖) := by
    intro z
    rw [TrigonometricField.sub_apply, TrigonometricField.sub_apply,
      TrigonometricField.smul_apply, Algebra.smul_def,
      Coupling.cost, ← mul_assoc, ← mul_assoc, mul_left_comm]
    exact h.quad z
  have e : back I (disp f I) = f I := by
    rw [← Law.undo_apply,
      Inverse.undo_disp (Coupling.macro_cue hr.active.field ..) (Coupling.kp_cue ..)]
  have h₂ := h₁.invert ht I
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_smul_of_tower, e, ← sub_add] at h₂
  rw [← add_sub_cancel_right (_ - r.echo ..) (absFreq I • f I)]
  exact (h₂.mono (by tfast)).sub
    (((hr.cue_thin n σ ht).scale (norm_absFreq_le I)).mono (by tfast))

end Plan.Ready
end

/-!
## Rank-one cancellation

Through the resonant inverse, the neighbor strike becomes a scalar
multiple of the impulse profile. The multiplier is determined by a
single sample in the neighbor line, hence is precisely what the
mixing prescription uses. We obtain cancellation between these
responses and the prescribed impulse. This is why we can contract to
solve the nonlinear mismatch without an obstruction, while emitting
the spinning waves.
-/

section

variable [Scale]

/-- Contraction gain. -/
def gain : 𝓡 := cpowN (-0.05 * Ex.x)

def sharp := ‖gain‖ * budget

variable [Capacity] [Data] [Binding.Law] {t : 𝓡} {i j : trios.Idx} {n : ℤ}

/-- Take advantage of testing against a neighbor's sampler, even when
the strike is on a signed or shifted line. -/
private lemma rank (h : trios.Adj i j) (hn : |n| = |trios.m i.1|) (σ)
    (ht : t ∈ timeTile.dom) {u v : TrigonometricField slab}
    (hu : Thin t u seedBudget)
    (he : demod (trios.primary i) v = jump • (θ i * u)) :
    Thin t (back (trios.atLabel i n σ) v - tone i ((trios.diag i)⁻¹ • ν j u)) sharp := by
  have he' : v = jump • demod (-(trios.primary i)) (θ i * u) := by
    rw [← ContinuousLinearMap.map_smul_of_tower, ← he, demod_neg]
  have hb : back (trios.atLabel i n σ) = back (trios.primary i) :=
    Law.moves_back.same rfl hn
  intro z
  rw [he', hb, tone_eq, ← norm_demod_apply (trios.primary i), ContinuousLinearMap.map_sub,
    demod_neg', ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul, smul_mul_assoc]
  change ‖(jump • bindOp i (θ i * u) - _ : TrigonometricField slab) (t, z)‖ ≤ _
  apply (Law.rank h ht hu z).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by tfast) (norm_nonneg _)

namespace Plan

variable [Division]

private def slotWeight (σ : ℚ) : 𝓡 := if σ = 0 then As else 0

omit [Binding.Law] in
private lemma impulse_eq (r : Plan) (hi : trios.Spin i) (hn : |n| = |trios.m i.1|) (σ) :
    r.impulse (trios.atLabel i n σ) =
      tone i (slotWeight σ • Mix.emit r.x i n) := by
  let a : Slot := ⟨i, n, hi, hn⟩
  rw [show trios.atLabel i n σ = Slot.key (a, σ) from rfl,
    impulse, sing_key, table_slot, slotWeight]
  split
  · rfl
  · rw [zero_smul]

namespace Ready

variable [DivisionLaw] [Frozen.Data] {w : Width} {r : Plan} (hr : Ready w r)
include hr

private lemma ν_env (h : trios.Adj i j) (hn : |n| = |trios.m i.1|) (σ) :
    ν j (r.envIn w i j n σ) =
      slotWeight σ • (Mix.edge r.x i j * (Mix.emit r.x j n + r.x j n)) := by
  let a : Slot := ⟨j, n, h.symm.spin, hn.trans h.abs_m⟩
  rw [envIn, (Law.wave h.symm.spin).ν_time_mul]
  have hs := hr.sample_pa a σ
  rw [sample_apply, readout_eq, Slot.key_eq] at hs
  dsimp only [a] at hs
  rw [hs, slotWeight]
  split
  · rw [mul_smul_comm]
  · rw [zero_smul, mul_zero]

variable (ht : t ∈ timeTile.dom) (hi : trios.Spin i) (hn : |n| = |trios.m i.1|) (σ : ℚ)
include ht hn

private lemma rank_strike (h : trios.Adj i j) :
    Thin t (back (trios.atLabel i n σ) (r.strike w i n σ j) -
      tone i ((trios.diag i)⁻¹ • slotWeight σ •
        (Mix.edge r.x i j * (Mix.emit r.x j n + r.x j n)))) sharp := by
  rw [← hr.ν_env h hn]
  exact rank h hn σ ht (hr.env_thin ht h n σ) (r.strike_eq w h n σ)

include hi

private lemma residual_thin :
    Thin t (tone i ((trios.diag i)⁻¹ • slotWeight σ • Mix.residual r.x i n)) sharp := by
  have hw : ‖slotWeight σ‖ ≤ ‖As‖ := by
    unfold slotWeight
    split
    · exact le_rfl
    · exact norm_zero.trans_le (norm_nonneg _)
  intro z
  apply (norm_tone hi _ ht z).trans
  rw [TrigonometricField.smul_apply, TrigonometricField.smul_apply,
    norm_smul, norm_inv, trios.norm_diag, inv_one,
      one_mul, norm_smul]
  apply (mul_le_mul hw (hr.mix.residual_bound hi hn _) (norm_nonneg _) (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by tfast) (norm_nonneg _)

/-- Net impulse-level cancellation. -/
lemma cancellation :
    Thin t (r.impulse (trios.atLabel i n σ) + r.echo w i n σ) sharp := by
  have h₁ := hr.residual_thin ht hi hn σ
  rw [Mix.residual, smul_add, smul_add, ContinuousLinearMap.map_add,
    smul_comm (slotWeight σ) (trios.diag i), inv_smul_smul₀ (trios.diag_ne _),
    ← r.impulse_eq hi hn σ, Finset.smul_sum, Finset.smul_sum, map_sum] at h₁
  have h₂ := Thin.sum (by tfast) (fun j hj =>
    hr.rank_strike ht hn σ (FrequencyGraph.mem_neighbors.mp hj))
  rw [Finset.sum_sub_distrib] at h₂
  have h := h₁.add h₂
  rw [add_assoc, add_sub_cancel] at h
  simp only [echo, Coupling.cue, Pack.sum_apply, map_sum]
  exact h

end Plan.Ready
end

/-! ## Response and gain -/

open ElasticDrive

namespace Plan

variable [Scale] [Capacity] [Data] [Division] [Frozen.Data]

def sharpD := ‖gain‖ * budgetD

/-- Preliminary information on the update `y`. -/
structure Response (w : Width) (r : Plan) (y : Skt) : Prop where
  ready : Ready w r
  beam : Beam w y
  disp_fee : Fee (disp y) sharpD
  error : Fee (disp (y + r.impulse) + quad (r.pa w) r.b) Frozen.err

variable {w : Width} {r : Plan} {y : Skt}
variable [Binding.Law] [DivisionLaw] [Inverse] [Frozen.Moves]

namespace Response

variable [Coupling.Theory] (h : Response w r y)
  {i : trios.Idx} (hi : trios.Spin i) (n : ℤ) (σ : ℚ)
  {t : 𝓡} (ht : t ∈ timeTile.dom)

include h hi ht

lemma critical :
    Thin t (y (trios.atLabel i n σ) +
      (r.impulse (trios.atLabel i n σ) + r.echo w i n σ)) faint := by
  have hm := (Thin.of_fee h.error ((trios.critical_at i n σ).mpr hi) ht).invert
    ht (trios.atLabel i n σ)
  rw [Pack.add_apply, ContinuousLinearMap.map_add, (h.beam.add h.ready.beam_impulse).recover,
      Pack.add_apply] at hm
  have hs := (hm.mono (by tfast)).sub (h.ready.strike_approx n σ (i := i) ht)
  rw [sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right] at hs
  rw [← add_assoc]
  exact hs

lemma critical_thin : Thin t (y (trios.atLabel i n σ)) sharp := by
  rw [← add_sub_cancel_right (y _) (r.impulse (trios.atLabel i n σ) + r.echo w i n σ)]
  refine ((h.critical hi n σ ht).mono (by tfast)).sub ?_
  by_cases hs : trios.Selected (trios.atLabel i n σ)
  · exact h.ready.cancellation ht hi ((trios.selected_at ..).mp hs).2 σ
  · rw [selected_off r.foot hs, zero_add]
    exact (h.ready.unselected n σ ht hs).mono (by tfast)

omit hi

private lemma line (l : Label) (z : 𝓡) :
    ‖y l (t, z)‖ ≤ (rampWeight t).eval l * (if ‖X‖ < ‖z‖ then faint else sharp) := by
  by_cases hc : trios.Critical l
  · obtain ⟨i, n, σ, hi, he⟩ := hc.cases
    have hy : ‖y l (t, z)‖ = ‖y (trios.atLabel i n σ) (t, z)‖ := by
      rcases he with e | e
      · rw [e]
      · rw [e, mirror h.beam.good.real, TrigonometricField.star_apply, norm_star]
    rw [hy, weight_critical hc ht]
    split
    · rename_i hz
      have hs := h.critical hi n σ ht z
      rw [TrigonometricField.add_apply, TrigonometricField.add_apply, impulse, short_sing _ ht hz,
        h.ready.short_echo _ _ ht _ hz, zero_add, add_zero] at hs
      exact hs
    · exact h.critical_thin hi n σ ht z
  · apply (h.beam.cheap (loosen h.disp_fee (by tfast)) (fun hk => hc hk.critical) ht z).trans
    exact mul_le_mul_of_nonneg_left (by split <;> tfast) (Wt.nonneg_eval ..)

omit ht

lemma fee : Fee y sharp := by
  rw [fee_iff]
  intro l t ht z
  exact (h.line ht l z).trans (mul_le_mul_of_nonneg_left (by split <;> tfast) (Wt.nonneg_eval ..))

lemma tail : Faint y := by
  intro l t ht z hz
  apply (h.line ht l z).trans
  rw [ite_eq_left hz]
  exact mul_le_of_le_one_left (by tfast) (Wt.eval_le ..)

end Response

variable [Plate] [PlateLaw] [DirectMap]

/-- Direct engine solution for this plan and feed. -/
def run (r : Plan) (d : Feed) := directSolve true (r.input d)

variable {d : Feed}
variable [Elastic] [CoreLaw]

lemma Ready.success (hr : Ready w r) (hd : d.OK w tol) :
    (r.run d).input = r.input d ∧ (r.run d).Core true w :=
  CoreLaw.solve (by intro h; contradiction) (hr.input_ok hd)

variable [Vacuum] [BoreAfter]

/-- One engine cycle on the plan; returns fresh trial pressure error. -/
def update (r : Plan) (d : Feed) : Skt :=
  r.Y - undo (r.run d).psi

lemma Family.rig_update {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {s : Set E} {f : E → Plan} (h : Family w f s) {g : E → Feed} (hg : RigOn g s)
    (hok : ∀ a ∈ s, (g a).OK w tol) :
    RigOn (fun a => (f a).update (g a)) s := by
  have hw : Direct true w := by intro e; contradiction
  have hs : RigOn (fun a => (f a).run (g a)) s :=
    (CoreLaw.rig hw).comp (h.rig_input hg) (fun _ ha => (h.ready _ ha).input_ok (hok _ ha))
  have hr := (BoreAfter.rig true w).comp hs
    (fun _ ha => ((h.ready _ ha).success (hok _ ha)).2)
  exact h.rig_Y.sub (hr.cmap undo)

namespace Ready

variable (hr : Ready w r) (hd : d.OK w tol)
include hr hd

lemma beam_psi : Beam w (r.run d).psi :=
  let hs := (hr.success hd).2
  ⟨BoreAfter.good hs, State.kp_psi _⟩

variable [Frozen.Sizes] [Frozen.Match]

/-- Frozen mismatch control gives response bounds. -/
lemma response : Response w r (r.update d) := by
  obtain ⟨hi, hs⟩ := hr.success hd
  have hp : (r.run d).Pk = r.p := congrArg Input.Pk hi
  have hg : Packet.kp (r.run d).gr = r.b := by
    have e : (r.run d).gr = r.gr := congrArg Input.gr hi
    rw [e, hr.kp]
  have hb := hr.beam_psi hd
  have l : disp r.p + K • r.b - (r.run d).psi =
      disp (r.update d) + disp r.impulse := by
    rw [p, disp.map_add, cancel, add_right_comm, add_neg_cancel, zero_add, surge,
      disp.map_add, add_sub_assoc, update, disp.map_sub, Inverse.disp_undo hb.good.macro hb.kp,
      add_comm]
  refine ⟨hr, hr.box.beam.sub hb.undo, ?_, ?_⟩
  · have h := (Frozen.Match.rough hs).neg
    rw [neg_sub, hp, hg, l] at h
    rw [← add_sub_cancel_right (disp _) (disp r.impulse)]
    exact (loosen h (by tfast)).sub_same (loosen hr.fee_disp_impulse (by tfast))
  · have h := (Frozen.Match.active hs (pa := r.pa w) (by rw [hp]; exact hr.close)).neg
    rw [neg_sub, hp, hg, add_sub_right_comm, l] at h
    rw [disp.map_add]
    exact h

end Plan.Ready

/-!
## Resonance solver

Proof of `ResonanceTuning.Law`. The update has a strict gain. We use preservation
of analytic discs for a contraction, even in the charge-weighted
and dispersion-weighted estimates.
-/

open scoped Pointwise

section

variable [Scale] [Frozen.Data]

lemma scaled_box {y} {w} (hy : Beam w y) (hf : Fee y sharp)
    (hd : Fee (disp y) Plan.sharpD) :
    y ∈ gain • {p | Box w p} := by
  refine ⟨gain⁻¹ • y, ⟨hy.smul _, scale_fee hf (by tfast), ?_⟩, smul_inv_smul₀ (by tfast) _⟩
  rw [ContinuousLinearMap.map_smul_of_tower]
  exact scale_fee hd (by tfast)

variable [Capacity] [Binding.Data] [Division]

abbrev Request := Feed × Score trios

def plan (a : Request) (y : Skt) : Plan := ⟨a.2, project y⟩

variable [Plate] [DirectMap] [Vacuum]

def improve (a : Request) (y : Skt) : Skt := (plan a y).update a.1

/-- Fixed point for the error pressure. -/
def solution (a : Request) := boxLimit (improve a)

def output (a : Request) := (plan a (solution a)).input a.1

variable [Binding.Law] [DivisionLaw] [Inverse] [Frozen.Moves]
  [PlateLaw] [Elastic] [CoreLaw] [BoreAfter]
  [Frozen.Sizes] [Frozen.Match] [Coupling.Theory]

/-- One Picard solve respects both widths. -/
lemma solve (w : Width) :
    RigOn output (dom w) ∧
    ∀ a ∈ dom w, Box w (solution a) ∧ improve a (solution a) = solution a := by
  let b := {y | Box w y}
  have ib := isBox w
  have fam : Plan.Family w (Function.uncurry plan) (dom w ×ˢ b) := {
    ready := fun _ ha => Plan.ready ha.2 ha.1.2
    main := fun i => RigOn.id.fst.snd.fst.apply i
    aux := fun i => RigOn.id.fst.snd.snd.apply i
    rig_Y := rig_project RigOn.id.snd
  }
  have rig : RigOn (Function.uncurry improve) (dom w ×ˢ b) :=
    fam.rig_update RigOn.id.fst.fst (fun _ ha => ha.1.1)
  have scale (a) (ha : a ∈ dom w) (y) (hy : y ∈ b) :
      improve a y ∈ gain • b :=
    let h := (fam.ready (a, y) ⟨ha, hy⟩).response ha.1
    scaled_box h.beam h.fee h.disp_fee
  have hg : ‖gain‖ < 1 := by tfast
  obtain ⟨hr, h⟩ := ib.boxLimit_spec improve rig hg scale
  have hm (a) (ha : a ∈ dom w) : boxLimit (improve a) ∈ b :=
    ib.smul_subset hg.le (h a ha).1

  constructor
  · have ho : RigOn (fun z : Request × Skt => (plan z.1 z.2).input z.1.1) (dom w ×ˢ b) :=
      fam.rig_input RigOn.id.fst.fst
    unfold output solution
    have hout := ho.comp (RigOn.id.prodMk hr) (fun a ha => ⟨ha, hm a ha⟩)
    exact hout
  · unfold solution
    exact fun a ha => ⟨hm a ha, (h a ha).2.1⟩

variable [Certificate] [WaveLaw]

namespace Plan.Ready

variable {w : Width} {r : Plan} (hr : Ready w r)
  {d : Feed} (hd : d.OK w tol)

include hr hd

/-- At a fixed point the mismatch is a dispersion of gauge waves,
summing to zero over shifts; and for narrow class it's literally zero. -/
lemma finish {y} (hy : Box w y) (hY : r.Y = project y) (h : r.update d = y) :
    Tuned w (r.input d) ∧ Matches r.score r.p := by
  have ht : Faint y := by
    rw [← h]
    exact (hr.response hd).tail
  have hs := (hr.success hd).2
  have hb := hr.beam_psi hd
  have he : (r.run d).psi = -disp (gauge y) := by
    rw [update, hY, project, sub_sub, sub_eq_self] at h
    rw [← Inverse.disp_undo hb.good.macro hb.kp,
        show undo (r.run d).psi = -gauge y from eq_neg_of_add_eq_zero_right h,
        disp.map_neg]
  have hv := spillover_voices hy.beam hy.fee
  refine ⟨⟨hr.input_ok hd, hr.plate, hr.program, ?_, ?_, ?_, ?_⟩,
    hr.meets (by rw [hY]; exact ht.project)⟩
  · change ‖(r.run d).mismatch‖ ≤ _
    rw [BoreAfter.norm hs, he, norm_neg, gauge]
    exact hv.fee_disp.norm_const.trans (by tfast)
  · rintro rfl
    change (r.run d).mismatch = 0
    rw [← norm_eq_zero, BoreAfter.norm hs, he, gauge_narrow hy.beam, disp.map_zero, neg_zero,
      norm_zero]
  · intro j
    apply BoreAfter.pitch_zero hs j
    rw [he, gauge]
    simp only [Pack.neg_apply, tsum_neg, hv.shift_disp (spillover_total y), neg_zero]
  · intro hw
    change Shining r.p (Packet.kp r.gr)
    rw [hr.kp]
    exact WaveLaw.cert.mpr ⟨_, hr.wave hw⟩

end Plan.Ready

lemma output_ok {w : Width} {a} (ha : a ∈ dom w) :
    Tuned w (output a) ∧ Matches a.2 (output a).Pk := by
  obtain ⟨hy, h⟩ := (solve w).2 a ha
  have hr : (plan a (solution a)).Ready w := Plan.ready hy ha.2
  exact hr.finish ha.1 hy rfl h

end

theorem buildSolver : WStep
    (CoreLaw BoreAfter Frozen.Moves Frozen.Sizes Frozen.Match
     PlateLaw Binding.Law DivisionLaw Inverse Coupling.Theory WaveLaw)
    (ResonanceTuning.Solver : ResonanceTuning.Law) := by
  filter_upwards with _
  intros
  let solver : ResonanceTuning.Solver := ⟨output⟩
  exact ⟨solver, {
    rig w := (solve w).1
    tuned ha := (output_ok ha).1
    feed _ := rfl
    «matches» ha := (output_ok ha).2
  }⟩

end HarmonicTransfer.ResonanceTuning

end

end OAI.MathematicalPhysics.NavierStokes
