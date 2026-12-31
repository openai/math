module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Lens multiplier

Take the action form Q for the wave transport generator. Transfer the
action inequality into residual coordinates, to estimate the energy
production for a multiplier `Q/μ`. We work on a thin sheet where
projection to the characteristic suffices to check the sign in the
estimate.

Then build the multiplier with an observing cutoff. Where this cutoff
decreases fast enough along the flow, the production form has good
(negative) sign.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Lens

set_option autoImplicit false
open scoped Accelerate FastAdditive EstAuto
open Filter Topology

open FBI
open scoped Matrix Matrix.Norms.Elementwise

open VacuumCollapse.Extensions
open scoped Dominance Est EvRW Price TensRing
variable {α ι : Type} [Fintype ι] [DecidableEq ι] {L : Lens α ι} {z : ℋ Phase}

/-! ## Transport generator -/

private theorem Sheet.speed_change (h : L.Sheet z) :
    Ev (fderiv ℝ L.μ z (L.V z) =
      -2 * Wave.speedDer L.P.prin z.1 (L.ζ z)) := by
  evt [h.transport_push, h.principal_diff, h.change_F.uc.diff le_top, h.safe.ell.uc 1 le_top]
    with ef dp df he
  let s (u : Phase) := (L.ℓ u.1).mv u.2 0
  have hs : CAt 1 s (L.F z) :=
    contDiffAt_pi.mp (CAt.mv (he.comp (L.F z) contDiffAt_fst) contDiffAt_snd) 0
  have push : fderiv ℝ L.F z (L.V z) = Wave.hamVec L.P.prin z.1 (L.ζ z) := by
    simpa only [Ray.dil_one, one_smul] using (ef 1 one_ne_zero).1
  change fderiv ℝ (fun y => -2 * (s ∘ L.F) y) z (L.V z) = _
  rw [fderiv_const_mul (hs.diff1.comp z df), fderiv_comp z hs.diff1 df,
    smul_apply, ContinuousLinearMap.comp_apply, push]
  rw [← Wave.fderiv_speed dp]
  rfl

private theorem Zone.drift_value (h : L.Zone z) :
    Ev (L.R.drift z =
      (-2:ℝ) • Wave.waveDrift L.ℓ z.1 (L.P z.1).b (L.ζ z)) := by
  evt [h.inner.cut] with hc
  unfold R
  rw [Patch.op_drift hc.self_of_nhds]
  ext
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Patch.B, smul_add, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Wave.waveDrift, Mat.mv, ℓ, ζ]
  tens_ring

/-- Subprincipal transport identity after changing to residual coordinates. -/
private theorem Sheet.transport (h : L.Sheet z) :
    Ev (L.R.drift z =
      (L.μ z) • Wave.gen L.P z.1 (L.ζ z) +
      (fderiv ℝ L.μ z (L.V z) / 2) • (1 : Matrix ι ι ℝ)) := by
  evt [h.speed_change, h.drift_value, h.nonzero] with hs hd hn
  rw [hs, hd]
  unfold μ at hn ⊢
  have gen := Wave.gen_eq (L := L.P) (x := z.1) (ζ := L.ζ z) (right_ne_zero_of_mul hn)
  change ((L.ℓ _).mv _ 0) • _ = Wave.waveDrift L.ℓ _ _ _ - _ at gen
  rw [← smul_smul, gen, smul_sub, smul_smul, ← mul_div_assoc, sub_add_cancel]

variable (L)
local notation "d" => L.m.d

/-! ## Action form and multiplier -/

def action : ℋ (Phase → Matrix ι ι ℝ) := fun z => L.Q (L.F z)

/-- Signed action multiplier. -/
def signed : ℋ (Phase → Matrix ι ι ℝ) := fun z => (L.μ z)⁻¹ • L.action z

theorem transpose :
    Ev (∀ z, (L.signed z).transpose = L.signed z) := by
  evt [L.w.transpose] with h
  intro z
  simp [signed, action, h]

variable {L}

private theorem Null.metric (h : L.Null z) :
    Ev ((L.g z.1).inv.bil (L.ζ z) (L.ζ z) = 0) := by
  evt [h.null] with hn
  simpa using hn 1

private theorem Sheet.action_local (h : L.Sheet z) :
    L.K.Sym 1e-5 1e-4 L.Q (L.F z) := by
  have hp := h.projection
  have hq := (L.w.single hp.safe.dom hp.metric
    (hp.zeta.kval.mono (by price)) (hp.zeta_lo.mono (by price))).1
    (L.ζ z) h.zeta_project.sub_flip
  simpa only [F, horizontal] using hq

private theorem Sheet.action (h : L.Sheet z) :
    L.K.Sym 2e-5 1e-4 L.action z :=
  h.change_F.kthen h.action_local

theorem Sheet.signed (h : L.Sheet z) :
    L.K.Sym 2e-5 0.00011 L.signed z := by
  unfold Lens.signed
  est [h.inv, h.action]

private theorem Sheet.unsigned (h : L.Sheet z) :
    Ev (L.action =ᶠ[𝓝 z] fun y => L.μ y • L.signed y) := by
  evt [h.nonzero, sym_diff h.speed] with hn hd
  filter_upwards [hd.continuousAt.eventually_ne hn] with y hy
  exact (smul_inv_smul₀ hy _).symm

private theorem Sheet.d_action (h : L.Sheet z) :
    Ev (fderiv ℝ L.action z (L.V z) =
      fderiv ℝ L.signed z (L.H z) + fderiv ℝ L.μ z (L.V z) • L.signed z) := by
  evt [h.flow, h.unsigned, sym_diff h.signed, sym_diff h.speed] with hf he ds dm
  rw [hf, map_smul]
  exact (((Moves.of_diff dm).smul (Moves.of_diff ds)).congr he).velocity

/-- The production form equals the form for the action estimate
(with derivative of action taken along V). -/
private theorem Sheet.form (h : L.Sheet z) :
    Ev (∀ w, L.R.form L.signed z w =
      w ⬝ᵥ (fderiv ℝ L.action z (L.V z) *ᵥ w) +
      2 * (w ⬝ᵥ (L.action z *ᵥ (Wave.gen L.P z.1 (L.ζ z) *ᵥ w)))) := by
  evt [h.d_action, h.unsigned, h.transport] with hd hu ht
  intro w
  rw [Op.form, ht, hd, hu.self_of_nhds]
  simp only [H, p, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Action estimate on the characteristic. Here it matters that V lifts
to the metric flow. -/
private theorem Null.form (h : L.Null z) :
    Ev (∀ w,
      L.K.val ^ (-1e-4 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (L.action z *ᵥ w) ∧
      L.R.form L.signed z w ≤ 4 * (w ⬝ᵥ (L.action z *ᵥ w))) := by
  have hq := (L.w.single h.safe.dom h.metric
    (h.zeta.kval.mono (by price)) (h.zeta_lo.mono (by price))).2
  evt [h.sheet.form, hq, h.full_lift, h.change_F.uc.diff le_top, sym_diff h.sheet.action_local]
    with hf hq he df dq
  intro w
  rw [hf]
  unfold Lens.action
  have push : normalized (qwave L.g 0) (L.F z) = fderiv ℝ L.F z (L.V z) := by
    simpa only [Ray.dil_one] using he 1 one_ne_zero
  erw [fderiv_fun_comp z dq df, ContinuousLinearMap.comp_apply, ← push]
  exact hq w

/-! To keep this sign near the characteristic we need derivative bounds.
The next two symbol bounds (`form_sym` and `action_sym`) are also used to
estimate losses where no sign is needed. -/

omit [DecidableEq ι] in
@[local est]
private theorem sym_mv {A : ℋ (Phase → Matrix ι ι ℝ)} {v : ℋ (Phase → ι → ℝ)}
    {s t : ℋ ℝ} {k : ℕ∞} {c : ℋ (Fin 4 ⊕ Fin 4 → ℝ)} {P : Gauge}
    (ha : P.Sym k A z c s) (hv : P.Sym k v z c t) :
    P.Sym k (fun y => A y *ᵥ v y) z c (s*t) :=
  ha.bilinear hv Matrix.mulVecRealCLM

private theorem Sheet.form_sym (h : L.Sheet z) (w : ℋ (ι → ℝ)) :
    L.K.g.Sym ⊤ (fun y => L.R.form L.signed y w) z (fun _ => L.K.val ^ (2e-5 : ℝ))
      (L.K.val ^ (0.0002 : ℝ) * ‖w‖^2) := by
  simp only [Op.form]
  have he : L.K.Sym 2e-5 _ (fun y => fderiv ℝ L.signed y (Ray.hamil L.R.symbol y)) z :=
    (Gauge.Sym.fderiv_of_pd h.signed.kpd).keval (h.hamil.kcost (by price))
  est [h.signed, h.drift]

private theorem Sheet.action_sym (h : L.Sheet z) (w : ℋ (ι → ℝ)) :
    L.K.g.Sym ⊤ (fun y => w ⬝ᵥ (L.action y *ᵥ w)) z (fun _ => L.K.val ^ (2e-5 : ℝ))
      (L.K.val ^ (0.0002 : ℝ) * ‖w‖^2) := by
  est [h.action]

/-- We keep the action estimate on the thin sheet, with losses.
Change from the projected root is at most `s`, small compared with the
action form there. -/
private theorem Thin.sign (h : L.Thin z) :
    Ev (∀ w, L.K.val ^ (-0.0002 : ℝ) * ‖w‖^2 ≤ w ⬝ᵥ (L.action z *ᵥ w) ∧
      L.R.form L.signed z w ≤ 5 * (w ⬝ᵥ (L.action z *ᵥ w))) := by
  refine Ev.forall_iff.mpr fun w => ?_
  let s : ℋ ℝ := L.K.val ^ (-0.0002 : ℝ) * ‖w‖^2
  have close (f : ℋ (Phase → ℝ))
      (hf : ∀ y : ℋ Phase, L.Sheet y →
        L.K.g.Sym ⊤ f y (fun _ => L.K.val ^ (2e-5 : ℝ))
          (L.K.val ^ (0.0002 : ℝ) * ‖w‖^2)) :
      Ev (‖f (L.project z) - f z‖ ≤ s) := by
    have e := Gauge.dom_segment (x := z) (y := L.project z) (f := f) fun y hy =>
      let hs := hf y (h.sheet.near (h.near_project.segment_left hy))
      ⟨hs.uc.diff le_top, hs.drift.p1 le_top⟩
    unfold s
    dominance only [e, h.near_project, L.numbers]
  obtain ⟨hp, hg⟩ := Ev.and_iff.mp (Ev.forall_iff.mp h.sheet.projection.form w)
  have hw : Ev (‖w‖^2 ≤ w ⬝ᵥ w) := by
    evt []
    rw [← len_sq_dot]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_len w) _
  have hc : Ev (20 * s ≤ w ⬝ᵥ (L.action (L.project z) *ᵥ w)) := by
    unfold s; dominance only [hp, hw]
  evt [hc, hg, close _ (fun _ hy => hy.action_sym w), close _ (fun _ hy => hy.form_sym w)]
    with hc hg da df
  price +zeta only [hc, hg, da, df]

/-- Incorporate an observing cutoff. -/
def weighted (L : Lens α ι) (a : ℋ (Phase → ℝ)) : ℋ (Phase → Matrix ι ι ℝ) :=
  fun z => a z • L.signed z

variable {a : ℋ (Phase → ℝ)}

private theorem Sheet.form_mul (h : L.Sheet z) (ha : Ev (DifferentiableAt ℝ a z)) :
    Ev (∀ w,
      L.R.form (L.weighted a) z w =
      a z * L.R.form L.signed z w +
      fderiv ℝ a z (L.V z) * (w ⬝ᵥ (L.action z *ᵥ w))) := by
  evt [ha, sym_diff h.signed, h.flow, h.unsigned] with da ds e he
  have ed : fderiv ℝ (L.weighted a) z (L.H z) =
      a z • fderiv ℝ L.signed z (L.H z) + fderiv ℝ a z (L.V z) • L.action z := by
    erw [((Moves.of_diff da).smul (Moves.of_diff ds)).velocity, he.self_of_nhds, e, map_smul]
    simp [smul_smul, mul_comm (L.μ z)]
  intro w
  unfold Op.form
  unfold H p at ed
  rw [ed]
  simp only [weighted, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem cform_gain {P : Op 4 ι} {A : Phase → Matrix ι ι ℝ}
    {y : Phase} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, P.form A y w ≤ -(c * ‖w‖^2)) (v) :
    P.cform A y v ≤ -(c * ‖v‖^2) := by
  unfold Op.cform
  refine (add_le_add (h _) (h _)).trans ?_
  rw [← neg_add, ← mul_add, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Complex.norm_def]
  apply Real.sqrt_le_sqrt
  have bound (f : ι → ℝ) : f i * f i ≤ ‖f‖^2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm f i) _
  exact add_le_add (bound (fun j => (v j).re)) (bound (fun j => (v j).im))

/-- Strictly favorable energy sign if the observing cutoff decreases fast. -/
theorem Thin.gain (h : L.Thin z) (ha : Ev (DifferentiableAt ℝ a z))
    (hp : Ev (0 ≤ a z)) (hd : Ev (fderiv ℝ a z (L.V z) ≤ -10 * a z)) :
    Ev (∀ v, L.R.cform (L.weighted a) z v ≤
      -(L.K.val ^ (-0.0002 : ℝ) * a z * ‖v‖^2)) := by
  evt [hp, hd, h.sheet.form_mul ha, h.sign] with hp hd hf hs
  exact cform_gain (mul_nonneg (Real.rpow_pos_of_pos L.K.pos _).le hp) fun w => by
    rw [hf]; price only [hp, hd, hs w, L.K.pos]

variable {ω : ℋ ℝ}

/-- Crude upper bound on the form. -/
theorem Sheet.loss (h : L.Sheet z)
    (ha : L.K.g.Sym ⊤ a z (fun _ => L.K.val ^ (d+0.002))
      (L.K.val ^ (0.0003 : ℝ) * ω)) (v : ℋ (ι → ℂ)) :
    L.K.g.Dom (L.R.cform (L.weighted a) z v) (L.K.val * ω * ‖v‖^2) := by
  have hd' : L.K.g.Dom (fderiv ℝ a z (L.V z)) (L.K.val ^ (0.4 : ℝ) * ω) := by
    est [h.velocity.val, ha.drift.d1 le_top, L.numbers]
  have hf (w : ℋ (ι → ℝ)) :
      L.K.g.Dom (L.R.form (L.weighted a) z w) (L.K.val * ω * ‖w‖^2) := by
    evrw [Ev.forall_iff.mp (h.form_mul (ha.uc.diff le_top)) w]
    dominance only [ha.val, hd', (h.action_sym w).val, (h.form_sym w).val]
  have hv : L.K.g.Dom v ‖v‖ := .self_norm
  have hr : L.K.g.Dom (fun i => (v i).re) ‖v‖ := .pi fun i => (hv.coord i).clm Complex.reCLM
  have hi : L.K.g.Dom (fun i => (v i).im) ‖v‖ := .pi fun i => (hv.coord i).clm Complex.imCLM
  unfold Op.cform
  dominance only [hr, hi, hf (fun i => (v i).re), hf (fun i => (v i).im)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Lens
