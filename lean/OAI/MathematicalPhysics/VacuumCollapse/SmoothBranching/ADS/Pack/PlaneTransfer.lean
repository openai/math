module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreFock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreVolumeRead

/-!
# Transfer of the optical symbol

We approximate by the plane cut kernels (ADS qquartic). With a fixed
cut we can transfer the pairing via `reads_volumeZ`, allowing genuine
raw Schwartz data without cutting to compact support. Then the tail
estimate identifies the transferred price limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

noncomputable section

section

open Delay ZoomCalc Ultra MeasureTheory
open scoped FastAdd

/-! ## The real tail moment -/

section
variable [Delay.SymbolAPI]

private def weighted (a : Tw → ℝ) (W : Tw) : ℝ :=
  a W / (1+‖W‖)^12

private def cutNorm (T : ℝ) (Z : Tw) : ℝ :=
  ∫ W, |weighted (symbolCut T Z) W|

omit [Delay.SymbolAPI] in
private theorem abs_weighted (a : Tw → ℝ) (W : Tw) :
    |weighted a W| = |a W| / (1+‖W‖)^12 := by
  rw [weighted, abs_div, abs_of_pos (show 0 < (1+‖W‖)^12 by positivity)]

private theorem cutNorm_bound :
    ∃ C D : ℝ, ∀ T, 0 < T → ∀ Z,
      cutNorm T Z ≤ C * ‖Z‖^2 + D * (1+‖Z‖^2) / √T := by
  obtain ⟨C,hC⟩ := integral_symbol_bound
  obtain ⟨D,hD⟩ := integral_symbol_error
  refine ⟨C,D, fun T hT Z => ?_⟩
  let f := weighted (symbolCut T Z)
  let g := weighted (symbol Z)
  have hf : Integrable f := integrable_symbolCut hT Z
  have hg : Integrable g := integrable_symbol Z
  calc
    cutNorm T Z ≤ ∫ W, |g W| + |g W - f W| :=
      integral_mono hf.abs (hg.abs.add (hg.sub hf).abs) fun W => by
        simpa using abs_sub (g W) (g W - f W)
    _ ≤ _ := by
      rw [integral_add hg.abs (show Integrable (fun W => |g W - f W|) from (hg.sub hf).abs)]
      have e (W) : |g W - f W| = |symbol Z W - symbolCut T Z W| / (1+‖W‖)^12 := by
        unfold g f weighted
        rw [← sub_div, abs_div, abs_of_pos (show 0 < (1+‖W‖)^12 by positivity)]
      simp_rw [e, g, abs_weighted]
      exact add_le_add (hC Z) (hD T hT Z)

private def rho (T : ℝ) (Z : Tw) (f : Tw → ℂ) (W : Tw) : ℂ :=
  (f W * symbolCut T Z W) / 2

omit [Delay.SymbolAPI] in
private theorem rho_bound {f : Tw → ℂ} (h : Rapid f) (T : ℝ) (Z W : Tw) :
    ‖‖W‖ * ‖rho T Z f W‖‖ ≤ spn 13 f * |weighted (symbolCut T Z) W| := by
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [rho, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hh : (1+‖W‖)^13 * ‖f W‖ ≤ spn 13 f := by simpa using h.bound 13 0 (Nat.zero_le _) W
  calc
    _ ≤ (1+‖W‖) * (‖f W‖ * |symbolCut T Z W|) := by
      gcongr
      · exact le_add_of_nonneg_left zero_le_one
      · exact div_le_self (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [abs_weighted, ← mul_div_assoc, le_div_iff₀' (by positivity)]
      rw [← mul_assoc, ← pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

private theorem rho_moment {T : ℝ} (hT : 0 < T) (Z : Tw)
    {f : Tw → ℂ} (h : Rapid f) (hi : Integrable (rho T Z f)) :
    Integrable (fun W => ‖W‖ * ‖rho T Z f W‖) ∧
    (∫ W, ‖W‖ * ‖rho T Z f W‖) ≤ spn 13 f * cutNorm T Z := by
  have hs : Integrable (weighted (symbolCut T Z)) := integrable_symbolCut hT Z
  have hs' := hs.abs.const_mul (spn 13 f)
  have hj := hs'.mono' (aestronglyMeasurable_id.norm.mul hi.aestronglyMeasurable.norm)
    (.of_forall (rho_bound h T Z))
  rw [cutNorm, ← integral_const_mul]
  exact ⟨hj, integral_mono hj hs' fun W => (Real.le_norm_self _).trans (rho_bound h T Z W)⟩

end

/-! ## Reading of the cut pairing -/

section
variable [Zoom]
variable {Z W : Zond} {z w : Hy Tw}

private theorem readX (hz : Reads Z z) (hw : Reads W w) :
    Reads (twX Z W) (crossX z w) := by
  refine Reads.div (Reads.sub (.sum ?_) (.sum ?_)) (.ofNat 2) two_ne_zero
  · exact fun i _ => (hz.fst.asSpin i).conj.mul (hw.snd.asSpin i)
  · exact fun i _ => (hz.snd.asSpin i).conj.mul (hw.fst.asSpin i)

private theorem readY (hz : Reads Z z) (hw : Reads W w) :
    Reads (twY Z W) (crossY z w) := by
  refine Reads.div (Reads.sub (.sum ?_) (.sum ?_)) (.ofNat 2) two_ne_zero
  · exact fun i _ => (hz.fst.asSpin i).mul (hw.snd.asSpin i)
  · exact fun i _ => (hz.snd.asSpin i).mul (hw.fst.asSpin i)

variable {T : K} {t : Hy ℝ}

private theorem read_rho [PlaneTheory] {u : KC} {f : Hy (Tw → ℂ)}
    (ht : Reads T t) (hz : Reads Z z) (hw : Reads W w) (hu : Reads u (f w)) :
    Reads (Plane.symbolCut T Z W • u) (rho t z f w) := by
  have hr : Reads (Plane.symbolCut T Z W) (symbolCut t z w / 2) :=
    (Plane.reads_fCut ht (readX hz hw).norm (readY hz hw).norm).div (.ofNat 2) two_ne_zero
  rw [KC.smul_def]
  exact (hr.ofK.mul hu).congr (.of_forall fun [_] => by
    rw [rho, Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm, ← mul_div_assoc])

private theorem mod_norm_sq (hz : Reads Z z) : Moderate (‖z‖^2) := by
  simp only [sq]
  exact hz.moderate_norm.mul hz.moderate_norm

variable [SymbolAPI]

private theorem mod_cutNorm (hT : 0 < T) (ht : Reads T t) (hz : Reads Z z) :
    Moderate (cutNorm t z) := by
  obtain ⟨C,D,h⟩ := cutNorm_bound
  obtain ⟨_,hr⟩ := ((Moderate.const D).mul ((Moderate.const 1).add (mod_norm_sq hz))).exists_value
  have hm := (hr.div ht.sqrt (K.sqrt_pos.mpr hT).ne').moderate
  refine (((Moderate.const C).mul (mod_norm_sq hz)).add hm).of_bound (.of_le ?_ ?_)
  · exact .of_forall (integral_nonneg fun _ => abs_nonneg _)
  · exact (ht.ev_pos hT).mono fun hT => h _ hT _

private theorem read_expectCut
    [IntegrationTheory] [RenderIntegrationTheory] [PlaneTheory]
    {a b : WallOsc} {x y : Hy GravOsc}
    (hk : RapLift (kwig a b) (wigner x y)) (hs : SoftZ (kwig a b))
    (hx : Ev (Rapid x)) (hy : Ev (Rapid y))
    (hz : Reads Z z) (hT : 0 < T) (ht : Reads T t) :
    Reads (opticCut T a b Z) (expectCut t z x y / 2) := by
  have hp := ht.ev_pos hT
  have hi : Ev (Integrable (rho t z (wigner x y))) :=
    ((hp.and hx).and hy).mono fun ⟨⟨h,hx⟩,hy⟩ =>
      (integrable_expectCut h _ hx hy).div_const _
  have hj := ((hp.and hk.rapid).and hi).mono fun ⟨⟨h,hr⟩,hi⟩ => rho_moment h z hr hi
  unfold opticCut
  refine (reads_volumeZ ?_ ?_ hi (hj.mono And.left) ?_).congr (.of_forall (integral_div _ _))
  · exact fun _ _ _ hw => read_rho ht hz hw (hk.reads hw)
  · obtain ⟨q,hq⟩ := hs.boundSupportZ
    exact ⟨q, fun W h => hq W fun e => h (by simp only [e, smul_zero])⟩
  · refine ((hk.mod 13).mul (mod_cutNorm hT ht hz)).of_bound (.of_le ?_ (hj.mono And.right))
    exact .of_forall (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

end

/-! ## Removing the cutoff -/

section
variable [Zoom]

private theorem remove {f : K → KC} {v : KC} (M : K)
    (h : ∀ T, 0 < T → (f T - v).abs ≤ M / T.sqrt) :
    Plane.atInfinity f = v := by
  have hl : LimZ Filter.atTop f v := by
    intro p
    refine (Filter.eventually_gt_atTop ((M / mon p)^2)).mono fun T hT => ?_
    have hp := (sq_nonneg _).trans_lt hT
    refine price_norm_iff.mp ((Price.mon p).of_le (KC.abs_nonneg _) ((h T hp).trans ?_))
    rw [div_le_iff₀ (K.sqrt_pos.mpr hp), ← div_le_iff₀' (mon_pos p)]
    exact le_of_sq_le_sq (by rw [K.sq_sqrt hp.le]; exact hT.le) (K.sqrt_nonneg T)
  exact LimZ.uniq (Classical.epsilon_spec ⟨v,hl⟩) hl

variable [IntegrationTheory] [RenderIntegrationTheory]
  [PhaseTheory] [Pack.RawTheory] [PlaneTheory] [SymbolAPI]

private theorem transfer {a b : WallOsc} {x y : Hy GravOsc}
    (hra : RapLift a x) (hrb : RapLift b y) (ha : SoftZ a) (hb : SoftZ b)
    {Z : Zond} {z : Hy Tw} (hz : Reads Z z) :
    Reads (2 * optic a b Z) (expect z x y) := by
  have hk := hra.kwig hrb ha hb
  have hxy := hra.rapid.and hrb.rapid
  have hm : Moderate (‖expect z x y‖) := by
    obtain ⟨C,h⟩ := expect_bound
    refine (((Moderate.const C).mul (mod_norm_sq hz)).mul (hk.mod 12)).of_bound ?_
    exact .of_le (.of_forall (norm_nonneg _)) (hxy.mono fun hh => h z x y hh.1 hh.2)
  obtain ⟨v,hv⟩ := hm.exists_norm_value (A:=KC)
  suffices optic a b Z = v / 2 by
    rw [this, mul_div_cancel₀ _ two_ne_zero]
    exact hv
  obtain ⟨C,h⟩ := expect_error
  obtain ⟨M,hM⟩ := (((Moderate.const C).mul ((Moderate.const 1).add (mod_norm_sq hz))).mul
    (hk.mod 12)).exists_value
  refine remove M fun T hp => ?_
  obtain ⟨t,ht⟩ := exists_reads T
  have hr := read_expectCut hk (ha.kwig hb) hra.rapid hrb.rapid hz hp ht
  refine (hr.sub (hv.div (.ofNat 2) two_ne_zero)).norm.le
    (hM.div ht.sqrt (K.sqrt_pos.mpr hp).ne') ?_
  refine (hxy.and (ht.ev_pos hp)).mono fun hh => ?_
  rw [← sub_div, norm_div, norm_sub_rev]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (h _ hh.2 z x y hh.1.1 hh.1.2)

end

public theorem makeOpticTransferTheory
    [IntegrationTheory] [RenderIntegrationTheory]
    [PhaseTheory] [Pack.RawTheory] [PlaneTheory] [SymbolAPI] :
    OpticTransferTheory where
  optic := transfer

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeOpticTransferTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
