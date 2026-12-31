module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevDefs
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Periodic Sobolev regularity

Absolute synthesis, embedding at arbitrary real orders,
and comparison with integer-order derivatives. Includes a bridge to
`PDE.HBall`. Also operator interpolation and Poisson summation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Micro
open SmoothBranching.Extensions

open _root_.Filter
open scoped Topology ComplexConjugate

open scoped _root_.ContDiff
open MeasureTheory

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w : Wt (Λ n)} {s t r : ℝ} {a : Arr (Λ n)} {l : List (Fin n)}
variable {f : V n → E} {u : V n → ℂ}
variable {I : Type} {b : FSeq n I} {v : V n → I → ℂ}

/-! ## Absolute synthesis in `C^k` -/

theorem contDiff_synth
    (ha : ∀ l : List (Fin n), l.length ≤ k → Summable (diffsOp l a)) :
    ContDiff ℝ k (synth a) := by
  have ha₀ : Summable a := by simpa using ha [] (by simp)
  let L := (List.finite_length_le (Fin n) k).toFinset
  have hL (l) : l ∈ L ↔ l.length ≤ k := Set.Finite.mem_toFinset _
  let u (p : Λ n) := ∑ l ∈ L, ‖diffsOp l a p‖
  have hu : Summable u := summable_sum fun l hl => (ha l ((hL l).mp hl)).norm
  have hd (p) : ContDiff ℝ k (fun x => osc p x * a p) := (contDiff_osc p).mul contDiff_const
  rw [funext (synth_eq ha₀)]
  refine contDiff_tsum (N := k) hd (fun _ _ => hu.mul_left
    (max 1 (Fintype.card (Fin n) : ℝ) ^ k)) (fun j p x hj => ?_)
  refine (iteratedFDeriv_le_jnorm (Nat.cast_le.mp hj)).trans ?_
  apply jnorm_le_of_pds (hd p).contDiffAt
  intro l hl
  have e : pds l (fun x => osc p x * a p) x = pds l (osc p) x * a p :=
    pds_clm_comp ((ContinuousLinearMap.mul ℝ ℂ).flip (a p)) (contDiff_osc p).contDiffAt
  calc
    _ = ‖diffsOp l a p‖ := by simp [e, pds_osc, diffsOp_apply]
    _ ≤ u p := Finset.single_le_sum (fun l _ => norm_nonneg (diffsOp l a p)) ((hL l).mpr hl)

private theorem continuous_pds (hf : ContDiff ℝ l.length f) : Continuous (pds l f) :=
  (hf.pds l (m := 0) (by simp)).continuous

theorem synth_diffsOp_analyze (hp : TPer u) (hc : ContDiff ℝ l.length u)
    (hs : Summable (diffsOp l (analyze u))) :
    synth (diffsOp l (analyze u)) = pds l u := by
  rw [← analyze_pds hp l hc] at hs ⊢
  exact synth_analyze (hp.pds _) (continuous_pds hc) hs

theorem pds_synth
    (ha : ∀ l' : List (Fin n), l'.length ≤ l.length → Summable (diffsOp l' a)) :
    pds l (synth a) = synth (diffsOp l a) := by
  have ha₀ : Summable a := by simpa using ha [] (by simp)
  rw [← synth_diffsOp_analyze (tper_synth _) (contDiff_synth ha), analyze_synth ha₀]
  rw [analyze_synth ha₀]
  exact ha l le_rfl

theorem pd_synth (ha : Summable a) (hs : ∀ i, Summable (diffOp i a)) (i) :
    pd i (synth a) = synth (diffOp i a) := by
  change pds [i] _ = _
  rw [pds_synth]
  · simp [diffsOp_cons]
  · rintro (_ | ⟨j, _ | ⟨k, l⟩⟩) hl
    · simpa
    · simpa [diffsOp_cons] using hs j
    · simp at hl

section
variable [Fintype I]

theorem contDiff_vsynth
    (hb : ∀ l : List (Fin n), l.length ≤ k → Summable (vdiffsOp l b)) :
    ContDiff ℝ k (vsynth b) := by
  rw [contDiff_pi]
  intro i
  apply contDiff_synth
  intro l hl
  rw [← pr_vdiffsOp]
  exact summable_pr (hb l hl) i

theorem vsynth_vdiffsOp_vanalyze (hp : TPer v) (hc : ContDiff ℝ l.length v)
    (hs : Summable (vdiffsOp l (vanalyze v))) :
    vsynth (vdiffsOp l (vanalyze v)) = pds l v := by
  rw [← vanalyze_pds hp l hc] at hs ⊢
  exact vsynth_vanalyze (hp.pds _) (continuous_pds hc) hs

theorem pds_vsynth
    (hb : ∀ l' : List (Fin n), l'.length ≤ l.length → Summable (vdiffsOp l' b)) :
    pds l (vsynth b) = vsynth (vdiffsOp l b) := by
  have hb₀ : Summable b := by simpa only [vdiffsOp_nil, LinearMap.id_apply] using hb [] (by simp)
  rw [← vsynth_vdiffsOp_vanalyze (tper_vsynth _) (contDiff_vsynth hb), vanalyze_vsynth' hb₀]
  rw [vanalyze_vsynth' hb₀]
  exact hb l le_rfl

theorem pd_vsynth (hb : Summable b) (hs : ∀ i, Summable (vdiffOp i b)) (i) :
    pd i (vsynth b) = vsynth (vdiffOp i b) := by
  change pds [i] _ = _
  rw [pds_vsynth]
  · rw [vdiffsOp_cons, vdiffsOp_nil, LinearMap.comp_apply, LinearMap.id_apply]
  · rintro (_ | ⟨j, _ | ⟨k, l⟩⟩) hl
    · rw [vdiffsOp_nil, LinearMap.id_apply]; exact hb
    · rw [vdiffsOp_cons, vdiffsOp_nil, LinearMap.comp_apply, LinearMap.id_apply]; exact hs j
    · simp at hl

end

theorem Ball.take_diffs (ha : Ball (w * sob k) a r) (hl : l.length ≤ k) :
    Ball w (diffsOp l a) r := by
  have h : w * sob l.length ≤ w * sob k :=
    mul_le_mul_right (sob_mono (Nat.cast_le.mpr hl)) _
  simpa only [one_mul] using (bd_diffsOp w l).ap (ha.wmono h)

theorem Fits.sum_diffs (ha : Fits (w * sob k) a) (hw : Fits w⁻¹ 1)
    (l : List (Fin n)) (hl : l.length ≤ k) : Summable (diffsOp l a) :=
  (ha.self.take_diffs hl).fits.summable hw

theorem Fits.contDiff_weight (ha : Fits (w * sob k) a) (hw : Fits w⁻¹ 1) :
    ContDiff ℝ k (synth a) :=
  contDiff_synth (ha.sum_diffs hw)

theorem Fits.sum_diffs_sob (ha : Fits (sob s) a) (hs : k + (n : ℝ) / 2 < s)
    (l : List (Fin n)) (hl : l.length ≤ k) : Summable (diffsOp l a) := by
  have h : Fits (sob (s-k) * sob k) a := by rwa [← sob_add, sub_add_cancel]
  exact h.sum_diffs (fits_one_sob (lt_sub_iff_add_lt'.mpr hs)) l hl

theorem Fits.contDiff_synth (ha : Fits (sob s) a) (hs : k + (n : ℝ) / 2 < s) :
    ContDiff ℝ k (synth a) :=
  Micro.contDiff_synth (ha.sum_diffs_sob hs)

theorem Fits.pds_synth (ha : Fits (sob s) a) (hs : l.length + (n : ℝ) / 2 < s) :
    pds l (synth a) = synth (diffsOp l a) :=
  Micro.pds_synth (ha.sum_diffs_sob hs)

theorem smooth_synth (ha : ∀ s, Fits (sob s) a) : ContDiff ℝ ∞ (synth a) :=
  contDiff_infty.mpr fun _ => (ha _).contDiff_synth (lt_add_one _)

section
variable {z : Wt (Λ n × I)}

theorem Ball.take_vdiffs (hb : Ball (z * vsob k) b r) (hl : l.length ≤ k) :
    Ball z (vdiffsOp l b) r := by
  have h : z * vsob l.length ≤ z * vsob k :=
    mul_le_mul_right (vsob_mono (Nat.cast_le.mpr hl)) _
  simpa only [one_mul] using (bd_vdiffsOp z l).ap (hb.wmono h)

theorem Fits.sum_vdiffs (hb : Fits (z * vsob k) b) (hw : Fits z⁻¹ 1)
    (l : List (Fin n)) (hl : l.length ≤ k) : Summable (vdiffsOp l b) :=
  (hb.self.take_vdiffs hl).fits.summable hw

variable [Fintype I]

theorem Fits.contDiff_vweight (hb : Fits (z * vsob k) b) (hw : Fits z⁻¹ 1) :
    ContDiff ℝ k (vsynth b) :=
  contDiff_vsynth (hb.sum_vdiffs hw)

theorem Fits.sum_vdiffs_vsob (hb : Fits (vsob s) b) (hs : k + (n : ℝ) / 2 < s)
    (l : List (Fin n)) (hl : l.length ≤ k) : Summable (vdiffsOp l b) := by
  have h : Fits (vsob (s-k) * vsob k) b := by rwa [← vsob_add, sub_add_cancel]
  exact h.sum_vdiffs (fits_one_vsob (lt_sub_iff_add_lt'.mpr hs)) l hl

theorem Fits.contDiff_vsynth (hb : Fits (vsob s) b) (hs : k + (n : ℝ) / 2 < s) :
    ContDiff ℝ k (vsynth b) :=
  Micro.contDiff_vsynth (hb.sum_vdiffs_vsob hs)

theorem Fits.pds_vsynth (hb : Fits (vsob s) b) (hs : l.length + (n : ℝ) / 2 < s) :
    pds l (vsynth b) = vsynth (vdiffsOp l b) :=
  Micro.pds_vsynth (hb.sum_vdiffs_vsob hs)

theorem smooth_vsynth (hb : ∀ s, Fits (vsob s) b) : ContDiff ℝ ∞ (vsynth b) :=
  contDiff_infty.mpr fun _ => (hb _).contDiff_vsynth (lt_add_one _)

end

/-! ## Derivative comparison -/

theorem sends_pds (hp : TPer f) (hc : ContDiff ℝ l.length f) :
    Physical.Sends (diffsOp l) f (pds l f) := by
  refine ⟨hp.pds l, continuous_pds hc, fun L => ?_⟩
  let A := Complex.ofRealCLM.comp L
  have h : pds l (fun x => A (f x)) = fun x => A (pds l f x) :=
    funext fun _ => pds_clm_comp A hc.contDiffAt
  rw [rayAnalyze_def, rayAnalyze_def]
  change analyze (fun x => A (pds l f x)) = _
  rw [← h, analyze_pds (hp.map A) l (A.contDiff.comp hc)]
  rfl

theorem sends_pd (hp : TPer f) (hc : ContDiff ℝ 1 f) (i) :
    Physical.Sends (diffOp i) f (pd i f) := by
  simpa [diffsOp_cons, pds_cons] using sends_pds (l := [i]) hp (by simpa)

theorem TorBall.take_pd (hf : TorBall (w * sob 1) f r) (hc : ContDiff ℝ 1 f) (i) :
    TorBall w (pd i f) r := by
  simpa using (sends_pd hf.per hc i).torBall hf (bd_diffOp _ _)

theorem TorBall.lift_pd (hf : TorBall w f r) (hc : ContDiff ℝ 1 f)
    (hd : ∀ i, TorBall w (pd i f) r) :
    TorBall (w * sob 1) f ((n + 1) * r) := by
  refine .of_test hf.per hf.continuous fun L hL => (hf.test hL).lift_diff fun i => ?_
  rw [← (sends_pd hf.per hc i).ray]
  exact (hd i).test hL

theorem TorBall.pd_lower (hf : TorBall (sob s) f r) (hc : ContDiff ℝ 1 f) (i) :
    TorBall (sob (s - 1)) (pd i f) r := by
  apply TorBall.take_pd _ hc
  rwa [← sob_add, sub_add_cancel]

theorem TorBall.pd_higher (hf : TorBall (sob s) f r) (hc : ContDiff ℝ 1 f)
    (hd : ∀ i, TorBall (sob s) (pd i f) r) :
    TorBall (sob (s+1)) f ((n + 1) * r) := by
  rw [sob_add]; exact hf.lift_pd hc hd

theorem TorBall.take_pds (hf : TorBall (w * sob k) f r) (hc : ContDiff ℝ k f)
    (hl : l.length ≤ k) : TorBall w (pds l f) r := by
  have h := sends_pds hf.per (hc.of_le (Nat.cast_le.mpr hl))
  refine .of_test h.per h.continuous fun L hL => ?_
  rw [h.ray]
  exact (hf.test hL).take_diffs hl

theorem torBall_lift_pds (hc : ContDiff ℝ k f)
    (hd : ∀ l : List (Fin n), l.length ≤ k → TorBall w (pds l f) r) :
    TorBall (w * sob k) f ((n + 1)^k * r) := by
  induction k generalizing f with
  | zero => simpa using hd [] (by simp)
  | succ k ih =>
    rw [Nat.cast_succ, sob_add, ← mul_assoc, pow_succ', mul_assoc _ _ r]
    apply TorBall.lift_pd
    · exact ih (hc.of_le (by norm_cast; omega)) (fun l hl => hd l (by omega))
    · exact hc.of_le (by norm_cast; omega)
    intro i
    apply ih (hc.pd i (by simp))
    intro l hl
    simpa [pds_append, pds_cons] using hd (l ++ [i]) (by simpa)

theorem TorBall.pds_lower (hf : TorBall (sob s) f r) (hc : ContDiff ℝ l.length f) :
    TorBall (sob (s - l.length)) (pds l f) r := by
  apply TorBall.take_pds _ hc le_rfl
  rwa [← sob_add, sub_add_cancel]

theorem TorBall.pds_one (hf : TorBall (sob k) f r) (hc : ContDiff ℝ k f)
    (hl : l.length ≤ k) : TorBall 1 (pds l f) r :=
  TorBall.take_pds (by simpa) hc hl

theorem torBall_integer (hc : ContDiff ℝ k f)
    (hd : ∀ l : List (Fin n), l.length ≤ k → TorBall 1 (pds l f) r) :
    TorBall (sob k) f ((n + 1)^k * r) := by
  simpa using torBall_lift_pds hc hd

/-! ## Integer order -/

theorem torBall_of_pds (hp : TPer f) (hc : ContDiff ℝ k f)
    (h : ∀ l : List (Fin n), l.length ≤ k → ∀ x, ‖pds l f x‖ ≤ r) :
    TorBall (sob k) f ((n + 1)^k * r) :=
  torBall_integer hc fun l hl => torBall_of_bound (hp.pds _)
    (continuous_pds (hc.of_le (Nat.cast_le.mpr hl))) (h l hl)

theorem torBall_of_jnorm (hp : TPer f) (hc : ContDiff ℝ k f) (h : ∀ x, jnorm k f x ≤ r) :
    TorBall (sob k) f ((n + 1)^k * r) :=
  torBall_of_pds hp hc fun _ hl x => (norm_pds_le_jnorm hc.contDiffAt hl).trans (h x)

theorem tper_jnorm (hp : TPer f) (k : ℕ) : TPer (jnorm k f) := by
  intro x p
  rw [← jnorm_comp_add_right, funext (fun y => hp y p)]

theorem TPer.exists_jnorm (hp : TPer f) (hc : ContDiff ℝ k f) :
    ∃ C, ∀ x, jnorm k f x ≤ C := by
  obtain ⟨C, hC⟩ := (tper_jnorm hp k).exists_bound hc.continuous_jnorm
  exact ⟨C, fun x => (Real.le_norm_self _).trans (hC x)⟩

theorem tor_mem_sob (hp : TPer f) (hc : ContDiff ℝ k f) (hk : s ≤ k) :
    (torGauge (sob s)).mem f := by
  obtain ⟨C, hC⟩ := hp.exists_jnorm hc
  exact ⟨_, (torBall_of_jnorm hp hc hC).wmono (sob_mono hk)⟩

theorem tor_mem_smooth (hp : TPer f) (hc : ContDiff ℝ ∞ f) (s : ℝ) :
    (torGauge (sob s)).mem f :=
  tor_mem_sob hp (contDiff_infty.mp hc _) (Nat.le_ceil s)

theorem torBall_of_jnorm_one (hp : TPer f) (hc : ContDiff ℝ k f)
    (h : TorBall 1 (jnorm k f) r) : TorBall (sob k) f ((n + 1)^k * r) :=
  torBall_integer hc fun _ hl => h.one_dom_real (hp.pds _)
    (continuous_pds (hc.of_le (Nat.cast_le.mpr hl)))
    (fun _ => (norm_pds_le_jnorm hc.contDiffAt hl).trans (Real.le_norm_self _))

theorem torBall_jnorm_one (n k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C ≥ 0, ∀ {f : V n → E} {r}, TorBall (sob k) f r → ContDiff ℝ k f →
      TorBall 1 (jnorm k f) (C * r) := by
  let c := max 1 (Fintype.card (Fin n) : ℝ) ^ k
  let L := (List.finite_length_le (Fin n) k).toFinset
  have hL (l) : l ∈ L ↔ l.length ≤ k := Set.Finite.mem_toFinset _
  refine ⟨|c| * (L.card * frameCost E),
    mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (frameCost_nonneg _)), ?_⟩
  intro f r hf hc
  have h := (TorBall.sum fun l hl => (hf.pds_one hc ((hL l).mp hl)).one_norm).smul c
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc _ _ r, ← mul_assoc _ _ r] at h
  apply h.one_dom_real (tper_jnorm hf.per k) hc.continuous_jnorm
  intro x
  rw [Real.norm_of_nonneg (jnorm_nonneg ..), Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine (jnorm_le_of_pds hc.contDiffAt ?_).trans (Real.le_norm_self _)
  intro l hl
  exact Finset.single_le_sum (fun l _ => norm_nonneg (pds l f x)) ((hL l).mpr hl)

theorem torBall_of_jnorm_l2 (hp : TPer f) (hc : ContDiff ℝ k f) (hr : 0 ≤ r)
    (h : ∫ x, jnorm k f x ^ 2 ∂tvol ≤ r ^ 2) :
    TorBall (sob k) f ((n + 1)^k * r) := by
  apply torBall_of_jnorm_one hp hc
  rw [torBall_one_real_iff (tper_jnorm hp k) hc.continuous_jnorm]
  exact ⟨hr, by simpa using h⟩

theorem torBall_jnorm_l2 (n k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C ≥ 0, ∀ {f : V n → E} {r}, TorBall (sob k) f r → ContDiff ℝ k f →
      ∫ x, jnorm k f x ^ 2 ∂tvol ≤ (C * r) ^ 2 := by
  obtain ⟨C, hC, h⟩ := torBall_jnorm_one n k E
  refine ⟨C, hC, fun {f r} hf hc => ?_⟩
  have hj := h hf hc
  simpa using ((torBall_one_real_iff hj.per hj.continuous).mp hj).2

/-! ## Sobolev embedding -/

theorem TorBall.drop_k (hf : TorBall (w * sob k) f r) : TorBall w f r := by
  have h : w * sob 0 ≤ w * sob k := mul_le_mul_right (sob_mono (by positivity)) _
  exact hf.wmono (by simpa using h)

section
variable [FiniteDimensional ℝ E]

theorem TorBall.contDiff_weight (hf : TorBall (w * sob k) f r) (hw : Fits w⁻¹ 1) :
    ContDiff ℝ k f := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hg : ContDiff ℝ k (e ∘ f) := by
    rw [contDiff_pi]
    intro i
    let L := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    have h := (hf.ray L).fits.contDiff_weight hw
    rw [hf.drop_k.synth_ray hw L] at h
    exact Complex.reCLM.contDiff.comp h
  convert e.symm.contDiff.comp hg
  funext x
  exact (e.symm_apply_apply _).symm

theorem TorBall.contDiff (hf : TorBall (sob s) f r) (hs : k + (n : ℝ) / 2 < s) :
    ContDiff ℝ k f := by
  have h : TorBall (sob (s-k) * sob k) f r := by rwa [← sob_add, sub_add_cancel]
  exact h.contDiff_weight (fits_one_sob (lt_sub_iff_add_lt'.mpr hs))

theorem TorBall.jnorm_weight (hf : TorBall (w * sob k) f r) (hw : Ball w⁻¹ 1 t) (x) :
    jnorm k f x ≤ max 1 (n : ℝ) ^ k * (t * r) := by
  have hc := hf.contDiff_weight hw.fits
  simpa using jnorm_le_of_pds hc.contDiffAt
    (fun _ hl => (hf.take_pds hc hl).norm_le hw x)

def jetEmbedC (n k : ℕ) (s : ℝ) : ℝ :=
  max 1 (max 1 (n : ℝ) ^ k * embedC n (s-k))

theorem jetEmbedC_pos (n k : ℕ) (s : ℝ) : 0 < jetEmbedC n k s :=
  lt_of_lt_of_le zero_lt_one (le_max_left ..)

theorem TorBall.jnorm_le (hf : TorBall (sob s) f r) (hs : k + (n : ℝ) / 2 < s) (x) :
    jnorm k f x ≤ jetEmbedC n k s * r := by
  have h : TorBall (sob (s-k) * sob k) f r := by rwa [← sob_add, sub_add_cancel]
  refine (h.jnorm_weight (ball_one_sob (lt_sub_iff_add_lt'.mpr hs)) x).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg

theorem TorBall.norm_iteratedFDeriv_le (hf : TorBall (sob s) f r)
    (hs : k + (n : ℝ) / 2 < s) {j : ℕ} (hj : j ≤ k) (x) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ jetEmbedC n k s * r :=
  (iteratedFDeriv_le_jnorm hj).trans (hf.jnorm_le hs x)

theorem tor_smooth_iff :
    TPer f ∧ ContDiff ℝ ∞ f ↔ ∀ s, (torGauge (sob s)).mem f := by
  refine ⟨fun h => tor_mem_smooth h.1 h.2, fun h => ⟨(h 0).choose_spec.per,
    contDiff_infty.mpr (fun k => ?_)⟩⟩
  exact TorBall.contDiff (h _).choose_spec (lt_add_one _)

end

/-! ## Analysis and inversion for smooth fields -/

theorem fits_analyze_sob (hp : TPer u) (hc : ContDiff ℝ k u) (hk : s ≤ k) :
    Fits (sob s) (analyze u) :=
  (TorBall.analyze_ball (tor_mem_sob hp hc hk).choose_spec).fits

theorem fits_analyze_smooth (hp : TPer u) (hc : ContDiff ℝ ∞ u) (s : ℝ) :
    Fits (sob s) (analyze u) :=
  fits_analyze_sob hp (contDiff_infty.mp hc _) (Nat.le_ceil s)

theorem summable_analyze (hp : TPer u) (hc : ContDiff ℝ k u) (hk : (n : ℝ) / 2 < k) :
    Summable (analyze u) :=
  (fits_analyze_sob hp hc le_rfl).summable_sob hk

theorem summable_analyze_smooth (hp : TPer u) (hc : ContDiff ℝ ∞ u) : Summable (analyze u) :=
  (fits_analyze_smooth hp hc _).summable_sob (lt_add_one _)

theorem synth_analyze_smooth (hp : TPer u) (hc : ContDiff ℝ ∞ u) : synth (analyze u) = u :=
  synth_analyze hp hc.continuous (summable_analyze_smooth hp hc)

theorem hasSum_analyze (hp : TPer u) (hc : ContDiff ℝ k u) (hk : (n : ℝ) / 2 < k) (x) :
    HasSum (fun p => osc p x * analyze u p) (u x) := by
  have hs := summable_analyze hp hc hk
  simpa only [synth_analyze hp hc.continuous hs] using hasSum_synth hs x

/-- Poisson summation with compact support and finitely many derivatives. -/
theorem hasSum_ft_period (hs : HasCompactSupport u) (hc : ContDiff ℝ k u)
    (hk : (n : ℝ) / 2 < k) (x) :
    HasSum (fun p => osc p x * ft u (freq p)) (periodSum u x) := by
  have hi := hc.continuous.integrable_of_hasCompactSupport hs (μ := volume)
  simpa only [analyze_periodSum hi] using
    hasSum_analyze (tper_periodSum u) (contDiff_periodSum hs hc) hk x

section
variable [Fintype I]

theorem fits_vanalyze_sob (hp : TPer v) (hc : ContDiff ℝ k v) (hk : s ≤ k) :
    Fits (vsob s) (vanalyze v) :=
  (TorBall.vanalyze_sob (tor_mem_sob hp hc hk).choose_spec).fits

theorem fits_vanalyze_smooth (hp : TPer v) (hc : ContDiff ℝ ∞ v) (s : ℝ) :
    Fits (vsob s) (vanalyze v) :=
  fits_vanalyze_sob hp (contDiff_infty.mp hc _) (Nat.le_ceil s)

theorem summable_vanalyze (hp : TPer v) (hc : ContDiff ℝ k v) (hk : (n : ℝ) / 2 < k) :
    Summable (vanalyze v) :=
  (fits_vanalyze_sob hp hc le_rfl).summable_vsob hk

theorem summable_vanalyze_smooth (hp : TPer v) (hc : ContDiff ℝ ∞ v) :
    Summable (vanalyze v) :=
  (fits_vanalyze_smooth hp hc _).summable_vsob (lt_add_one _)

theorem vsynth_vanalyze_smooth (hp : TPer v) (hc : ContDiff ℝ ∞ v) :
    vsynth (vanalyze v) = v :=
  vsynth_vanalyze hp hc.continuous (summable_vanalyze_smooth hp hc)

theorem hasSum_vanalyze (hp : TPer v) (hc : ContDiff ℝ k v) (hk : (n : ℝ) / 2 < k) (x) :
    HasSum (fun p => osc p x • vecAt p (vanalyze v)) (v x) := by
  have hs := summable_vanalyze hp hc hk
  simpa only [vsynth_vanalyze hp hc.continuous hs] using hasSum_vsynth hs x

theorem Ball.tor_vsynth (hb : Ball (vsob s) b r) (hs : (n : ℝ) / 2 < s) :
    TorBall (sob s) (vsynth b) r := by
  have h := hb.fits.summable_vsob hs
  apply Ball.torBall_vsob _ (tper_vsynth _) (continuous_vsynth h)
  rwa [vanalyze_vsynth' h]

theorem smooth_vanalyze_iff (hp : TPer v) (hc : Continuous v) :
    ContDiff ℝ ∞ v ↔ ∀ s, Fits (vsob s) (vanalyze v) :=
  ⟨fits_vanalyze_smooth hp, fun h => (tor_smooth_iff.mpr
    (fun s => ⟨_, (h s).self.torBall_vsob hp hc⟩)).2⟩

end

theorem Ball.tor_synth (ha : Ball (sob s) a r) (hs : (n : ℝ) / 2 < s) :
    TorBall (sob s) (synth a) r := by
  have h := ha.fits.summable_sob hs
  apply Ball.torBall_sob _ (tper_synth _) (continuous_synth h)
  rwa [analyze_synth h]

theorem smooth_analyze_iff (hp : TPer u) (hc : Continuous u) :
    ContDiff ℝ ∞ u ↔ ∀ s, Fits (sob s) (analyze u) :=
  ⟨fits_analyze_smooth hp, fun h => (tor_smooth_iff.mpr
    (fun s => ⟨_, (h s).self.torBall_sob hp hc⟩)).2⟩

/-! ## Compatibility with `PDE` -/

theorem pde_periodic {G : Type*} (g : V 3 → G) : PDE.IsPeriodic g ↔ TPer g := Iff.rfl

theorem pde_mode (p : Λ 3) : PDE.mode p = osc p := rfl

theorem pde_weight (p : Λ 3) : PDE.weight p = brk (freq p) ^ 2 :=
  (brk_sq _).symm

theorem pde_weight_pow (k : ℕ) (p : Λ 3) : PDE.weight p ^ k = sob k p ^ 2 := by
  rw [pde_weight, sob_apply, Real.rpow_natCast, ← pow_mul, ← pow_mul, mul_comm]

theorem pde_coeff {g : V 3 → ℝ} (hg : Integrable g tvol) :
    PDE.coeff g = analyze (fun x => (g x : ℂ)) :=
  funext fun p => (analyze_eq hg.ofReal p).symm

theorem hBall_iff_torBall {g : V 3 → E} :
    PDE.HBall k g r ↔ TorBall (sob k) g r := by
  constructor
  · intro h
    refine ⟨h.periodic, h.continuous, h.nonneg, fun L =>
      ⟨mul_nonneg (norm_nonneg _) h.nonneg, fun S => ?_⟩⟩
    rw [← pde_coeff (integrable_tvol (L.continuous.comp' h.continuous))]
    simpa only [pde_weight_pow, ← mul_pow] using h.bound L S
  · intro h
    refine ⟨h.per, h.continuous, h.nonneg, fun L S => ?_⟩
    rw [pde_coeff (integrable_tvol (L.continuous.comp' h.continuous))]
    simpa only [pde_weight_pow, ← mul_pow] using (h.bound L).bound S

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.HBall.torBall {g : V 3 → E} (h : PDE.HBall k g r) :
    TorBall (sob k) g r := hBall_iff_torBall.mp h

theorem TorBall.hBall {g : V 3 → E} (h : TorBall (sob k) g r) :
    PDE.HBall k g r := hBall_iff_torBall.mpr h

/-! ## Auxiliary: decay weights for kernels -/

section
variable [Fintype I]

theorem integrable_brk_smul (hr : 0 < r) (hs : s < -(Fintype.card I : ℝ)) :
    Integrable (fun y : I → ℝ => r ^ Fintype.card I * brk (r • y) ^ s) :=
  ((integrable_brk hs).comp_smul hr.ne').const_mul _

theorem integral_brk_smul (hr : 0 < r) (s : ℝ) :
    ∫ y : I → ℝ, r ^ Fintype.card I * brk (r • y) ^ s = ∫ y : I → ℝ, brk y ^ s := by
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg _ (fun y => brk y ^ s) r (hR := hr.le)]
  simp [smul_eq_mul, hr.ne']

end

/-! ## Strong topology, approximation -/

section
variable {α : Type*} {p : Filter α} {g : α → V n → E}

private theorem eps_helper (d : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, d * δ ≤ ε := by
  refine ⟨ε / (|d| + 1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm d]
  gcongr
  exact (le_abs_self d).trans (le_add_of_nonneg_right zero_le_one)

theorem tor_tendsto_ray (h : (torGauge w).Tendsto g p f) (L : E →L[ℝ] ℝ) :
    WTendsto w (fun i => rayAnalyze L (g i)) p (rayAnalyze L f) := by
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := eps_helper ‖L‖ hε
  filter_upwards [h δ hδ] with i hi
  rw [← map_sub]
  exact (TorBall.ray hi L).mono he

theorem tor_tendsto_of_ray [FiniteDimensional ℝ E]
    (hf : TPer f) (hc : Continuous f)
    (hg : ∀ᶠ i in p, TPer (g i) ∧ Continuous (g i))
    (h : ∀ L, WTendsto w (fun i => rayAnalyze L (g i)) p (rayAnalyze L f)) :
    (torGauge w).Tendsto g p f := by
  intro ε hε
  let basis := Module.finBasis ℝ E
  let L := fun j => (basis.coord j).toContinuousLinearMap
  obtain ⟨δ, hδ, he⟩ := eps_helper (∑ j, ‖basis j‖) hε
  filter_upwards [hg, eventually_all.mpr fun j => h (L j) δ hδ] with i hi H
  rw [Finset.sum_mul] at he
  refine (TorBall.of_basis basis (a := fun _ => δ) ?_).mono he
  intro j
  change TorBall w (fun x => L j ((g i - f) x)) δ
  rw [torBall_real_iff]
  refine ⟨(hi.1.sub hf).map _, (L j).continuous.comp (hi.2.sub hc), ?_⟩
  rw [← rayAnalyze_def, map_sub]
  exact H j

theorem tor_tendsto_jnorm [FiniteDimensional ℝ E]
    (h : (torGauge (sob s)).Tendsto g p f) (hs : k + (n : ℝ) / 2 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, ContDiff ℝ k (g i - f) ∧ ∀ x, jnorm k (g i - f) x ≤ ε := by
  obtain ⟨δ, hδ, he⟩ := eps_helper (jetEmbedC n k s) hε
  filter_upwards [h δ hδ] with i hi
  exact ⟨TorBall.contDiff hi hs, fun x => (TorBall.jnorm_le hi hs x).trans he⟩

theorem tor_tendsto_jnorm_of_pointwise [FiniteDimensional ℝ E]
    (hs : k + (n : ℝ) / 2 < s)
    (ht : Tendsto g p (𝓝 f)) (hb : ∀ᶠ i in p, TorBall (sob s) (g i) r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, ContDiff ℝ k (g i - f) ∧ ∀ x, jnorm k (g i - f) x ≤ ε := by
  obtain ⟨t, hl, hu⟩ := exists_between hs
  exact tor_tendsto_jnorm (tor_tendsto_sob ((le_add_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ k)).trans_lt hs) hu ht hb) hl hε

end

section
variable {α : Type*} {p : Filter α}

theorem WTendsto.diag_var {w' z : Wt I} {x d : Arr I} {y m : α → Arr I}
    (h : WTendsto w' y p x) (hx : Fits w' x)
    (ht : Tendsto m p (𝓝 d)) (hb : ∀ᶠ i in p, Bd w' z (diagOp (m i)) r) :
    WTendsto z (fun i => diagOp (m i) (y i)) p (diagOp d x) := by
  refine wtendsto_apply_columns hb (produces_diagOp _).byRows (fun j => ?_) h hx
  simp only [diagOp_unit]
  have h' : Tendsto (fun i => ‖m i j - d j‖ * z j) p (𝓝 0) := by
    simpa using ((tendsto_pi_nhds.mp ht j).sub_const (d j)).norm.mul_const (z j)
  refine .of_ball h' (.of_forall fun i => ?_)
  rw [← sub_smul]
  exact (ball_unit z j).smul _

theorem bd_diag_same {d : Arr I} (hr : 0 ≤ r) (hd : ∀ i, ‖d i‖ ≤ r) (z : Wt I) :
    Bd z z (diagOp d) r := bd_diagOp hr fun i =>
  (mul_le_mul_of_nonneg_left (hd i) (z.pos i).le).trans_eq (mul_comm _ _)

theorem tor_tendsto_diag [FiniteDimensional ℝ E] {g : α → V n → E}
    (hf : (torGauge w).mem f) {m : α → Arr (Λ n)}
    (ht : Tendsto m p (𝓝 1)) (hb : ∀ᶠ i in p, ∀ j, ‖m i j‖ ≤ r)
    (hg : ∀ᶠ i in p, Physical.Sends (diagOp (m i)) f (g i)) :
    (torGauge w).Tendsto g p f := by
  obtain ⟨c, hc : TorBall _ _ _⟩ := hf
  apply tor_tendsto_of_ray hc.per hc.continuous (hg.mono fun _ h => ⟨h.per, h.continuous⟩)
  intro L ε hε
  have hb' : ∀ᶠ i in p, Bd w w (diagOp (m i)) r :=
    hb.mono fun _ h => bd_diag_same ((norm_nonneg _).trans (h 0)) h _
  have h := WTendsto.const.diag_var (hc.ray L).fits ht hb' ε hε
  have e : diagOp (1 : Arr (Λ n)) = LinearMap.id := by
    ext; simp [diagOp_apply]
  simp only [e, LinearMap.id_apply] at h
  filter_upwards [h, hg] with i hi hg
  rwa [hg.ray]

theorem FinSupp.apply_diag_right {d : Arr I} (hd : FinSupp d) (x) : FinSupp (Micro.diagOp d x) :=
  hd.mono (by simp +contextual [diagOp_apply])

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

open Physical

theorem sends_diag_finite (ha : FinSupp a) (hr : flipConj a = a) (g : V n → G) :
    Sends (diagOp a) g (lift (diagOp a) g) :=
  sends_lift (by simp [flipConj_diagOp, hr]) (fun _ => (ha.apply_diag_right _).summable)

theorem smooth_lift_diag_finite (ha : FinSupp a) (hr : flipConj a = a) (g : V n → G) :
    ContDiff ℝ ∞ (lift (diagOp a) g) := by
  have h := sends_diag_finite ha hr g
  refine (tor_smooth_iff.mpr (fun s => torGauge_mem_iff.mpr
    ⟨h.per, h.continuous, fun L => ?_⟩)).2
  rw [h.ray]
  exact (ha.apply_diag_right _).fits _

theorem tor_tendsto_diag_finite {g : V n → G}
    (hg : (torGauge w).mem g) {m : α → Arr (Λ n)} (ht : Tendsto m p (𝓝 1))
    (hb : ∀ᶠ i in p, ∀ j, ‖m i j‖ ≤ r)
    (hm : ∀ᶠ i in p, FinSupp (m i) ∧ flipConj (m i) = m i) :
    (torGauge w).Tendsto (fun i => lift (diagOp (m i)) g) p g :=
  tor_tendsto_diag hg ht hb (hm.mono fun _ h => sends_diag_finite h.1 h.2 _)

private theorem freqBall_mask (n : ℕ) (r : ℝ) :
    let d : Arr (Λ n) := (freqBall n r : Set _).indicator 1
    FinSupp d ∧ flipConj d = d := by
  constructor
  · exact (freqBall n r).finite_toSet.subset (Set.support_indicator_subset ..)
  · funext j
    simp [flipConj_apply, Set.indicator]

theorem sends_freqBall (g : V n → G) (r : ℝ) :
    Sends (projOp (freqBall n r)) g (lift (projOp (freqBall n r)) g) :=
  sends_diag_finite (freqBall_mask ..).1 (freqBall_mask ..).2 g

theorem TorBall.trunc_freq {g : V n → G} (hg : TorBall w g r) (R : ℝ) :
    TorBall w (lift (projOp (freqBall n R)) g) r := by
  simpa using (sends_freqBall g R).torBall hg (bd_projOp _ _)

theorem smooth_trunc_freq (g : V n → G) (r : ℝ) :
    ContDiff ℝ ∞ (lift (projOp (freqBall n r)) g) :=
  smooth_lift_diag_finite (freqBall_mask ..).1 (freqBall_mask ..).2 g

theorem tor_tendsto_trunc {g : V n → G} (hg : (torGauge w).mem g) :
    (torGauge w).Tendsto (fun R => lift (projOp (freqBall n R)) g) atTop g := by
  refine tor_tendsto_diag_finite hg (r := 1) ?_ ?_ (.of_forall (freqBall_mask n))
  · refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖freq j‖] with R h
    simp [h]
  · exact .of_forall fun _ _ => by simp [Set.indicator]; split <;> simp

theorem TorBall.exists_smooth {g : V n → G} (hg : TorBall w g r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g', ContDiff ℝ ∞ g' ∧ TorBall w g' r ∧ TorBall w (g' - g) ε := by
  obtain ⟨R, h⟩ := (tor_tendsto_trunc ⟨_, hg⟩ ε hε).exists
  exact ⟨_, smooth_trunc_freq g R, hg.trunc_freq R, h⟩

end

/-! ## Operator interpolation

Three-lines on finite matrix tests, then split on the input side to
verify compatibility of the actual operator with the matrix
on the whole interpolated space.
-/

section

open Complex.HadamardThreeLines

private def StripReg (h : ℂ → ℂ) : Prop :=
  Differentiable ℂ h ∧ ∃ C, ∀ ζ ∈ verticalClosedStrip 0 1, ‖h ζ‖ ≤ C

private theorem strip_const (c : ℂ) : StripReg (fun _ => c) :=
  ⟨differentiable_const _, ‖c‖, fun _ _ => le_rfl⟩

private theorem StripReg.add {g h} (hg : StripReg g) (hh : StripReg h) :
    StripReg (fun ζ => g ζ + h ζ) := by
  obtain ⟨dg, C, hC⟩ := hg
  obtain ⟨dh, D, hD⟩ := hh
  exact ⟨dg.add dh, C+D, fun ζ hz =>
    (norm_add_le ..).trans (add_le_add (hC ζ hz) (hD ζ hz))⟩

private theorem StripReg.mul {g h} (hg : StripReg g) (hh : StripReg h) :
    StripReg (fun ζ => g ζ * h ζ) := by
  obtain ⟨dg, C, hC⟩ := hg
  obtain ⟨dh, D, hD⟩ := hh
  exact ⟨dg.mul dh, C*D, fun ζ hz =>
    (norm_mul_le ..).trans (mul_le_mul (hC ζ hz) (hD ζ hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hC ζ hz)))⟩

private theorem strip_sum {h : I → ℂ → ℂ} (hh : ∀ i, StripReg (h i)) (S : Finset I) :
    StripReg (fun ζ => ∑ i ∈ S, h i ζ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using strip_const 0
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (hh i).add ih

variable {J : Type} {θ c d : ℝ} {p p' : Wt I} {q q' : Wt J} {T : Op I J}

private theorem strip_test {A : ℂ → Op I J}
    (hg : ∀ j i, StripReg (fun ζ => mat (A ζ) j i))
    (h₀ : ∀ ζ : ℂ, ζ.re = 0 → TestBd p q (A ζ) c)
    (h₁ : ∀ ζ : ℂ, ζ.re = 1 → TestBd p q (A ζ) d)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    TestBd p q (A θ) (c ^ (1-θ) * d ^ θ) := by
  apply TestBd.of_pair
  intro x y hx hy ux uy
  have hr : StripReg (fun ζ => pair y (A ζ x)) := by
    simp_rw [hy.pair_eq_sum_left, hx.apply_eq_sum]
    exact strip_sum (fun j => (strip_const _).mul
      (strip_sum (fun i => (hg j i).mul (strip_const _)) _)) _
  obtain ⟨hd, C, hC⟩ := hr
  exact norm_le_interp_of_mem_verticalClosedStrip₀₁' (fun ζ => pair y (A ζ x)) (z := θ)
    hθ hd.diffContOnCl ⟨C, by rintro _ ⟨ζ, hz, rfl⟩; exact hC ζ hz⟩
    (fun ζ hz => (h₀ ζ hz).pair_le hx ux uy)
    (fun ζ hz => (h₁ ζ hz).pair_le hx ux uy)

namespace Wt

@[simp] theorem mix_zero (p p' : Wt I) : p.mix p' 0 = p := by
  ext; simp [mix_apply]

@[simp] theorem mix_one (p p' : Wt I) : p.mix p' 1 = p' := by
  ext; simp [mix_apply]

theorem mix_inv (p p' : Wt I) (θ) : p⁻¹.mix p'⁻¹ θ = (p.mix p' θ)⁻¹ := by
  ext i; simp [mix_apply, Real.inv_rpow (p.nonneg i), Real.inv_rpow (p'.nonneg i), mul_comm]

@[simp] theorem mix_self (p : Wt I) (θ) : p.mix p θ = p := by
  ext i; simp [mix_apply, ← Real.rpow_add (p.pos i)]

theorem mix_mono (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {r r' : Wt I} (h : p ≤ r) (h' : p' ≤ r') :
    p.mix p' θ ≤ r.mix r' θ := by
  intro i
  rw [mix_apply, mix_apply]
  have := p.pos i
  have := p'.pos i
  have := r.pos i
  rcases hθ with ⟨hl, hu⟩
  gcongr
  · exact h _
  · exact h' _

theorem inf_le_mix (p p' : Wt I) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    p ⊓ p' ≤ p.mix p' θ := by
  rw [← mix_self (p ⊓ p') θ]
  exact mix_mono hθ inf_le_left inf_le_right

theorem mix_le_sup (p p' : Wt I) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    p.mix p' θ ≤ p ⊔ p' := by
  rw [← mix_self (p ⊔ p') θ]
  exact mix_mono hθ le_sup_left le_sup_right

end Wt

private def twistW (p p' : Wt I) (ζ : ℂ) (i : I) : ℂ :=
  Complex.exp (Real.log (p i) * (1-ζ) + Real.log (p' i) * ζ)

private theorem norm_twistW (p p' : Wt I) (ζ : ℂ) (i) :
    ‖twistW p p' ζ i‖ = p.mix p' ζ.re i := by
  simp [twistW, Wt.mix_apply, Real.rpow_def_of_pos (p.pos i),
    Real.rpow_def_of_pos (p'.pos i), Complex.norm_exp, Real.exp_add]

private theorem twistW_real (p p' : Wt I) (θ : ℝ) :
    twistW p p' θ = fun i => (p.mix p' θ i : ℂ) := by
  funext i
  simp [twistW, Wt.mix_apply, Real.rpow_def_of_pos (p.pos i),
    Real.rpow_def_of_pos (p'.pos i), ← Real.exp_add]

private theorem strip_twist (p p' : Wt I) (i) :
    StripReg (fun ζ => twistW p p' ζ i) := by
  refine ⟨?_, (p ⊔ p') i, fun ζ hz => ?_⟩
  · unfold twistW; fun_prop
  · rw [norm_twistW]
    exact p.mix_le_sup p' hz i

theorem TestBd.interp (h₀ : TestBd p q T c) (h₁ : TestBd p' q' T d)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    TestBd (p.mix p' θ) (q.mix q' θ) T (c ^ (1-θ) * d ^ θ) := by
  let A (ζ : ℂ) := diagOp (twistW q q' ζ) ∘ₗ T ∘ₗ diagOp (twistW p⁻¹ p'⁻¹ ζ)
  have h (ζ : ℂ) (d : ℝ) (h : TestBd (p.mix p' ζ.re) (q.mix q' ζ.re) T d) :
      TestBd 1 1 (A ζ) d := by
    have hin : Bd 1 (p.mix p' ζ.re) (diagOp (twistW p⁻¹ p'⁻¹ ζ)) 1 :=
      bd_diagOp zero_le_one fun i => by
        simp [norm_twistW, Wt.mix_inv, Wt.ne_zero]
    have hout : Bd (q.mix q' ζ.re) 1 (diagOp (twistW q q' ζ)) 1 :=
      bd_diagOp zero_le_one fun _ => by simp [norm_twistW]
    intro x hx ux
    simpa [A] using hout.ap (h _ (hx.diagOp _) (hin.ap_one ux))
  have e : A θ = normalizeOp (p.mix p' θ) (q.mix q' θ) T := by
    simp [A, twistW_real, Wt.mix_inv, normalizeOp, weightOp]
  rw [← testBd_normalizeOp_iff, ← e]
  apply strip_test _ (fun ζ hz => h ζ _ (by simpa [hz])) (fun ζ hz => h ζ _ (by simpa [hz])) hθ
  intro j i
  simp only [A, mat_diagOp_comp, mat_comp_diagOp]
  exact (strip_twist ..).mul ((strip_const _).mul (strip_twist ..))

/-- Interpolation for operators between weighted ℓ² spaces.

No side condition about the action on infinite series is needed:
the two bounds imply continuity on the sum space, hence consistency
with the matrix on the intermediate space. -/
theorem Bd.interp (h₀ : Bd p q T c) (h₁ : Bd p' q' T d)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Bd (p.mix p' θ) (q.mix q' θ) T (c ^ (1-θ) * d ^ θ) :=
  (h₀.test.interp h₁.test hθ).bd
    ((h₀.inf h₁).maps.byRows.wmono (p.inf_le_mix p' hθ))

theorem Maps.interp (h₀ : Maps p q T) (h₁ : Maps p' q' T)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Maps (p.mix p' θ) (q.mix q' θ) T :=
  (h₀.self.interp h₁.self hθ).maps

end

/-! ## Poisson summation for decaying functions -/

section

theorem summable_brk_grid (hs : s < -(n : ℝ)) :
    Summable (fun p : Λ n => brk (grid p) ^ s) := by
  let R := 2 * Real.pi
  have hR : 1 ≤ R := by unfold R; linarith [Real.two_le_pi]
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine ((summable_sob hs).div_const (R ^ s)).of_nonneg_of_le
    (fun _ => Real.rpow_nonneg (brk_nonneg _) _) (fun p => ?_)
  rw [le_div_iff₀ (by positivity), mul_comm, ← Real.mul_rpow hp.le (brk_nonneg _), sob_apply]
  apply Real.rpow_le_rpow_of_nonpos (brk_pos _) _ (hs.le.trans (neg_nonpos.mpr (by positivity)))
  rw [freq_grid]
  exact brk_smul_le hR (abs_of_pos hp).le _

private theorem grid_shift (x : V n) (hx : brk x ≤ r) (s : ℝ) (p) :
    brk (x + grid p) ^ s ≤ (2*r)^|s| * brk (grid p) ^ s := by
  have := brk_pos x
  have := brk_pos (grid p)
  refine (brk_rpow_le _ (grid p) s).trans ?_
  rw [add_sub_cancel_right]
  gcongr

theorem summable_brk_grid_add (hs : s < -(n : ℝ)) (x : V n) :
    Summable (fun p => brk (x + grid p) ^ s) :=
  ((summable_brk_grid hs).mul_left _).of_nonneg_of_le
    (fun _ => Real.rpow_nonneg (brk_nonneg _) _) (grid_shift x le_rfl s)

variable {G : Type*} [NormedAddCommGroup G] {g : V n → G}

theorem summable_grid_decay [CompleteSpace G] (hs : s < -(n : ℝ))
    (h : ∀ x, ‖g x‖ ≤ r * brk x ^ s) (x : V n) : Summable (fun p => g (x + grid p)) :=
  ((summable_brk_grid_add hs x).mul_left r).of_norm_bounded (fun _ => h _)

theorem continuous_periodSum_decay [CompleteSpace G] (hc : Continuous g) (hs : s < -(n : ℝ))
    (h : ∀ x, ‖g x‖ ≤ r * brk x ^ s) : Continuous (periodSum g) := by
  rw [continuous_iff_continuousAt]
  intro x
  let B := brk x + 1
  have hB : {y | brk y ≤ B} ∈ 𝓝 x :=
    continuous_brk.continuousAt.eventually (ge_mem_nhds (lt_add_one _))
  refine ContinuousOn.continuousAt ?_ hB
  unfold periodSum
  refine continuousOn_tsum (fun p => (hc.comp' (continuous_id'.add continuous_const)).continuousOn)
    (((summable_brk_grid hs).mul_left ((2*B)^|s|)).mul_left r) (fun p y hy => ?_)
  have hr : 0 ≤ r := by simpa [brk_zero] using (norm_nonneg _).trans (h 0)
  exact (h _).trans (mul_le_mul_of_nonneg_left (grid_shift y hy s p) hr)

theorem integrable_of_brk_decay (hc : Continuous g) (hs : s < -(n : ℝ))
    (h : ∀ x, ‖g x‖ ≤ r * brk x ^ s) : Integrable g :=
  ((integrable_brk (by simpa using hs)).const_mul r).mono' hc.aestronglyMeasurable (.of_forall h)

theorem hasSum_ft_period_of_summable (hi : Integrable u) (hc : Continuous (periodSum u))
    (h : Summable (fun p => ft u (freq p))) (x) :
    HasSum (fun p => osc p x * ft u (freq p)) (periodSum u x) := by
  rw [← funext (analyze_periodSum hi)] at h
  simp_rw [← analyze_periodSum hi]
  simpa only [synth_analyze (tper_periodSum _) hc h] using hasSum_synth h x

theorem hasSum_ft_decay (hc : Continuous u) (hs : s < -(n : ℝ))
    (h : ∀ x, ‖u x‖ ≤ r * brk x ^ s)
    (hf : Summable (fun p => ft u (freq p))) (x) :
    HasSum (fun p => osc p x * ft u (freq p)) (periodSum u x) :=
  hasSum_ft_period_of_summable (integrable_of_brk_decay hc hs h)
    (continuous_periodSum_decay hc hs h) hf x

theorem hasSum_ft_decay_vec [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (hc : Continuous g) (hs : s < -(n : ℝ)) (h : ∀ x, ‖g x‖ ≤ r * brk x ^ s)
    (hf : Summable (fun p => ft g (freq p))) (x) :
    HasSum (fun p => osc p x • ft g (freq p)) (periodSum g x) := by
  have := FiniteDimensional.complete ℂ G
  have hn : Summable (fun p => osc p x • ft g (freq p)) :=
    hf.norm.of_norm_bounded (fun p => by simp [norm_smul])
  convert hn.hasSum
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have hL (y) : ‖L (g y)‖ ≤ (‖L‖ * r) * brk y ^ s := by
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))
  have he (ξ) : ft (L ∘ g) ξ = L (ft g ξ) := by
    rw [ft, ft, ← L.integral_comp_comm]
    · simp only [Function.comp_apply, map_smul]
    · refine (integrable_of_brk_decay hc hs h).bdd_smul 1 ?_ (by simp)
      exact (continuous_cis.comp (by fun_prop)).aestronglyMeasurable
  have he' : Summable (fun p => ft (L ∘ g) (freq p)) := by
    simp_rw [he]
    exact hf.map L L.continuous
  rw [periodSum, L.map_tsum (summable_grid_decay hs h x), L.map_tsum hn]
  change periodSum (L ∘ g) x = _
  rw [← (hasSum_ft_decay (L.continuous.comp hc) hs hL he' x).tsum_eq]
  simp only [he, map_smul, smul_eq_mul]

end

/-! ## Smooth coefficients as multipliers -/

theorem Bd.sob_interval {T : Op (Λ n) (Λ n)} (hs : Bd (sob s) (sob s) T r)
    (ht : Bd (sob t) (sob t) T r) {z : ℝ} (hz : z ∈ Set.uIcc s t) :
    Bd (sob z) (sob z) T r := by
  rw [← segment_eq_uIcc] at hz
  obtain ⟨a', θ, ha', hθ, h, rfl⟩ := hz
  obtain rfl : a' = 1 - θ := eq_sub_iff_add_eq.mpr h
  have hb := hs.interp ht (θ := θ) ⟨hθ, sub_nonneg.mp ha'⟩
  rw [mix_sob, ← Real.rpow_add_of_nonneg hs.nonneg ha' hθ, h, Real.rpow_one] at hb
  exact hb

theorem bd_mulOp_jet (hp : TPer u) (hc : ContDiff ℝ k u) (hj : ∀ x, jnorm k u x ≤ r)
    (hk : |s| ≤ k) : Bd (sob s) (sob s) (mulOp u) ((2*(n+1))^k * r) := by
  have h := bd_mulOp_sob_nat k hp hc
    (fun _ hl x => (norm_pds_le_jnorm hc.contDiffAt hl).trans (hj x))
  exact h.mulOp_dual.sob_interval h (Set.Icc_subset_uIcc (abs_le.mp hk))

theorem maps_mulOp_sob (hp : TPer u) (hc : ContDiff ℝ k u) (hk : |s| ≤ k) :
    Maps (sob s) (sob s) (mulOp u) := by
  obtain ⟨_, h⟩ := hp.exists_jnorm hc
  exact (bd_mulOp_jet hp hc h hk).maps

section
open scoped Extensions.Matrix
open scoped Matrix.Norms.Elementwise
sb_fix_matrix
variable {J : Type} [Fintype I] [Fintype J] {M : V n → Matrix J I ℂ}

theorem bd_vmulOp_jet (hp : TPer M) (hc : ContDiff ℝ k M) (hj : ∀ x, jnorm k M x ≤ r)
    (hk : |s| ≤ k) : Bd (vsob s) (vsob s) (vmulOp M)
      ((Fintype.card J * Fintype.card I * (2*(n+1))^k) * r) := by
  rw [mul_assoc _ _ r]
  apply Bd.of_entry'
  intro j i
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ j i)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact Matrix.norm_entry_le_entrywise_sup_norm x
  rw [entry_vmulOp]
  exact bd_mulOp_jet (hp.map L) (L.contDiff.comp hc)
    (fun x => (jnorm_clm_comp_of_le_one L hc.contDiffAt hL).trans (hj x)) hk

theorem maps_vmulOp_sob (hp : TPer M) (hc : ContDiff ℝ k M) (hk : |s| ≤ k) :
    Maps (vsob s) (vsob s) (vmulOp M) := by
  obtain ⟨_, h⟩ := hp.exists_jnorm hc
  exact (bd_vmulOp_jet hp hc h hk).maps

theorem Fits.vsynth_vmulOp (hb : Fits (vsob s) b) (hs : (n : ℝ) / 2 < s)
    (hp : TPer M) (hc : ContDiff ℝ k M) (hk : s ≤ k) :
    vsynth (vmulOp M b) = fun x => (M x).mulVec (vsynth b x) := by
  have hk' : |s| ≤ k := by rwa [abs_of_nonneg (le_trans (by positivity) hs.le)]
  have hf := ((maps_vmulOp_sob hp hc hk').ap hb).summable_vsob hs
  have hm := hb.summable_vsob hs
  rw [vmulOp_eq_vanalyze (matLp hc.continuous _) hm] at hf ⊢
  apply vsynth_vanalyze _ _ hf
  · intro x p; simp only [hp x p, tper_vsynth b x p]
  · exact hc.continuous.matrix_mulVec (continuous_vsynth hm)

end

theorem Fits.synth_mulOp (ha : Fits (sob s) a) (hs : (n : ℝ) / 2 < s)
    (hp : TPer u) (hc : ContDiff ℝ k u) (hk : s ≤ k) :
    synth (mulOp u a) = u * synth a := by
  have hk' : |s| ≤ k := by rwa [abs_of_nonneg (le_trans (by positivity) hs.le)]
  have hf := ((maps_mulOp_sob hp hc hk').ap ha).summable_sob hs
  have hm := ha.summable_sob hs
  rw [mulOp_eq_analyze (memLp_tvol hc.continuous _) hm] at hf ⊢
  apply synth_analyze _ (hc.continuous.mul (continuous_synth hm)) hf
  intro x p
  simp only [Pi.mul_apply, hp x p, tper_synth a x p]

end Micro

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
