module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIConeDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Calculus of the cone operators

We prove the symbolic and operator properties needed of the conical
cutoffs and the free dispersion (ADS X local). The latter splits
into the temporal linear part and the part proportional to spatial
frequency. The nonlinear symbols all have profiles compactly supported
as functions of the temporal-to-spatial frequency ratio.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.ConeProof

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

section
open scoped FilterAll

open RM Micro Ultra Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Ratio profiles -/

variable {a b : ℝ}

/-- Factoring a bump. -/
theorem split_transition {c d x : ℝ} (hd : 0 < d) (hc : d ≤ c) :
    Real.smoothTransition ((c - |x|) / d) =
      Real.smoothTransition ((c - x) / d) * Real.smoothTransition ((c + x) / d) := by
  rcases le_total 0 x with h | h
  · have he := Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr
      (hc.trans (le_add_of_nonneg_right h)))
    rw [abs_of_nonneg h, he, mul_one]
  · have he := Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr
      (hc.trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right h))))
    rw [abs_of_nonpos h, sub_neg_eq_add, he, one_mul]

def bump (a b : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((b - |x|) / (b - a))

theorem bump_smooth (ha : 0 < a) (hab : a < b) : ContDiff ℝ ∞ (bump a b) := by
  unfold bump
  simp_rw [split_transition (sub_pos.mpr hab) (sub_le_self _ ha.le)]
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

theorem bump_zero (hab : a < b) {x} (hx : b ≤ |x|) : bump a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le)

def coneProfile (a b : ℝ) (s : Sense) (x : ℝ) : ℂ :=
  bump a b (s.val * x - 1)

def freeProfile (_ : Sense) (x : ℝ) : ℂ :=
  bump 3 4 x

structure GoodProfile (g : Sense → ℝ → ℂ) : Prop where
  smooth (s : Sense) : ContDiff ℝ ∞ (g s)
  range : ∃ C : ℝ, ∀ s x, C < |x| → g s x = 0

theorem cone_good (ha : 0 < a) (hab : a < b) :
    GoodProfile (coneProfile a b) where
  smooth _ := Complex.ofRealCLM.contDiff.comp ((bump_smooth ha hab).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))
  range := by
    refine ⟨b + 1, fun s x hx => ?_⟩
    rw [coneProfile, bump_zero hab, Complex.ofReal_zero]
    apply le_trans _ (abs_sub_abs_le_abs_sub _ _)
    rw [abs_mul, Sense.abs_val, one_mul, abs_one]
    exact le_sub_iff_add_le.mpr hx.le

theorem free_good : GoodProfile freeProfile where
  smooth _ := Complex.ofRealCLM.contDiff.comp (bump_smooth (by norm_num) (by norm_num))
  range := ⟨4, fun _ _ hx => by
    rw [freeProfile, bump_zero (by norm_num) hx.le, Complex.ofReal_zero]⟩

theorem cone_eq (a b s t h) :
    (coneSwitch a b s t h : ℂ) = waveHom 0 (coneProfile a b) s t h := by
  rw [coneSwitch, waveHom]
  split
  · rename_i hh
    rw [Real.rpow_zero, one_smul, coneProfile, bump, ← mul_div_assoc,
      div_sub_one hh.ne', abs_div, abs_of_pos hh,
      sub_div' hh.ne', div_div, mul_comm h]
  · exact Complex.ofReal_zero

theorem free_eq (s t h) :
    (freeDisp s t h : ℂ) = ((s.val * t : ℝ) : ℂ) - waveHom 1 freeProfile s t h := by
  rw [freeDisp, Complex.ofReal_sub, waveHom]
  split
  · rename_i hh
    rw [Real.rpow_one, freeProfile, bump, abs_div, abs_of_pos hh,
      show (4 : ℝ) - 3 = 1 by norm_num, div_one,
      mul_comm _ h, Complex.ofReal_mul h, Complex.real_smul]
  · rw [zero_mul, Complex.ofReal_zero]

/-! ## Smoothness and homogeneity off zero -/

variable {g : Sense → ℝ → ℂ}

def onFreq (m : ℝ) (g : Sense → ℝ → ℂ) (s : Sense) (p : V 4) :=
  waveHom m g s (-p 0) (rad (space p))

theorem space_smooth : ContDiff ℝ ∞ (space : V 4 → V 3) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

theorem space_smul (p : V 4) (r : ℝ) : space (r • p) = r • space p := rfl

/-- Compact support in the slope variable ensures vanishing near any
nonzero temporal point. -/
theorem GoodProfile.axis (h : GoodProfile g) (m) {p : V 4} (hp : p ≠ 0)
    (hz : space p = 0) : ∀ᶠ q in 𝓝 p, ∀ s, onFreq m g s q = 0 := by
  obtain ⟨C, hC⟩ := h.range
  have ht : 0 < |p 0| := by
    rw [abs_pos]
    intro he
    exact hp ((vecT_space p).symm.trans (by rw [he, hz]; exact vecT_space 0))
  have hlo : ∀ᶠ q in 𝓝 p, C * rad (space q) < |q 0| :=
    ContinuousAt.eventually_lt
      (continuousAt_const.mul (continuous_rad.comp space_smooth.continuous).continuousAt)
      (continuous_apply 0).continuousAt.abs (by simpa [hz] using ht)
  filter_upwards [hlo] with q hq s
  rw [onFreq, waveHom]
  split
  · rename_i hn
    rw [hC, smul_zero]
    rwa [abs_div, abs_neg, abs_of_pos hn, lt_div_iff₀ hn]
  · rfl

theorem GoodProfile.on_smooth (h : GoodProfile g) (m s) {p : V 4} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (onFreq m g s) p := by
  by_cases hz : space p = 0
  · exact contDiffAt_const.congr_of_eventuallyEq ((h.axis m hp hz).mono fun _ h' => h' s)
  have hr : ContDiffAt ℝ ∞ (fun q => rad (space q)) p :=
    (contDiffAt_rad hz).comp _ space_smooth.contDiffAt
  have hn := rad_pos_iff.mpr hz
  have h' : ContDiffAt ℝ ∞
      (fun q => rad (space q) ^ m • g s (-q 0 / rad (space q))) p :=
    (hr.rpow contDiffAt_const hn.ne').smul ((h.smooth s).contDiffAt.comp _
      ((contDiff_apply ℝ ℝ 0).contDiffAt.neg.div hr hn.ne'))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt hr.continuousAt hn] with q hq
  exact ite_eq_left hq

theorem on_smul (m s) (p : V 4) {r : ℝ} (hr : 0 < r) :
    onFreq m g s (r • p) = (r ^ m) • onFreq m g s p := by
  simp only [onFreq, waveHom, Pi.smul_apply, smul_eq_mul, space_smul, rad_smul,
    abs_of_pos hr, mul_pos_iff_of_pos_left hr]
  split
  · rw [← mul_neg, mul_div_mul_left _ _ hr.ne', Real.mul_rpow hr.le (rad_nonneg _), mul_smul]
  · rw [smul_zero]

abbrev M := Matrix WaveIx WaveIx ℂ

theorem mat {n : ℕ} {f : V n → M} {p : V n} :
    ContDiffAt ℝ ∞ f p ↔ ∀ i j, ContDiffAt ℝ ∞ (fun q => f q i j) p :=
  (contDiffAt_pi (Φ := fun q i j => f q i j)).trans (forall_congr' fun _ => contDiffAt_pi)

structure Compact (m : ℝ) (f : V 4 → M) : Prop where
  smooth {p : V 4} (hp : p ≠ 0) : ContDiffAt ℝ ∞ f p
  smul (p) {r : ℝ} (hr : 0 < r) : f (r • p) = (r ^ m) • f p

theorem Compact.sym {m : ℝ} {f : V 4 → M} (h : Compact m f) :
    CompactSym m (fun _ _ => f) :=
  .of_forall fun _ _ _ hp =>
    ⟨(h.smooth hp).comp _ contDiffAt_id.snd.snd, fun _ hr => h.smul _ hr⟩

theorem Compact.sub {m : ℝ} {f g : V 4 → M} (hf : Compact m f) (hg : Compact m g) :
    Compact m (fun p => f p - g p) where
  smooth hp := (hf.smooth hp).sub (hg.smooth hp)
  smul _ _ hr := by rw [hf.smul _ hr, hg.smul _ hr, smul_sub]

theorem compact_sense {m : ℝ} {d : Sense → V 4 → ℂ}
    (h : ∀ s p, p ≠ 0 → ContDiffAt ℝ ∞ (d s) p)
    (hr : ∀ s p (r : ℝ), 0 < r → d s (r • p) = (r ^ m) • d s p) :
    Compact m (fun p => senseDiag fun s => d s p) where
  smooth hp := by
    refine mat.mpr fun i j => ?_
    by_cases hij : i = j
    · subst j
      simp only [senseDiag, Matrix.diagonal_apply_eq]
      exact h _ _ hp
    · simp only [senseDiag, Matrix.diagonal_apply_ne _ hij]
      exact contDiffAt_const
  smul _ _ hpos := by
    rw [senseDiag, senseDiag, ← Matrix.diagonal_smul]
    exact congrArg Matrix.diagonal (funext fun _ => hr _ _ _ hpos)

theorem GoodProfile.compact (h : GoodProfile g) (m) :
    Compact m (waveMat (waveHom m g)) :=
  compact_sense (d := onFreq m g) (fun s _ hp => h.on_smooth _ s hp)
    (fun s _ _ hr => on_smul _ s _ hr)

/-- We can insert the angular TT projector: the singularity
where spatial frequency vanishes is hidden in the region of vanishing. -/
theorem GoodProfile.ttCompact [SpectralAPI] (h : GoodProfile g) (m) :
    Compact m (fun p => ttMat (space p) * waveMat (waveHom m g) p) where
  smul _ _ hr := by
    rw [space_smul, ttMat_smul _ hr, (h.compact m).smul _ hr, Matrix.mul_smul]
  smooth {p} hp := by
    refine mat.mpr fun i j => ?_
    simp only [waveMat, senseDiag, Matrix.mul_diagonal]
    change ContDiffAt ℝ ∞ (fun q => ttMat (space q) i j * onFreq m g j.1 q) p
    by_cases hz : space p = 0
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      exact (h.axis m hp hz).mono fun q hq => by dsimp only; rw [hq, mul_zero]
    · exact ((mat.mp (contDiffAt_ttMat hz) i j).comp _ space_smooth.contDiffAt).mul
        (h.on_smooth _ _ hp)

def tauMat (p : V 4) : M :=
  senseDiag fun s => ((s.val * -p 0 : ℝ) : ℂ)

theorem tauMat_compact : Compact 1 tauMat := by
  refine compact_sense (fun _ _ _ => Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt.neg)) ?_
  intro s p r _
  rw [Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_left_comm, Complex.ofReal_mul r,
    Real.rpow_one, Complex.real_smul]

theorem cone_mat (a b) : coneDiag a b = waveMat (waveHom 0 (coneProfile a b)) := by
  funext p
  rw [waveMat, senseDiag]
  exact congrArg Matrix.diagonal (funext fun _ => cone_eq ..)

theorem free_mat :
    freeDiag = fun p => tauMat p - waveMat (waveHom 1 freeProfile) p := by
  funext p
  rw [tauMat, waveMat, senseDiag, senseDiag, Matrix.diagonal_sub]
  exact congrArg Matrix.diagonal (funext fun _ => free_eq ..)

/-! ## Corresponding operator properties -/

def profile (m : ℝ) (g : Sense → ℝ → ℂ) (s : Sense) (t : ℝ) (n : ℕ) :=
  (n : ℝ) ^ m • g s (t / n)

theorem waveHom_nat (m s t) {n : ℕ} (hn : 0 < (n : ℝ)) :
    waveHom m g s t n = profile m g s t n :=
  ite_eq_left hn

def profileOp [Period] (m : ℝ) (g : Sense → ℝ → ℂ) :=
  csp fun s l => profile m g s (tau l)

variable [JointAPI]

theorem cone_op [Period] (a b) : coneBump a b = profileOp 0 (coneProfile a b) := by
  rw [coneBump, profileOp, csp_eq, csp_eq]
  exact cjoint_congr fun s l m k _ => (cone_eq ..).trans (waveHom_nat _ _ _ (waveFreq_pos m k))

theorem free_op [Period] : opD = senseTau - profileOp 1 freeProfile := by
  rw [opD, senseTau, profileOp, csp_eq, csp_eq, csp_eq, cjoint_sub]
  refine cjoint_congr fun s l m k _ => ?_
  rw [free_eq, Complex.ofReal_mul, waveHom_nat _ _ _ (waveFreq_pos m k)]

variable [SpectralAPI]

omit [JointAPI] in
theorem GoodProfile.cal [HPeriod] (h : GoodProfile g) (m) :
    WaveCal .base 1 m (profile m g) (waveHom m g) := by
  obtain ⟨C, hC⟩ := h.range
  exact waveCal_fixed m (g := fun s x _ => g s x) (fun s => (h.smooth s).comp contDiff_fst)
    ⟨C, fun s x _ => hC s x⟩

theorem cone_principal [HPeriod] (ha : 0 < a) (hab : a < b) :
    Principal .base 1 0 (coneBump a b) (fun _ => coneDiag a b) := by
  simp only [cone_op, cone_mat]
  exact ((cone_good ha hab).cal 0).main

theorem tt_principal [HPeriod] (ha : 0 < a) (hab : a < b) :
    Principal .base 1 0 (projectTT ⊚ coneBump a b) (fun _ => ttConeDiag a b) := by
  unfold ttConeDiag
  simp only [cone_op, cone_mat]
  exact ((cone_good ha hab).cal 0).tt

omit [JointAPI] [SpectralAPI] in
theorem GoodProfile.cont (h : GoodProfile g) (m s n) :
    Continuous fun t => profile m g s t n :=
  (continuous_const (y := (n : ℝ) ^ m)).smul
    ((h.smooth s).continuous.comp (continuous_id.div_const _))

theorem cone_station (ha : 0 < a) (hab : a < b) : Station 0 (coneBump a b) where
  smooth := (cone_principal ha hab).smooth
  coherent := by
    simp only [cone_op, profileOp, csp_eq]
    exact coherent_cjoint (fun s t n k => profile 0 (coneProfile a b) s t (waveFreq n k))
      (fun s _ _ => (cone_good ha hab).cont _ s _)

theorem tt_station (ha : 0 < a) (hab : a < b) :
    Station 0 (projectTT ⊚ coneBump a b) where
  smooth := (tt_principal ha hab).smooth
  coherent := by
    simp only [cone_op, profileOp, csp_eq, projectTT_eq, cjoint_mul]
    exact coherent_cjoint (fun s t n k =>
        _ * profile 0 (coneProfile a b) s t (waveFreq n k))
      (fun s _ _ => continuous_const.mul ((cone_good ha hab).cont _ s _))

theorem free_coherent : Coherent opD := by
  simp only [free_op, senseTau, profileOp, csp_eq, cjoint_sub]
  exact coherent_cjoint (fun s t n k => s.val * t - profile 1 freeProfile s t (waveFreq n k))
    (fun s _ _ => (continuous_const.mul Complex.continuous_ofReal).sub (free_good.cont _ s _))

/-! ## Switching lanes in the cone -/

omit [JointAPI] in
theorem cone_transfer [HPeriod] {T : Hy (COp WaveIx WaveIx)}
    (h : Rough .base 1 0 .F .F T) (C : ℝ)
    (hs : Ev (∀ q p, T.get q p ≠ 0 → lam p.1 ≤ C * tlam p.1.1 ∧ lam q.1 ≤ C * tlam q.1.1))
    (i j : Lane) : Rough .base 1 0 i j T := by
  have h₁ : Rough .base 1 0 i .F T := by
    cases i with
    | F => exact h
    | T => exact h.of_full_source ⟨C, filter_all _ => fun q p ht => ((¡hs) q p ht).1⟩
  cases j with
  | F => exact h₁
  | T => exact h₁.of_full_target ⟨C, filter_all _ => fun q p ht => ((¡hs) q p ht).2⟩

omit [SpectralAPI] in
theorem cone_band [Period] (hb : b < 1) {f : Sense → ℤ → ℕ → ℕ → ℂ}
    (hf : ∀ s l n k, f s l n k ≠ 0 → coneOK b s l (waveFreq n k)) :
    ∀ q p, (cjoint f).get q p ≠ 0 →
      lam p.1 ≤ (1 + 3 * (1 - b)⁻¹) * tlam p.1.1 ∧
      lam q.1 ≤ (1 + 3 * (1 - b)⁻¹) * tlam q.1.1 := by
  intro q p hp
  obtain ⟨ht, _, hd, k, hk, hp⟩ := cjoint_support f hp
  rw [lam_congr ht hd, ht, and_self]
  exact (hf _ _ _ k hp).lam_le hb hk

end

section
open scoped DiagGate

open RM Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## The temporal term -/

def signCoeff : M :=
  senseDiag fun s => s.val * Complex.I

theorem senseTau_eq [BaseAPI] [JointAPI] [Period] :
    senseTau = matrixOp (fun _ => signCoeff) ⊚ frameOp 0 := by
  have hm : matrixOp (fun _ => signCoeff) =
      MatOp.diag (fun p => p.2.1.val * Complex.I) := by
    rw [matrixOp_const]
    refine MatOp.ext fun ⟨k, i⟩ ⟨l, j⟩ => ?_
    simp only [MatOp.mmul_get, MatOp.diag_get, signCoeff, senseDiag, Matrix.diagonal_apply,
      unit_apply, Prod.mk.injEq]
    by_cases h : i = j
    · simp only [h, ite_true, and_true]
    · simp only [h, ite_false, and_false, zero_mul, mul_zero]
  rw [hm, frameOp_zero, MatOp.diag_mul_diag, senseTau, csp_eq,
    cjoint_right (fun s l _ => s.val * tau l)]
  refine congrArg MatOp.diag (funext fun k => ?_)
  rw [Pi.mul_apply, mul_assoc, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul]

theorem tau_mat :
    tauMat = fun p => signCoeff * ((Complex.I * p 0) • 1) := by
  funext p
  rw [Matrix.mul_smul, Matrix.mul_one, tauMat, signCoeff, senseDiag, senseDiag,
      ← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    mul_left_comm (Complex.I * _), mul_comm Complex.I, mul_assoc, Complex.I_mul_I,
    mul_neg_one]

section

variable [JointAPI] [BaseAPI] [RoughAPI] [SymbolAPI]

theorem tau_principal [HPeriod] :
    Principal .base 1 1 senseTau (fun _ => tauMat) := by
  simp only [senseTau_eq, tau_mat]
  simpa only [one_mul, zero_add] using
    (Coeff.const_std signCoeff).principal_matrixOp.mul (principal_frameOp .base 0)

variable [SpectralAPI]

theorem free [HPeriod] :
    Principal .base 1 1 opD (fun _ => freeDiag) := by
  simp only [free_op, free_mat]
  exact tau_principal.sub (free_good.cal 1).main

/-! ## Putting the properties together -/

public theorem provide : ConeAPI where
  compact_freeDiag := by
    rw [free_mat]
    exact (tauMat_compact.sub (free_good.compact 1)).sym
  compact_coneDiag ha hab _ := by
    rw [cone_mat]
    exact ((cone_good ha hab).compact 0).sym
  compact_ttConeDiag ha hab _ := by
    unfold ttConeDiag
    rw [cone_mat]
    exact ((cone_good ha hab).ttCompact 0).sym
  station_opD := ⟨free_coherent, free.smooth⟩
  station_cone ha hab _ := cone_station ha hab
  station_ttCone ha hab _ := tt_station ha hab
  principal_opD := free
  principal_cone ha hab _ := cone_principal ha hab
  principal_ttCone ha hab _ := tt_principal ha hab
  rough_cone ha hab hb := by
    rename_i b
    refine cone_transfer (cone_principal ha hab).smooth.rough
      (1 + 3 * (1 - b)⁻¹) (.of_forall ?_)
    intro _
    rw [coneBump, csp_eq]
    exact cone_band hb fun _ _ _ _ => coneSwitch_cone hab
  rough_ttCone ha hab hb := by
    rename_i b
    refine cone_transfer (tt_principal ha hab).smooth.rough
      (1 + 3 * (1 - b)⁻¹) (.of_forall ?_)
    intro _
    rw [projectTT_eq, coneBump, csp_eq, cjoint_mul]
    exact cone_band hb fun _ _ _ _ h => coneSwitch_cone hab (right_ne_zero_of_mul h)

end

/-! ## Preparing deep locality

The cone cutoff involves the joint spectral radius. To analyze it as
a temporal multiplier we split the spatial fields into finitely
many subspaces where this radius differs from the ordinary spatial
frequency by a specified offset.
-/

variable {a b : ℝ}

def offset (m k : ℕ) := m + 3 - waveFreq m k

def radius (i m : ℕ) : ℝ := max 1 ((m : ℝ) + 3 - i)

theorem offset_ok {m k} (h : degreeOK m k) :
    offset m k ∈ Finset.range 5 ∧ radius (offset m k) m = waveFreq m k := by
  obtain ⟨_, h₁, h₂⟩ := degreeOK_waveFreq h
  rw [radius, offset, Finset.mem_range, Nat.cast_sub h₁, Nat.cast_add,
    Nat.cast_ofNat, sub_sub_cancel]
  exact ⟨by omega, max_eq_right (by exact_mod_cast one_le_waveFreq m k)⟩

def sector (i : ℕ) : COp WaveIx WaveIx :=
  cjoint fun _ _ m k => if i = offset m k then 1 else 0

def slope (a b u : ℝ) (i : ℕ) (s : Sense) (m : ℕ) :=
  (u * s.val / radius i m) / (b - a)

def intercept (a b u : ℝ) := (b - u) / (b - a)

def profileHalf (a b u : ℝ) (i : ℕ) (s : Sense) (t : ℝ) (m : ℕ) :=
  Real.smoothTransition (slope a b u i s m * t + intercept a b u)

theorem slope_bdd (hab : a < b) (u i s m) :
    |slope a b u i s m| ≤ |u| / (b - a) := by
  have hr : 1 ≤ radius i m := le_max_left ..
  rw [slope, abs_div, abs_div, abs_mul, Sense.abs_val, mul_one,
    abs_of_pos (zero_lt_one.trans_le hr), abs_of_pos (sub_pos.mpr hab)]
  exact div_le_div_of_nonneg_right (div_le_self (abs_nonneg _) hr) (sub_pos.mpr hab).le

def halfOp [Period] (a b u : ℝ) (i : ℕ) : COp WaveIx WaveIx :=
  cjoint fun s l m _ => profileHalf a b u i s (tau l) m

theorem half_profile (ha : 0 < a) (hab : a < b) (s t m i) :
    (profileHalf a b (-1) i s t m : ℂ) * (profileHalf a b 1 i s t m : ℂ) =
      coneProfile a b s (t / radius i m) := by
  rw [coneProfile, bump, split_transition (sub_pos.mpr hab) (sub_le_self _ ha.le),
    ← Complex.ofReal_mul]
  congr 1
  unfold profileHalf slope intercept
  congr 2 <;> ring

section
variable [JointAPI] [Period]

/-- On a sector with fixed offset the cutoff splits into two transitions;
their arguments are affine in temporal frequency with bounded slope.
These individual transitions are just diagonal multipliers (parameters may
depend on sign and ordinary spatial frequency). -/
theorem cone_split (ha : 0 < a) (hab : a < b) :
    coneBump a b =
      ∑ i ∈ Finset.range 5,
        (halfOp a b (-1) i ⊚ halfOp a b 1 i) ⊚ sector i := by
  simp only [cone_op, profileOp, csp_eq, halfOp, sector, cjoint_mul, cjoint_sum]
  refine cjoint_congr fun s l m k hk => ?_
  obtain ⟨h₁, h₂⟩ := offset_ok hk
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', ite_eq_left h₁, half_profile ha hab,
    h₂, profile, Real.rpow_zero, one_smul]

end

/-! ## Deep locality -/

variable [Request] [Design]

/-- Locality of the fixed dispersion, by choice of scales. -/
public class DeepFree [Scene] : Prop where
  deep : Deep opD

@[diag_gate]
public theorem gate [Blocks] [ConeAPI] [GalaxyAPI] : DiagGate DeepFree :=
  (deep_station opD 1 principal_opD.smooth).mono fun h => ⟨h⟩

variable [Scene]

theorem small {T : Hy (COp WaveIx WaveIx)}
    (h : Ev (MBd (full 0) (full 0) T 1)) : OMB coarse 1 1 T 1 :=
  .of_mbd (by simpa only [SobWt.zero] using h)

variable [JointAPI]

theorem half_small (a b u i) : OMB coarse 1 1 (halfOp a b u i) 1 := by
  refine small (.of_forall (mbd_cjoint_full (fun _ _ _ _ _ => ?_) 0))
  rw [profileHalf, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

variable [FlashGate]

theorem half_deep (hab : a < b) (u i) : Deep (halfOp a b u i) := by
  unfold halfOp
  have he [UIdx] := cjoint_right (fun s l m => (profileHalf a b u i s (tau l) m : ℂ))
  simp only [he]
  unfold profileHalf
  refine deep_transition (I := WaveIx) (fun p => slope a b u i p.2.1 (S3.deg p.1))
    (fun _ => intercept a b u)
    (fun _ => ⟨|u| / (b - a) + 1, ?_, .of_forall ?_⟩)
  · have := sub_pos.mpr hab
    positivity
  · intro _
    simp only [abs_one, mul_one]
    exact (slope_bdd hab ..).trans (le_add_of_nonneg_right zero_le_one)

variable [GalaxyAPI]

theorem cone_deep (ha : 0 < a) (hab : a < b) : Deep (coneBump a b) := by
  have he [UIdx] := cone_split ha hab
  simp only [he]
  refine Deep.sum _ (fun i => _ ⊚ sector i) ?_
  intro i _
  refine ((half_deep hab (-1) i).mul₀ (half_deep hab 1 i)
    (half_small ..) (half_small ..)).mul₀ ?_ ?_ ?_
  · unfold sector cjoint
    exact deep_spatial (jointDegree fun _ m k => if i = offset m k then 1 else 0)
  · simpa only [one_mul] using (half_small a b (-1) i).mul (half_small a b 1 i)
  · exact small (.of_forall (mbd_cjoint_full (fun _ _ _ _ _ => by split <;> simp) 0))

public theorem provideDeep [DeepFree] : ConeDeep where
  deep_opD := DeepFree.deep
  deep_cone ha hab _ := cone_deep ha hab
  deep_ttCone ha hab _ := by
    have h : Deep projectTT := deep_spatial _
    exact h.mul₀ (cone_deep ha hab) (small (.of_forall (mbd_projectTT_full _)))
      (small (.of_forall (mbd_coneBump_full ..)))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.ConeProof.provide
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.ConeProof.provideDeep

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.ConeProof
