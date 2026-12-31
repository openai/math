module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole.AlgebraTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPoleMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolExt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSpectral

/-!
# Symbol estimates for the temporal lift; raw pole package

The temporal lift is built homogeneously modulo analytic functions of
inverse frequency. Work modulo operators vanishing on the cut: we can
then treat rational and square-root factors directly with smooth spectral
profiles, only imposing their values in the narrow cone and on TT (so
frequency stays ≥ 3).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix Reflection RM Micro
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

namespace LiftPole
open scoped RM.Charge RM.Matcalc
open Pack Internal

open Tone

/-! ## Work modulo operators vanishing on transverse-traceless cut -/

def cuff [Period] := projectTT ⊚ poleCut

@[scoped charge_rule]
lemma rigid_cuff [Period] [JointAPI] : Rigid cuff := by unfold cuff; charge

@[scoped charge_rule]
lemma weight_cuff [Period] [JointAPI] :
    Weighting cuff (fun b => (if b.gap then 1 else 0) * b.cap) := weight_TT.mul weight_cap

/-- Symbolic order with homogeneous top after possibly changing off the cuff. -/
structure Sleeve {I : Type} [Fintype I] (m : ℝ) (T : PerOp WaveIx I) : Prop where
  rigid [Period] : Rigid T
  surrogate : ∃ A : PerOp WaveIx I, HasMono m A ∧ ∀ [Period], T ⊚ cuff = A ⊚ cuff

namespace Sleeve
variable {I J : Type} [Fintype I] [Fintype J] {m n : ℝ} {S T : PerOp WaveIx I}

lemma full [StationAPI] (h : HasMono m T) : Sleeve m T :=
  ⟨h.station.rigid, T, h, fun [_] => rfl⟩

lemma adjust (h : Sleeve m T) (e : m = n) : Sleeve n T := e ▸ h

variable [MonoAPI]

lemma add (h : Sleeve m S) (k : Sleeve m T) : Sleeve m (S + T) := by
  obtain ⟨A, a, r⟩ := h.surrogate
  obtain ⟨B, b, s⟩ := k.surrogate
  refine ⟨h.rigid.add k.rigid, _, a.add b, ?_⟩
  intro
  rw [MatOp.add_mul, MatOp.add_mul, r, s]

lemma neg (h : Sleeve m T) : Sleeve m (-T) := by
  obtain ⟨A, a, r⟩ := h.surrogate
  refine ⟨h.rigid.neg, _, a.neg, ?_⟩
  intro
  rw [MatOp.neg_mul, MatOp.neg_mul, r]

lemma sub (h : Sleeve m S) (k : Sleeve m T) : Sleeve m (S - T) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma smul (h : Sleeve m T) (c : ℂ) : Sleeve m (c • T) := by
  obtain ⟨A, a, r⟩ := h.surrogate
  refine ⟨h.rigid.smul _, _, a.smul c, ?_⟩
  intro
  rw [MatOp.smul_mul, MatOp.smul_mul, r]

variable [StationAPI]

lemma mono (h : Sleeve m T) (e : m + 1 ≤ n) : Sleeve n T := by
  obtain ⟨A, a, r⟩ := h.surrogate
  exact ⟨h.rigid, A, a.mono e, r⟩

variable [JointAPI]

lemma left {A : PerOp I J} (h : Sleeve m T) (a : HasMono 0 A) :
    Sleeve m (A ⊚ T) := by
  obtain ⟨B, b, s⟩ := h.surrogate
  refine ⟨a.station.rigid.mul h.rigid, (A ⊚ B), (zero_add m ▸ a.mul b), ?_⟩
  intro
  matrigid [s] using [h.rigid, a.station.rigid, b.station.rigid]

lemma right {U : PerOp WaveIx WaveIx} (h : Sleeve m T) (k : Sleeve n U)
    (hc : ∀ [Period], U ⊚ cuff = cuff ⊚ U) : Sleeve (m + n) (T ⊚ U) := by
  obtain ⟨A, a, r⟩ := h.surrogate
  obtain ⟨B, b, s⟩ := k.surrogate
  refine ⟨h.rigid.mul k.rigid, _, a.mul b, ?_⟩
  intro
  matrigid [s.symm, hc, r] using [h.rigid, k.rigid, a.station.rigid, b.station.rigid]

omit [StationAPI] [JointAPI] in
lemma cut [MonoSpectral] (h : Sleeve m T) : HasMono m (T ⊚ cuff) := by
  obtain ⟨A, a, r⟩ := h.surrogate
  simpa only [add_zero] using
    (a.mul MonoSpectral.pole.tt.has).congr (fun [_] => r.symm)

end Sleeve

/-! ## Frequency profiles -/

open Real.smoothTransition

def guardDen (y : ℝ) := 1 - y ^ 2 * Real.smoothTransition (2 - 4 * y ^ 2)

lemma guard_pos (y) : 0 < guardDen y := by
  rw [guardDen]
  rcases le_or_gt (2 - 4 * y ^ 2) 0 with h | h
  · rw [zero_of_nonpos h, mul_zero, sub_zero]; exact zero_lt_one
  · have k := mul_le_of_le_one_right (sq_nonneg y) (Real.smoothTransition.le_one (2 - 4 * y ^ 2))
    linarith only [h, k]

lemma smooth_guard : ContDiff ℝ ∞ guardDen :=
  contDiff_const.sub (by
    refine ContDiff.mul (by fun_prop) ?_
    exact Real.smoothTransition.contDiff.comp (by fun_prop))

lemma Sector.guarded (b : Sector) (h : b.gap) :
    guardDen (b.n : ℝ)⁻¹ = 1 - (b.n : ℝ)⁻¹ ^ 2 := by
  rw [guardDen, one_of_one_le, mul_one]
  have := b.n_pos
  field_simp
  linarith only [b.n_big h, sq_nonneg ((b.n : ℝ) - 3)]

lemma sleeve_of_profile [MonoSpectral] [JointAPI] {T f} (w : Weighting T f)
    (h : ∀ [Period], Rigid T)
    (m : ℝ) (g : Sense → ℝ → ℝ) (hg : ∀ s, ContDiff ℝ ∞ (g s))
    (e : ∀ b : Sector, b.gap → f b = (b.n : ℝ) ^ m * g b.s (b.n : ℝ)⁻¹) :
    Sleeve m T := by
  let G (s : Sense) (x y : ℝ) := Real.smoothTransition (5 - x ^ 2) * g s y
  have hg' (s) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (G s z.1 z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff.comp
      (f := fun z : ℝ × ℝ => 5 - z.1 ^ 2) (by fun_prop)).mul
      ((hg s).comp contDiff_snd))
  have hs (s x y) (hx : 3 < |x|) : (G s x y : ℂ) = 0 := by
    have hz : 5 - x ^ 2 ≤ 0 := by
      linarith only [hx, sq_nonneg (|x| - 3), sq_abs x]
    unfold G
    rw [zero_of_nonpos hz, zero_mul, Complex.ofReal_zero]
  let U : PerOp WaveIx WaveIx := csp fun s l n =>
    (n : ℝ) ^ m • (G s (tau l / n) (n : ℝ)⁻¹ : ℂ)
  refine ⟨h, U, (MonoSpectral.fixed m (g := fun s x y => (G s x y : ℂ)) hg' ⟨3, hs⟩).main.has, ?_⟩
  intro
  have u : Weighting U (fun b => (b.n : ℝ) ^ m * G b.s (tau b.l / b.n) (b.n : ℝ)⁻¹) :=
    ⟨_, csp_eq _, fun b => by rw [Complex.real_smul, ← Complex.ofReal_mul]; rfl⟩
  refine (w.mul weight_cuff).eq (u.mul weight_cuff) fun b => ?_
  split
  · rename_i k
    by_cases hb : b.cap = 0
    · rw [hb]; ring
    · have bd : |tau b.l / b.n| ≤ 2 := by
        rw [abs_div, abs_of_pos b.n_pos, div_le_iff₀ b.n_pos,
          ← one_mul |tau b.l|, ← b.s.abs_val, ← abs_mul, abs_le]
        constructor <;> linarith only [abs_le.mp (b.cone hb), b.n_pos]
      have low := sq_le_sq.mpr (bd.trans (le_abs_self _))
      unfold G
      have hc : 1 ≤ 5 - (tau b.l / b.n) ^ 2 := by linarith only [low]
      rw [one_of_one_le hc, one_mul, one_mul, e b k]
  · rw [zero_mul, mul_zero, mul_zero]

section
variable [JointAPI] [MonoSpectral]

lemma sleeve_slow : Sleeve (-1) slowRate := by
  refine sleeve_of_profile weight_slow rigid_slow _ (fun s _ => s.val⁻¹)
    (fun _ => contDiff_const) fun b _ => ?_
  rw [Real.rpow_neg b.n_pos.le, Real.rpow_one, Sector.freq, _root_.mul_inv_rev]
  rfl

lemma sleeve_clutch : Sleeve (-2) clutch := by
  refine sleeve_of_profile weight_clutch rigid_clutch _ (fun _ y => (guardDen y)⁻¹)
    (fun _ => smooth_guard.inv fun y => (guard_pos y).ne') fun b h => ?_
  rw [Real.rpow_neg b.n_pos.le, Real.rpow_two, ite_eq_left h, b.freq_sq, b.guarded h,
    ← mul_inv]
  congr 1
  field_simp [b.n_pos.ne']

variable [BaseAPI]

lemma sleeve_rate : Sleeve 1 rate := by
  refine sleeve_of_profile weight_rate rigid_rate _ (fun s _ => s.val)
    (fun _ => contDiff_const) fun b _ => ?_
  rw [Real.rpow_one, Sector.freq, mul_comm]
  rfl

lemma sleeve_scale : Sleeve (3 / 2) scalePole := by
  refine sleeve_of_profile weight_scale rigid_scale _
    (fun _ y => electricScale * Real.sqrt (guardDen y))
    (fun _ => contDiff_const.mul (smooth_guard.sqrt fun y => (guard_pos y).ne')) fun b h => ?_
  refine (sq_eq_sq₀ b.factor_nn
    (mul_nonneg (Real.rpow_nonneg b.n_pos.le _) (mul_nonneg electricScale_pos.le
      (Real.sqrt_nonneg _)))).mp ?_
  rw [b.factor_sq, mul_pow, mul_pow, ← Real.rpow_mul_natCast b.n_pos.le,
    Real.sq_sqrt (guard_pos _).le, b.guarded h]
  norm_num
  field_simp [b.n_pos.ne']

end

/-! ## Helicity -/

section
variable [JointAPI] [MonoSpectral]

omit [MonoSpectral] in
lemma sleeve_TT [MonoAPI] : Sleeve 0 projectTT := by
  refine ⟨by intro; charge, 1, HasMono.one, ?_⟩
  intro
  weights
  intro b
  split <;> ring

lemma sleeve_hel : Sleeve 0 (helOp .pos) := by
  have h := MonoSpectral.cone (show (0 : ℝ) < 0.001 by norm_num)
    (show (0.001 : ℝ) < 0.01 by norm_num) (by norm_num)
  refine ⟨?_, _, (h.hel .pos).has, ?_⟩
  · intro
    refine weight_hel.rigid_one fun b => ?_
    split <;> norm_num
  · intro
    have w : Weighting (coneBump 0.001 0.01)
        (fun b => coneSwitch 0.001 0.01 b.s (tau b.l) b.n) :=
      ⟨_, csp_eq _, fun _ => rfl⟩
    refine (weight_hel.mul weight_cuff).eq
      ((weight_hel.mul w).mul weight_cuff) fun b => ?_
    by_cases hb : b.cap = 0
    · rw [hb]; ring
    · rw [coneSwitch_one (by norm_num) b.n_pos (b.cone hb), mul_one]

variable [MonoAPI] [StationAPI]

omit [JointAPI] [MonoAPI] [StationAPI] in
lemma mono_sign : HasMono 0 senseOp := MonoSpectral.sense.has

lemma sleeve_spin : Sleeve 0 phaseSpin := by
  unfold phaseSpin
  -- real action equals complex
  apply Sleeve.left _ mono_sign
  refine Sleeve.sub ?_ (.full HasMono.one)
  exact sleeve_hel.smul _

variable [BaseAPI]

omit [JointAPI] in
lemma mono_feed : HasMono 0 feed := by
  unfold feed
  exact (((HasMono.one.add mono_sign).mul
    (HasMono.one.add (.mmul _))).smul _).adjust (by norm_num) (by norm_num)

lemma sleeve_rotor : Sleeve 0 rotor :=
  (.full mono_feed : Sleeve 0 feed).add
    (((sleeve_spin.left mono_feed).left
      (show HasMono 0 starPair from by
        unfold starPair exchange
        charge [mono_sign] <;> norm_num)).smul _)

lemma sleeve_pot : Sleeve (-1) pot := by
  have t := sleeve_TT.right sleeve_slow (weight_slow.comm weight_cuff)
  have m := sleeve_rotor.right t ((weight_TT.mul weight_slow).comm weight_cuff)
  have p : Sleeve (-1) pilot := (m.adjust (by norm_num)).smul _
  exact p.left (.mmul _)

end

/-! ## Coefficients -/

section
variable [MonoAPI]

lemma mono_thread {E F I J : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [Fintype I] [Fintype J]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    {L : Tcr → E → F} (h : IsBilinearMap ℝ L) : HasMono 0 (thread d e L) :=
  HasMono.matrix (f := fun q => matrix d e (L (ESU.I₀ (0, q))))
    (fun j i => (Pack.cm_matrix d e (cm_thread h)).postcomp
      (p := fun M : Matrix J I ℂ => M j i) (by fun_prop))

@[local charge_rule] lemma mono_hook (t) : HasMono 0 (hook t) := mono_thread _ _ (wrap_bil t)

@[local charge_rule] lemma mono_loop (t) : HasMono 0 (loop t) := mono_thread _ _ (wrap2_bil t)

@[local charge_rule] lemma mono_link (t) : HasMono 0 (link t) := mono_thread _ _ (spring_bil t)

variable [BaseAPI]

@[local charge_rule] lemma mono_phaseA : HasMono 0 phaseA := HasMono.mmul _

@[local charge_rule] lemma mono_phaseB : HasMono 0 phaseB := HasMono.mmul _

@[local charge_rule] lemma mono_phaseC : HasMono 0 phaseC := HasMono.mmul _

@[local charge_rule] lemma mono_phaseF : HasMono 0 phaseF := HasMono.mmul _

@[local charge_rule] lemma mono_driveB : HasMono 0 driveB := HasMono.mmul _

@[local charge_rule] lemma mono_dtC : HasMono 0 dtC := HasMono.mmul _

variable [StationAPI]

@[local charge_rule] lemma mono_wingC : HasMono 0 wingC := by
  unfold wingC; charge <;> norm_num

@[local charge_rule] lemma mono_wingF : HasMono 0 wingF := by
  unfold wingF; charge <;> norm_num

@[local charge_rule] lemma mono_companion : HasMono 0 companion := by
  unfold companion; charge <;> norm_num

@[local charge_rule]
lemma mono_Y : HasMono 0 phaseY := by
  simp only [phaseY, phaseFluxCell]
  charge <;> norm_num

/-! ## Gauge -/

lemma mono_column [MonoExt] : HasMono 1 columnC := by
  unfold columnC; charge <;> norm_num

lemma mono_column_mul [ExtOpAPI] [GeoExterior]
    {I : Type} [Fintype I] {X : PerOp I Ix.c}
    (h : HasMono 0 X) (hd : HasMono 0 (highDiffOp ⊚ X)) :
    HasMono 0 (columnC ⊚ X) ∧ HasMono 0 (connDiffOp ⊚ phaseA ⊚ columnC ⊚ X) := by
  have r [Period] := h.station.rigid
  constructor
  · have a : HasMono 0 ((phaseA† ⊚ hook principal + wingC) ⊚ X - wingF ⊚ highDiffOp ⊚ X) := by
      charge [h, hd] <;> norm_num
    exact a.congr (by intro; rw [columnC]; matrigid using [r])
  · have a : HasMono 0 (loop principal ⊚ highDiffOp ⊚ X - link principal ⊚ X) := by
      charge [h, hd] <;> norm_num
    exact a.congr (by intro; matrigid [column_A, D_hook principal] using [r])

/-! ## Lift -/

variable [JointAPI] [MonoSpectral]

lemma sleeve_tap : Sleeve (-1) tap :=
  (sleeve_pot.left (mono_link principal)).left (.mmul _)

lemma sleeve_shaft : Sleeve (-2) shaft := by
  have rc := sleeve_rate.right sleeve_clutch (weight_clutch.comm weight_cuff)
  have a := sleeve_tap.right sleeve_clutch (weight_clutch.comm weight_cuff)
  have b := sleeve_tap.right rc ((weight_rate.mul weight_clutch).comm weight_cuff)
  exact ((a.mono (n := -2) (by norm_num)).left (.mmul _)).neg.sub
    ((b.adjust (by norm_num)).smul _)

lemma sleeve_body : Sleeve (-1) body :=
  ((sleeve_shaft.mono (by norm_num)).left mono_phaseA.dag).add (sleeve_pot.left mono_wingC)

lemma lift_gain {I : Type} [Fintype I] {T : PerOp WaveIx I} {m n : ℝ}
    (h : Sleeve m T) (t : ∀ [Period], T ⊚ projectTT = T)
    (e : m + 3 / 2 = n) : HasMono n (T ⊚ gain) := by
  have a := h.right sleeve_scale (weight_scale.comm weight_cuff)
  refine (a.neg.adjust e).cut.congr ?_
  intro
  rw [cuff, gain]
  matrigid [weight_scale.comm weight_TT, t] using [h.rigid]

@[local charge_rule]
lemma mono_beacon : HasMono (1 / 2) beacon :=
  lift_gain sleeve_body body_tt (by norm_num)

@[local charge_rule]
lemma mono_A_beacon : HasMono (-1 / 2) (phaseA ⊚ beacon) := by
  refine (lift_gain sleeve_shaft shaft_tt (by norm_num)).congr ?_
  intro
  rw [beacon]
  matrigid [body_A]

lemma mono_test : HasMono (1 / 2) (phaseY ⊚ beacon ⊚ senseOp) := by
  charge [mono_sign] <;> norm_num

lemma mono_tail [IconAPI] :
    HasMono (-1 / 2) (phaseTail ⊚ phaseY ⊚ beacon ⊚ senseOp) := by
  have h : HasMono (-1 / 2) ((-Complex.I) •
      (phaseB† ⊚ driveB ⊚ dtA ⊚ (phaseA ⊚ beacon) ⊚ senseOp)) := by
    have d : HasMono 0 dtA := HasMono.mmul _
    charge [mono_sign, d] <;> norm_num
  refine h.congr ?_
  intro
  rw [phaseTail, phaseY, flux_eq]
  matrigid [AA, AB]

end
end LiftPole

/-! ## Raw package -/

section
open LiftPole

@[instance_reducible] def makeRawPole : RawPole where
  rawGaugeC := columnC
  poleZ := beacon

attribute [local instance] makeRawPole

variable [BaseAPI] [StationAPI] [JointAPI] [ExtOpAPI] [IconAPI]
  [GeoExterior] [MonoAPI]

theorem makeRawPoleAPI [CasimirAPI] [DriveAdjointAPI] : RawPoleAPI where
  gauge_K := column_K
  gauge_proj := column_proj
  gauge_C := column_C
  gauge_F := column_F
  gauge_bar := column_bar
  gauge_reflect := column_reflect
  gauge_flux := ⟨companion, mono_companion.station, column_flux⟩
  reduction := beacon_K
  flux := flux
  proj := beacon_proj
  tt := beacon_tt
  cone := beacon_cone
  bar := beacon_bar
  reflect := beacon_mirror
  electric := electric
  ker := ker

theorem makeRawPoleMono [MonoExt] [MonoSpectral] : RawPoleMono where
  z := mono_beacon
  z_a := mono_A_beacon
  test := mono_test
  test_tail := mono_tail
  gauge := mono_column
  gauge_mul := mono_column_mul

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.makeRawPole SmoothBranching.ADS.Action.makeRawPoleAPI SmoothBranching.ADS.Action.makeRawPoleMono

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
