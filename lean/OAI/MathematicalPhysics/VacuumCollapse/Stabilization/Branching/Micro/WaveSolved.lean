module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.Prod
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro

/-!
# Proof of wave Fourier theory contracts and high path realization

* For WP, approximate any of our generators by a principal-only
  full para one (the difference is a bounded perturbation). For the
  latter, the diagonal criterion after the frame change applies,
  including at negative Sobolev levels.
* Verify generator bounds and locality.
* The phase-space Fourier transform.
* Joint regularity and representatives for high paths. This is a step
  toward physical-side well-posedness.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Micro

open Set SmoothBranching.Ultra Filter SmoothBranching.He
open scoped Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Well-posedness -/

variable {n : ℕ} {I : Type} [Fintype I]
variable {a b r s M : ℝ} {w : ℝ → WC n I} {c : WaveChoice n}

private theorem WaveReg_reverse (h : WC.WaveReg (Icc a b) r M w) :
    WC.WaveReg (Icc (-b) (-a)) r M (fun t => w (-t)) := by
  have rev {u : ℝ → WC n I} {s : ℝ} (h : WC.PathReg (Icc a b) s M u) :
      WC.PathReg (Icc (-b) (-a)) s M (fun t => u (-t)) :=
    ⟨fun _ ht => h.hyp _ (maps_neg_Icc a b ht), fun _ ht => h.tor _ (maps_neg_Icc a b ht),
      fun x => (h.cont x).comp continuousOn_neg (maps_neg_Icc ..)⟩
  obtain ⟨v, hv⟩ := h.principalReg
  refine ⟨rev h.toPathReg, h.threshold, fun t => -v (-t), rev hv.toPathReg,
    fun _ ht => (hv.tor' _ (maps_neg_Icc a b ht)).neg,
    fun x => ((hv.cont' x).comp continuousOn_neg (maps_neg_Icc ..)).neg, ?_⟩
  intro x t ht
  have hd := (hv.deriv x _ (maps_neg_Icc a b ht)).scomp t
    (hasDerivWithinAt_id t _).neg (maps_neg_Icc a b)
  rw [neg_smul, one_smul] at hd
  exact hd

private def signed (c : WaveChoice n) (sign : Bool) (w : ℝ → WC n I)
    (t : ℝ) : Op (WaveIdx n I) (WaveIdx n I) :=
  genSign sign (c.gen (w t))

section
variable [WaveGenAPI]
variable (hn : n ≤ 4)
include hn

private theorem signed_maps (hw : WC.WaveReg (Icc a b) r M w)
    (hs : c.Guard r s) (sign : Bool) :
    MapsOn (Icc a b) (waveWt s) (waveWt (s - 1)) (signed c sign w) := by
  have h := hw.gen_maps' hn hs
  cases sign
  · exact h
  · exact h.neg

private theorem signed_cont (hw : WC.WaveReg (Icc a b) r M w)
    (c : WaveChoice n) (sign : Bool) :
    EntryContinuousOn (Icc a b) (signed c sign w) := by
  have h := hw.gen_cont hn c
  cases sign
  · exact h
  · exact h.neg

private theorem wp_principal [ParaFrameAPI]
    {p : ParaCfg n} (hp : p.coarse) (sign : Bool) (r s M L : ℝ) :
    ∀ᶠ C in atTop, ∀ a b (w : ℝ → WC n I), a ≤ b → b - a ≤ L →
      WC.WaveReg (Icc a b) r M w →
        WP (waveQ s) a b (instant (signed (.para p p) sign (fun t => (w t).principal))) C := by
  refine eventually_iff_near.mpr fun C hC => ev_forall.mpr fun a => ev_forall.mpr fun b =>
    ev_forall.mpr fun w => ev_imp.mpr fun hab => ev_imp.mpr fun hl => ev_imp.mpr fun hw => ?_
  have hreg : Ev (WC.PrincipalReg (Icc a b) 50000 M w) :=
    hw.mono fun hw => hw.principalReg
  obtain ⟨w', hw'⟩ := ev_exists.mp hreg
  obtain ⟨_, _, _, hf, hlev⟩ :=
    ParaFrameAPI.frame hn p hp hab hw' (.of_forall (fun _ => rfl)) sign
  obtain ⟨K, hh⟩ := hlev s
  obtain ⟨_, ho⟩ := hlev (s - 1)
  obtain ⟨_, hb⟩ := hlev (s - 1 - 1)
  filter_upwards [hab, hl, hw, hf, hh, ho, hb, near_atTop.mp hC (K*K*Real.exp (K*L))]
    with _ hab hl hw hf hh ho hb hc
  have hK := (hh.change _ (left_mem_Icc.mpr hab)).nonneg
  have h₁ : s - 1 < s := by linarith
  have h₂ : s - 1 - 1 < s - 1 := by linarith
  have hw₁ := hw.principal
  refine (hf.wp hh ho hb.maps (waveWt_mono h₁.le) (waveWt_mono h₂.le) (vsob_mono h₁.le)
    (compactWt_vsob h₁) ?_ ?_ ?_ hK hab).mono ?_
  · exact signed_maps hn hw₁ (c := .para p p) WaveChoice.para_guard sign
  · exact signed_maps hn hw₁ (c := .para p p) WaveChoice.para_guard sign
  · exact signed_cont hn hw₁ (.para p p) sign
  · refine le_trans ?_ hc
    gcongr

private theorem approx [ParaAPI] (hr : 100 ≤ r) (hc : c.Good) (hs : c.Guard r s) (M : ℝ) :
    ∃ p : ParaCfg n, p.coarse ∧ ∃ N, ∀ {w : WC n I}, TorBall (sob r) w M →
      Bd (waveWt s) (waveWt s)
        (c.gen w - (WaveChoice.para p p).gen w.principal) N := by
  obtain ⟨K, _, hk⟩ := WaveGenAPI.genVar_bd hn I c.stencils hr s s
  have hbc {w : WC n I} (hw : TorBall (sob r) w M) :
      Bd (waveWt s) (waveWt s) (c.gen w - c.gen w.principal)
        (K * c.maxScale ^ |s-1| * (M+M)) := by
    rw [WaveChoice.gen_sub]
    have hz : (w - w.principal).a = 0 := funext fun x => sub_self (w.a x)
    exact hk rfl hs (.inr ⟨rfl, hz⟩) (hw.sub (WC.torBall_principal hw))
  cases c with
  | para p q =>
    have he (w : WC n I) : (WaveChoice.para p q).gen w.principal =
        (WaveChoice.para p p).gen w.principal := by
      change WC.gen _ _ _ = WC.gen _ _ _
      simp only [WC.gen_eq, WC.genVar_eq, WC.accel_eq, WC.disp_eq, WC.principal_pot, map_zero]
      rfl
    exact ⟨p, hc, _, fun hw => he _ ▸ hbc hw⟩
  | actual =>
    obtain ⟨st, -⟩ := Stencil.exists_narrow n zero_lt_one
    let p : ParaCfg n := ⟨st, 0, true⟩
    obtain ⟨D, _, hd⟩ := WaveGenAPI.compare hn I (WaveChoice.para p p).stencils hr hs
    refine ⟨p, rfl, ?_, fun {w} hw => ?_⟩
    swap
    · rw [← sub_add_sub_cancel _ (WaveChoice.actual.gen w.principal)]
      exact (hbc hw).add ((hd (c := .para p p) rfl rfl (WC.torBall_principal hw)).wmono
        (waveWt_mono (by linarith)) le_rfl)

private theorem wp_uniform [ParaAPI] [ParaFrameAPI]
    (hc : c.Good) (hs : c.Allows r s ∨ c.Allows r (s+1))
    (sign : Bool) (M L : ℝ) :
    ∃ C, 0 < C ∧ ∀ a b (w : ℝ → WC n I), b-a ≤ L →
      WC.WaveReg (Icc a b) r M w →
        WPOn (waveQ s) (Icc a b) (instant (signed c sign w)) C := by
  by_cases hr : 100 ≤ r
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ hw => (hr ((by norm_num : (100:ℝ) ≤ _).trans
      hw.threshold)).elim⟩
  have hg : c.Guard r s := hs.elim (·.guard) (fun h => h.guard_low (by linarith) (by linarith))
  have hg' : c.Guard r (s-1) := hs.elim (·.guard_sub)
    (fun h => h.guard_low (by linarith) (by linarith))
  obtain ⟨p, hp, N, hd⟩ := approx (I := I) hn hr hc hg M
  obtain ⟨C, hC, hf⟩ := ((eventually_gt_atTop 0).and
    (wp_principal (I := I) hn hp sign r s M L)).exists
  let D := Real.exp ((2*C*N+1)*L) * (2*C)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, hD, fun _ _ w hl hw => ⟨hD.le, ?_⟩⟩
  intro a b hab hsub
  have hl := (sub_le_sub (hsub (right_mem_Icc.mpr hab)).2
    (hsub (left_mem_Icc.mpr hab)).1).trans hl
  have hw := hw.restrict hsub
  let A := signed (.para p p) sign (fun t => (w t).principal)
  rw [← add_sub_cancel A (signed c sign w)]
  refine (hf _ _ _ hab hl hw).perturb_instant (A := signed c sign w - A) (N := N) ?_ ?_ hl
  · intro t ht
    cases sign with
    | false => exact hd (hw.tor t ht)
    | true => simpa [A, signed, genSign, sub_eq_add_neg, add_comm] using (hd (hw.tor t ht)).neg
  · intro y hy
    have hs := compactWt_wave (n := n) (I := I) (show s-1 < s by linarith)
    exact ((signed_cont hn hw c sign).cont (signed_maps hn hw hg' sign) hs hy).sub
      ((signed_cont hn hw.principal (.para p p) sign).cont
        (signed_maps hn hw.principal WaveChoice.para_guard sign) hs hy)

end

public theorem makeWaveWPAPI [ParaAPI] [ParaFrameAPI] [WaveGenAPI] : WaveWPAPI where
  biWP := by
    intro n hn I _ c hc r s hs M L
    obtain ⟨C, hC, hf⟩ := wp_uniform (I := I) hn hc hs false M L
    obtain ⟨D, _, hb⟩ := wp_uniform (I := I) hn hc hs true M L
    refine ⟨max C D, hC.trans_le (le_max_left _ _), fun hl _ hw =>
      ⟨(hf _ _ _ hl hw).mono (le_max_left _ _), ?_⟩⟩
    exact (hb _ _ _ (by rwa [neg_sub_neg]) (WaveReg_reverse hw)).mono (le_max_right _ _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Micro.makeWaveWPAPI

/-! ## From multiplier bounds to generator bounds -/

namespace GenProof

open Branching.Micro.WC SmoothBranching.Micro.WC

variable {t u K : ℝ} {v : WC n I}

public theorem torA (hv : TorBall (sob r) v M) (i j : Fin (n + 1)) :
    TorBall (sob r) (fun x => eye (I := I) (v.a x i j)) M := by
  classical
  simp_rw [eye_eq]
  have ha := (hv.contract (ContinuousLinearMap.norm_fst_le ..)).mat_apply i j
  apply (ha.smul_const _).mono
  refine mul_le_of_le_one_left hv.nonneg ((Matrix.norm_le_iff zero_le_one).2 fun i j => ?_)
  rw [Matrix.one_apply]; split <;> simp

public theorem torB (hv : TorBall (sob r) v M) (i : Fin (n + 1)) :
    TorBall (sob r) (fun x => v.b x i) M :=
  ((hv.contract (ContinuousLinearMap.norm_snd_le ..)).contract
    (ContinuousLinearMap.norm_fst_le ..)).apply i

public theorem torPot (hv : TorBall (sob r) v M) : TorBall (sob r) v.pot M :=
  (hv.contract (ContinuousLinearMap.norm_snd_le ..)).contract
    (ContinuousLinearMap.norm_snd_le ..)

private def cost (n : ℕ) : ℝ := n * n + 3*n + 2
private theorem cost_pos : 0 < cost n := by unfold cost; positivity

private theorem bdSum {J : Type} {x y : Wt J} {F : Fin n → Op J J} (h : ∀ i, Bd x y (F i) K) :
    Bd x y (∑ i, F i) (n * K) := by
  simpa using (Bd.sum (t := Finset.univ) (a := fun _ => K) fun i _ => h i)

private theorem of_mul {m p : MulOp n I} (hv : TorBall (sob r) v.noPot M)
    (hu : u ≤ s-1) (hu' : u ≤ s-1-1 ∨ v.a = 0)
    (hm : ∀ a, TorBall (sob r) a M → Bd (vsob u) (vsob (t-1)) (m a) K)
    (hp : Bd (vsob s) (vsob (t-1)) (p v.pot) K) :
    Bd (waveWt s) (waveWt t) (genVar m p v) (cost n * K) := by
  have ha (i j) :
      Bd (vsob (s-1-1)) (vsob (t-1)) (m fun x => eye (v.a x i j)) K := by
    rcases hu' with h|h
    · exact (hm _ (torA hv i j)).wmono (vsob_mono h) le_rfl
    · simp only [h, Pi.zero_apply, Matrix.zero_apply, map_zero]
      rw [show (fun _ => (0 : Matrix I I ℂ)) = 0 by rfl, map_zero]
      exact Bd.zero.mono hp.nonneg
  have hb (i) : Bd (vsob (s-1)) (vsob (t-1)) (m fun x => v.b x i) K :=
    (hm _ (torB hv i)).wmono (vsob_mono hu) le_rfl
  have D (s : ℝ) (i : Fin n) : Bd (vsob s) (vsob (s-1)) (vdiffOp (I := I) i) 1 := by
    simpa using (bd_vdiffOp_sob (I := I) (s-1) i)
  rw [genVar_eq, accel_eq, disp_eq, velo_eq]
  have hd := ((bdSum fun i => bdSum fun j =>
    (ha i.succ j.succ).comp ((D (s-1) i).comp (D s j))).add
    (bdSum fun i => (hb i.succ).comp (D s i))).add hp
  have hv := ((bdSum fun i => (ha 0 i.succ).comp (D (s-1) i)).rsmul 2).add (hb 0)
  apply ((bd_wave_binj_true t).comp ((hd.comp (bd_wave_bpr_false s)).add
    (hv.comp (bd_wave_bpr_true s)))).mono
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold cost; exact le_of_eq (by ring)

variable (hn : n ≤ 4) (hr : 100 ≤ r)
include hn hr

private theorem reg : (n : ℝ) + 3 ≤ r := by
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  linarith

private theorem gain (hu : -(r/2)-8 ≤ u) (hu' : t-u ≤ 2) (ht : t ≤ r) :
    ParaGain n r u (max t 0) 0 := by
  refine ⟨reg hn hr, le_rfl, zero_le_one, le_max_right .., ?_, ?_⟩
  · simpa using max_le ht (by linarith)
  · have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
    rcases max_choice t 0 with h|h <;> rw [h] <;> linarith

variable [ParaAPI]

private theorem actualBound (hl : -(r/2)-8 ≤ s) (hr' : s ≤ r) :
    ∃ C, 0 < C ∧ ∀ {a : V n → Matrix I I ℂ} {M}, TorBall (sob r) a M →
      Bd (vsob s) (vsob s) (vmulOp a) (C * M) := by
  obtain ⟨st, _⟩ := Stencil.exists_narrow n one_pos
  let p : ParaCfg n := ⟨st, 0, true⟩
  obtain ⟨C, hC, he⟩ := st.bd_sub_pmul (gain hn hr hl (by linarith) hr') I I
  obtain ⟨D, hD, hb⟩ := st.bd_pmul (reg hn hr) s I I
  refine ⟨C + D, add_pos hC hD, fun ha => ?_⟩
  simpa [p, ParaCfg.scale, dyad, add_mul] using ((he p rfl rfl ha).wmono le_rfl
    (vsob_mono (le_max_left ..))).add (hb p rfl ha)

private theorem bothMul (s t : ℝ) (S : Option (Stencil n × Stencil n)) :
    ∃ C, 0 < C ∧ ∀ {c : WaveChoice n}, c.stencils = S → c.Guard r s →
      s-1 ≤ t → t ≤ s →
      ∀ {a : V n → Matrix I I ℂ} {M}, TorBall (sob r) a M →
      Bd (vsob (t-1)) (vsob (t-1)) (c.mainOp a) (C * c.maxScale ^ |t-1| * M) ∧
      Bd (vsob (t-1)) (vsob (t-1)) (c.potOp a) (C * c.maxScale ^ |t-1| * M) := by
  rcases S with _|⟨S, S'⟩
  · by_cases h : -(r/2)-8 ≤ t-1 ∧ t-1 ≤ r
    · obtain ⟨C, hC, hb⟩ := actualBound (I := I) hn hr h.1 h.2
      refine ⟨C, hC, ?_⟩
      rintro (_|_) he _ _ _ _ _ ha
      · simp only [WaveChoice.maxScale, Real.one_rpow, mul_one]
        exact ⟨hb ha, hb ha⟩
      · cases he
    · refine ⟨1, one_pos, ?_⟩
      rintro (_|_) he hs hlt hrt
      · exfalso
        obtain ⟨hl, hr⟩ := hs rfl
        exact h ⟨by linarith, by linarith⟩
      · cases he
  · obtain ⟨C, hC, hb⟩ := S.bd_pmul (reg hn hr) (t-1) I I
    obtain ⟨D, hD, hd⟩ := S'.bd_pmul (reg hn hr) (t-1) I I
    have hmax : 0 < max C D := hC.trans_le (le_max_left ..)
    refine ⟨max C D, hmax, ?_⟩
    rintro (_|⟨p, q⟩) he _ _ _ _ _ ha
    · cases he
    obtain ⟨he, he'⟩ := Prod.mk.inj (Option.some.inj he)
    constructor
    · apply (hb _ he ha).mono
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..)
        (Real.rpow_le_rpow p.scale_pos.le (le_max_left ..) (abs_nonneg _))
        (Real.rpow_nonneg p.scale_pos.le _) hmax.le) ha.nonneg
    · apply (hd _ he' ha).mono
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right ..)
        (Real.rpow_le_rpow q.scale_pos.le (le_max_right ..) (abs_nonneg _))
        (Real.rpow_nonneg q.scale_pos.le _) hmax.le) ha.nonneg

private theorem var_bd (S : Option (Stencil n × Stencil n)) (s t : ℝ) :
    ∃ K, 0 < K ∧ ∀ {c : WaveChoice n}, c.stencils = S → c.Guard r s →
      ∀ {w : WC n I}, t = s-1 ∨ (t = s ∧ w.a = 0) →
      ∀ {M}, TorBall (sob r) w M →
      Bd (waveWt s) (waveWt t) (c.genVar w) (K * c.maxScale ^ |t-1| * M) := by
  obtain ⟨C, hC, hb⟩ := bothMul (I := I) hn hr s t S
  refine ⟨cost n * C, mul_pos cost_pos hC, ?_⟩
  intro c he hs w ht M hw
  have ⟨hlt, hrt⟩ : s-1 ≤ t ∧ t ≤ s := by cases ht <;> constructor <;> linarith
  specialize @hb c he hs hlt hrt
  rw [mul_assoc (cost n), mul_assoc (cost n)]
  refine of_mul (torBall_noPot hw) (sub_le_sub_right hrt _) ?_ (fun _ ha => (hb ha).1)
    ((hb (torPot hw)).2.wmono (vsob_mono (by linarith)) le_rfl)
  exact ht.imp (fun h => by rw [h]) And.right

private theorem compare_bd (S : Option (Stencil n × Stencil n))
    (hs : (WaveChoice.actual (n := n)).Guard r s) :
    ∃ K, 0 < K ∧ ∀ {c : WaveChoice n}, c.stencils = S → c.Good →
      ∀ {w : WC n I} {M}, TorBall (sob r) w M →
      Bd (waveWt (s-1)) (waveWt s) (w.trueGen - c.gen w)
        (K * c.maxScale ^ |s-1| * M) := by
  rcases S with _|⟨S, S'⟩
  · refine ⟨1, one_pos, ?_⟩
    rintro (_|_) he _ _ _ hw
    · rw [WaveChoice.actual_gen, sub_self]
      exact Bd.zero.mono (by simpa [WaveChoice.maxScale] using hw.nonneg)
    · cases he
  have ⟨hl, ht⟩ := hs rfl
  obtain ⟨C, hC, he⟩ := S.bd_sub_pmul
    (gain hn hr (u := s-1-1-1) (t := s-1) (by linarith) (by linarith) (by linarith)) I I
  obtain ⟨D, hD, hd⟩ := actualBound (I := I) (s := s-1) hn hr (by linarith) (by linarith)
  obtain ⟨F, hF, hf⟩ := bothMul (I := I) hn hr s s (some (S, S'))
  let K := max C (D + F)
  have hk : 0 < K := hC.trans_le (le_max_left ..)
  refine ⟨cost n * K, mul_pos cost_pos hk, ?_⟩
  rintro (_|⟨p, q⟩) hst hc w M hw
  · cases hst
  let z := (WaveChoice.para p q).maxScale ^ |s-1|
  have hz : 1 ≤ z := Real.one_le_rpow (WaveChoice.one_le_maxScale _) (abs_nonneg _)
  rw [WaveChoice.para_gen, trueGen, paraGen, gen_sub_mul,
    mul_assoc (cost n), mul_assoc (cost n)]
  apply of_mul (torBall_noPot hw) (show s-1-1-1 ≤ _ by linarith) (Or.inl le_rfl)
  · intro a ha
    have hp := he p (Prod.mk.inj (Option.some.inj hst)).1 hc ha
    rw [neg_zero, Real.rpow_zero, mul_one] at hp
    exact (hp.wmono le_rfl (vsob_mono (le_max_left ..))).mono
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans
        (le_mul_of_one_le_right hk.le hz)) hw.nonneg)
  · have hv := torPot hw
    apply ((hd hv).sub (hf hst WaveChoice.para_guard (by linarith) le_rfl hv).2).mono
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hw.nonneg
    calc D + F * z ≤ D*z + F*z := by gcongr; exact le_mul_of_one_le_right hD.le hz
         _ ≤ K*z := by
           rw [← add_mul]
           exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hz)

omit hn hr [ParaAPI] in
private theorem noPot_gen : v.noPot.trueGen = gen vmulOp 0 v := by
  simp only [trueGen, gen_eq, genVar_eq, accel_eq, disp_eq, velo_eq, noPot_pot, map_zero,
    LinearMap.zero_apply]
  rfl

omit hr in
private theorem low_bd (S S' : Stencil n) :
    ∃ K, 0 < K ∧ ∀ {c p : ParaCfg n}, c.stencil = S → p.stencil = S' →
      c.coarse → p.coarse = false →
      ∀ {w : WC n I} {M N}, TorBall (sob 100) w.noPot M → TorBall (sob 100) w N →
      Bd (waveWt 1) (waveWt 1) (w.noPot.trueGen - w.paraGen c p)
        (K * (M/c.scale + N/p.scale)) := by
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have hg : ParaGain n 100 (1-1-1) (1-1) 1 := by constructor <;> linarith
  obtain ⟨C, hC, he⟩ := S.bd_sub_pmul hg I I
  obtain ⟨D, _, hd⟩ := S'.bd_tail_pmul (reg hn le_rfl) 1 I I
  have hk : 0 < max C D := hC.trans_le (le_max_left ..)
  refine ⟨cost n * max C D, mul_pos cost_pos hk, ?_⟩
  intro c p hc hp hc' hp' w M N hv hw
  have hm := div_nonneg hv.nonneg c.scale_pos.le
  have hn := div_nonneg hw.nonneg p.scale_pos.le
  rw [noPot_gen, paraGen, gen_sub_mul, zero_sub (p.pmul : MulOp n I), mul_assoc]
  apply of_mul hv (show (1:ℝ)-1-1 ≤ _ by norm_num) (Or.inl le_rfl)
  · intro a ha
    apply (he c hc hc' ha).mono
    rw [Real.rpow_neg_one, mul_assoc, inv_mul_eq_div]
    exact mul_le_mul (le_max_left ..) (le_add_of_nonneg_right hn) hm hk.le
  · apply (hd p hp hp' (torPot hw)).neg.mono
    rw [mul_assoc, inv_mul_eq_div]
    exact mul_le_mul (le_max_right ..) (le_add_of_nonneg_left hm) hn hk.le

open scoped Topology

omit hr in
private theorem cont {T : Set ℝ} (hr : 200 ≤ r)
    (ht : ∀ t ∈ T, TorBall (sob r) (w t) M)
    (hc : ∀ x, ContinuousOn (fun t => w t x) T) (c : WaveChoice n) :
    EntryContinuousOn T (fun t => c.gen (w t)) := by
  intro j i t h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have hw : (torGauge (sob 100)).Tendsto w (𝓝[T] t) (w t) :=
    tor_tendsto_sob (by linarith) (by linarith) (tendsto_pi_nhds.mpr fun x => hc x t h)
      (eventually_nhdsWithin_of_forall ht)
  obtain ⟨K, _, hb⟩ := var_bd (I := I) hn le_rfl c.stencils 2 1
  let F (δ : ℝ) := K * c.maxScale ^ |(1:ℝ)-1| * δ * waveWt 2 i
  have hj := (waveWt 1).pos j
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), F δ < waveWt 1 j * ε :=
    (show Continuous F by unfold F; fun_prop).continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [F] using mul_pos hj hε))
  obtain ⟨δ, hd, hδ⟩ := (eventually_mem_nhdsWithin.and hδ).exists
  filter_upwards [hw δ hd] with t' ht
  rw [dist_eq_norm, ← mat_sub, c.gen_sub]
  exact lt_of_mul_lt_mul_left (((hb rfl (fun _ => by norm_num)
    (Or.inl (by norm_num)) ht).mat_le j i).trans_lt hδ) hj.le

omit hn hr

private theorem mul_flip (p : Option (ParaCfg n))
    (a : V n → Matrix I I ℂ) (x) :
    vflipConj (WaveChoice.mulOp p a x) = WaveChoice.mulOp p
      (fun t => (a t).map conj) (vflipConj x) := by
  cases p with
  | none => exact vflipConj_vmulOp a x
  | some q => exact q.flip_pmul a x

private theorem flip (hv : v.IsReal) (c : WaveChoice n) (x) :
    vflipConj (c.gen v x) = c.gen v (vflipConj x) := by
  have he (a : ℝ) : (eye (I := I) a).map conj = eye a := by
    classical
    ext i j; by_cases h : i = j <;> simp [eye_eq, h]
  simp only [WaveChoice.gen, WaveChoice.mainOp, WaveChoice.potOp, gen_apply, accel_apply,
    disp_eq, velo_eq, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, vflipConj_joinWave, map_add, map_smul, map_sum, mul_flip, L, L0,
    hv.1, hv.2, he, vflipConj_vdiffOp, vflipConj_bpr]
  rfl

end GenProof

public theorem makeWaveGenAPI [ParaAPI] [DampAPI] : WaveGenAPI where
  genVar_bd hn _ _ S _ hr := GenProof.var_bd hn hr S
  compare hn _ _ S _ _ hr := GenProof.compare_bd hn hr S
  compare_low hn _ _ := GenProof.low_bd hn
  entryCont hn _ _ _ _ _ hr := GenProof.cont hn hr
  flip := GenProof.flip
  damp_bd I _ _ hd s := by
    obtain ⟨P, hp, hd⟩ := hd
    obtain ⟨C, hC, hb⟩ := (hd.fest hp I).rhs s
    refine ⟨C, hC, fun {k} _ t => ?_⟩
    simpa only [Damp.gen, one_mul] using (bd_wave_binj_true s).comp (hb k t)
  damp_cont I _ _ hd k T := by
    obtain ⟨P, _, hd⟩ := hd
    intro j i
    simp only [mat, Damp.gen, LinearMap.comp_apply, binj_apply]
    exact continuousOn_const.mul (hd.entry_rhs k _ _)
  damp_flip _ _ _ _ _ := by
    rw [Damp.gen, LinearMap.comp_apply, vflipConj_binj, Damp.flip_rhs]; rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Micro.makeWaveGenAPI

/-! ## Generator locality -/

open GenProof

public theorem vanish_gen [ParaAPI] [DampAPI] {T : Set ℝ} {w : ℝ → WC 3 I}
    (hw : WC.WaveReg T r M w) {c : WaveChoice 3} {d : Damp} (hd : DampOK d)
    {freq : ℝ} (hs : c.Allows r s)
    {O} (hi : WaveInward O c d freq) {t} (ht : t ∈ T)
    {x} (hx : Fits (waveWt s) x) (hz : Vanish O x) :
    Vanish O (He.generator c d freq w t x) := by
  have hm : ∀ {a : V 3 → Matrix I I ℂ} {s' y}, s-1-1 ≤ s' → TorBall (sob r) a M →
      Fits (vsob s') y → Vanish O y →
      Vanish O (c.mainOp a y) ∧ Vanish O (c.potOp a y) := by
    intro a s' y hs' ha hy hz
    have hr := hw.threshold
    have hr' : ((3:ℕ):ℝ) + 3 ≤ r := by push_cast; linarith
    cases c with
    | actual =>
      obtain ⟨st, hst⟩ := hi.inward
      have h := ParaAPI.vanish_vmulOp hst.self hr'
        (by push_cast; linarith [(hs rfl).1]) ha hy (.inr hz)
      exact ⟨h, h⟩
    | para c p =>
      have ⟨hc, hp⟩ := hi.para _ _ rfl
      exact ⟨c.vanish_pmul hc.self hr' ha hz.vdistr (.inr hz),
        p.vanish_pmul hp.self hr' ha hz.vdistr (.inr hz)⟩
  have D {s : ℝ} {y : FSeq 3 I} (hy : Fits (vsob s) y) (i) :
      Fits (vsob (s-1)) (vdiffOp i y) := by
    obtain ⟨_, hy⟩ := hy
    have hb := bd_vdiffOp_sob (I := I) (s-1) i
    rw [sub_add_cancel] at hb
    exact ⟨_, hb.ap hy⟩
  obtain ⟨P, hp, hd⟩ := hd
  rw [generator, LinearMap.add_apply]
  refine Vanish.add ?_ (((hd.fest hp I).local_rhs t hz hi.damp).binj true)
  obtain ⟨hu, hv⟩ := fits_wave_iff.mp hx
  have u := hz.bpr false
  have v := hz.bpr true
  have hw := hw.tor t ht
  have h' : s-1-1 ≤ s-1 := by linarith
  simp only [WaveChoice.gen, WC.gen_apply, WC.accel_apply, WC.disp_eq, WC.velo_eq,
    LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  refine Vanish.add (v.binj false) ((Vanish.add ?_ ?_).binj true)
  · exact ((Vanish.sum fun i _ => Vanish.sum fun j _ =>
      (hm le_rfl (torA hw i.succ j.succ) (D (D hu j) i) ((u.diff j).diff i)).1).add
      (Vanish.sum fun i _ => (hm h' (torB hw i.succ) (D hu i) (u.diff i)).1)).add
        (hm (by linarith) (torPot hw) hu u).2
  · exact ((Vanish.sum fun i _ =>
      (hm le_rfl (torA hw 0 i.succ) (D hv i) (v.diff i)).1).rsmul 2).add
      (hm h' (torB hw 0) hv v).1

/-! ## Phase Fourier transforms -/

open Branching.Ground SmoothBranching.Ground
variable {K : Type} [RCLike K]

namespace PhysProof

@[expose] public def embed : (I → K) →L[ℝ] (I → ℂ) :=
  ContinuousLinearMap.pi fun i => phaseEmbed.comp (ContinuousLinearMap.proj i)

@[expose] public def retr : (I → ℂ) →L[ℝ] (I → K) :=
  ContinuousLinearMap.pi fun i => (RCLike.map ℂ K).comp (ContinuousLinearMap.proj i)

omit [Fintype I] in
public theorem retr_embed (x : I → K) : retr (embed x) = x := by
  ext i; change RCLike.map ℂ K ⟨_, _⟩ = _
  simp

variable {f g : V 3 → I → K} {y : FSeq 3 I}

omit [Fintype I] in
public theorem analyzeField_eq :
    analyzeField f = vanalyze (embed ∘ f) := rfl

omit [Fintype I] in
public theorem synthField_eq :
    synthField (K := K) y = retr ∘ vsynth y := rfl

omit [Fintype I] in
public theorem cp (h : FieldCP f) : FieldCP (embed ∘ f) :=
  ⟨embed.continuous.comp h.1, fun x k => congrArg embed (h.2 x k)⟩

public theorem inject_field (hf : FieldCP f) (hg : FieldCP g)
    (h : analyzeField f = analyzeField g) : f = g := by
  have e := eq_of_vanalyze (cp hf).2 (cp hf).1 (cp hg).2 (cp hg).1 h
  ext x : 1
  rw [← retr_embed (f x), ← retr_embed (g x), show embed (f x) = embed (g x) from congrFun e x]

variable (I K) in
@[expose] public def forwardCost : ℝ := Fintype.card I * (2 * ‖embed (I := I) (K := K)‖)
variable (I K) in
private def backCost : ℝ := ‖retr (I := I) (K := K)‖

public theorem field_bd (h : TorBall (sob s) f r) :
    Ball (vsob s) (analyzeField f) (forwardCost I K * r) := by
  rw [analyzeField_eq, forwardCost, mul_assoc, mul_assoc]
  exact (h.clm embed).vanalyze_sob

private theorem field_back (h : FieldCP f) (ha : Ball (vsob s) (analyzeField f) r) :
    TorBall (sob s) f (backCost I K * r) := by
  rw [analyzeField_eq] at ha
  have hc := cp h
  simpa [Function.comp, retr_embed, backCost] using
    (ha.torBall_vsob hc.2 hc.1).clm (retr (K := K))

public theorem synth_vsob (hy : Summable y) (h : Ball (vsob s) y r) :
    TorBall (sob s) (vsynth y) r :=
  Ball.torBall_vsob (by rwa [vanalyze_vsynth' hy]) (tper_vsynth _) (continuous_vsynth hy)

private theorem synth_back (hy : Summable y) (h : Ball (vsob s) y r) :
    TorBall (sob s) (synthField (K := K) y) (backCost I K * r) := by
  rw [synthField_eq]; exact (synth_vsob hy h).clm (retr (K := K))

private theorem props : ∃ C, PhaseProps I K C := by
  let A := forwardCost I K
  let C := max (max 1 (A+A)) (backCost I K)
  have fp : 0 < C := (one_pos.trans_le (le_max_left ..)).trans_le (le_max_left ..)
  have fa : A+A ≤ C := (le_max_right ..).trans (le_max_left ..)
  have fb : backCost I K ≤ C := le_max_right ..
  refine ⟨C, fp, ?_, ?_, ?_⟩
  · intro s r x hx
    exact ((field_bd hx.1).joinWave (field_bd hx.2)).mono (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right fa hx.1.nonneg)
  · intro s r x hc hx
    have h := mul_le_mul_of_nonneg_right fb hx.nonneg
    exact ⟨(field_back hc.1 (by simpa [analyzePhase_apply] using hx.wave_bpr_false)).mono h,
      (field_back hc.2 (by simpa [analyzePhase_apply] using hx.wave_bpr_true)).mono h⟩
  · intro s r y hf hy
    obtain ⟨hu, hv⟩ := fits_wave_iff.mp hf
    have h := mul_le_mul_of_nonneg_right fb hy.nonneg
    rw [synthPhase_apply]
    exact ⟨(synth_back (hu.summable_vsob (by norm_num)) hy.wave_bpr_false).mono h,
      (synth_back (hv.summable_vsob (by norm_num)) hy.wave_bpr_true).mono h⟩

public theorem synth_analyze_field (h : TorBall (sob s) f r) (hs : ((3:ℕ):ℝ) / 2 < s) :
    synthField (K := K) (analyzeField f) = f := by
  have hc := cp ⟨h.continuous, h.per⟩
  have hb := field_bd h
  rw [analyzeField_eq] at hb
  rw [synthField_eq, analyzeField_eq,
    vsynth_vanalyze hc.2 hc.1 (Fits.summable_vsob ⟨_, hb⟩ hs)]
  exact funext fun _ => retr_embed _

omit [Fintype I] in
public theorem flip_field (f : V 3 → I → ℝ) : vflipConj (analyzeField f) = analyzeField f := by
  rw [analyzeField_eq, vflipConj_vanalyze]
  congr 1
  funext x i
  exact Complex.conj_ofReal _

omit [Fintype I] in
private theorem proj_real (hy : Summable y) :
    analyzeField (synthField (K := ℝ) y) = (2:ℂ)⁻¹ • (y + vflipConj y) := by
  have e : embed ∘ (fun x i => (vsynth y x i).re) =
      (2:ℂ)⁻¹ • (vsynth y + star (vsynth y)) := by
    funext x i
    change ((vsynth y x i).re : ℂ) = (2:ℂ)⁻¹ * (_ + _)
    rw [Complex.re_eq_add_conj]
    exact div_eq_inv_mul ..
  rw [analyzeField_eq, synthField_R, e, map_smul, map_add, ← vflipConj_vanalyze,
    vanalyze_vsynth' hy]

omit [Fintype I] in
public theorem bpr_extend (st : Stencil n) (O : Set (V n)) (y : FSeq n (Bool × I)) (b) :
    bpr b (st.extend O y) = st.extend O (bpr b y) := rfl

variable [ParaAPI] {shop : Ha.Shop}

public theorem cut_synth_field (hy : Summable y) :
    shop.cut (synthField (K := K) y) = synthField (shop.st.extend shop.out y) := by
  have e : shop.st.extendPhys shop.out (vsynth y) =
      vsynth (shop.st.extend shop.out (vanalyze (vsynth y))) :=
    shop.st.extendPhys_vproject shop.out (.id ℝ (I → ℂ)) (vsynth y)
  rw [vanalyze_vsynth' hy] at e
  rw [synthField_eq, Ha.Shop.cut, ← Stencil.extendPhys_natural, e, synthField_eq]

public theorem analyze_cut_field (hi : shop.st.Inward shop.out) (h : TorBall (sob s) f r)
    (hs : ((3:ℕ):ℝ) / 2 < s) :
    analyzeField (shop.cut f) = shop.st.extend shop.out (analyzeField f) := by
  obtain ⟨_, _, he⟩ := shop.st.bd_extend s
  have hb := (he _ _ hi.torOpen.1).ap (field_bd h)
  rw [analyzeField_eq, Ha.Shop.cut, Stencil.extendPhys_vproject, ← analyzeField_eq]
  exact vanalyze_vsynth' (Fits.summable_vsob ⟨_, hb⟩ hs)

omit [Fintype I] in
public theorem vanish_field {O : Set (V 3)} (h : FieldCP f) (ho : TorOpen O) :
    Vanish O (analyzeField f) ↔ EqOn f 0 O := by
  rw [analyzeField_eq, vanish_vanalyze_iff ho (cp h).2 (cp h).1]
  constructor
  · intro e x hx
    rw [← retr_embed (f x)]
    exact (congrArg retr (e hx)).trans (map_zero _)
  · intro e x hx
    exact (congrArg embed (e hx)).trans (map_zero _)

omit [Fintype I] [ParaAPI] in
public theorem vanish_wave_iff (O : Set (V n)) (y : FSeq n (Bool × I)) :
    Vanish O y ↔ Vanish O (bpr false y) ∧ Vanish O (bpr true y) := by
  constructor
  · exact fun h => ⟨h.bpr _, h.bpr _⟩
  · rintro ⟨hu, hv⟩
    rw [← joinWave_bpr y]
    exact (hu.binj false).add (hv.binj true)

end PhysProof
open PhysProof

public theorem makePhaseAPI [ParaAPI] : PhaseAPI where
  props _ _ := PhysProof.props
  inject := by
    intro I K _ _ x y hx hy e
    rw [analyzePhase_apply, analyzePhase_apply] at e
    refine Prod.ext (inject_field hx.1 hy.1 ?_) (inject_field hx.2 hy.2 ?_)
    · simpa using congrArg (bpr false) e
    · simpa using congrArg (bpr true) e
  synth_analyze hx := by
    obtain ⟨_, hu, hv⟩ := hx
    rw [synthPhase_apply, analyzePhase_apply, bpr_false_joinWave, bpr_true_joinWave,
      synth_analyze_field hu (by norm_num), synth_analyze_field hv (by norm_num)]
  analyze_synth hy := by
    obtain ⟨hu, hv⟩ := fits_wave_iff.mp hy
    simp only [synthPhase_apply, analyzePhase_apply, synthField_C, analyzeField_C,
      vanalyze_vsynth' (hu.summable_vsob (by norm_num)),
      vanalyze_vsynth' (hv.summable_vsob (by norm_num)), joinWave_bpr]
  analyze_real _ := by rw [analyzePhase_apply, vflipConj_joinWave, flip_field, flip_field]
  analyze_synth_R hy := by
    obtain ⟨hu, hv⟩ := fits_wave_iff.mp hy
    simp only [synthPhase_apply, analyzePhase_apply, proj_real (hu.summable_vsob (by norm_num)),
      proj_real (hv.summable_vsob (by norm_num)), joinWave_smul, joinWave_add, vflipConj_bpr,
      joinWave_bpr]
  cut_synth _ hy := by
    obtain ⟨hu, hv⟩ := fits_wave_iff.mp hy
    rw [synthPhase_apply, synthPhase_apply, bpr_extend, bpr_extend]
    exact Prod.ext (cut_synth_field (hu.summable_vsob (by norm_num)))
      (cut_synth_field (hv.summable_vsob (by norm_num)))
  analyze_cut hi hx := by
    obtain ⟨_, hu, hv⟩ := hx
    rw [analyzePhase_apply, analyzePhase_apply]
    apply wave_ext
    · rw [bpr_extend, bpr_false_joinWave, bpr_false_joinWave]
      exact analyze_cut_field hi hu (by norm_num)
    · rw [bpr_extend, bpr_true_joinWave, bpr_true_joinWave]
      exact analyze_cut_field hi hv (by norm_num)
  vanish hx ho := by
    rw [vanish_wave_iff, analyzePhase_apply, bpr_false_joinWave, bpr_true_joinWave,
      vanish_field hx.1 ho, vanish_field hx.2 ho]
    simp only [EqOn, Pi.zero_apply, forall_and]
  mem_cd huu hvv hu hv := by
    obtain ⟨a, ha⟩ := tor_mem_sob huu hu le_rfl
    obtain ⟨b, hb⟩ := tor_mem_sob hvv hv (sub_le_self _ zero_le_one)
    exact ⟨max a b, TorBall.mono ha (le_max_left ..), TorBall.mono hb (le_max_right ..)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Micro.makePhaseAPI

/-! ## Synthesis on spacetime slabs

For high spatial regularity, Fourier paths with weak time derivatives here
give classical fields. We first lower the spatial level and lift paths into
a Banach space with a smooth synthesis-evaluation map. There the time
extension is by extending the top derivative continuously, then taking
primitives.
-/

namespace PhysProof

namespace Slab

open scoped Topology ContDiff

private def B := ↥(lp (fun _ : Λ 3 => ℂ) ⊤)

local instance : NormedAddCommGroup B := inferInstanceAs (NormedAddCommGroup ↥(lp _ _))
local instance : NormedSpace ℝ B := inferInstanceAs (NormedSpace ℝ ↥(lp _ _))
local instance : CompleteSpace B := inferInstanceAs (CompleteSpace ↥(lp _ _))

private def proj (p : Λ 3) : B →L[ℝ] ℂ := lp.evalCLM ℝ _ ⊤ p

private def coef (p : Λ 3) : B →L[ℝ] ℂ := (sob 10 p)⁻¹ • proj p

private def modulate (p : Λ 3) : ℂ →L[ℝ] (B →L[ℝ] ℂ) :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip (coef p)

private def series (x : V 3) : B →L[ℝ] ℂ := ∑' p, modulate p (osc p x)

private theorem coef_norm (p : Λ 3) : ‖coef p‖ ≤ (sob 10 p)⁻¹ := by
  have hp : ‖proj p‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z p
  rw [coef, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ((sob 10).pos p).le)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ((sob 10).pos p).le) hp

private theorem norm_modulate (p : Λ 3) (z : ℂ) :
    ‖modulate p z‖ ≤ ‖z‖ * (sob 10 p)⁻¹ := by
  change ‖z • coef p‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (coef_norm p) (norm_nonneg _)

private theorem series_smooth : ContDiff ℝ 2 series := by
  have h (p : Λ 3) : ContDiff ℝ (↑(2:ℕ)) (fun x => modulate p (osc p x)) :=
    (modulate p).contDiff.comp (contDiff_osc _)
  have hs : Summable (sob (2-10) : Λ 3 → ℝ) := summable_sob (by norm_num)
  refine contDiff_tsum (N := (2:ℕ)) h
    (fun _ _ => hs.mul_left (max 1 (Fintype.card (Fin 3) : ℝ) ^ 2)) (fun k p x hk => ?_)
  refine (iteratedFDeriv_le_jnorm (Nat.cast_le.mp hk)).trans ?_
  apply jnorm_le_of_pds (h p).contDiffAt
  intro l hl
  rw [pds_clm_comp (modulate p) (contDiff_osc p).contDiffAt, pds_osc]
  apply (norm_modulate ..).trans
  rw [norm_mul, norm_osc, mul_one, sob_sub, Wt.div_apply, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    ((norm_diffWord_le ..).trans (sob_mono (by exact_mod_cast hl) p))
    (inv_nonneg.mpr ((sob 10).pos p).le)

private def Covers (c : B) (u : Arr (Λ 3)) : Prop := ∀ p, coef p c = u p

variable {c d : B} {u v : Arr (Λ 3)}

private theorem Covers.synth (h : Covers c u) (hu : Summable u) (x) : series x c = Micro.synth u x := by
  have hs : Summable (fun p => modulate p (osc p x)) := by
    refine (summable_sob (n := 3) (s := -10) (by norm_num)).of_norm_bounded fun p => ?_
    simpa [sob_neg] using norm_modulate p (osc p x)
  have he (p : Λ 3) : modulate p (osc p x) c = osc p x * u p := by rw [← h]; rfl
  rw [synth_eq hu]
  simp_rw [← he]
  exact (ContinuousLinearMap.apply ℝ ℂ c).map_tsum hs

private theorem covers_iff : Covers c u ↔ ∀ p, proj p c = sob 10 p • u p :=
  forall_congr' fun p => inv_smul_eq_iff₀ ((sob 10).pos p).ne'

private theorem exists_covers (h : Fits (sob 10) u) : ∃ c : B, Covers c u := by
  obtain ⟨r, hr⟩ := h
  have h : Memℓp (fun p => sob 10 p • u p) ⊤ := by
    apply memℓp_infty
    refine ⟨r, ?_⟩
    rintro _ ⟨p, rfl⟩
    simpa [norm_smul, abs_of_pos ((sob 10).pos p)] using hr.coord p
  exact ⟨⟨_, h⟩, covers_iff.mpr fun _ => rfl⟩

private theorem Covers.near (hc : Covers c u) (hd : Covers d v)
    (h : Ball (sob 10) (u-v) r) : dist c d ≤ r := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le h.nonneg fun p => ?_
  change ‖proj p c - proj p d‖ ≤ _
  rw [covers_iff.mp hc, covers_iff.mp hd, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ((sob 10).pos p).le]
  exact h.coord p

private theorem continuous_cover (hab : a ≤ b) {x : Traj (Λ 3)}
    (hx : ∀ t ∈ Icc a b, Fits (sob 10) (x t))
    (hc : ∀ t ∈ Icc a b, WTendsto (sob 10) x (𝓝[Icc a b] t) (x t)) :
    ∃ q, ContDiff ℝ 0 q ∧ ∀ t ∈ Icc a b, Covers (q t) (x t) := by
  choose! q hq using fun t ht => exists_covers (hx t ht)
  have h : ContinuousOn q (Icc a b) := by
    intro t ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hc t ht _ (half_pos hε)] with u hu hx
    exact ((hq _ hu).near (hq _ ht) hx).trans_lt (half_lt_self hε)
  refine ⟨IccExtend hab ((Icc a b).domRestrict q),
    contDiff_zero.mpr (h.domRestrict.comp continuous_projIcc), ?_⟩
  intro t ht
  rw [IccExtend_of_mem _ _ ht]
  exact hq _ ht

variable {q q' : ℝ → B}

private theorem primitive {k : ℕ} (h : ContDiff ℝ k q') (a : ℝ) (c : B) :
    ∃ q : ℝ → B, ContDiff ℝ (k+1) q ∧ q a = c ∧ ∀ t, HasDerivAt q (q' t) t := by
  let q t := c + ∫ x in a..t, q' x
  have d (t) : HasDerivAt q (q' t) t :=
    (h.continuous.integral_hasStrictDerivAt a t).hasDerivAt.const_add c
  refine ⟨q, contDiff_succ_iff_deriv.mpr
    ⟨fun t => (d t).differentiableAt, by simp, ?_⟩, by simp [q], d⟩
  rwa [show deriv q = q' from funext fun t => (d t).deriv]

private theorem observe (L : B →L[ℝ] ℂ) (dq : ∀ t, HasDerivAt q (q' t) t) {f : ℝ → ℂ}
    (init : L (q a) = f a)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (L (q' t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, L (q t) = f t := by
  have d (t) := (L.hasFDerivAt.comp_hasDerivAt t (dq t)).hasDerivWithinAt (s := Icc a b)
  refine eq_of_derivWithin_eq (fun t _ => (d t).differentiableWithinAt)
    (fun t ht => (df t ht).differentiableWithinAt) ?_ init
  intro t ht
  have h := uniqueDiffOn_Icc (ht.1.trans_lt ht.2) _ (Ico_subset_Icc_self ht)
  exact ((d t).derivWithin h).trans ((df t (Ico_subset_Icc_self ht)).derivWithin h).symm

private theorem series_curve {k : ℕ} (hk : k ≤ 2) (h : ContDiff ℝ k q) :
    ContDiff ℝ k (Ground.uncurry (fun t x => series x (q t))) :=
  ((series_smooth.of_le (by exact_mod_cast hk)).comp
    (contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ)).clm_apply
    (h.comp (contDiff_apply ℝ ℝ _))

variable {x y z : Traj (Λ 3)}

private theorem step {k : ℕ} (hx : Fits (sob 10) (x a))
    (hq' : ContDiff ℝ k q') (hc : ∀ t ∈ Icc a b, Covers (q' t) (y t))
    (h : PathDerivOn (Icc a b) x y) :
    ∃ q, ContDiff ℝ (k+1) q ∧ (∀ t ∈ Icc a b, Covers (q t) (x t)) ∧
      ∀ t, HasDerivAt q (q' t) t := by
  obtain ⟨c, ha⟩ := exists_covers hx
  obtain ⟨q, hq, hi, dq⟩ := primitive hq' a c
  refine ⟨q, hq, fun t ht p => ?_, dq⟩
  refine observe (coef p) dq (f := fun t => x t p) (a := a) ?_ ?_ t ht
  · rw [hi, ha p]
  · intro t ht
    rw [hc t ht p]; exact h p t ht

private theorem path (hab : a ≤ b) (hx : FitsOn (Icc a b) (sob 11) x)
    (hy : FitsOn (Icc a b) (sob 11) y) (hz : FitsOn (Icc a b) (sob 11) z)
    (dx : PathDerivOn (Icc a b) x y) (dy : PathDerivOn (Icc a b) y z)
    (hc : ContinuousOn z (Icc a b)) :
    ∃ u : Ground ℂ, ContDiff ℝ 2 u.uncurry ∧
      ∀ t ∈ Icc a b, u t = synth (x t) ∧ ∀ r, HasDerivAt (u · r) (synth (y t) r) t := by
  have fit {x} (hx : FitsOn (Icc a b) (sob (n := 3) 11) x) t (ht : t ∈ Icc a b) :
      Fits (sob 10) (x t) :=
    ⟨_, (hx.choose_spec t ht).wmono (sob_mono (by norm_num))⟩
  obtain ⟨_, h0, c0⟩ := continuous_cover hab (fit hz) fun t ht =>
    (compactWt_sob (by norm_num)).tendsto (hc t ht) (eventually_nhdsWithin_of_forall hz.choose_spec)
  have ha := left_mem_Icc.mpr hab
  obtain ⟨q', h1, c1, _⟩ := step (k := 0) (fit hy a ha) h0 c0 dy
  obtain ⟨q, h2, c2, d⟩ := step (k := 1) (fit hx a ha) h1 c1 dx
  refine ⟨_, series_curve le_rfl h2, fun t ht => ⟨funext ((c2 t ht).synth ?_), ?_⟩⟩
  · exact (fit hx t ht).summable_sob (by norm_num)
  · intro r
    rw [← (c1 t ht).synth ((fit hy t ht).summable_sob (by norm_num))]
    exact (series r).hasFDerivAt.comp_hasDerivAt t (d t)

public theorem synth_path (K : Type) [RCLike K] (hab : a ≤ b)
    {x y z : ℝ → FSeq 3 I} (hx : FitsOn (Icc a b) (vsob 11) x)
    (hy : FitsOn (Icc a b) (vsob 11) y) (hz : FitsOn (Icc a b) (vsob 11) z)
    (dx : PathDerivOn (Icc a b) x y) (dy : PathDerivOn (Icc a b) y z)
    (hc : ContinuousOn z (Icc a b)) :
    ∃ u : Ground (I → K), u.Class 2 (Icc a b) ∧
      ∀ t ∈ Icc a b, u t = synthField (x t) ∧ u.dt t = synthField (y t) := by
  have proj {x : ℝ → FSeq 3 I} (h : FitsOn (Icc a b) (vsob 11) x) i :
      FitsOn (Icc a b) (sob 11) (fun t => pr i (x t)) :=
    ⟨_, fun t ht => (h.choose_spec t ht).pr i⟩
  choose u hu hv using fun i => path hab (proj hx i) (proj hy i) (proj hz i)
    (fun p => dx (p, i)) (fun p => dy (p, i))
    (continuousOn_pi.mpr fun p => continuousOn_pi.mp hc (p, i))
  refine ⟨fun t x => retr fun i => u i t x, fun _ _ _ =>
    ((retr (I := I) (K := K)).contDiff.comp (contDiff_pi.mpr hu)).contDiffAt, ?_⟩
  intro t ht
  rw [synthField_eq, synthField_eq]
  refine ⟨funext fun x => congrArg retr (funext fun i => congrFun (hv i t ht).1 x),
    funext fun x => ((retr (I := I) (K := K)).hasFDerivAt.comp_hasDerivAt t ?_).deriv⟩
  exact hasDerivAt_pi.mpr fun i => (hv i t ht).2 x

private abbrev coeffs (f : V 3 → ℝ) := rayAnalyze (.id ℝ ℝ) f

variable {f : V 3 → ℝ}

private theorem covers_real (h : TorBall (sob 10) f M) : Fits (sob 10) (coeffs f) :=
  ⟨_, h.analyze_real⟩

private theorem Covers.eval_real (hc : Covers c (coeffs f)) (h : TorBall (sob 10) f M) (x) :
    series x c = f x := by
  rw [hc.synth ((covers_real h).summable_sob (by norm_num))]
  exact congrFun (h.synth_ray (fits_one_sob (by norm_num)) (.id ℝ ℝ)) x

variable {g g' : Ground ℝ}

private theorem c1_real (hab : a ≤ b) (ha : TorBall (sob 10) (g a) M)
    (ht : ∀ t ∈ Icc a b, TorBall (sob 11) (g' t) M)
    (hc : ContinuousOn g' (Icc a b))
    (d : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (g · x) (g' t x) (Icc a b) t) :
    ∃ u : Ground ℝ, ContDiff ℝ 1 u.uncurry ∧ EqOn u g (Icc a b) := by
  have h t ht' : TorBall (sob 10) (g' t) M := (ht t ht').wmono (sob_mono (by norm_num))
  have e t (ht' : t ∈ Icc a b) :
      WTendsto (sob 10) (fun s => coeffs (g' s)) (𝓝[Icc a b] t) (coeffs (g' t)) := by
    have w := tor_tendsto_sob (by norm_num) (show (10:ℝ) < 11 by norm_num)
      (hc t ht') (eventually_nhdsWithin_of_forall ht)
    intro ε hε
    filter_upwards [w ε hε] with s hs
    unfold coeffs
    rw [← map_sub]
    exact TorBall.analyze_real hs
  obtain ⟨q', hq', cq'⟩ := continuous_cover hab (fun t ht => covers_real (h t ht)) e
  obtain ⟨c, cc⟩ := exists_covers (covers_real ha)
  obtain ⟨q, hq, hi, dq⟩ := primitive (k := 0) hq' a c
  refine ⟨fun t x => (series x (q t)).re, Complex.reCLM.contDiff.comp
    (series_curve (by decide : 1 ≤ 2) hq), fun t ht => funext fun x => ?_⟩
  have eq : series x (q t) = g t x := by
    refine observe (series x) dq (f := fun t => (g t x : ℂ)) (a := a) ?_ ?_ t ht
    · rw [hi, cc.eval_real ha]
    · intro t ht
      rw [(cq' t ht).eval_real (h t ht)]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (d x t ht)
  exact congrArg Complex.re eq

/-- Principal coefficients admit a joint C¹ representative, including
at slab endpoints. -/
public theorem principal_curve (hab : a ≤ b)
    {w : ℝ → WC 3 I} (hw : WC.WaveReg (Icc a b) r M w) :
    ∃ g : Ground (Mat 4 4), ContDiff ℝ 1 g.uncurry ∧ EqOn g (fun t => (w t).a) (Icc a b) := by
  obtain ⟨v, hv⟩ := hw.principalReg
  have aux (i j : Fin 4) :
      ∃ g : Ground ℝ, ContDiff ℝ 1 g.uncurry ∧ EqOn g (fun t x => (w t).a x i j) (Icc a b) := by
    let L : WCVal 3 I →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.comp (ContinuousLinearMap.fst ..)
    refine c1_real (g := fun t x => L ((w t).principal x))
      (g' := fun t x => L (v t x)) (M := ‖L‖ * M) hab
      (((hv.tor _ (left_mem_Icc.mpr hab)).clm L).wmono (sob_mono (by norm_num)))
      (fun t ht => ((hv.tor' t ht).clm L).wmono (sob_mono (by norm_num)))
      (continuousOn_pi.mpr fun x => L.continuous.comp_continuousOn (hv.cont' x))
      (fun x t ht => L.hasFDerivAt.comp_hasDerivWithinAt t (hv.deriv x t ht))
  choose u h e using aux
  refine ⟨fun t x => Matrix.of fun i j => u i j t x, ?_, fun t ht =>
    funext fun x => Matrix.ext fun i j => congrFun (e i j ht) x⟩
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr (h i)

end Slab

@[expose] public section
variable {x : Arr (WaveIdx 3 I)} {y f : Traj (WaveIdx 3 I)}

structure HighPath (T : Set ℝ) (y : Traj (WaveIdx 3 I)) : Prop where
  mem : (wpg T (waveWt 20)).mem y
  dt : ∃ z, PathDerivOn T y z ∧ (wpg T (waveWt (20-1))).mem z ∧
    ∀ t ∈ T, bpr false (z t) = bpr true (y t)

theorem HighPath.synth (K : Type) [RCLike K] (hab : a ≤ b) (h : HighPath (Icc a b) y) :
    ∃ u : Ground (I → K), u.Class 2 (Icc a b) ∧
      (Wave 20 (Icc a b)).mem u ∧
      ∀ t ∈ Icc a b, u.pair t = synthPhase K (y t) := by
  obtain ⟨z, d, hz, eq⟩ := h.dt
  obtain ⟨u, hu, he⟩ := Slab.synth_path K hab
    ((wpg_fitsOn ((bd_wave_bpr_false _).maps.wpg_mem h.mem)).wmono
      (vsob_mono (by norm_num)))
    ((wpg_fitsOn ((bd_wave_bpr_true _).maps.wpg_mem h.mem)).wmono
      (vsob_mono (by norm_num)))
    ((wpg_fitsOn ((bd_wave_bpr_true _).maps.wpg_mem hz)).wmono
      (vsob_mono (by norm_num)))
    (fun i t ht => by rw [← eq t ht]; exact d (i.1, false, i.2) t ht)
    (fun i => d (i.1, true, i.2))
    ((bd_wave_bpr_true _).maps.cont hz)
  have e t (ht : t ∈ Icc a b) : u.pair t = synthPhase K (y t) :=
    Prod.ext (he t ht).1 (he t ht).2
  obtain ⟨r, hr⟩ := wpg_fitsOn h.mem
  have r0 := (hr a (left_mem_Icc.mpr hab)).nonneg
  obtain ⟨C, hc⟩ := props (I := I) (K := K)
  refine ⟨u, hu, ⟨C*r, mul_nonneg hc.pos.le r0, hu.of_le (by decide), ?_⟩, e⟩
  intro t ht
  rw [e t ht]
  exact hc.synth ⟨_, hr t ht⟩ (hr t ht)

theorem allows20 {w : ℝ → WC 3 I} {T} (hw : WC.WaveReg T r M w)
    {c : WaveChoice 3} : c.Allows r 20 :=
  fun _ => ⟨by linarith [hw.threshold], by linarith [hw.threshold]⟩

theorem generator_disp {w : ℝ → WC 3 I} {c : WaveChoice 3} {d : Damp} {k t : ℝ} :
    bpr false (generator c d k w t x) = bpr true x := by
  simp [generator, Damp.gen, WaveChoice.bpr_false_gen]

theorem HighPath.of_sol [WaveGenAPI]
    {w : ℝ → WC 3 I} (hw : WC.WaveReg (Icc a b) r M w)
    {c : WaveChoice 3} {d : Damp} (hd : DampOK d) {k : ℝ} (hk : 0 ≤ k)
    (h : TrajSol (waveQ 20) a b (wave c d k w) x f y)
    (hf : (wpg (Icc a b) (waveWt 20)).mem f) (he : ∀ t ∈ Icc a b, bpr false (f t) = 0) :
    HighPath (Icc a b) y := by
  refine ⟨h.mem, _, h.deriv, ?_, ?_⟩
  · exact (wpg_valid ..).add_mem (hw.wave_mem hd hk (allows20 hw) h.mem)
      (wpg_mem_mono hf (waveWt_mono (by norm_num)))
  · intro t ht
    rw [Pi.add_apply, map_add, he t ht, add_zero]
    exact generator_disp

variable [ParaAPI]

omit [Fintype I] in
theorem wave_extend (st : Stencil 3) (s : ℝ) :
    ∃ C, 0 < C ∧ ∀ O, IsOpen O → Bd (waveWt s) (waveWt s) (st.extend (I := Bool × I) O) C := by
  obtain ⟨C, hc, H⟩ := st.bd_extend s
  obtain ⟨D, hd, G⟩ := st.bd_extend (s-1)
  refine ⟨C+D, add_pos hc hd, fun O ho => ⟨(add_pos hc hd).le, ?_⟩⟩
  intro x r hx
  rw [← joinWave_bpr (st.extend O x), bpr_extend, bpr_extend, add_mul]
  exact ((H I _ ho).ap hx.wave_bpr_false).joinWave ((G I _ ho).ap hx.wave_bpr_true)

omit [Fintype I] in
theorem maps_extend (st : Stencil 3) (s : ℝ) {O} (ho : IsOpen O) :
    Maps (waveWt s) (waveWt s) (st.extend (I := Bool × I) O) := by
  obtain ⟨_, _, h⟩ := wave_extend (I := I) st s
  exact (h _ ho).maps

omit [Fintype I] in
theorem HighPath.extend (h : HighPath (Icc a b) y) (st : Stencil 3) {O} (ho : IsOpen O) :
    HighPath (Icc a b) (fun t => st.extend O (y t)) := by
  obtain ⟨z, d, hz, eq⟩ := h.dt
  refine ⟨(maps_extend st _ ho).wpg_mem h.mem, fun t => st.extend O (z t),
    (maps_extend st _ ho).path d (convex_Icc ..) (wpg_fitsOn hz),
    (maps_extend st _ ho).wpg_mem hz, ?_⟩
  intro t ht
  rw [bpr_extend, bpr_extend, eq t ht]

end
end PhysProof

/-! ## Another transfer of cheap level 1 estimates -/

open GenProof Branching.Micro.WC SmoothBranching.Micro.WC

variable (hn : n ≤ 4) [ParaAPI]
include hn

private theorem huge_bd (S : Stencil n) :
    ∃ K, 0 < K ∧ ∀ {c : ParaCfg n}, c.stencil = S → c.coarse →
      ∀ {w : WC n I} {M}, TorBall (sob 100) w M →
      Bd (waveWt 1) (waveWt 1) (w.trueGen - w.paraGen c c) (K * c.scale⁻¹ * M) := by
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have hg : ParaGain n 100 (1-1-1) (1-1) 1 := by constructor <;> linarith
  obtain ⟨C, hC, he⟩ := S.bd_sub_pmul hg I I
  refine ⟨cost n * C, mul_pos cost_pos hC, ?_⟩
  intro c hs hc w M hw
  specialize @he c hs hc; rw [Real.rpow_neg_one] at he
  rw [trueGen, paraGen, gen_sub_mul, mul_assoc, mul_assoc, ← mul_assoc C]
  exact of_mul (torBall_noPot hw) (by norm_num) (Or.inl le_rfl) (fun _ ha => he ha)
    ((he (torPot hw)).wmono (vsob_mono (by norm_num)) le_rfl)

public theorem para_low_huge [WaveGenAPI]
    {B : Budget} {c : Hy (ParaCfg n)} (hc : Ev (c.coarse = true))
    {S : Stencil n} (hst : Ev (c.stencil = S)) (hs : c.scale⁻¹ ≺₀[B] 1)
    {a b : Hy ℝ} (hlen : b-a ≲[B] 1)
    {r : ℝ} {M : Hy ℝ} {w : Hy (ℝ → WC n I)}
    (hw : Ev (WC.WaveReg (Icc a b) r M w)) (hm : M ≲[B] 1)
    (h : UWPOn B (waveQ 1) (Icc a b) (instant (fun t => (w t).trueGen))) :
    UWPOn B (waveQ 1) (Icc a b) (instant (fun t => (w t).paraGen c c)) := by
  let P : Hy (ℝ → Op (WaveIdx n I) (WaveIdx n I)) :=
    fun t => (w t).paraGen c c - (w t).trueGen
  refine (h.perturb (G := P) ?_ ?_ ?_).congr (.of_forall ?_)
  · intro a b hab hsub
    refine Budget.Bound.trans (.of_le (hab.mono sub_nonneg.mpr) ?_) hlen
    exact filter_all _ => sub_le_sub ((¡hsub) (right_mem_Icc.mpr ¡hab)).2
      ((¡hsub) (left_mem_Icc.mpr ¡hab)).1
  · filter_upwards [hw] with _ hw
    intro u v hs y hy
    have hw' := hw.restrict hs
    exact (hw'.gen_path_cont (c := .para c c) hn WaveChoice.para_allows hy).sub
      (hw'.gen_path_cont (c := .actual) hn
        (WaveChoice.allows (by linarith only [hw.threshold]) (by linarith only [hw.threshold])) hy)
  · obtain ⟨K, _, hh⟩ := huge_bd (I := I) hn S
    intro t ht
    refine ⟨K * c.scale⁻¹ * M, ?_, by ugrow [hs, hm]⟩
    filter_upwards [hw, ht, hst, hc] with _ hw ht hst hc
    have hh := (hh hst hc ((hw.tor t ht).wmono (sob_mono (by linarith only [hw.threshold])))).neg
    rw [neg_sub] at hh
    exact hh
  · intro
    rw [← map_add]
    apply congrArg instant
    funext t
    exact add_sub_cancel _ _

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro
