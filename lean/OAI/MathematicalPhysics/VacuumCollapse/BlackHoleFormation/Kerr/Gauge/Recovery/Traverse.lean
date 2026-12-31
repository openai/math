module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.ThreadJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeProbes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBase
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.CapUnit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Test

/-!
# Slice estimates for recovery on the Kerr tube

Main lemmas:

* `Trip.pass`: transport estimate for systems on short trips (duration
  up to 32) in a radial band. Small initial and source costs through order
  imply small final cost through order.
* `Trip.pass_form`: one-form version.
* `YRep.l2`: through-order spatial slice cost in terms of spatial jet L².
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Recovery

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

/-!
## Threadlines on radial bands

Basic finite-time transport estimate on a band containing the repeller.
The band and the tube are both preserved under backward flow. Initial costs
can be taken in a narrower band; crucially, after one period the required
initial data lie entirely within the gauge core.

We use an explicit change of variables along the threads. Its Jacobian cost
is bounded by a fixed constant thanks to the fixed period length.
-/

section Ride

open MeasureTheory _root_.Set Thread
open scoped _root_.ContDiff

/-!
### Energy on a family of lines

An elementary fixed-length estimate for transport, after straightening the
lines. Final energy is controlled by initial energy plus a source energy at
some intermediate time.
-/

section
open scoped InnerProductSpace

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma energy {C : ℝ} (hC : 0 ≤ C) :
    ∃ e : E → ℝ, ∃ A L M : ℝ,
      ContDiff ℝ 1 e ∧ 0 ≤ A ∧ 0 ≤ L ∧ 0 ≤ M ∧ (∀ v, 0 ≤ e v) ∧
      (∀ v, ‖v‖^2 ≤ L * e v) ∧ (∀ v, e v ≤ M * ‖v‖^2) ∧
      ∀ (f : ℝ → E) t g, DifferentiableAt ℝ f t → ‖deriv f t‖ ≤ C * ‖f t‖ + g →
        deriv (e ∘ f) t ≤ A * e (f t) + g^2 := by
  let u : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    .ofFinrankEq finrank_euclideanSpace_fin.symm
  let l := ‖u.symm.toContinuousLinearMap‖
  let m := ‖u.toContinuousLinearMap‖
  have hl : 0 ≤ l := norm_nonneg _
  have hm : 0 ≤ m := norm_nonneg _
  have lower (v) : ‖v‖ ≤ l * ‖u v‖ := by
    simpa using u.symm.toContinuousLinearMap.le_opNorm (u v)
  have upper (v) : ‖u v‖ ≤ m * ‖v‖ := u.toContinuousLinearMap.le_opNorm v
  refine ⟨_, 2*m*C*l+m^2, l^2, m^2, u.contDiff.norm_sq ℝ,
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hm) hC) hl) (sq_nonneg _),
    sq_nonneg _, sq_nonneg _, fun _ => sq_nonneg _, ?_, ?_, ?_⟩
  · intro v; rw [← mul_pow]; gcongr; exact lower v
  · intro v; rw [← mul_pow]; gcongr; exact upper v
  intro f t g hd hg
  have hh := (u.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).norm_sq.deriv
  refine hh.trans_le ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two).trans ?_)
  change 2 * (‖u (f t)‖ * ‖u (deriv f t)‖) ≤ _
  apply le_trans (b := 2 * (‖u (f t)‖ * (m * (C * (l * ‖u (f t)‖) + g))))
  · gcongr
    exact (upper _).trans (mul_le_mul_of_nonneg_left (hg.trans (by gcongr; exact lower _)) hm)
  linarith only [sq_nonneg (m * ‖u (f t)‖ - g)]

lemma evolve {a b A : ℝ} (h : a ≤ b) (hA : 0 ≤ A) {H G : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ G t)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ H t)
    (he : ∀ t ∈ Icc a b, deriv H t ≤ A * H t + G t) :
    ∃ t ∈ Icc a b, H b ≤ Real.exp (A*(b-a)) * (H a + G t * (b-a)) := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨_, right_mem_Icc.mpr le_rfl, by simp⟩
  let w t := Real.exp (A*(b-t))
  let F t := w t * H t
  have hf (t) (ht : t ∈ Icc a b) :
      HasDerivAt F (w t * (deriv H t - A * H t)) t := by
    convert! ((((hasDerivAt_id' t).const_sub b).const_mul A).exp.mul (hd t ht).hasDerivAt) using 1
    unfold w
    ring
  obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope F h
    (fun _ ht => (hf _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hf _ (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  replace ht := Ioo_subset_Icc_self ht
  refine ⟨_, ht, ?_⟩
  rw [mul_add, ← mul_assoc, ← sub_le_iff_le_add']
  rw [← div_le_iff₀ (sub_pos.mpr h), ← show F b = H b by simp [F, w]]
  change (F b - F a) / _ ≤ _
  rw [← hder, (hf _ ht).deriv]
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (he _ ht))
    (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (by gcongr; exact ht.1) (hg _))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]

theorem line_estimate {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a b : ℝ}, a ≤ b → b-a ≤ 32 →
      ∀ {s : Set Y}, IsCompact s → ∀ {f : ℝ → Y → E} {g : ℝ → Y → ℝ},
      (∀ t ∈ Icc a b, ∀ y ∈ s, ContDiffAt ℝ 1 (fun p : ℝ × Y => f p.1 p.2) (t, y)) →
      (∀ t ∈ Icc a b, ContinuousOn (g t) s) →
      (∀ t ∈ Icc a b, ∀ y ∈ s, ‖deriv (fun u => f u y) t‖ ≤ C * ‖f t y‖ + g t y) →
      ∃ t ∈ Icc a b, ∫ y in s, ‖f b y‖^2 ∂μ ≤
        B * ((∫ y in s, ‖f a y‖^2 ∂μ) + ∫ y in s, g t y ^ 2 ∂μ) := by
  obtain ⟨e, A, L, M, ec, An, Ln, Mn, en, lower, upper, ed⟩ := energy E hC
  refine ⟨L * (Real.exp (A*32) * max M 32), by positivity, ?_⟩
  intro a b h hab s hs f g fc gc fd
  let F t := ∫ y in s, ‖f t y‖^2 ∂μ
  let G t := ∫ y in s, g t y ^ 2 ∂μ
  let H t := ∫ y in s, e (f t y) ∂μ
  have Fn (t) : 0 ≤ F t := integral_nonneg (fun _ => sq_nonneg _)
  have Gn (t) : 0 ≤ G t := integral_nonneg (fun _ => sq_nonneg _)
  have Hn (t) : 0 ≤ H t := integral_nonneg (fun _ => en _)
  have fc' {t} (ht : t ∈ Icc a b) : ContinuousOn (f t) s := fun y hy =>
    ((fc t ht y hy).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hi {t} (ht : t ∈ Icc a b) : IntegrableOn (fun y => e (f t y)) s μ :=
    (ec.continuous.comp_continuousOn (fc' ht)).integrableOn_compact (μ := μ) hs
  have fi {t} (ht : t ∈ Icc a b) :=
    ((fc' ht).norm.pow 2).integrableOn_compact (μ := μ) hs
  have hd (t) (ht : t ∈ Icc a b) :
      HasDerivAt H (∫ y in s, deriv (fun u => e (f u y)) t ∂μ) t :=
    hasDerivAt_setIntegral_compact hs (fun y hy => ec.contDiffAt.comp _ (fc t ht y hy))
  have he (t) (ht : t ∈ Icc a b) : deriv H t ≤ A * H t + G t := by
    rw [(hd t ht).deriv]
    by_cases i : IntegrableOn (fun y => deriv (fun u => e (f u y)) t) s μ
    · unfold H G
      have gi : IntegrableOn (fun y => g t y ^ 2) s μ := ((gc t ht).pow 2).integrableOn_compact (μ := μ) hs
      have ai := Integrable.const_mul (hi ht) A
      rw [← integral_const_mul, ← integral_add ai gi]
      exact setIntegral_mono_on i (ai.add gi) hs.measurableSet fun y hy =>
        ed _ _ _ (((fc t ht y hy).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero) (fd t ht y hy)
    · rw [integral_undef i]; exact add_nonneg (mul_nonneg An (Hn _)) (Gn _)
  obtain ⟨t, ht, hg⟩ := evolve h An Gn (fun t ht => (hd t ht).differentiableAt) he
  refine ⟨t, ht, ?_⟩
  have ha := left_mem_Icc.mpr h
  have hb := right_mem_Icc.mpr h
  have low : F b ≤ L * H b := by
    unfold H; rw [← integral_const_mul]
    exact integral_mono (fi hb) (Integrable.const_mul (hi hb) L) fun _ => lower _
  have up : H a ≤ max M 32 * F a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Fn a))
    unfold F; rw [← integral_const_mul]
    exact integral_mono (hi ha) (Integrable.const_mul (fi ha) M) fun _ => upper _
  rw [mul_assoc, mul_assoc (Real.exp _), mul_add (max _ _)]
  refine low.trans (mul_le_mul_of_nonneg_left (hg.trans ?_) Ln)
  refine mul_le_mul (by gcongr) (add_le_add up ((mul_comm ..).trans_le
    (mul_le_mul_of_nonneg_right (hab.trans (le_max_right _ _)) (Gn _)))) ?_ (Real.exp_pos _).le
  exact add_nonneg (Hn _) (mul_nonneg (Gn _) (sub_nonneg.mpr h))

end

/-! ### Bands and thread transport -/

@[expose] public section

structure Band where
  l : ℝ
  r : ℝ
  pos : 0 < l
  lo : l ≤ 1/4
  hi : 1/4 ≤ r
  top : r ≤ 1

namespace Band

variable (S : Band)

def radii : Set ℝ := Icc S.l S.r

def gate : Set (V 4) := x ⁻¹' S.radii

lemma measurableSet : MeasurableSet S.gate :=
  continuous_x.measurable measurableSet_Icc

def core : Band :=
  ⟨1/4 - 1/1000, 1/4 + 1/1000, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma reaches_self {a b : ℝ} (h : a ≤ b) : MapsTo (shift (a-b)) S.radii S.radii :=
  fun _ hx => shift_mem_Icc S.lo S.hi hx (sub_nonpos.mpr h)

lemma reaches_core {a b : ℝ} (h : b-a = 32) : MapsTo (shift (a-b)) S.radii core.radii := by
  intro ρ hρ
  have hc := shift_close (ρ := ρ)
    ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (S.pos.le.trans hρ.1),
      hρ.2.trans (S.top.trans (by norm_num))⟩ (s := a-b) (by linarith only [h])
  exact (abs_sub_le_iff.mp hc.le).symm.imp sub_le_comm.mp sub_le_iff_le_add'.mp

end Band
end

variable {S R : Band} {u : Tube} {a b t : ℝ}

def path (b t : ℝ) (y : V 3) : V 4 :=
  flow (t-b) (tx b y)

def region (u : Tube) (S : Band) (t : ℝ) : Set (V 3) :=
  tx t ⁻¹' S.gate ∩ u.shell t

lemma compact : IsCompact (region u S t) :=
  u.isCompact_shell.inter_left
    (isClosed_Icc.preimage (continuous_x.comp (continuous_const.tx continuous_id)))

lemma integral_region (f : V 4 → ℝ) :
    ∫ y in region u S t, f (tx t y) = ∫ z in S.gate, f z ∂u.slice t := by
  rw [Tube.slice, Measure.restrict_map (Tube.me_tx _).measurable S.measurableSet,
    Measure.restrict_restrict ((Tube.me_tx _).measurable S.measurableSet),
    (Tube.me_tx _).integral_map]
  rfl

@[simp] lemma path_same (y : V 3) : path b b y = tx b y := by simp [path]

lemma qr {y : V 3} (hy : y ∈ region u S b) : x (tx b y) < 2 :=
  hy.1.2.trans_lt (S.top.trans_lt (by norm_num))

lemma path_mem (h : u.Good b) (ht : t ≤ b)
    (hr : MapsTo (shift (t-b)) S.radii R.radii) {y} (hy : y ∈ region u S b) :
    path b t y ∈ R.gate ∩ u.face t := by
  have hx : x (path b t y) = shift (t-b) (x (tx b y)) :=
    x_flow_of_nonpos (qr hy) (sub_nonpos.mpr ht)
  have hm := shift_mem_Icc (h.outer.trans (by norm_num)) (le_trans (by norm_num) h.inner.1)
    (u.tx_face.mpr hy.2).2 (sub_nonpos.mpr ht)
  refine ⟨?_, by simp [path], ?_⟩
  · exact show x (path b t y) ∈ R.radii from hx.symm ▸ hr hy.1
  rw [hx]
  exact ⟨(h.b_mono ht).trans hm.1, hm.2⟩

lemma cd_path {y} (hy : y ∈ region u S b) (t : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (path b)) (t, y) :=
  contDiffAt_flow (contDiffAt_fst.sub contDiffAt_const)
    (contDiffAt_const.tx contDiffAt_snd) (qr hy)

lemma path_der {y} (hy : y ∈ region u S b) (ht : t ≤ b) :
    HasDerivAt (fun s => path b s y) (X (path b t y)) t := by
  have hd := hasDerivAt_flow (qr hy) (shift_lt (qr hy) (sub_nonpos.mpr ht))
  simpa using! hd.scomp t ((hasDerivAt_id' t).sub_const b)

def push (τ : ℝ) (y : V 3) := sp (flow τ (tx 0 y))

def shell : Set (V 3) := rad ⁻¹' Icc 1 2

lemma cd_push {τ : ℝ} {y} (hy : y ∈ shell) :
    ContDiffAt ℝ 1 (Function.uncurry push) (τ, y) := by
  have hx : x (tx 0 y) < 2 := by
    rw [x_tx]
    exact sub_lt_self _ (zero_lt_one.trans_le hy.1)
  have h : ContDiffAt ℝ 1 (fun p => flow p.1 (tx 0 p.2)) (τ, y) :=
    contDiffAt_flow contDiffAt_fst (contDiffAt_const.tx contDiffAt_snd) hx
  exact h.sp

lemma det_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (0:ℝ) 32, ∀ y ∈ shell,
      |(fderiv ℝ (push τ) y).det| ≤ C := by
  have hs : IsCompact shell := (isCompact_rad_le _).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)
  have hc : ContinuousOn (fun p : ℝ × V 3 => (fderiv ℝ (push p.1) p.2).det)
      (Icc 0 32 ×ˢ shell) := by
    intro p hp
    have hd := ContDiffAt.fderiv (f := fun p : ℝ × V 3 => push p.1) (m := 0) (n := 1)
      (x₀ := p)
      ((cd_push hp.2).comp (f := fun z => (z.1.1, z.2)) (p, p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)
    exact ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      hd.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun τ hτ y hy =>
    (hC (τ, y) ⟨hτ, hy⟩).trans (le_max_left _ _)⟩

lemma change_vars :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Tube} {S R : Band} {b t : ℝ},
      u.Good b → b-t ∈ Icc 0 32 → MapsTo (shift (t-b)) S.radii R.radii →
      ∀ f : V 4 → ℝ, ContinuousOn f (u.face t) →
        (∫ y in region u S b, f (path b t y) ^ 2) ≤
          C * ∫ z in R.gate, f z ^ 2 ∂u.slice t := by
  obtain ⟨C, hC, det⟩ := det_bound
  refine ⟨C, hC, ?_⟩
  intro u S R b t h ht hr f fc
  let s := region u S b
  let P := sp ∘ path b t
  let v := P '' s
  let Q := push (b-t)
  have hm {y} (hy : y ∈ s) := path_mem h (sub_nonneg.mp ht.1) hr hy
  have pc : ContinuousOn P s := fun y hy =>
    (((cd_path hy t).sp.continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have mv : IsCompact v := compact.image_of_continuousOn pc
  have left : LeftInvOn Q P s := by
    intro y hy
    have n := Thread.flow_neg_flow (qr hy)
      (shift_lt (qr hy) (sub_nonpos.mpr (sub_nonneg.mp ht.1)))
    rw [neg_sub] at n
    exact (sp_flow_stationary (z' := path b t y) (sp_tx ..) _).trans
      ((congrArg sp n).trans (sp_tx ..))
  have right : LeftInvOn P Q v := by
    rintro _ ⟨y, hy, rfl⟩
    rw [left hy]
  have im : Q '' v = s := by
    rw [show v = P '' s from rfl, ← image_comp]
    exact (image_congr left).trans (image_id s)
  have split {y} (hy : y ∈ s) : tx t (P y) = path b t y := by
    exact ((congrArg (fun t => tx t (P y)) (hm hy).2.1.symm).trans (tx_sp _))
  have sub : v ⊆ region u R t := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨show tx t (P y) ∈ R.gate from (split hy).symm ▸ (hm hy).1,
      u.tx_face.mp ((split hy).symm ▸ (hm hy).2)⟩
  have vs : v ⊆ shell := by
    intro y hy
    have hq : x (tx t y) ∈ R.radii := (sub hy).1
    rw [x_tx] at hq
    constructor
    · linarith only [hq.2, R.top]
    · linarith only [hq.1, R.pos]
  have qd (y) (hy : y ∈ v) : HasFDerivWithinAt Q (fderiv ℝ Q y) v y :=
    (((cd_push (vs hy)).comp (f := fun y => (b-t, y)) y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have jac := integral_image_eq_integral_abs_det_fderiv_smul volume mv.measurableSet qd
    right.injOn (fun y => f (path b t y) ^ 2)
  rw [im] at jac
  rw [jac, ← integral_region, ← integral_const_mul]
  have fi : IntegrableOn (fun y => C * f (tx t y) ^ 2) (region u R t) :=
    (continuousOn_const.mul ((fc.comp
      (continuous_const.tx continuous_id).continuousOn
      (fun _ h => u.tx_face.mpr h.2)).pow 2)).integrableOn_compact compact
  refine le_trans ?_ (setIntegral_mono_set (s := v) fi (.of_forall fun _ => mul_nonneg hC (sq_nonneg _))
    (.of_forall fun _ h => sub h))
  apply integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fi.mono_set sub)
  filter_upwards [ae_restrict_mem mv.measurableSet] with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [left hz, split hz]
  exact mul_le_mul_of_nonneg_right (det _ ht _ (vs ⟨_, hz, rfl⟩)) (sq_nonneg _)

theorem ride (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : Tube} {S R : Band} {a b : ℝ},
      u.Good b → a ≤ b → b-a ≤ 32 → MapsTo (shift (a-b)) S.radii R.radii →
      ∀ {f : V 4 → E} {g : V 4 → ℝ},
      (∀ t ∈ Icc a b, ∀ z ∈ u.face t, ContDiffAt ℝ 1 f z) →
      (∀ t ∈ Icc a b, ContinuousOn g (u.face t)) →
      (∀ t ∈ Icc a b, ∀ z ∈ u.face t, z ∈ S.gate →
        ‖fderiv ℝ f z (X z)‖ ≤ C * ‖f z‖ + g z) →
      ∃ t ∈ Icc a b,
        ∫ z in S.gate, ‖f z‖^2 ∂u.slice b ≤
          B * ((∫ z in R.gate, ‖f z‖^2 ∂u.slice a) + ∫ z in S.gate, g z ^2 ∂u.slice t) := by
  obtain ⟨D, hD, jac⟩ := change_vars
  obtain ⟨B, hB, line⟩ := line_estimate E (volume : Measure (V 3)) hC
  refine ⟨B*D, mul_nonneg hB hD, ?_⟩
  intro u S R a b h hab dur hr f g fc gc fd
  have mem {t} (ht : t ∈ Icc a b) {y} (hy : y ∈ region u S b) :=
    path_mem h ht.2 (S.reaches_self ht.2) hy
  have en := line hab dur (compact (u := u) (S := S) (t := b))
    (f := fun t y => f (path b t y)) (g := fun t y => g (path b t y))
    (fun t ht y hy => (fc t ht _ (mem ht hy).2).comp (t, y) (cd_path hy t))
    (fun t ht => (gc t ht).comp
      (fun y hy => ((cd_path hy t).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
      (fun _ hy => (mem ht hy).2))
    (fun t ht y hy => by
      have hd := ((fc t ht _ (mem ht hy).2).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (path_der hy ht.2)
      exact (congrArg norm hd.deriv).trans_le (fd t ht _ (mem ht hy).2 (mem ht hy).1))
  obtain ⟨t, ht, en⟩ := en
  refine ⟨t, ht, ?_⟩
  simp_rw [path_same] at en
  rw [← integral_region, mul_assoc, mul_add D]
  exact en.trans (mul_le_mul_of_nonneg_left (add_le_add
    (jac h ⟨sub_nonneg.mpr hab, dur⟩ hr (fun z => ‖f z‖)
      (fun _ hz => (fc _ (left_mem_Icc.mpr hab) _ hz).continuousAt.norm.continuousWithinAt))
    (jac h ⟨sub_nonneg.mpr ht.2, (sub_le_sub_left ht.1 b).trans dur⟩
      (S.reaches_self ht.2) g (gc t ht))) hB)

end Ride

/-!
## Through-order transport on radial bands

Reduce to order zero (`traverse_zero`) by prolonging the equation to
a larger system on the unknown and its gradient; the initial spatial
cost for this system uses the equation itself for the time derivative.

Also reuse the prolongation for one-form transport.
-/

section Traverse

open Thread _root_.Set _root_.Filter MeasureTheory SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

public structure Trip (d : Drum) where
  a : d.Time
  b : d.Time
  band : Band
  start : Band
  le : a ≤ b
  dur : Ev (b.val - a.val ≤ 32)
  sub : start.radii ⊆ band.radii
  reaches : Ev (MapsTo (shift (a.val-b.val)) band.radii start.radii)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transport equation with matrix coefficient. -/
@[expose] public def rhs (K : Jet d.zone (E →L[ℝ] E)) (f : Jet d.zone E) : Jet d.zone E :=
  Jet.D d.thread f - K.ap f

def size (S : Band) (t : d.Time) (f : Jet d.zone E) : Hy ℝ :=
  (t.slice.restrict S.gate).norm2 f

lemma size_iff (S : Band) (t : d.Time) (f : Jet d.zone E) (r : Hy ℝ) :
    size S t f ≺₀ r ↔ ∀ᶠ p in t.slice.probes, Ev (p.x.val ∈ S.gate) → ‖f p.x‖ ≺₀ r * p.A :=
  ((t.slice.restrict S.gate).norm2_iff f).trans
    (t.slice.probes_restrict_iff (.of_forall S.measurableSet))

lemma size_nonneg (S : Band) (t : d.Time) (f : Jet d.zone E) [UIdx] :
    0 ≤ (size S t f : ℝ) := Test.norm2_nonneg ..

lemma size_sq (S : Band) (t : d.Time) (f : Jet d.zone E) [UIdx] :
    size S t f ^ 2 = ∫ z in S.gate, ‖f.rep z‖^2 ∂d.tube.slice t.val := by
  rw [size, Test.norm2_sq]
  exact integral_congr_ae ((t.slice.restrict S.gate).lives.mono fun z hz => by dsimp; rw [f.eqOn hz])

variable (w : Trip d) {r : Hy ℝ}

lemma deriv_bound (K : Jet d.zone (E →L[ℝ] E)) (f : Jet d.zone E) {C : ℝ} [UIdx]
    (x : d.zone.Loc) (h : ‖K x‖ ≤ C) :
    ‖fderiv ℝ f.rep x.val (X x.val)‖ ≤ C * ‖f.rep x.val‖ + ‖(rhs K f).rep x.val‖ := by
  rw [f.rep_val, Jet.rep_val]
  change ‖_‖ ≤ _ + ‖fderiv ℝ f.rep x.val (X x.val) - K x (f x)‖
  rw [add_comm]
  exact (norm_le_norm_sub_add ..).trans (add_le_add le_rfl
    (((K x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))

variable [FiniteDimensional ℝ E]

lemma traverse_zero (K : Jet d.zone (E →L[ℝ] E)) (f : Jet d.zone E)
    (hK : ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val ∈ w.band.gate) → ‖K z‖ ≲ 1)
    (ha : size w.start w.a f ≺₀ r)
    (hg : ∀ t ∈ Icc w.a w.b, size w.band t (rhs K f) ≺₀ r) :
    size w.band w.b f ≺₀ r := by
  let g := rhs K f
  obtain ⟨C, hC, hK⟩ := uniformizeBound (fun z => (d.zone.loc z).val ∈ w.band.gate)
    (fun z => ‖K (d.zone.loc z)‖) (fun _ => 1) (fun _ => hK _)
  obtain ⟨B, hB, h⟩ := ride E hC.le
  have hr : Ev (∃ t ∈ Icc w.a.val w.b.val,
      size w.band w.b f ^ 2 ≤ B * (size w.start w.a f ^ 2 +
        ∫ z in w.band.gate, ‖g.rep z‖^2 ∂d.tube.slice t)) := by
    filter_upwards [hK, Drum.Time.le_iff.mp w.le, w.dur, w.reaches] with i hK le dur reaches
    rw [size_sq, size_sq]
    have sub {t} (ht : t ∈ Icc w.a.val w.b.val) : d.tube.face t ⊆ d.zone.set :=
      d.tube.face_subset ⟨w.a.mem.1.trans ht.1, ht.2.trans w.b.mem.2⟩
    refine h w.b.good le dur reaches
      (fun _ ht z hz => (f.cd ⟨z, sub ht hz⟩).of_le (by simp))
      (fun _ ht z hz => (g.cd ⟨z, sub ht hz⟩).continuousAt.norm.continuousWithinAt) ?_
    intro t ht z hz hm
    let x : d.zone.Loc := ⟨z, sub ht hz⟩
    apply deriv_bound K f x
    simpa using (hK x.val (by simpa using hm))
  obtain ⟨s, hs⟩ := ev_exists.mp hr
  let t := d.clip s
  have he : Ev (t.val = s) := hs.mono fun h =>
    d.clip_eq _ ⟨w.a.mem.1.trans h.1.1, h.1.2.trans w.b.mem.2⟩
  have ht : t ∈ Icc w.a w.b :=
    ⟨Drum.Time.le_iff.mpr ((he.and hs).mono fun h => h.2.1.1.trans_eq h.1.symm),
      Drum.Time.le_iff.mpr ((he.and hs).mono fun h => h.1.trans_le h.2.1.2)⟩
  refine Bound.trans_little (Bound.of_at √B ?_) (ha.add (hg t ht))
  filter_upwards [he, hs] with i he hs
  have hsq := hs.2
  rw [← he, ← size_sq] at hsq
  rw [← abs_of_nonneg (Real.sqrt_nonneg B), ← abs_mul, ← sq_le_sq, mul_pow, Real.sq_sqrt hB]
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [add_sq]
  exact add_le_add (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg zero_le_two (size_nonneg ..)) (size_nonneg ..))) le_rfl

/-! ### Prolongation -/

open Jet

public lemma cap_thread (z : ∀ [UIdx], d.zone.Loc) (m : ℕ) :
    PCap z m false d.thread 1 := by
  apply (base_pCap z m).local_post (g := X) (d.near_baseLim z)
  · exact ((continuous_x.continuousAt.eventually_lt continuousAt_const
      ((d.x_baseLim_le z).trans_lt (by norm_num : (0.66:ℝ) < 2)))).mono fun _ => contDiffAt_X
  · exact .of_forall (.of_forall fun y => X_stationary (sp_tx _ _).symm)

abbrev Grad (F : Type) := Fin 4 → F
abbrev End (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] F

def partials (f : Jet d.zone E) : Jet d.zone (Grad E) := Jet.pi (fun i => P i f)
def prolong (f : Jet d.zone E) : Jet d.zone (E × Grad E) := f.pair (partials f)

def block (k : (End E × Grad (End E)) × Grad (V 4)) (v : E × Grad E) :
    E × Grad E :=
  (k.1.1 v.1, fun i => k.1.2 i v.1 + k.1.1 (v.2 i) - ∑ j, k.2 i j • v.2 j)

omit [FiniteDimensional ℝ E] in
lemma block_bi : IsBilinearMap ℝ (block (E := E)) := by
  constructor <;> intros <;> unfold block <;> refine Prod.ext ?_ (funext fun i => ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, add_smul, smul_add, smul_sub,
      Finset.sum_add_distrib, smul_assoc, Finset.smul_sum, map_add, map_smul]
  · rw [add_add_add_comm, add_sub_add_comm]
  · rw [add_add_add_comm, add_sub_add_comm]
  · exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => smul_comm ..)

def blm {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F → G} (h : IsBilinearMap ℝ f) :
    E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp h.toLinearMap)

def blockMap :
    (End E × Grad (End E)) × Grad (V 4) →L[ℝ] End (E × Grad E) :=
  blm block_bi

def lift (K : Jet d.zone (End E)) : Jet d.zone (End (E × Grad E)) :=
  Jet.map blockMap ((prolong K).pair (partials d.thread))

lemma lift_fst (K : Jet d.zone (End E)) (f : Jet d.zone (E × Grad E)) :
    (rhs (lift K) f).fst = rhs K f.fst := by
  rw [rhs, rhs, D_fst]; rfl

lemma lift_snd (K : Jet d.zone (End E)) (f : Jet d.zone (E × Grad E)) (i : Fin 4) :
    (rhs (lift K) f).snd.get i =
      D d.thread (f.snd.get i) - ((P i K).ap f.fst + K.ap (f.snd.get i) -
        ∑ j, (P i d.thread).get j • f.snd.get j) := by
  rw [rhs, D_get, D_snd]
  apply Jet.ext; intro _ x
  rw [run_sub, run_sub, run_sum]
  rfl

lemma prolong_rhs (K : Jet d.zone (End E)) (f : Jet d.zone E) :
    rhs (lift K) (prolong f) = prolong (rhs K f) := by
  have hs (i : Fin 4) : (rhs (lift K) (prolong f)).snd.get i =
      P i (rhs K f) := by
    rw [lift_snd, rhs]
    change D _ (P i f) - ((P i K).ap f + K.ap (P i f) - ∑ j, _ • P j f) = _
    rw [← D_eq_sum_P]
    unfold P
    rw [D_sub, D_ap, sub_sub_eq_add_sub]
    congr 1
    rw [eq_comm, ← sub_eq_iff_eq_add', D_comm, D_const, sub_zero]
  apply Jet.ext; intro _ x
  exact Prod.ext (congrArg (fun u => Jet.run u x) (lift_fst K (prolong f)))
    (funext fun i => congrArg (fun u => Jet.run u x) (hs i))

/-- Spatial cap. -/
public abbrev YCap (z : ∀ [UIdx], d.zone.Loc) (m : ℕ) (b : Bool)
    (f : Jet d.zone E) (r : Hy ℝ) :=
  Cap (fun i : Fin 3 => cart d.zone i.succ) z m b f r

variable {z : ∀ [UIdx], d.zone.Loc} {m : ℕ} {K : Jet d.zone (End E)} {f : Jet d.zone E}

section
omit [FiniteDimensional ℝ E]

public lemma spatial {b} (h : PCap z m b f r) : YCap z m b f r :=
  h.toCap (fun _ => .const (Bound.const _))

lemma prolong_iff {b} :
    PCap z m b (prolong f) r ↔ PCap z (m+1) b f r :=
  ⟨fun h => .step h.fst.val (fun i => h.snd.get i),
    fun h => (h.mono (Nat.le_succ _)).pair (.pi h.P)⟩

lemma prolong_spatial (hk : PCap z m false K 1) (hf : YCap z (m+1) true f r)
    (hg : PCap z m true (rhs K f) r) : YCap z m true (prolong f) r := by
  have hf' := hf.mono (Nat.le_succ m)
  refine hf'.pair (.pi (Fin.cases ?_ (fun i => hf.D i)))
  have hd : YCap z m true (D d.thread f) r := by
    unfold rhs at hg
    simpa using (spatial hg).add ((spatial hk).ap_unit hf')
  rw [D_eq_sum_P, Fin.sum_univ_succ, show d.thread.get 0 = 1 from rfl, one_smul] at hd
  rw [← add_sub_cancel_right (P 0 f) _]
  exact hd.sub (.sum fun i _ => ((spatial (cap_thread z m)).get i.succ).smul_unit (hf.D i))

end

lemma lift_cap (hk : PCap z (m+1) false K 1) : PCap z m false (lift K) 1 :=
  ((prolong_iff.mpr hk).pair (.pi (cap_thread z (m+1)).P)).map _

@[expose] public def Bounded (S : Band) (m : ℕ) (f : Jet d.zone E) : Prop :=
  ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val ∈ S.gate) → PCap z m false f 1

/-- Slice cost, through-order spatial. -/
@[expose] public def Start (t : d.Time) (S : Band) (m : ℕ) (r : Hy ℝ) (f : Jet d.zone E) : Prop :=
  ∀ᶠ p in t.slice.probes, Ev (p.x.val ∈ S.gate) → YCap p.x m true f (r * p.A)

/-- Slice cost, through-order all derivatives. -/
@[expose] public def Ended (t : d.Time) (S : Band) (m : ℕ) (r : Hy ℝ) (f : Jet d.zone E) : Prop :=
  ∀ᶠ p in t.slice.probes, Ev (p.x.val ∈ S.gate) → PCap p.x m true f (r * p.A)

/-- Transport all derivatives from spatial initial data and a source. -/
public lemma Trip.pass {K : Jet d.zone (E →L[ℝ] E)}
    (hk : Bounded w.band m K) (ha : Start w.a w.start m r f)
    (hg : ∀ t ∈ Icc w.a w.b, Ended t w.band m r (rhs K f)) :
    Ended w.b w.band m r f := by
  unfold Start Ended at *
  induction m generalizing E with
  | zero =>
    have h := (size_iff ..).mp (traverse_zero w K f
      (fun z hz => (hk z hz).val)
      ((size_iff ..).mpr (ha.mono fun _ h hmem => (h hmem).val))
      (fun t ht => (size_iff ..).mpr ((hg t ht).mono fun _ h hmem => (h hmem).val)))
    exact h.mono fun _ h hmem => cap_zero_iff.mpr (h hmem)
  | succ m ih =>
    have main := ih (f := prolong f) (K := lift K) (fun z hz => lift_cap (hk z hz))
    rw [prolong_rhs] at main
    refine (main ?_ ?_).mono fun _ h hmem => prolong_iff.mp (h hmem)
    · filter_upwards [ha, hg w.a (left_mem_Icc.mpr w.le)] with p ha hg hmem
      have hm : Ev (p.x.val ∈ w.band.gate) := hmem.mono fun hm => w.sub hm
      exact prolong_spatial ((hk p.x hm).mono (Nat.le_succ _)) (ha hmem)
        ((hg hm).mono (Nat.le_succ _))
    · exact fun t ht => (hg t ht).mono fun _ h hmem => prolong_iff.mpr (h hmem)

/-- One-form transport: ordinary RHS + deformation term. -/
@[expose] public def rhsForm (K : Jet d.zone (E →L[ℝ] E)) (w : Jet d.zone (Fin 4 → E)) :
    Jet d.zone (Fin 4 → E) :=
  Jet.pi fun i => rhs K (w.get i) + ∑ j, (P i d.thread).get j • w.get j

lemma lift_form (w : Jet d.zone (Grad E)) :
    rhs (lift K) ((0 : Jet d.zone E).pair w) = (0 : Jet d.zone E).pair (rhsForm K w) := by
  let g := rhs (lift K) ((0 : Jet d.zone E).pair w)
  have ap (F : Jet d.zone (End E)) : F.ap 0 = 0 := Jet.ext fun x => map_zero (F x)
  have h₁ : g.fst = 0 := by
    unfold g
    rw [lift_fst, rhs]
    change D _ 0 - K.ap 0 = 0
    rw [D_zero, ap, sub_zero]
  have h₂ (i) : g.snd.get i = (rhsForm K w).get i := by
    unfold g
    rw [lift_snd]
    change D _ (w.get i) - ((P i K).ap 0 + K.ap (w.get i) - ∑ j, _ • w.get j) =
      rhs K (w.get i) + ∑ j, (P i d.thread).get j • w.get j
    rw [ap, zero_add, ← sub_add, rhs]
  apply Jet.ext; intro _ x
  exact Prod.ext (congrArg (fun u => Jet.run u x) h₁)
    (funext fun i => congrArg (fun u => Jet.run u x) (h₂ i))

/-- Transport for a one-form; convenience version reusing prolongation. -/
public lemma Trip.pass_form {K : Jet d.zone (E →L[ℝ] E)} {γ : Jet d.zone (Fin 4 → E)}
    (hk : Bounded w.band (m+1) K) (ha : Start w.a w.start m r γ)
    (hg : ∀ t ∈ Icc w.a w.b, Ended t w.band m r (rhsForm K γ)) :
    Ended w.b w.band m r γ := by
  unfold Start Ended at *
  have main := w.pass (m := m) (f := (0 : Jet d.zone E).pair γ)
    (r := r) (K := lift K) (fun z hz => lift_cap (hk z hz))
    (ha.mono fun _ h hm => Cap.zero.pair (h hm))
  rw [lift_form] at main
  unfold Ended at main
  exact (main fun t ht => (hg t ht).mono fun _ h hm => Cap.zero.pair (h hm)).mono
    fun _ h hm => (h hm).snd

end Traverse

/-!
## Slice restriction of jets and spatial regularity

A smooth representative of a jet **restricted to a time slice** has
unambiguous derivatives even at the radial boundaries. Spatial costs
are thus equivalent to bounds on its jet norm.
-/

section YRep

open _root_.Set _root_.Filter SmoothBranching.Ultra Jet
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public structure YRep (t : d.Time) (f : Jet d.zone E) (g : Hy (V 3 → E)) : Prop where
  cd [i : UIdx] (z : d.zone.Loc) (hz : z.val 0 = t.val) :
    ContDiffAt ℝ ∞ g (sp z.val)
  eq [i : UIdx] (z : d.zone.Loc) (hz : z.val 0 = t.val) : g (sp z.val) = f z

lemma dense (t : d.Time) [UIdx] (z : d.zone.Loc) (hz : z.val 0 = t.val) :
    sp z.val ∈ closure (interior (d.tube.shell t.val)) := by
  let F (q : ℝ) := sp (d.tube.cell t.val q (ang z.val))
  have hf : Continuous F :=
    continuous_sp.comp (d.tube.continuous_cell continuous_const continuous_id continuous_const)
  have hm : MapsTo F (Ioo 0 1) (interior (d.tube.shell t.val)) := by
    intro q hq
    let fn (y : V 3) := 2 - rad y
    have hc := isOpen_Ioo.preimage (t := Ioo (d.tube.b t.val) d.tube.a)
      (show Continuous fn from continuous_const.sub continuous_rad)
    apply interior_maximal (fun y hy => d.tube.mem_shell'.mpr (Ioo_subset_Icc_self hy)) hc
    have hl := t.good.lerp_open hq
    change x (polar _ _ _) ∈ Ioo _ _
    rwa [x_polar _ (hl.2.trans t.good.a_lt) (rad_ang (d.good.x_lt z.property))]
  have he : F (d.tube.frac z.val) = sp z.val := by
    unfold F
    rw [← hz, d.good.cell_repr z.property]
  rw [← he]
  exact hm.closure hf (by rw [closure_Ioo zero_ne_one]; exact d.good.frac_mem z.property)

variable {t : d.Time} {f : Jet d.zone E} {g : Hy (V 3 → E)}

public lemma yrep_of_rep {G : Hy (V 4 → E)}
    (h : ∀ [UIdx], Zone.Represents f.run G) : YRep t f (fun y => G (tx t.val y)) where
  cd z hz := ContDiffAt.comp _ (by rw [← hz, tx_sp]; exact h.cd z)
    (contDiffAt_const.tx contDiffAt_id)
  eq z hz := by rw [← hz, tx_sp]; exact h.eq z

lemma pd_unique {g' : Hy (V 3 → E)} (h : YRep t f g) (h' : YRep t f g')
    (j : Fin 3) [UIdx] (z : d.zone.Loc) (hz : z.val 0 = t.val) :
    pd j g (sp z.val) = pd j g' (sp z.val) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (dense t z hz)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[interior (d.tube.shell t.val)] _)
    (((h.cd z hz).pd j (m := ∞) le_rfl).continuousAt.continuousWithinAt)
    (((h'.cd z hz).pd j (m := ∞) le_rfl).continuousAt.continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply Filter.EventuallyEq.pd_eq
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  let x : d.zone.Loc := ⟨tx t.val w, d.tube.tx_dom.mpr ⟨t.mem, hw⟩⟩
  have e : sp x.val = w := sp_tx ..
  rw [← e, h.eq x rfl, h'.eq x rfl]

public lemma YRep.partial (h : YRep t f g) (j : Fin 3) :
    YRep t (P j.succ f) (pd j g) where
  cd z hz := (h.cd z hz).pd j le_rfl
  eq z hz := by
    rw [pd_unique h (yrep_of_rep f.represents) j z hz, pd_tx_right]
    · rw [← hz, tx_sp]; rfl
    · rw [← hz, tx_sp]; exact (f.cd z).differentiableAt (by simp)

public lemma YRep.sub {f' : Jet d.zone E} {g' : Hy (V 3 → E)}
    (h : YRep t f g) (h' : YRep t f' g') :
    YRep t (f - f') (fun y => g y - g' y) where
  cd z hz := (h.cd z hz).sub (h'.cd z hz)
  eq z hz := by rw [h.eq z hz, h'.eq z hz]; rfl

lemma yrep_pds (h : YRep t f g) (l : List (Fin 3)) :
    YRep t (Ds (fun i : Fin 3 => cart d.zone i.succ) l f) (pds l g) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.partial i

variable {z : ∀ [UIdx], d.zone.Loc} {m : ℕ} {b : Bool} {r : Hy ℝ}

public lemma YRep.cap (h : YRep t f g) (hz : Ev (z.val 0 = t.val)) :
    YCap z m b f r ↔ jnorm m g (sp z.val) ≲{b} r := by
  rw [jnorm_iff_pds (hz.mono (fun hz => (h.cd z hz).of_le (WithTop.coe_le_coe.mpr le_top)))]
  exact ⟨fun hf l hl => Rel.norm_evEq (hz.mono ((yrep_pds h l).eq z)) (hf l hl),
    fun hg l hl => Rel.norm_evEq (hz.mono (fun hz => ((yrep_pds h l).eq z hz).symm)) (hg l hl)⟩

/-- Agreement on a slice suffices for spatial caps. -/
public lemma ycap_congr {f' : Jet d.zone E} (hf : YCap z m b f r)
    (hz : Ev (z.val 0 = t.val))
    (he : ∀ [UIdx] (y : d.zone.Loc), y.val 0 = t.val → f y = f' y) :
    YCap z m b f' r :=
  let h : YRep t f (fun y => f.rep (tx t.val y)) := yrep_of_rep f.represents
  let h' : YRep t f' (fun y => f.rep (tx t.val y)) :=
    ⟨h.cd, fun y hy => (h.eq y hy).trans (he y hy)⟩
  (h'.cap hz).mpr ((h.cap hz).mp hf)

/-! ### Spatial L² -/

open MeasureTheory SmoothBranching.Gauge

public lemma slice_clock (t : d.Time) : ∀ᶠ p in t.slice.probes, Ev (p.x.val 0 = t.val) :=
  t.slice_mem.mono fun _ h => h.mono (fun h => h.1)

lemma outer_iff (μ : Test d.zone) (G : Hy (V 4 → ℝ)) :
    G ≺₀g[L2 μ.m] r ↔ ∀ᶠ p in μ.probes, ‖G p.x.val‖ ≺₀ r * p.A := by
  rw [← μ.l2_iff (fun z => G z.val)]
  rw [show Budget.base.Little = Little from funext fun _ => funext fun _ =>
    propext Budget.little_base]
  have he [UIdx] : G =ᵐ[μ.m] fun z => G (d.zone.loc z).val :=
    μ.lives.mono fun z hz => congrArg _ (by unfold Zone.loc; rw [dite_eq_left hz])
  exact ⟨fun h => h.lcongr (.of_forall he), fun h => h.lcongr (.of_forall he.symm)⟩

variable {U : Set (V 3)}

lemma shell_l2 (hu : MeasurableSet U) (hs : ∀ [UIdx], U ⊆ d.tube.shell t.val)
    (G : Hy (V 3 → ℝ)) :
    G ≺₀g[L2 (volume.restrict U)] r ↔ ∀ᶠ p in t.slice.probes,
      Ev (sp p.x.val ∈ U) → ‖G (sp p.x.val)‖ ≺₀ r * p.A := by
  let μ := t.slice.restrict (sp ⁻¹' U)
  have hv := hu.preimage (continuous_sp (n := 3)).measurable
  have h1 [UIdx] : MeasurePreserving (tx t.val) (volume.restrict U) μ.m := by
    have e : tx t.val ⁻¹' (sp ⁻¹' U) = U := Set.ext fun y => by simp
    have h := (d.tube.mp_slice t.val).restrict_preimage hv
    rw [e, Measure.restrict_restrict hu, inter_eq_self_of_subset_left hs] at h
    exact h
  have h2 [UIdx] : MeasurePreserving sp μ.m (volume.restrict U) := by
    refine ⟨continuous_sp.measurable, ?_⟩
    rw [← h1.map_eq, Measure.map_map continuous_sp.measurable h1.measurable,
      show sp ∘ tx t.val = id from funext (sp_tx _), Measure.map_id]
  refine Iff.trans ?_ ((outer_iff μ (fun z => G (sp z))).trans
    (t.slice.probes_restrict_iff (.of_forall hv)))
  exact ⟨fun h => h.lmp (.of_forall h2), fun h => by
    simpa only [sp_tx] using h.lmp (.of_forall h1)⟩

/-- Spatial jet L² on a subset of the slice. -/
public lemma YRep.l2 (h : YRep t f g)
    (hu : MeasurableSet U) (hs : ∀ [UIdx], U ⊆ d.tube.shell t.val) :
    jnorm m g ≺₀g[L2 (volume.restrict U)] r ↔ ∀ᶠ p in t.slice.probes,
      Ev (sp p.x.val ∈ U) → YCap p.x m true f (r * p.A) := by
  rw [shell_l2 (t := t) hu @hs]
  simp only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)]
  apply eventually_congr
  filter_upwards [slice_clock t] with p hp
  exact imp_congr_right fun _ => (h.cap (b := true) hp).symm

end YRep

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Recovery
