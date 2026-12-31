module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZJet
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.StandardScale.FlowBounds

/-!
# Through the accelerations

Reference-point estimate in the A3 stages (Paper II A19). Gradient evolution
for the regular program at **any** NI curve in an ordinary bounded region is
stable after accounting for the fast oscillatory strain.

Conjugate by the oscillatory strain. The remainder then only needs a coarse
bound, but the constant must be uniform over scales given score and
session-price bounds.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ReferenceCore

open Set Analysis.AsymptoticField MovingLoop

/-- The exponent choices include room for the fixed-program matrix
cost (on each of disk, neck). -/
public class Prepared [Scale] [Score] [Session] [p : Params] : Prop where
  steady [Tempo] [Track] [Playback]
    {y : 𝓡 → AsymptoticVector3} {a b : 𝓡}
    (side : uIcc a b ⊆ Iic ChargingGeometry.join ∨ uIcc a b ⊆ Ici ChargingGeometry.join)
    (yn : NearlyInternalOn y (uIcc a b))
    (ynear : ∀ t ∈ uIcc a b, cmag (y t) ≤ 1e12) :
    LinStable (clin (fun t => VJet.ceval (Meridian.zjet (tone t))) y)
      a b (Real.exp (p.B 5))

open Meridian Avg

variable [Scale] {n : ℕ}

/-! ## Splitting off the strain -/

/-- Diagonal coefficients for the axial strain field. -/
def weight (i : Fin 3) : 𝓡 := if i = 2 then 1 else -(1 / 2)

theorem axial (x : AsymptoticVector3) (i) : zgrad 1 x i = weight i * x i := by
  have zonal : (zon 𝓡 1).eval = Prod.snd := by
    ext
    simp [zon, Bin.eval, zonCoeff]
  unfold zgrad weight
  split
  next hi =>
    subst i
    rw [zpot_axial, zonal, fderiv_fun_mul differentiableAt_fst differentiableAt_snd]
    simp [fderiv_fst, fderiv_snd, cyl]
  · rw [zpot_radial, zonal]
    simp [fderiv_snd]
    ring

abbrev Notes (n : ℕ) := Fin (n + 1) → 𝓡

/-- Remove the oscillatory linear part. -/
def calm (p : Program n) (σ : 𝓡) (s : 𝓡) : Notes n :=
  fun i => if i.val = 1 then σ else p.cmd s i

def field (c : Notes n) : AsymptoticVector3 → AsymptoticVector3 := VJet.ceval (zjet c)
def jac (c : Notes n) := fderiv 𝓡 (field c)

variable {p : Program n} {σ N : 𝓡} {M : 𝓡 → PolyB n 𝓡}

section
variable [HarmCol]

theorem regular_comp {X : Type} {X₀ : ℕ → Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model X X₀] {c : X → Notes n} {x : X → AsymptoticVector3} (hc : Regular c) (hx : Regular x) :
    Regular (fun t => field (c t) (x t)) := by
  have h : Regular (fun t => zjet (c t)) := by
    unfold zjet
    fun_prop
  -- Abstract here to keep defeq cheap.
  let pack {F : Col (Analysis.Harmonic.SolidHarmonic.VJet n) →
    AsymptoticVector3 → AsymptoticVector3} (hF : Regular (Function.uncurry F)) :
      Regular (fun t => F (zjet (c t)) (x t)) := hF.after (h.prod hx)
  exact pack (VJet.regular_ceval n)

theorem regular_left (c : Notes n) : Regular (field c) :=
  regular_comp (.const c) .id

variable [HarmTheory]

theorem split_field (hn : 0 < n) (h : Works p N σ M) (s r : 𝓡) (x : AsymptoticVector3) (i) :
    field (r • p.cmd s) x i =
      r * (deriv p.d s / p.d s * (weight i * x i) + field (calm p σ s) x i) := by
  let j : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
  unfold field
  rw [ceval_zjet, ceval_zjet, Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [h.linear_cmd s j rfl, show calm p σ s j = σ by exact ite_eq_left rfl,
      show j.val = 1 by rfl, axial]
    ring
  · intro k _ hk
    rw [show calm p σ s k = p.cmd s k by exact ite_eq_right (fun e => hk (Fin.ext e)), sub_self]
  · simp

theorem split_jac (hn : 0 < n) (h : Works p N σ M) (s r : 𝓡) (x v : AsymptoticVector3) (i) :
    jac (r • p.cmd s) x v i =
      r * (deriv p.d s / p.d s * (weight i * v i) + jac (calm p σ s) x v i) := by
  have tang (c : Notes n) : HasRegularDerivAlongAt x v (fun x => field c x i) (jac c x v i) := by
    have reg : Regular (field c) := regular_left c
    simpa only [dirDerivWithin_univ, jac] using ((reg.regAt Filter.univ_mem).cdat v).apply i
  rw [← (tang _).eqn]
  simp_rw [split_field hn h]
  exact (((((HasRegularDerivAlongAt.id.apply i).const_mul _).const_mul _).add
    (tang _)).const_mul _).eqn

/-! ## A fixed bound for the remainder matrix

Get a fixed Lipschitz bound from real calculus, transport to Col, then bound
the differential. Used for the remainder after removing the fast strain.
-/

open Filter Metric
open scoped Topology ContDiff

def realField (z : (Fin (n + 1) → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  (VJet.evalL (WithLp.toLp 2 z.2) (∑ i, z.1 i • zunit i)).ofLp

omit [Scale] [HarmCol] in
theorem regular : ContDiff ℝ ω (realField (n := n)) := by
  have ed := VJet.contDiff_evalL n
  unfold realField
  fun_prop

section

omit [HarmTheory]

theorem rep {c : Notes n} {x : AsymptoticVector3} {Z} (h : Represents Z (c, x)) :
    Represents (fun i => realField (Z i)) (field c x) :=
  VJet.represents_ceval (j' := fun k => ∑ i, (Z k).1 i • zunit i)
    (x' := fun k => WithLp.toLp 2 (Z k).2)
    (Represents.sum (fun i => (h.fst i).smul (represents_fixed _)) _) h.snd

theorem lip {R K} (h : LipschitzOnWith K (realField (n := n)) (closedBall 0 R))
    {c : Notes n} {x y : AsymptoticVector3}
      (hz : cmag (c, x) < fixed R) (hw : cmag (c, y) < fixed R) :
    cmag (field c x - field c y) ≤ fixed (K : ℝ) * cmag (x - y) := by
  have e : cmag ((c, x) - (c, y)) = cmag (x - y) := by
    rw [cmag_prod, Prod.fst_sub, sub_self, cmag_zero, max_eq_right (cmag_nonneg _)]
    rfl
  rw [← e]
  have f := represents_reprSeq (c, x)
  have g := represents_reprSeq (c, y)
  refine ((rep f).sub (rep g)).cmag.le ((represents_fixed _).mul (f.sub g).cmag) ?_
  filter_upwards [f.cmag.lt (represents_fixed _) hz, g.cmag.lt (represents_fixed _) hw] with i iz iw
  exact h.norm_sub_le (mem_closedBall_zero_iff.mpr iz.le) (mem_closedBall_zero_iff.mpr iw.le)

theorem jac_bound {R K} (h : LipschitzOnWith K (realField (n := n)) (closedBall 0 R))
    {c : Notes n} {x : AsymptoticVector3} (hx : cmag (c, x) < fixed R) (v : AsymptoticVector3) :
    cmag (jac c x v) ≤ fixed (K : ℝ) * cmag v := by
  have diff := (differentiableOn_univ.mp (regular_left c).diff x).hasFDerivAt
  have lim := diff.lim v (c := fun t => t⁻¹) (tendsto_norm_cobounded_atTop.comp
    tendsto_inv₀_nhdsNE_zero)
  have cont : Continuous (cmag (X := AsymptoticVector3)) := continuousOn_univ.mp ni_cmag.continuousOn
  simp only [inv_inv] at lim
  refine le_of_tendsto ((cont.tendsto _).comp lim) ?_
  have near : ∀ᶠ t in 𝓝 (0 : 𝓡), cmag (c, x + t • v) < fixed R := by
    have cgy : Continuous (fun t : 𝓡 => cmag (c, x + t • v)) :=
      (continuousOn_univ.mp ni_cmag.continuousOn).comp (by fun_prop)
    exact cgy.continuousAt.eventually (gt_mem_nhds (by simpa using hx))
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with t ht ht'
  rw [Function.comp_apply, cmag_smul]
  refine (mul_le_mul_of_nonneg_left (lip h ht' hx) (abs_nonneg _)).trans ?_
  rw [add_sub_cancel_left, cmag_smul, abs_inv, mul_left_comm,
    inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]

end

/-- Ordinary cost bound for the remainder. -/
structure Controls (p : Program n) (σ : 𝓡) (K : ℝ) : Prop where
  nonneg : 0 ≤ fixed K
  bound (s) {x} (hx : cmag x ≤ 1e12) (v) :
    cmag (jac (calm p σ s) x v) ≤ fixed K * cmag v

omit [Scale] in
theorem controls (n : ℕ) (price : ℝ) :
    ∃ K, ∀ [Scale] (p : Program n) (σ : 𝓡), |σ| ≤ 1 →
      (∀ s i, i.val ≠ 1 → |p.cmd s i| ≤ fixed price) →
      Controls p σ K := by
  let R := (max price 1e12) + 1
  obtain ⟨K, h⟩ := (regular (n := n)).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall 0 R) (isCompact_closedBall _ _)
  refine ⟨K, ?_⟩
  intro _ p σ hσ hcmd
  refine ⟨by rw [← fixed_zero, fixed_le]; exact K.2, ?_⟩
  have big : (1e12 : 𝓡) < fixed R := by
    have eq : fixed (1e12 : ℝ) = 1e12 := by norm_num; exact fixed_natCast 1000000000000
    rw [← eq, fixed_lt]
    exact (le_max_right ..).trans_lt (lt_add_one _)
  intro s x hx
  apply jac_bound h
  rw [cmag_prod]
  refine max_lt ?_ (hx.trans_lt big)
  obtain ⟨i, he⟩ := cmag_pi_max (calm p σ s)
  rw [he, cmag_real]
  unfold calm
  split
  · exact hσ.trans_lt ((by norm_num : (1 : 𝓡) ≤ 1e12).trans_lt big)
  · exact (hcmd _ _ (by assumption)).trans_lt
      (fixed_lt.mpr ((le_max_left ..).trans_lt (lt_add_one _)))

end

/-! ## Strained coordinates -/

abbrev window : Set 𝓡 := Icc (1 / 2) 2

theorem pos {d} (h : d ∈ window) : 0 < d := lt_of_lt_of_le (by norm_num) h.1

def factor (d : 𝓡) (i : Fin 3) : 𝓡 := if i = 2 then d⁻¹ else csqrt d

theorem factor_range {d} (h : d ∈ window) (i) : factor d i ∈ window := by
  unfold factor
  split
  · refine ⟨?_, ?_⟩
    · simpa only [one_div] using inv_anti₀ (pos h) h.2
    · simpa using inv_anti₀ (by norm_num) h.1
  · constructor
    · rw [← sq_le_sq₀ (by norm_num) (csqrt_nonneg _), sq_csqrt (pos h).le]
      exact le_trans (by norm_num) h.1
    · rw [← sq_le_sq₀ (csqrt_nonneg _) (by norm_num), sq_csqrt (pos h).le]
      exact h.2.trans (by norm_num)

theorem factor_deriv {d : 𝓡} (hd : 0 < d) (i) :
    HasDerivAt (fun t => factor t i) (-(weight i * factor d i / d)) d := by
  unfold weight factor
  split
  · rw [show -(1 * d⁻¹ / d) = -(d ^ 2)⁻¹ by ring]
    exact hasDerivAt_inv hd.ne'
  · rw [show -(-(1 / 2) * csqrt d / d) = (2 * csqrt d)⁻¹ from ?_]
    · exact hasDerivAt_csqrt hd
    · have hs := csqrt_pos.mpr hd
      field_simp
      exact sq_csqrt hd.le

/-- Transform a vector to the oscillating frame. -/
def strain (d : 𝓡) (v : AsymptoticVector3) : AsymptoticVector3 := fun i => factor d i * v i

theorem upper {d} (h : d ∈ window) (v : AsymptoticVector3) :
    cmag (strain d v) ≤ 2 * cmag v := by
  obtain ⟨i, he⟩ := cmag_pi_max (strain d v)
  have m := factor_range h i
  rw [he, strain, ← smul_eq_mul, cmag_smul, abs_of_pos (pos m)]
  exact mul_le_mul m.2 (cmag_apply_le ..) (cmag_nonneg _) (by norm_num)

theorem lower {d} (h : d ∈ window) (v : AsymptoticVector3) :
    cmag v ≤ 2 * cmag (strain d v) := by
  obtain ⟨i, he⟩ := cmag_pi_max v
  have m := factor_range h i
  rw [he, ← inv_mul_le_iff₀ (by norm_num)]
  refine le_trans ?_ (cmag_apply_le _ i)
  rw [strain, ← smul_eq_mul (factor d i), cmag_smul, abs_of_pos (pos m), ← one_div]
  exact mul_le_mul_of_nonneg_right m.1 (cmag_nonneg _)

theorem strained_norm {d} (h : d ∈ window) (v) : ‖strain d v‖ = ‖v‖ := by
  have aux {x y : AsymptoticVector3} (b : cmag x ≤ 2 * cmag y) : ‖x‖ ≤ ‖y‖ := by
    simpa only [norm_mul, norm_cmag, norm_ofNat_col, one_mul] using norm_mono_cmag b
  exact le_antisymm (aux (upper h v)) (aux (lower h v))

theorem strained_ni {d : 𝓡 → 𝓡} {z : 𝓡 → AsymptoticVector3} {I} (nd : NearlyInternalOn d I)
    (hd : ∀ t, 0 < d t) (nz : NearlyInternalOn z I) :
    NearlyInternalOn (fun t => strain (d t) (z t)) I := by
  refine .pi (fun i => NearlyInternalOn.mul ?_ (nz.apply i))
  unfold factor
  split
  · exact nd.inv (fun t _ => (hd t).ne')
  exact nd.csqrt

theorem strained_deriv [HarmCol] [HarmTheory] (hn : 0 < n) (h : Works p N σ M)
    {z : 𝓡 → AsymptoticVector3} {S : 𝓡 → 𝓡} {I t r} {x} (hd : HasDerivAt S r t)
    (hz : HasDerivWithinAt z (jac (r • p.cmd (S t)) x (z t)) I t) :
    HasDerivWithinAt (fun t => strain (p.d (S t)) (z t))
      (r • strain (p.d (S t)) (jac (calm p σ (S t)) x (z t))) I t := by
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  have dr := (differentiableOn_univ.mp h.regular_d.diff (S t)).hasDerivAt.comp t hd
  have df := (factor_deriv (pos (h.range_d _)) i).comp t dr (h := p.d ∘ S)
  rw [Pi.smul_apply, smul_eq_mul]; unfold strain
  refine (df.hasDerivWithinAt.mul (hasDerivWithinAt_pi.mp hz i)).congr_deriv ?_
  rw [split_jac hn h]
  simp only [Function.comp_apply]
  ring

/-! ## Integrated bound -/

/-- Total Gronwall exponent, as a multiple of $\log N$. -/
def budget (K : ℝ) := 4 * K * (1e102 + 1e102)

variable [Tempo] {a b : 𝓡} {K : ℝ}

theorem beat_deriv (t) : HasDerivAt play (beat t) t :=
  hasDerivAt_dirDerivWithin (differentiableOn_univ.mp regular_play.diff t)

/-- Gronwall, using the integral of the playback rate. -/
theorem paced {y y' : 𝓡 → AsymptoticVector3} (hK : 0 ≤ fixed K)
    (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (y' t) (uIcc a b) t)
    (h : ∀ t ∈ uIcc a b, cmag (y' t) ≤ 4 * fixed K * beat t * cmag (y t)) :
    ‖y b‖ ≤ Real.exp (budget K) * ‖y a‖ := by
  let L := 4 * fixed K
  have hL : 0 ≤ L := mul_nonneg (by norm_num) hK
  let r t := L * beat t
  have nr := regular_beat.ni.mono (subset_univ (uIcc a b))
  let gap := cpowN (budget K)
  have ok := expOK_clog gap
  have pay : |intervalIntegral a b r| ≤ clog gap := by
    have e : intervalIntegral a b r = L * (play b - play a) := by
      change intervalIntegral a b (fun t => L • beat t) = _
      rw [intervalIntegral_smul nr, intervalIntegral_eq_sub_of_deriv ordConnected_univ regular_play.ni
        (fun t _ => beat_deriv t) trivial trivial, smul_eq_mul]
    rw [e, abs_mul, abs_of_nonneg hL, av_clog_cpowN]
    rw [budget, fixed_mul, fixed_mul, show fixed (4 : ℝ) = 4 by exact fixed_natCast 4,
      mul_assoc _ _ clogN, fixed_add, add_mul]
    refine mul_le_mul_of_nonneg_left ?_ hL
    exact (abs_sub _ _).trans (add_le_add (bound_play _) (bound_play _))
  have main := gronwall_cmag_integral hy hd ((NearlyInternalOn.const L).mul nr) (.const 0)
    (fun t _ => mul_nonneg hL (beat_nonneg t)) (fun _ _ => le_rfl) (ok.mono pay)
    (fun t ht => (h t ht).trans (add_zero _).ge)
  have co := cexp_le_cexp ok pay
  rw [cexp_clog (cpowN_pos _)] at co
  have fin : cmag (y b) ≤ gap * cmag (y a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right co (cmag_nonneg _))
    simpa using main
  simpa only [gap, norm_mul, norm_cmag, norm_cpowN] using norm_mono_cmag fin

variable [HarmTheory] [HarmCol]

/-- Bound through a single program by paying for the remainder in the
oscillating frame. The factor of 4 pays for frame condition number. -/
theorem stable (hn : 0 < n) (h : Works p N σ M) (k : Controls p σ K)
    {S r : 𝓡 → 𝓡} (ns : NearlyInternal S) (hd : ∀ t, HasDerivAt S (r t) t)
    (rate : ∀ t, |r t| = beat t)
    {y : 𝓡 → AsymptoticVector3} (ynear : ∀ t ∈ uIcc a b, cmag (y t) ≤ 1e12)
    {cmd : 𝓡 → Notes n} (how : ∀ t ∈ uIcc a b, cmd t = r t • p.cmd (S t))
    {z} (hz : CTraj (clin (fun t => field (cmd t)) y) z (uIcc a b)) :
    ‖z b‖ ≤ Real.exp (budget K) * ‖z a‖ := by
  have d_ok (t) : p.d (S t) ∈ window := h.range_d _
  rw [← strained_norm (d_ok b), ← strained_norm (d_ok a) (z a)]
  refine paced (y := fun t => strain (p.d (S t)) (z t)) k.nonneg
    (strained_ni ((h.regular_d.ni.after ns).mono (subset_univ _))
      (fun t => pos (d_ok t)) hz.ni)
    (fun t ht => strained_deriv hn h (hd t) (x := y t) ?_) ?_
  · rw [← how t ht]; exact hz.deriv t ht
  · intro t ht
    rw [cmag_smul, rate, mul_comm (4 * fixed K), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (beat_nonneg t)
    calc
      _ ≤ _ := upper (d_ok t) _
      _ ≤ 2 * (fixed K * cmag (z t)) :=
        mul_le_mul_of_nonneg_left (k.bound _ (ynear _ ht) _) (by norm_num)
      _ ≤ 2 * (fixed K * (2 * cmag (strain (p.d (S t)) (z t)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lower (d_ok t) _) k.nonneg)
          (by norm_num)
      _ = _ := by
        rw [mul_left_comm (fixed K), ← mul_assoc (2 : 𝓡) 2, show (2 : 𝓡) * 2 = 4 by norm_num,
          ← mul_assoc]

/-! ## Uniform preparation, before exponents -/

omit [Scale] [Tempo] in
public theorem eventually_prepared [Score] (price : ℝ) :
    ∀ᶠ p in separated, ∀ [Scale] [Session], SessionPrice price → Prepared (p := p) := by
  obtain ⟨K, k⟩ := controls voice price
  have early : Earlier 5 (fun _ => budget K) := fun _ _ _ => rfl
  filter_upwards [early.eventually_lt_B] with p hp
  intro _ _ paid
  constructor
  intro _ _ _ y a b side yn near
  refine ⟨(Real.exp_pos _).le, ?_, fun t _ => ⟨_, rfl⟩, ?_⟩
  · exact ni_clin_av ((regular_comp (regular_tone.after RegularOn.id.fst) RegularOn.id.snd).mono
      (subset_univ _)) yn
  intro s hs t ht z hz
  have sub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
  have yloc := fun u hu => near u (sub hu)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp.le) (norm_nonneg _))
  rcases side with disk | neck
  · exact stable Session.dw.target.pos Session.dw.works (k _ _ (by simp) paid.dp)
      regular_play.ni.neg (fun t => (beat_deriv t).neg)
      (fun t => (abs_neg _).trans (abs_of_nonneg (beat_nonneg t))) yloc
      (fun _ hu => Playback.tone_disk (disk (sub hu))) hz
  · exact stable Session.nw.target.pos Session.nw.works (k _ _ (by simp) paid.np)
      regular_play.ni beat_deriv (fun t => abs_of_nonneg (beat_nonneg t)) yloc
      (fun _ hu => Playback.tone_neck (neck (sub hu))) hz

end HarmonicTransfer.ReferenceCore

end

end OAI.MathematicalPhysics.NavierStokes
