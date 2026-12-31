module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.Pre.LogarithmicTimeAndOpticalEstimates

/-!
# Factored inverse solves the focusing column in log time

The two Duhamel operators solve first-order equations (involving a
spatial Fourier multiplier) whose product yields the desired second-order
equation with a small mass term (`gap`). This file checks the equations.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wall.Heat.Pre
open Analysis.AsymptoticField Set FocusingFixedPoint
open scoped FastCol

variable [Scale]

section Swap

variable {a b : 𝓡} {f : 𝓡 → 𝓡 → 𝓒} {m : 𝓡 → 𝓒}

lemma cmul_intervalIntegral (hm : Test m)
    (hf : RegularOn (fun p => f p.1 p.2) (univ ×ˢ uIcc a b)) (z) :
    cmul m (fun y => intervalIntegral a b (f y)) z =
      intervalIntegral a b (fun d => cmul m (fun y => f y d) z) := by
  obtain ⟨R, hR⟩ := hm.icft.exists_short
  obtain ⟨r, hp, hr⟩ := exists_col_pos_gt R
  have e {g} (hg : Regular g) : cmul m g z = intervalIntegral
    (-r) r (fun y => icft m y * g (z - y)) :=
    (hm.cmul_integrand hg z).eq_intervalIntegral (hR.mul_right (fun y => g (z - y))) hp hr
  let G := fun y d => icft m y * f (z - y) d
  have hn : NearlyInternalOn (fun p => G p.1 p.2) (uIcc (-r) r ×ˢ uIcc a b) :=
    ((hm.icft.reg.after RegularOn.id.fst).mul
      (hf.comp (((RegularOn.const z).sub RegularOn.id.fst).prod RegularOn.id.snd)
        (fun _ h => ⟨trivial, h.2⟩))).ni
  rw [e (hf.intervalIntegral_const_open isOpen_univ)]
  refine (intervalIntegral_congr ?_).trans
    ((intervalIntegral_swap (F := G) hn).trans (intervalIntegral_congr ?_))
  · intro y _
    exact (intervalIntegral_const_mul (hf.holdLeft (x := z - y) trivial).ni (icft m y)).symm
  · intro _ hd
    exact (e (hf.holdRight hd)).symm

end Swap

abbrev Field := TrigonometricField box
abbrev dt := TrigonometricField.pd (b := box) dtDir

variable {m : Mode} {r v z d : 𝓡} {a : 𝓡 → 𝓒}

namespace Kernel
variable (D : Kernel m) (f : Field)

/-- Lag integrand followed by another Fourier multiplier. -/
def tested (a : 𝓡 → 𝓒) (r z : 𝓡) (b : Side) (d : 𝓡) :=
  cmul a (fun y => D.lag f (r, y) b d) z

lemma tested_ok (ha : Test a) (hr : r ∈ logs) (z) :
    frame.OK (D.tested f a r z) := by
  intro b
  let g := fun d y => D.lag f (r, y) b d
  have hg : RegularOn (Function.uncurry g) (logs ×ˢ univ) := by
    apply (D.reg_lag f b).comp (f := fun p : Space => ((r, p.2), p.1)) (by fun_prop)
    exact fun _ h => ⟨⟨hr, h.2⟩, h.1⟩
  exact ((ha.testOn_const _).regularOn_cmul hg open_logs z).ni.mono lag_logs

lemma tested_eq (ha : Test a) (hr : r ∈ logs)
    (hd : d ∈ logs) (z b) :
    D.tested f a r z b d =
      cmul (a * D.sym b r d) (row f (r - d)) z :=
  congrFun (cmul_mul_ni ha (D.test hr hd) (regular_row f (sub_logs hr hd)).ni).symm z

lemma cmul_op (ha : Test a) (hr : r ∈ logs) (z) :
    cmul a (row (D.op f) r) z = frame.both (D.tested f a r z) := by
  let g := fun b y d => D.lag f (r, y) b d
  let G := fun b y => intervalIntegral 0 (frame.stop b) (g b y)
  have hg (b) : RegularOn (fun p => g b p.1 p.2) (univ ×ˢ frame.interval b) := D.reg_lag_row f hr b
  have hG (b) : Regular (G b) := (hg b).intervalIntegral_const_open isOpen_univ
  have e (b) : cmul a (G b) z = intervalIntegral 0 (frame.stop b) (D.tested f a r z b) :=
    cmul_intervalIntegral ha (hg b) z
  rw [D.row_op f hr]
  change cmul a (G .past + G .future) z = _
  rw [cmul_add ha (hG _) (hG _), Pi.add_apply, e, e]
  rfl

end Kernel

/-- Silence required at large scales, including the overlap. -/
def Silent (f : Field) : Prop := ∀ ⦃r⦄, r ∈ logs → seam r → row f r = 0

/-- Times where we require the equation. -/
def core := {r ∈ logs | 1 < ‖s r‖}

lemma open_core : IsOpen core := by
  rw [isOpen_iff_mem_nhds]
  rintro r ⟨hr, h⟩
  exact Filter.inter_mem (open_logs.mem_nhds hr)
    ((der_s hr).continuousAt.norm.eventually (lt_mem_nhds h))

lemma Kernel.endpoint (D : Kernel m) {f : Field} (hf : Silent f) (hr : r ∈ core) (z b) :
    D.lag f (r, z) b (frame.stop b) = 0 := by
  unfold Duhamel.lag
  cases b with
  | past =>
    erw [hf (frame.lands hr.1 (lag_logs (b := .past) right_mem_uIcc))
      (past_seam hr.1 hr.2), cmul_zero]
    rfl
  | future =>
    have h : D.sym .future r (frame.stop .future) = 0 :=
      by_contra fun hn => (future_small hr.1).not_ge (D.advance hr.1 right_mem_uIcc hn)
    rw [h, zero_cmul]; rfl

namespace Pair
variable (P : Pair m) {f : Field}

/-- Log-time solution (massive operator). -/
def solve : Field →L[𝓒] Field := P.un.op.comp P.st.op

lemma silent_st (hf : Silent f) : Silent (P.st.op f) := by
  intro r hr h
  erw [P.st.row_op f hr]
  funext z
  apply Window.both_zero
  intro b d hd
  unfold Duhamel.lag
  cases b with
  | past =>
    have hv := sub_logs hr (lag_logs hd)
    erw [hf hv (seam_anti hv (sub_le_self _ (past hd)) h), cmul_zero]; rfl
  | future => rw [P.retarded, zero_cmul]; rfl

set_option backward.isDefEq.respectTransparency false in
lemma pd_un (hf : Silent f) (hr : r ∈ core) :
    row (dt (P.un.op f)) r = row f r + cmul (P.q r) (row (P.un.op f) r) := by
  have ha := P.family.test hr.1
  funext z
  rw [Pi.add_apply, P.un.cmul_op f ha hr.1]
  refine (P.un.pd_time f P.un.jump hr.1 (P.un.endpoint hf hr z)).trans
    (congrArg (f (r, z) + ·) (Window.both_congr ?_))
  intro b d hd
  have e : P.un.dsym b r d = P.q r * P.un.sym b r d := funext (P.unstable hr.1 hd)
  dsimp only
  rw [e, P.un.tested_eq f ha hr.1 (lag_logs hd)]

lemma pd_st (hf : Silent f) (hr : r ∈ core) :
    row (dt (P.st.op f)) r = row f r -
      (row (P.st.op f) r + cmul (P.q r) (row (P.st.op f) r)) := by
  have ha := P.family.test hr.1
  funext z
  let l := P.st.lag f (r, z)
  let t := P.st.tested f (P.q r) r z
  have hl := P.st.ok_lag f (x := (r, z)) ⟨hr.1, trivial⟩
  have ht := P.st.tested_ok f ha hr.1 z
  have hb : frame.both (fun b d => (-1 : 𝓒) • (l b d + t b d)) =
      -(frame.both l + frame.both t) := by
    rw [Window.both_smul (fun b => (hl b).add (ht b)), neg_one_smul,
      Window.both_add hl ht]
  rw [Pi.sub_apply, Pi.add_apply, P.st.cmul_op f ha hr.1]
  erw [P.st.row_op f hr.1]
  change _ = _ - (frame.both l + frame.both t)
  rw [sub_eq_add_neg, ← hb]
  refine (P.st.pd_time f P.st.jump hr.1 (P.st.endpoint hf hr z)).trans
    (congrArg (f (r, z) + ·) (Window.both_congr ?_))
  intro b d hd
  have e : P.st.dsym b r d =
      (-1 : 𝓒) • (P.st.sym b r d + P.q r * P.st.sym b r d) := by
    rw [neg_one_smul]
    exact funext (P.stable hr.1 hd)
  have h1 := P.st.test (b := b) hr.1 (lag_logs hd)
  have h2 := ha.mul h1
  have h3 := regular_row f (sub_logs hr.1 (lag_logs hd))
  dsimp only [l, t]
  erw [e, smul_cmul (h1.add h2) h3, add_cmul h1 h2 h3,
    P.st.tested_eq f ha hr.1 (lag_logs hd)]
  rfl

def dq (r k) := dirDerivWithin univ 1 (fun v => P.q v k) r

private lemma dd {X g : Field}
    (h : ∀ v ∈ core, row (dt X) v = row g v + cmul (P.q v) (row X v))
    (hr : r ∈ core) :
    row (dt (dt X)) r = row (dt g) r +
      (cmul (P.dq r) (row X r) + cmul (P.q r) (row (dt X) r)) := by
  funext z
  have nh := open_logs.mem_nhds hr.1
  have hx : RegularOn (Function.uncurry (row X)) (logs ×ˢ univ) := X.reg
  have hg : RegularOn (fun u => g (u, z)) logs :=
    g.reg.holdRight trivial
  have he : (fun u => dt X (u, z)) =ᶠ[nhds r]
      (fun u => g (u, z) + cmul (P.q u) (row X u) z) := by
    filter_upwards [open_core.mem_nhds hr] with u hu using congrFun (h u hu) z
  refine (pd_time_row (dt X) (t := r) (z := z) ⟨hr.1, trivial⟩).trans
    ((cds_congr_nhds he [1]).trans (((hg.regAt nh).cdr.dirDerivWithin_add
      (((P.family.regularOn_cmul hx open_logs z).regAt nh).cdr) 1).trans ?_))
  rw [dirDerivWithin_cmul_param P.family hx open_logs 1 hr.1,
    ← pd_time_row g (t := r) (z := z) ⟨hr.1, trivial⟩]
  have e : (fun y => dirDerivWithin univ 1 (fun u => row X u y) r) = row (dt X) r :=
    funext fun _ => (pd_time_row X ⟨hr.1, trivial⟩).symm
  rw [e]; rfl

private lemma factor {X g F : Field}
    (hx : ∀ v ∈ core, row (dt X) v = row g v + cmul (P.q v) (row X v))
    (hg : row (dt g) r = row F r - (row g r + cmul (P.q r) (row g r)))
    (hr : r ∈ core) :
    row (dt (dt X)) r + row (dt X) r = row F r +
      cmul (P.dq r + P.q r + P.q r * P.q r) (row X r) := by
  have ha := P.family.test hr.1
  have hd : Test (P.dq r) := (P.family.cd open_logs 1).test hr.1
  have h : Regular (row X r) := regular_row X hr.1
  have hg' : Regular (row g r) := regular_row g hr.1
  rw [P.dd hx hr, hg, hx r hr, cmul_add ha hg' (ha.regular_cmul h),
    add_cmul (hd.add ha) (ha.mul ha) h, add_cmul hd ha h, cmul_mul_ni ha ha h.ni]
  abel

private lemma band (X : Field) (hr : r ∈ logs) : FourierTransform.Band (row X r) frame.freq :=
  band_row X frame.freq_pos rfl hr

private lemma cut {X : Field} {c}
    (hr : r ∈ logs) (hc : Test c) (he : ∀ k, ‖k‖ ≤ frame.freq → c k = 1) :
    cmul (P.dq r + P.q r + P.q r * P.q r) (row X r) =
      (m.R r : 𝓒) ^ 2 •
        (row (mom (m.n + m.n) X) r + (gap : 𝓒) ^ 2 • row X r) := by
  let e := (m.R r : 𝓒) ^ 2
  let g := (gap : 𝓒) ^ 2
  have ha := P.family.test hr
  have hd : Test (P.dq r) := (P.family.cd open_logs 1).test hr
  have hw := weight_test hc (m.n + m.n)
  have hsum := hw.add (hc.smul g)
  have h : Regular (row X r) := regular_row X hr
  refine (cmul_congr_of_band ((hd.add ha).add (ha.mul ha)) (hsum.smul e) h (band X hr)
    frame.freq_pos ?_).trans ?_
  · intro k hk
    simp only [Pi.add_apply, Pi.smul_apply, weight, smul_eq_mul, pow_add,
      he k hk, mul_one, ← sq]
    exact P.riccati hr hk
  have self (Y : Field) : cmul c (row Y r) = row Y r :=
    cmul_eq_self_of_band hc (regular_row Y hr) (band Y hr) frame.freq_pos he
  have hmc : cmul (weight (m.n + m.n) c) (row X r) = row (mom (m.n + m.n) X) r :=
    (cmul_row_mom X hr hc _).symm.trans (self _)
  rw [smul_cmul hsum h, add_cmul hw (hc.smul g) h, smul_cmul hc h,
    hmc, self]

/-- The q factors telescope; Riccati plus band limitation leaves a differential operator. -/
lemma equation (hf : Silent f) (hr : r ∈ core) (z) :
    dt (dt (P.solve f)) (r, z) + dt (P.solve f) (r, z) =
      f (r, z) + (m.R r : 𝓒) ^ 2 *
        (mom (m.n + m.n) (P.solve f) (r, z) + (gap : 𝓒) ^ 2 * P.solve f (r, z)) := by
  have h := P.factor (X := P.solve f) (g := P.st.op f) (F := f)
    (fun _ => P.pd_un (P.silent_st hf)) (P.pd_st hf hr) hr
  have ht (b) : Test (P.st.sym b r 0) := P.st.test hr.1 frame.zero_lag
  rw [P.cut hr.1 ((ht .past).add (ht .future)) (P.st.jump hr.1)] at h
  exact congrFun h z

end Pair

/-! ## Estimates

At lag `d`, we can pay a factor of `load` on the output multiplier
by using the integration width `‖d‖`. We use this both for momentum
and for the first-order operator `q` itself.
-/

def Budget (f : Field) (r : 𝓡) (A : ℝ) : Prop :=
  ∀ v ∈ logs, ‖s r‖ ≤ ‖s v‖ → ∀ z, ‖f (v, z)‖ ≤ A

variable {f : Field} {A : ℝ}

lemma Budget.before (h : Budget f r A) (hv : ‖s r‖ ≤ ‖s v‖) : Budget f v A :=
  fun u hu hlu => h u hu (hv.trans hlu)

namespace Kernel

variable (D : Kernel m)

lemma gain_jet {b} (hr : r ∈ logs) (hd : d ∈ frame.interval b)
    (ja : ∀ k, JetBound (testBall ‖k‖) a k (max 1 (m.load r k))) (k) :
    JetBound (testBall ‖k‖) ((d : 𝓒) • (a * D.sym b r d)) k 1 := by
  rcases le_or_gt (‖d‖ * m.load r k) 1 with h | h
  · refine ((JetBound.const (d : 𝓒)).mul ((ja k).mul (D.jet_freq hr hd k))).mono ?_
    rw [norm_algebraMap', mul_one, mul_max_of_nonneg _ _ (norm_nonneg _), mul_one]
    exact max_le (size_log (lag_logs hd)) h
  have hc : Continuous (fun k => ‖d‖ * m.load r k) := by
    unfold Mode.load
    fun_prop
  apply ((JetBound.const 0).mono (norm_zero.trans_le zero_le_one)).congr
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with u hu
  have he : D.sym b r d u = 0 :=
    by_contra fun hn => (D.gate hr hd hn).not_gt hu
  rw [Pi.smul_apply, Pi.mul_apply, he, mul_zero, smul_zero]

lemma gain (ha : Test a) (hr : r ∈ logs) (hf : Budget f r A)
    (ja : ∀ k, JetBound (testBall ‖k‖) a k (max 1 (m.load r k))) (z) :
    ‖cmul a (row (D.op f) r) z‖ ≤ A := by
  rw [D.cmul_op f ha hr]
  refine Window.both_bound (D.tested_ok f ha hr z) fun b d hd => ?_
  rw [D.tested_eq f ha hr (lag_logs hd)]
  by_cases h : D.sym b r d = 0
  · rw [h, mul_zero, zero_cmul, Pi.zero_apply, norm_zero, mul_zero]
    exact (norm_nonneg _).trans (hf r hr le_rfl 0)
  have him := D.advance hr hd h
  have hv := sub_logs hr (lag_logs hd)
  have ht := ha.mul (D.test (b := b) hr (lag_logs hd))
  have hc := norm_cmul_le (ht.smul (d : 𝓒)) (regular_row f hv)
    (D.gain_jet hr hd ja) (hf _ hv him) z
  rw [smul_cmul ht (regular_row f hv), Pi.smul_apply, norm_smul, norm_algebraMap', one_mul] at hc
  exact hc

-- To apply `gain` even with polynomial symbols, we need a
-- frequency cutoff. Can just use the jump symbol itself.
include D in
private lemma exists_cut (hr : r ∈ logs) :
    ∃ c, Test c ∧
      (∀ k, JetBound (testBall ‖k‖) c k 1) ∧
      ∀ X : Field, cmul c (row X r) = row X r := by
  have hc := (D.test (b := .past) hr frame.zero_lag).add
    (D.test (b := .future) hr frame.zero_lag)
  exact ⟨_, hc,
    (fun k => ((D.jet_freq hr left_mem_uIcc k).add (D.jet_freq hr left_mem_uIcc k)).mono
      (max_le le_rfl le_rfl)),
    fun X => cmul_eq_self_of_band hc (regular_row X hr) (Pair.band X hr) frame.freq_pos (D.jump hr)⟩

lemma budget (hf : Budget f r A) : Budget (D.op f) r A := by
  intro v hv h z
  obtain ⟨_, hc, jc, he⟩ := D.exists_cut hv
  have hg := D.gain hc hv (hf.before h) (fun k => (jc k).mono (le_max_left ..)) z
  erw [he] at hg
  exact hg

lemma gain_mom (hr : r ∈ logs) (hf : Budget f r A) (z) :
    ‖m.R r‖ * ‖mom m.n (D.op f) (r, z)‖ ≤ A := by
  obtain ⟨c, hc, jc, he⟩ := D.exists_cut hr
  have j (k) : JetBound (testBall ‖k‖) ((m.R r : 𝓒) • weight m.n c) k (max 1 (m.load r k)) := by
    refine ((JetBound.const (m.R r : 𝓒)).mul (weight_jet (jc k) _)).mono ?_
    rw [norm_algebraMap', mul_one]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) (norm_nonneg _)).trans (le_max_right ..)
  have hw := weight_test hc m.n
  have hg := D.gain (hw.smul _) hr hf j z
  erw [smul_cmul hw (regular_row (D.op f) hr), ← cmul_row_mom _ hr hc, he,
    Pi.smul_apply, norm_smul, norm_algebraMap'] at hg
  exact hg

end Kernel

namespace Pair
variable (P : Pair m)

lemma bound (hr : r ∈ logs) (hf : Budget f r A) (z) :
    ‖P.solve f (r, z)‖ ≤ A :=
  P.un.budget (P.st.budget hf) r hr le_rfl z

lemma bound_dt (hr : r ∈ core) (hs : Silent f) (hf : Budget f r A) (z) :
    ‖dt (P.solve f) (r, z)‖ ≤ A := by
  have hw := P.st.budget hf
  change ‖row (dt (P.un.op (P.st.op f))) r z‖ ≤ A
  rw [P.pd_un (P.silent_st hs) hr, Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (hw r hr.1 le_rfl z) (P.un.gain (P.family.test hr.1) hr.1 hw
      (fun k => (P.qjet hr.1 k).mono (le_max_right ..)) z))

lemma bound_mom (hr : r ∈ logs) (hf : Budget f r A) (z) :
    ‖m.R r‖ ^ 2 * ‖mom (m.n + m.n) (P.solve f) (r, z)‖ ≤ A := by
  have hw : Budget (mom m.n (P.st.op f)) r (A / ‖m.R r‖) := by
    intro v hv h y
    rw [le_div_iff₀' (m.nR_pos hr)]
    exact (mul_le_mul_of_nonneg_right (m.nR_le hr hv h) (norm_nonneg _)).trans
      (P.st.gain_mom hv (hf.before h) y)
  rw [sq, mul_assoc, ← le_div_iff₀' (m.nR_pos hr)]
  have h := P.un.gain_mom hr hw z
  erw [← P.un.mom_op, ← mom_add] at h
  exact h

end Pair
end HarmonicTransfer.Wall.Heat.Pre

end

end OAI.MathematicalPhysics.NavierStokes
