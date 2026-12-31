module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Kick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Dyad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Track
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Entry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry

/-!
# Paralinearization above U

The telescope is on *jets*. Use low-frequency spectral jets so that their increments,
contracted with lagged Taylor coefficients, give exactly one band of the operator.
They differ from jets of low-pass fields by an error with an extra order of decay.

`Duet.para_err`: hybrid error estimate on all probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear
attribute [local instance 950] FiniteDimensional.rclike_to_real -- faster synthesis

noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open Filter Topology
open Tay Pulse
open DSS (op low lowSym dySym)
open PDO (Symb)
open Solve (Loc Staff)

/-! ## Spectral jets -/

abbrev ord (w : Dr) : ℝ := w.word.length

def letter (w : Dr) : Symb 4 :=
  fun z => Torus.pdsSymbol w.word z.2

/-- Spectral jet: the differential multipliers for `pulse` times a symbol. -/
def jc [Trial] (a : Symb 4) (v : Met) (x : X 4) : Jt ℝ :=
  fun (w, i, j) => freq⁻¹ ^ w.word.length * op (letter w * a) v x i j

theorem ord_bounds (w : Dr) : 0 ≤ ord w ∧ ord w ≤ 2 := by
  cases w <;> norm_num [ord, Dr.word]

theorem letter_real (w : Dr) : DSS.realSym (letter w) :=
  fun _ _ ξ => (Torus.conj_pdsSymbol w.word ξ).symm

theorem letter_echo (k) (w : Dr) : DSS.echoSym k (letter w) :=
  fun _ _ => rfl

theorem letter_ord (r : DSS.Regime) (w : Dr) : r.S (ord w) 1 (letter w) :=
  r.s_pds w.word

theorem letter_temp (w : Dr) {a : Symb 4} (ha : DSS.Temper 0 1 a) :
    DSS.Temper 2 1 (letter w * a) where
  cont z hz := ContinuousAt.mul
    ((Torus.contDiff_pdsSymbol (k := 0) w.word).continuous.comp continuous_snd).continuousAt
    (ha.cont _ hz)
  bound z hz := by
    have h := ha.bound z hz
    simp only [one_mul, Real.rpow_zero] at h
    simp only [Pi.mul_apply, norm_mul, one_mul, Real.rpow_two]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) h)
    refine (Torus.norm_pdsSymbol_br w.word z.2).trans
      (pow_le_pow_right₀ (Torus.one_le_br _) ?_)
    cases w <;> simp [Dr.word]

theorem temp_id : DSS.Temper 0 1 (1 : Symb 4) where
  cont _ _ := continuousAt_const
  bound _ _ := by simp

theorem temp_letter (w : Dr) : DSS.Temper 2 1 (letter w) := by
  simpa using letter_temp w temp_id

section
variable [Trial]

theorem letter_pulse {v : Met} (hv : Gear.Has per 30 v) (x : X 4) (w i j) :
    pulse v x (w, i, j) = freq⁻¹ ^ w.word.length * op (letter w) v x i j := by
  obtain rfl | hx := eq_or_ne x 0
  · cases w <;> simp [DSS.op_zero, pulse, atx_origin, hv.1, zip, scale, base]
  have h : DSS.Ready 4 w.word.length 30 := by cases w <;> norm_num [DSS.Ready, Dr.word]
  rw [DSS.op_freq (a := letter w) w.word h hv.2 hx (Torus.pdsSymbol_eq _)]
  rfl

theorem jc_dy (n) {v : Met} (hv : Gear.Has per 30 v) :
    jc (lowSym (DSS.level (n+1))) v - jc (lowSym (DSS.level n)) v = jc (dySym (n+1)) v := by
  ext x ⟨w, i, j⟩
  have t (k) := letter_temp w (DSS.low_temp _ (DSS.level_one k))
  simp [jc, DSS.dySym, mul_sub, (t _).sub_op (t _) ok2_30 hv.2]

theorem run_jc {a} (ha : DSS.Temper (d := 4) 0 1 a)
    {v : Bool → Met} (hv : ∀ k, Gear.Has per 30 (v k)) (δ) (b) :
    run δ b (fun k => jc a (v k)) = jc a (run δ b v) := by
  ext x ⟨w, i, j⟩
  rw [run_apply, run_apply]
  simp only [jc]
  rw [← run_op (letter_temp w ha) ok2_30 (fun k => (hv k).2)]
  rw [run_apply, run_apply, run_apply]
  exact run_smul (A := ℝ) ..

/-- Single-letter composition error. -/
def dropLetter (w : Dr) (a : Symb 4) (v : Met) : Met :=
  op (letter w) (op a v) - op (letter w * a) v

theorem clear_low {p : ℝ} (hp : 1 ≤ p) {v : Met} (hv : Gear.Has per 30 v) :
    Gear.Has per 30 (low p v) :=
  ⟨DSS.op_zero .., hv.2.low ok0_30 hp 30⟩

theorem drop_high (w : Dr) {p : ℝ} (hp : 1 ≤ p) {v : Met} (hv : Gear.Has per 30 v) :
    dropLetter w (1-lowSym p) v = - dropLetter w (lowSym p) v := by
  have hl := DSS.low_temp (d := 4) p hp
  unfold dropLetter
  rw [mul_sub, mul_one, (temp_letter w).sub_op (letter_temp w hl) ok2_30 hv.2,
    temp_id.sub_op hl ok0_30 hv.2, DSS.op_id' ok0_30 hv.2 hv.1]
  rw [(temp_letter w).op_sub ok2_30 hv.2
    (show DSS.Has per 30 (op (lowSym p) v) from (clear_low hp hv).2)]
  abel

theorem jc_limit {v : Met} (hv : Gear.Has per 30 v) :
    Tendsto (fun n => jc (lowSym (DSS.level n)) v) atTop (𝓝 (pulse v)) := by
  simp only [tendsto_pi_nhds]
  rintro x ⟨w, i, j⟩
  simp only [jc, letter_pulse hv]
  have ht : Tendsto (fun n => op (letter w * lowSym (DSS.level n)) v) atTop
      (𝓝 (op (letter w) v)) := by
    refine DSS.op_tendsto _ ok2_30 ?_ (fun _ _ => tendsto_const_nhds)
      (Eventually.of_forall (fun n => letter_temp w (DSS.low_temp _ (DSS.level_one n))))
      ⟨_, Eventually.of_forall (fun _ => DSS.Bd.ub ⟨hv.2, le_rfl⟩ per_pos)⟩
    intro y _ ξ
    have hl : Tendsto DSS.level atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually (eventually_ge_atTop (len ξ))] with n hn
    simp only [Pi.mul_apply, DSS.low_inner (z := (y, ξ)) (DSS.level_one n) hn, mul_one]
  simp only [tendsto_pi_nhds] at ht
  exact (ht x i j).const_mul _

end

/-! ### Exact row identity -/

theorem row_letters [Trial] (r : Rows) (x ξ : X 4) (i j) :
    (Solve.rowTwo r ξ + tail r ξ) i j =
      ∑ w, (freq^2 * freq⁻¹ ^ w.word.length * r (w, j) i.1 i.2) • letter w (x, ξ) := by
  rw [sum_dr]
  simp only [Solve.rowTwo, Solve.row, tail, Solve.rowOne, letter, Torus.pdsSymbol_eq,
    Matrix.add_apply, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Finset.mul_sum, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_mul, Dr.word, List.length_nil,
    pow_zero, List.map_nil, List.prod_nil, Complex.ofReal_one, List.length_cons, zero_add,
    pow_one, List.map_cons, List.prod_cons, Complex.ofReal_inv, Nat.reduceAdd, inv_pow,
    Complex.I_sq, mul_one, neg_mul, one_mul, mul_neg, Finset.sum_neg_distrib]
  have h : (freq:ℂ) ≠ 0 := by exact_mod_cast freq_pos.ne'
  have t : (freq:ℂ)^2 * (freq:ℂ)⁻¹ = freq := by field_simp
  simp only [t, mul_inv_cancel₀ (pow_ne_zero 2 h)]
  simp only [one_mul, mul_assoc, mul_comm, mul_left_comm]
  abel

/-- A row contraction against a spectral jet gives exactly the value of a
matrix-symbol operator under the corresponding identification of symbols. -/
theorem op_contract [Trial] {a : Symb 4} (ha : DSS.Temper 0 1 a)
    {b : Loc → Staff} {v : Met} (hv : Gear.Has per 30 v) (x : X 4) (r : Rows)
    (he : x ≠ 0 → ∀ ξ, b (x, ξ) = a (x, ξ) • (Solve.rowTwo r ξ + tail r ξ)) :
    Solve.op b v x = freq^2 • contract (jc a v x) r := by
  rw [contract_eq, Fintype.sum_prod_type_right]
  ext i j
  simp only [Solve.op, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change op _ (Mat.getCLM p ∘ v) x = _
  let c (w : Dr) := freq^2 * freq⁻¹ ^ w.word.length * r (w, p) i j
  have ht (w) := letter_temp w ha
  have hs : DSS.Has per 30 (Mat.getCLM p ∘ v) := hv.2.clm _
  rw [DSS.Temper.sum_at (fun w => ⟨_, _, ht w, ok2_30⟩) hs c]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [(ht w).op_clm ok2_30 hv.2]
    simp [Mat.getCLM, jc, c]
    ring
  · intro hx ξ
    rw [PDO.entry, he hx, Matrix.smul_apply, smul_eq_mul, row_letters _ x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [Complex.real_smul, c]
    ring

/-! ### Spectral estimates -/

section
variable [Run] {p r : ℋ ℝ} {s : ℝ} {v : ℋ Met}

theorem H.raw (hv : H s v r) : Ev (DSS.Has per s v) :=
  hv.has.mono fun h => h.2

local notation "std" => DSS.standard N.g

theorem drop_cost (hs : 30 ≤ s) (hv : H s v r) (w : Dr) (l : ℝ)
    {a : ℋ (Symb 4)} {c c₀ : ℋ ℝ}
    (ha : (std).S l c a) (ha₀ : (std).S 0 c₀ a)
    (hr : Ev (DSS.realSym a)) (he : Ev (DSS.echoSym per a)) :
    H (s - (ord w + l - 1)) (dropLetter w a v) (c*r) := by
  have A := letter_ord (std) w
  have h : DSS.Ready 4 (ord w) (30-0) := by unfold DSS.Ready; price only [ord_bounds w]
  obtain ⟨h1, h2⟩ := A.comp_bound ha (.all (letter_real w)) hr (.all (letter_echo per w)) he
    A ha₀ ok0_30 h (hv.lower hs).raw hv.raw
  have heq : (std).ρ-(std).δ = 1 := by simp [DSS.standard]
  rw [heq] at h1 h2
  simp only [one_mul] at h2
  exact H.of_dss
    (h1.mono fun h => ⟨by simp [dropLetter, DSS.op_zero], h, le_rfl⟩)
    (h2.trans (.mul .refl hv.norm))

theorem drop_low (hs : 30 ≤ s) (hv : H s v r) (w : Dr)
    (hp : Ev (1 ≤ p)) (l : ℝ) :
    H (s - (ord w + l - 1)) (dropLetter w (lowSym p) v) (p^(-l)*r) := by
  rcases le_total l 0 with hl | hl
  · exact drop_cost hs hv w l ((std).low hp hl) ((std).low hp le_rfl)
      (.all (DSS.low_real _)) (.all (DSS.low_echo _ _))
  · refine (drop_cost hs hv w l ((std).high hp hl) ((std).high hp le_rfl)
      (.all ?_) (.all ?_)).neg.congr ?_
    · exact DSS.realSym.sub (fun _ _ _ => by simp) (DSS.low_real _)
    · exact DSS.echoSym.sub (fun _ _ => rfl) (DSS.low_echo _ _)
    · evt [hp, (hv.lower hs).has] with hp hv
      rw [drop_high w hp hv, neg_neg]

theorem dy_cost (hs : 30 ≤ s) (hv : H s v r) (w : Dr)
    (n : ℋ ℕ) (l : ℝ) :
    H (s - (ord w + l)) (op (letter w * dySym n) v) (DSS.level n^(-l)*r) := by
  have A := letter_ord (std) w
  have h : DSS.Ready 4 (ord w + 0) 30 := by unfold DSS.Ready; price only [ord_bounds w]
  obtain ⟨h1, h2⟩ := (A.mul ((std).dy n l)).bound_of
    (.all ((letter_real w).mul (DSS.dy_real _)))
    (.all ((letter_echo per w).mul (DSS.dy_echo per _))) (A.mul ((std).dy n 0))
    h (hv.lower hs).raw hv.raw
  simp only [one_mul] at h2
  exact H.of_dss (h1.mono fun h => ⟨DSS.op_zero .., h, le_rfl⟩) (h2.trans (.mul .refl hv.norm))

variable {j : ℝ}

/-- Low spectral jet discrepancy scale at frequency `p` (scaled Sobolev cost).
Band spectral jet costs this times `p`. -/
@[price_unfold] def dCost [Trial] (j p : ℝ) :=
  R * powN (j-2.505) * p^(-j)

theorem jc_low (hj : 100 ≤ j) (hv : H (j+1) v (R * powN (j-0.505)))
    (hp : Ev (freq ≤ p)) (t : ℝ) :
    H t (pulse (low p v) - jc (lowSym p) v) (dCost j p * p^t) := by
  have hs : 30 ≤ j+1 := by linarith
  have hp' : Ev (1 ≤ p) := by
    evt [ge_freq, hp] with hf hp
    exact hf.trans hp
  refine H.pi ?_
  rintro ⟨w, i, k⟩
  have h := (drop_low hs hv w hp' (j+2-t-ord w)).clm (Mat.getCLM (i, k))
  refine ((h.smul (freq⁻¹ ^ w.word.length)).weaken (by linarith) ?_).congr ?_
  · unfold ord
    have hw := ord_bounds w
    unfold ord at hw
    dominance only [N_facts, hw, hp]
  · evt [hp', (hv.lower hs).has] with hp hv
    ext x
    rw [Pi.sub_apply, Pi.sub_apply, letter_pulse (clear_low hp hv)]
    simp [Mat.getCLM, dropLetter, jc, mul_sub, low]

theorem jc_dy_cost (hj : 100 ≤ j) (hv : H (j+1) v (R * powN (j-0.505)))
    {n : ℋ ℕ} (hp : Ev (freq ≤ DSS.level n)) (t : ℝ) :
    H t (jc (dySym n) v) (dCost j (DSS.level n) * DSS.level n * DSS.level n^t) := by
  refine H.pi ?_
  rintro ⟨w, i, k⟩
  have hs : 30 ≤ j+1 := by linarith
  have h := (dy_cost hs hv w n (j+1-t-ord w)).clm (Mat.getCLM (i, k))
  refine (h.smul (freq⁻¹ ^ w.word.length)).weaken (by linarith) ?_
  have hw := ord_bounds w
  unfold ord at hw ⊢
  dominance only [N_facts, hw, hp]

end

/-! ## One step of the telescope -/

open Para (rear blend)

variable [Cut]

section
variable [Trial]

/-- Wave pulse plus low spectral jet of metric correction. -/
def stage (s : Book) (u : X 4) (x : State) (n : ℕ) :=
  pulse (wave s u x) + jc (lowSym (DSS.level n)) x.2

def partialSymbol (s : Book) (u : X 4) (x : State) (n : ℕ) :=
  blend (fun k => if k ≤ n then topAt s u x k + tailAt s u x k else 0)

def cubic (s : Book) (u : X 4) (x : State) :=
  let v := hear s u x Ktop
  Tay.Q (bg u) v v + Tay.T (bg u) v v v

/-- Truncated paralinearization error. -/
def roll (s : Book) (u : X 4) (x : State) (n : ℕ) :=
  nonlinear u (stage s u x n) - cubic s u x -
    Solve.op (partialSymbol s u x n) x.2

end

section
variable [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}
  {n l : ℋ ℕ}

omit [Cut] in
theorem level_up (hl : Ev (freq ≤ DSS.level l)) (hle : Ev (l ≤ n)) :
    Ev (freq ≤ DSS.level n) ∧ N.g.Dom (DSS.level l) (DSS.level n) := by
  have hc := hle.mono fun h => DSS.level_mono.monotone h
  constructor
  · evt [hl, hc]
    exact hl.trans hc
  · dominance only [N_facts, hl, hc]

namespace Duet

variable (h : Duet η s u j d z)
include h

theorem separation_cost (hn : Ev (freq ≤ DSS.level n)) (i : Probe) (t : ℝ) :
    H t (run d i (fun k => stage s u (z k) n - pulse (hear s u (z k) n)))
      (dCost j (DSS.level n) * DSS.level n^t) := by
  refine (jc_low h.level.huge (h.X_norm i).metric.hi hn t).neg.congr ?_
  have hw : PairFull d freq (fun k => wave s u (z k)) (powN (-1)) := h.wave_cost
  have hr := Ev.forall_finite.mpr fun k => (hw.side k).reg 2
  evt [h.clear_sides, h.run_hear_pulse hn i, (hw i).reg 2, hr,
    (h.low_jet hn i 0).reg (i := 2) (by norm_num), h.low_eq i n] with hz ha hw hr hl he
  rw [run_sub, ha]
  unfold hear stage
  rw [run_add, run_add,
    run_jc (DSS.low_temp _ (DSS.level_one _)) hz, run_pulse hr, pulse_add hw hl, he]
  abel

theorem separation_pair (hn : Ev (freq ≤ DSS.level n)) :
    PairFull d (DSS.level n) (fun k => stage s u (z k) n - pulse (hear s u (z k) n))
      (R * (DSS.level n / freq) ^ (-20 : ℝ)) := by
  intro i
  refine ⟨(h.separation_cost hn i 0).echo,
    jet_of_h (show (2 : ℝ) < 2.2 by norm_num) ?_⟩
  exact fun k _ => (h.separation_cost hn i _).mono
    (by dominance only [N_facts, hn, h.level.huge])

theorem stage_hard (hn : Ev (freq ≤ DSS.level n)) :
    Hard d (DSS.level n) (fun k => stage s u (z k) n) := by
  have hv := (h.hear_pulse hn).add ((h.separation_pair hn).mono
    (by dominance only [N_facts, hn, rad_eq]))
  simpa only [add_sub_cancel] using hv

theorem actual_gap (hl : Ev (freq ≤ DSS.level l)) (hle : Ev (l ≤ n)) :
    PairFull d (DSS.level n)
      (fun k => pulse (hear s u (z k) n) - pulse (hear s u (z k) l))
      (R * (DSS.level l / freq) ^ (-20 : ℝ)) := by
  have hn := (level_up hl hle).1
  intro i
  let tap (q : ℋ ℕ) : ℋ Met := run d i (fun k => hear s u (z k) q)
  have he : Ev (Echo (tap n - tap l)) := by
    evt [h.hear_echo n i, h.hear_echo l i] with hn hl
    exact hn.sub hl
  refine (full_pulse he ?_).congr ?_
  · intro q
    refine (((h.X_norm i).low_sub_jet h.level.huge hl hle q).lower
      (add_le_add le_rfl (by norm_num))).congr ?_
    evt [h.low_eq i n, h.low_eq i l] with hu hl
    unfold tap hear
    rw [run_add, run_add, hu, hl, add_sub_add_left_eq_sub]
  · evt [h.run_hear_pulse hn i, h.run_hear_pulse hl i,
      (h.hear_pair hn i).reg 2, (h.hear_pair hl i).reg 2] with en el rn rl
    rw [run_sub, en, el]
    exact pulse_sub rn rl

/-- Compare spectral stage with actual pulse even from an earlier step.
Will use with the earlier step at the rear scale. -/
theorem stage_gap (hl : Ev (freq ≤ DSS.level l)) (hle : Ev (l ≤ n)) :
    PairFull d (DSS.level n)
      (fun k => stage s u (z k) n - pulse (hear s u (z k) l))
      (R * (DSS.level l / freq) ^ (-20 : ℝ)) := by
  obtain ⟨hn, hl'⟩ := level_up hl hle
  exact (((h.separation_pair hn).mono (by dominance only [N_facts, hl, hn, hl'])).add
    (h.actual_gap hl hle)).congr (.all (fun _ => sub_add_sub_cancel ..))

end Duet

omit [Run] in
theorem stage_diff [Trial] (s u x) (n) (hv : Gear.Has per 30 x.2) :
    stage s u x (n+1) - stage s u x n = jc (dySym (n+1)) x.2 := by
  rw [stage, stage, add_sub_add_left_eq_sub, jc_dy n hv]

omit [Cut] in
theorem scaled_make {p r : ℋ ℝ} {a : ℋ Pulse.Field}
    (hp : Ev (1 ≤ p)) (ha : ∀ t : ℝ, H t a (r * p^t)) :
    Scaled j p a r :=
  ⟨hp, by simpa using ha 0, ha _⟩

theorem Duet.stage_scaled (h : Duet η s u j d z) (hn : Ev (freq ≤ DSS.level (n+1))) (i : Probe) :
    Scaled j (DSS.level (n+1))
      (run d i (fun k => stage s u (z k) (n+1) - stage s u (z k) n))
      (dCost j (DSS.level (n+1)) * DSS.level (n+1)) := by
  refine (scaled_make (.all (DSS.level_one _))
    (jc_dy_cost h.level.huge (h.X_norm i).metric.hi hn)).congr ?_
  evt [h.clear_sides] with hv
  rw [← run_jc (DSS.dy_temp _) hv]
  exact congrArg (run d i) (funext (fun k => (stage_diff _ _ _ _ (hv k)).symm))

theorem scale_error {p r : ℋ ℝ} {a : ℋ (Bool → Met)} (hj : Level j)
    (hp : Ev (freq ≤ p)) {i : Probe} (ha : Scaled j p (run d i a) r) :
    F j 0 (run d i (fun k => freq^2 • a k)) (r * p^j * powN (2.505-j)) := by
  simp only [run_smul]
  exact ⟨(((ha.lower priced (by price only [hj.huge])).hi).smul _).mono
      (by dominance only [N_facts, hp, hj.huge]),
    (ha.hi.smul _).weaken (by simp) (by dominance only [N_facts, hp])⟩

/-- Above U, the telescope error has summable increments (`roll_step`
will identify them with what's being estimated here). -/
theorem Duet.step_cost (h : Duet η s u j d z) (hn : Above (n+1)) (i : Probe) :
    F j 0 (run d i (fun k =>
      freq^2 • step u (stage s u (z k) n) (stage s u (z k) (n+1))
        (pulse (hear s u (z k) (rear (n+1))))))
      (Dyad.kernel n * strict η) := by
  have hle : Ev (rear (n+1) ≤ n) := hn.facts.2.1.mono fun h => Nat.le_of_lt_succ h
  have hle' : Ev (rear (n+1) ≤ n+1) := hn.facts.2.1.mono fun h => h.le
  obtain ⟨hn', hd₀⟩ := level_up hn.high hle
  -- Keep `n+1` syntactically for dominance.
  obtain ⟨hp, hd⟩ := level_up (n := n+1) hn' (.all n.le_succ)
  have hs := (h.arena hp).step_scaled ⟨_, h.level.cast_floor.symm⟩
    ((h.stage_hard hn').scale hd) (h.stage_hard hp)
    ((h.hear_pulse hn.high).scale (hd₀.trans hd))
    ((h.stage_gap hn.high hle).scale hd) (h.stage_gap hn.high hle') (h.stage_scaled hp) i
  refine (scale_error h.level hp hs).mono
    (Gauge.Dom.trans (a := R^2 * freq * (freq / DSS.level (n+1))) ?_ ?_)
  · dominance only [N_facts, hn.facts, hp]
  · dominance only [N_facts, hp, hd, hn', rad_eq, h.tiny, beta_info]

theorem start_ge : Ev (freq ≤ DSS.level Ktop) := by
  change Ev (freq ≤ U)
  dominance only [N_facts, U_facts, beta_info]

/-- Start at U: change between spectral and actual jets here, then use quartic gain. -/
theorem Duet.start_cost (h : Duet η s u j d z) (i : Probe) :
    F j 0 (run d i (fun k =>
      nonlinear u (stage s u (z k) Ktop) - cubic s u (z k))) (strict η) := by
  have hp := start_ge
  have ge : Ev (1 ≤ DSS.level Ktop) := .all (DSS.level_one _)
  have hs := (h.arena hp).step_scaled ⟨_, h.level.cast_floor.symm⟩
    (h.hear_pulse hp) (h.stage_hard hp) PairFull.zeros
    ((h.hear_pulse hp).sub PairFull.zeros) ((h.stage_hard hp).sub PairFull.zeros)
    (fun i => scaled_make ge (h.separation_cost hp i)) i
  have ht := ((h.arena hp).rem_pair (h.hear_pulse hp) i).scaled ge
    (show 0 ≤ j by linarith [h.level.huge])
  refine (((scale_error h.level hp hs).mono ?_).add
    ((scale_error (p := U) h.level hp ht).mono ?_)).congr ?_
  · dominance only [N_facts, hp, h.tiny, beta_info]
  · -- For quartic cost we can afford U^j in place of N^j.
    refine Gauge.Dom.trans ?_ (powN_dom (show -4 + Uexp*j + (2.505-j) ≤ radExp - 1000*η by
      price only [beta_info, h.level.le, rad_eq, h.tiny]))
    simp only [powN_add]
    refine Gauge.Dom.mul (Gauge.Dom.mul .refl ?_) .refl
    dominance only [U_facts, N_facts]
  · evt [h.here.bg_metric, (h.hear_pair hp).echoes] with hg he
    rw [← run_add]
    refine congrArg (run d i) (funext fun k => ?_)
    rw [show (fun _ => 0 : Pulse.Field) = 0 from rfl, step_zero, nonlinear_cubic hg (he k).1, cubic]
    abel

end

/-! ## The partial symbols and the telescope -/

section
variable [Trial]

theorem roll_top (s u x) :
    roll s u x Ktop = nonlinear u (stage s u x Ktop) - cubic s u x := by
  have hp : partialSymbol s u x Ktop = 0 := by
    funext z
    unfold partialSymbol blend
    rw [finsum_eq_single _ Ktop]
    · simp
    · intro i _
      by_cases h : Ktop < i
      · simp [h, h.not_ge]
      · simp [h]
  rw [roll, hp]
  have hz := Solve.smul_op 0 0 x.2
  rw [zero_smul, zero_smul] at hz
  rw [hz, sub_zero]

theorem partial_step (s u x) {n : ℕ} (hn : Ktop < n+1) (z : Loc) :
    (partialSymbol s u x (n+1) - partialSymbol s u x n) z =
      dySym (n+1) z • (topAt s u x (n+1) z + tailAt s u x (n+1) z) := by
  let b (k : ℕ) := if k = n+1 then topAt s u x k + tailAt s u x k else 0
  have he : partialSymbol s u x (n+1) - partialSymbol s u x n = blend b := by
    rw [partialSymbol, partialSymbol, sub_eq_iff_eq_add, blend_add]
    congr 1
    funext k
    dsimp [b]
    split_ifs <;> first | omega | simp
  rw [he, blend, finsum_eq_single _ (n+1)]
  · simp [hn, b]
  · exact fun i hi => by simp [b, hi]

theorem partial_limit (s u x) (z : Loc) :
    Tendsto (fun n => partialSymbol s u x n z) atTop (𝓝 (kickSymbol s u x z)) := by
  have he : ∀ᶠ n in atTop, ∀ i, pick z.2 i ≤ n :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  rw [kick_eq_blend, blend_eq, partialSymbol, blend_eq]
  simp only [hn, ↓reduceIte]

end

section
variable [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)} {n : ℋ ℕ}

theorem Tune.partial_bound (h : Tune η s u j x) :
    Ev (∀ n, Solve.GridBd 2 1 (partialSymbol s u x n)) := by
  refine Ev.forall_iff.mpr fun n => ?_
  obtain ⟨c, hc, hg⟩ := Solve.symbol_growth
    ((h.duet.spray_kick .atLeft).restrict (fun i => i ≤ n)).sym
  change N.g.Dom c _ at hc
  have hc' : Ev (|c| ≤ 1) := by dominance only [N_facts, hc]
  evt [hc', hg]
  exact hg.mono le_rfl ((le_abs_self _).trans hc')

/-- One band of the operator realizes the linear correction in `step`.
This is precisely why we telescope spectral jets. -/
theorem Tune.roll_step (h : Tune η s u j x) (hn : Above (n+1)) :
    Ev (roll s u x (n+1) - roll s u x n =
      freq^2 • step u (stage s u x n) (stage s u x (n+1))
        (pulse (hear s u x (rear (n+1))))) := by
  evt [show Ev _ from hn, h.partial_bound, h.reg_h, h.top_tail hn] with hn hb hv ht
  rw [roll, roll, step_eq, sub_sub_sub_comm, sub_sub_sub_cancel_right,
    ← (hb _).sub_op (hb _) ok2_30 hv.2]
  congr 1
  funext y
  rw [Pi.smul_apply, ← Pi.sub_apply, stage_diff _ _ _ _ hv.2]
  refine op_contract (DSS.dy_temp _) hv.2 y _ fun hy ξ => ?_
  obtain ⟨h1, h2⟩ := ht (y, ξ) hy
  rw [partial_step s u x hn, h1, h2]

theorem Duet.roll_cost (h : Duet η s u j d z) (i : Probe) (hn : Ev (Ktop ≤ n)) :
    F j 0 (run d i (fun k => roll s u (z k) n)) (strict η) := by
  let f : ℋ (ℕ → Met) := fun n => run d i (fun k => roll s u (z k) n)
  have start : F j 0 (f Ktop) (strict η) := by
    simpa only [f, roll_top] using h.start_cost i
  have diff (l : ℋ ℕ) (hl : Ev (l ∈ Finset.Ico Ktop n)) :
      F j 0 (f (l+1) - f l) (Dyad.kernel l * strict η) := by
    have hl' : Above (l+1) := hl.mono fun h => Nat.lt_succ_of_le (Finset.mem_Ico.mp h).1
    refine (h.step_cost hl' i).congr ?_
    evt [Ev.forall_finite.mpr fun k => (h.tune k).roll_step hl'] with he
    simp only [f, ← he, run_sub]
  refine (((F.sum (v := fun l => f (l+1) - f l) diff).mono (Dyad.kernel_sum _ _)).add start).congr ?_
  evt [hn]
  rw [Finset.sum_Ico_sub f hn, sub_add_cancel]

end

/-! ## Pointwise limit -/

section
variable [Trial] {s : Book} {x : State} {u : X 4}

omit [Trial] [Cut] in
theorem jump_cont (g v : Jt ℝ) (h : (met (g+v)).det ≠ 0) :
    ContinuousAt (Pulse.jump g) v := by
  have hd : Continuous (Tay.dE (R := ℝ) g) :=
    (dE_linear (R := ℝ) g).mk' _ |>.continuous_of_finiteDimensional
  exact (((E_smooth h).continuousAt.comp (continuousAt_const.add continuousAt_id)).sub
    continuousAt_const).sub hd.continuousAt

theorem roll_limit
    (hsV : Solve.Has per 30 x.2) (hsW : Solve.Has per 30 (wave s u x))
    (hg : ∀ y, y ≠ 0 → MetricAt 2 (bg u) y)
    (hdet : ∀ y, y ≠ 0 → ((bg u + bump s u x) y).det ≠ 0)
    (hp : ∀ n, Solve.GridBd 2 1 (partialSymbol s u x n)) :
    Tendsto (roll s u x) atTop (𝓝 (paraErr s u x)) := by
  have hv := hsV.2
  have hc := hv.2.cOn (n := 2) priced
  have hw := hsW.2.2.cOn (n := 2) priced
  have hz := hsW.2.1
  have hs : (bump s u x).Symm := hsW.1.add hsV.1
  have hj : Tendsto (stage s u x) atTop (𝓝 (pulse (bump s u x))) := by
    rw [bump, pulse_add hw hc]
    exact tendsto_const_nhds.add (jc_limit hv)
  have hz' : bump s u x 0 = 0 := by simp [bump, hz, hv.1]
  have hc' : COn 2 (bump s u x) {0}ᶜ := fun y hy => (hw y hy).add (hc y hy)
  have hb y hy : MetricAt 2 (bg u + bump s u x) y :=
    ⟨(hg y hy).reg.add (hc' y hy),
     (hg y hy).symm.mono fun z h i j => congrArg₂ (· + ·) (h i j) (hs z i j), hdet y hy⟩
  have hj' : Tendsto (fun n => nonlinear u (stage s u x n)) atTop
      (𝓝 (nonlinear u (pulse (bump s u x)))) := by
    refine tendsto_pi_nhds.mpr fun y => Tendsto.const_smul ?_ _
    obtain rfl | hy := eq_or_ne y 0
    · apply tendsto_const_nhds.congr'
      refine Eventually.of_forall fun n => ?_
      have h0 : jc (lowSym (DSS.level n)) x.2 0 = 0 := by
        ext ⟨w, i, j⟩
        simp [jc, DSS.op_zero]
      simp [stage, pulse, atx_origin, hz', hz, h0]
    · refine (jump_cont _ _ ?_).tendsto.comp (tendsto_pi_nhds.mp hj y)
      rw [← Pi.add_apply, ← pulse_add (fun z hz => (hg z hz).reg) hc', pulse, zip, met_scale]
      exact Pulse.atx_det (hb y hy)
  have hf : (feed u x).sum = low U x.2 := DSS.sum_dy ok0_30 hv.2 Ktop
  rw [paraErr, hf, ← nonlinear_red hg hz' hc' hs hb]
  exact (hj'.sub tendsto_const_nhds).sub (Solve.op_tendsto _ per_pos ok2_30
    (fun z _ => partial_limit s u x z) tendsto_const_nhds (.of_forall hp)
    (.of_forall fun _ => hv.bd))

theorem closed_f {j : ℝ} (hj : Level j) (r : ℝ) :
    IsClosed {v : Met | FBall j 0 v r} := by
  let A := {v : Met | Gear.Bd per (j+0) v (r * powN (j-0.505))}
  have h : ((4:ℕ):ℝ)/2 < j+0 := by price only [hj.huge]
  have ha : Chart (j+0) id A := ⟨continuousOn_id, _, fun _ h => h⟩
  have b := ha.band h (show 0.505 + 0 < j + 0 by price only [hj.huge])
  have e : {v : Met | FBall j 0 v r} =
      {v ∈ A | Gear.norm per (0.505+0) v ≤ r} := by
    ext v
    exact ⟨fun hv => ⟨hv.hi, hv.lo.le⟩,
      fun hv => ⟨⟨b.has v hv.1, hv.2⟩, hv.1⟩⟩
  rw [e]
  exact b.norm.preimage_isClosed_of_isClosed (Gear.isCompact_bd per_pos h _).isClosed isClosed_Iic

end

variable [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}

theorem limit_event (h : Tune η s u j x) :
    Ev (Tendsto (roll s u x) atTop (𝓝 (paraErr s u x))) := by
  evt [h.reg_h, h.data.sym, h.wave_full.has 30, h.here.bg_metric, h.entry, h.partial_bound]
    with hv hw hw' hg he hp
  exact roll_limit hv ⟨hw.2.2, hw'⟩ hg
    (fun y hy => (he.base.choose_spec.temp y hy).lorentz.det) hp

/-- Error of paralinearization above `U` and cubic expansion below. -/
public theorem Duet.para_err (h : Duet η s u j d z) (i : Probe) :
    F j 0 (run d i (fun k => paraErr s u (z k))) (strict η) := by
  refine F.of_budget (OnBudget.of_test fun e he => ?_)
  have hcost : Ev (∀ n, Ktop ≤ n →
      FBall j 0 (run d i (fun k => roll s u (z k) n)) (powN e * |strict η|)) :=
    Ev.forall_imp.mpr fun _ hn => (h.roll_cost i hn).test he
  evt [hcost, Ev.forall_finite.mpr fun k => limit_event (h.tune k)] with hc hl
  have ht : Tendsto (fun n => run d i (fun k => roll s u (z k) n)) atTop
      (𝓝 (run d i (fun k => paraErr s u (z k)))) := by
    cases i
    · exact hl _
    · exact hl _
    · exact ((hl true).sub (hl false)).const_smul _
  exact (closed_f h.level _).mem_of_tendsto ht (eventually_atTop.2 ⟨Ktop, hc⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
