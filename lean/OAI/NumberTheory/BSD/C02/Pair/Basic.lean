module

public import OAI.NumberTheory.BSD.C02.Pair.API

import OAI.NumberTheory.RankCircuits.Cash

/-!
# Asymptotics from regularity

First part of the proof of `PairAPI` (its class is **not** assumed).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Bilateral

open Filter Topology

universe u

variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} (B : Bilateral L R)
variable {A A' : Row I} {w w' : Rack C} {r r' : Rack D}
variable {x : L.T w A} {y : R.T r A} {j : ℝ}

/-- Finite upper price at each separation. -/
def Affordable (x : L.T w A) (y : R.T r A) : Prop :=
  ∀ j : ℝ, 0 < j → B.q j x y ≠ ⊤

structure Admissible (x : L.T w A) (y : R.T r A) : Prop where
  left : B.op.Mild x
  right : B.Mild y
  aff : B.Affordable x y
  lower : ∃ b : ℝ, ∀ᶠ j in atTop, b ≤ B.exposure j x y

/-- First-order value for an admissible pair. -/
def d (x : L.T w A) (y : R.T r A) : ℝ :=
  limsup (fun j => B.exposure j x y) atTop

lemma d_origin : B.d (L.o 1 A) y = B.v y := rfl

lemma op_d : B.op.d y x = B.d x y := rfl

/-! ## Costs -/

def escalate (j : ℝ) (c : EReal) : ENNReal := (c / (j : EReal)).exp

lemma Q_escalate : B.Q j x y = escalate j (B.q j x y) := rfl

lemma escalate_coe (j t : ℝ) :
    escalate j (t : EReal) = ENNReal.ofReal (Real.exp (t / j)) := rfl

lemma escalate_add (hj : 0 < j) (c d : EReal) :
    escalate j (c + d) = escalate j c * escalate j d := by
  unfold escalate
  rw [EReal.add_div_of_nonneg_right (by exact_mod_cast hj.le), EReal.exp_add]

lemma escalate_zero (j : ℝ) : escalate j 0 = 1 := by
  rw [escalate, EReal.zero_div, EReal.exp_zero]

lemma escalate_top (hj : 0 < j) : escalate j ⊤ = ⊤ := by
  rw [escalate, EReal.top_div_of_pos_ne_top (by exact_mod_cast hj) (by simp), EReal.exp_top]

lemma escalate_bot (hj : 0 < j) : escalate j ⊥ = 0 := by
  rw [escalate, EReal.bot_div_of_pos_ne_top (by exact_mod_cast hj) (by simp), EReal.exp_bot]

lemma escalate_strictMono (hj : 0 < j) : StrictMono (escalate j) :=
  EReal.exp_strictMono.comp (EReal.strictMono_div_right_of_pos
    (show 0 < (j : EReal) by exact_mod_cast hj) (by simp))

lemma Q_ne_top (hj : 0 < j) :
    B.Q j x y ≠ ⊤ ↔ B.q j x y ≠ ⊤ := by
  rw [Q_escalate, ← escalate_top hj, Ne, (escalate_strictMono hj).injective.eq_iff]

lemma Q_eq_one (hj : 0 < j) :
    B.Q j x y = 1 ↔ B.q j x y = 0 := by
  rw [Q_escalate, ← escalate_zero j, (escalate_strictMono hj).injective.eq_iff]

/-- Positive weight multiplication is strictly monotone. -/
lemma wt_strictMono (a : Atmos I K) (A : Row I) :
    StrictMono (ENNReal.ofReal (Row.wt a.U A) * ·) :=
  fun _ _ => ENNReal.mul_lt_mul_right
    (ENNReal.ofReal_pos.mpr (Row.wt_pos ..)).ne' ENNReal.ofReal_ne_top

lemma P_ne_top (hj : 0 < j) :
    B.P j x y ≠ ⊤ ↔ B.q j x y ≠ ⊤ := by
  have hw := (ENNReal.ofReal_pos.mpr (Row.wt_pos a.U A)).ne'
  rw [← B.Q_ne_top hj, P]
  exact not_congr <| calc
    _ ↔ ENNReal.ofReal (Row.wt a.U A) * B.Q j x y =
        ENNReal.ofReal (Row.wt a.U A) * ⊤ := by rw [ENNReal.mul_top hw]
    _ ↔ _ := (wt_strictMono a A).injective.eq_iff

lemma P_toReal : (B.P j x y).toReal = Row.wt a.U A * B.Qr j x y := by
  rw [P, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Row.wt_pos _ _).le, Qr]

lemma wt_exposure :
    Row.wt a.U A * B.exposure j x y =
      j * ((B.P j x y).toReal - Row.wt a.U A) := by
  rw [P_toReal, exposure]
  ring

variable {B}

lemma Affordable.op (h : B.Affordable x y) : B.op.Affordable y x := h

lemma Affordable.Q (h : B.Affordable x y) (hj : 0 < j) : B.Q j x y ≠ ⊤ :=
  (B.Q_ne_top hj).mpr (h _ hj)

lemma Affordable.P (h : B.Affordable x y) (hj : 0 < j) : B.P j x y ≠ ⊤ :=
  (B.P_ne_top hj).mpr (h _ hj)

lemma affordable_of_Q (h : ∀ {j : ℝ}, 0 < j → B.Q j x y ≠ ⊤) :
    B.Affordable x y :=
  fun _ hj => (B.Q_ne_top hj).mp (h hj)

lemma affordable_of_P (h : ∀ {j : ℝ}, 0 < j → B.P j x y ≠ ⊤) :
    B.Affordable x y :=
  fun _ hj => (B.P_ne_top hj).mp (h hj)

lemma Proper.aff (h : B.Proper y) : B.Affordable (L.o 1 A) y := h

lemma Admissible.op (h : B.Admissible x y) : B.op.Admissible y x :=
  ⟨h.right, h.left, h.aff.op, h.lower⟩

lemma Admissible.good (h : B.Admissible (L.o 1 A) y) : B.Good y :=
  ⟨h.right, h.aff, h.lower⟩

variable {x' : L.T w' A'} {y' : R.T r' A'}

lemma Q_le_iff (hj : 0 < j) :
    B.Q j x y ≤ B.Q j x' y' ↔ B.q j x y ≤ B.q j x' y' :=
  (escalate_strictMono hj).le_iff_le

lemma Q_eq_iff (hj : 0 < j) :
    B.Q j x y = B.Q j x' y' ↔ B.q j x y = B.q j x' y' :=
  (escalate_strictMono hj).injective.eq_iff

lemma P_eq_iff (hj : 0 < j) (hA : Row.wt a.U A = Row.wt a.U A') :
    B.P j x y = B.P j x' y' ↔ B.q j x y = B.q j x' y' := by
  rw [← Q_eq_iff hj, P, P, hA]
  exact (wt_strictMono a A').injective.eq_iff

lemma exposure_le (hj : 0 < j) (h : B.Affordable x' y')
    (hle : B.q j x y ≤ B.q j x' y') :
    B.exposure j x y ≤ B.exposure j x' y' :=
  mul_le_mul_of_nonneg_left (sub_le_sub_right
    (ENNReal.toReal_mono (h.Q hj) ((Q_le_iff hj).mpr hle)) 1) hj.le

lemma Qr_congr (he : B.q j x y = B.q j x' y') :
    B.Qr j x y = B.Qr j x' y' :=
  congrArg (fun z => (escalate j z).toReal) he

lemma exposure_congr (he : B.q j x y = B.q j x' y') :
    B.exposure j x y = B.exposure j x' y' := by
  rw [exposure, exposure, Qr_congr he]

lemma exposure_zero (he : B.q j x y = 0) :
    B.exposure j x y = 0 := by
  rw [exposure, Qr, Q_escalate, he, escalate_zero]
  simp

/-! ## Quadratic estimate for the exponential -/

lemma exp_lower (hj : 0 < j) (b : ℝ) : b ≤ j * (Real.exp (b / j) - 1) := by
  cash [Real.add_one_le_exp (b / j)]

lemma exp_upper (hj : 0 < j) {b : ℝ} (hle : |b| ≤ j) :
    j * (Real.exp (b / j) - 1) ≤ b + b^2 / j := by
  have h := Real.abs_exp_sub_one_sub_id_le (show |b / j| ≤ 1 by cash)
  cash

lemma tendsto_exp_first (b : ℝ) :
    Tendsto (fun j : ℝ => j * (Real.exp (b / j) - 1)) atTop (𝓝 b) := by
  have ht : Tendsto (fun j : ℝ => b + b^2 / j) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add
      (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ) (x := atTop)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht
    ((eventually_gt_atTop 0).mono fun _ hj => exp_lower hj b)
    (((eventually_gt_atTop 0).and (eventually_ge_atTop |b|)).mono fun _ h => exp_upper h.1 h.2)

lemma exposure_le_exp (hj : 0 < j) {b : ℝ} (h : B.q j x y ≤ (b : EReal)) :
    B.exposure j x y ≤ j * (Real.exp (b / j) - 1) := by
  have h' : B.Q j x y ≤ ENNReal.ofReal (Real.exp (b / j)) :=
    (escalate_strictMono hj).monotone h
  apply mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) hj.le
  rw [← ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h'

lemma le_exposure (hj : 0 < j) (ha : B.q j x y ≠ ⊤)
    {b : ℝ} (h : (b : EReal) ≤ B.q j x y) :
    b ≤ B.exposure j x y := by
  have h' : ENNReal.ofReal (Real.exp (b / j)) ≤ B.Q j x y :=
    (escalate_strictMono hj).monotone h
  refine (exp_lower hj b).trans ?_
  apply mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) hj.le
  rw [← ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact ENNReal.toReal_mono ((B.Q_ne_top hj).mpr ha) h'

/-! ## First-order convergence -/

variable [CharZero K] [a.Air] [B.Sound]

lemma Good.adm (h : B.Good y) : B.Admissible (L.o 1 A) y :=
  ⟨B.left.mild_o 1 A, h.mild, h.proper, h.lower⟩

lemma eventually_exposure_le (hx : B.op.Mild x) (hy : B.Mild y)
    (hj : 0 < j) {b : ℝ} (h : B.q j x y < (b : EReal)) :
    ∀ᶠ k in atTop, B.exposure k x y ≤ b := by
  obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real h
  have ht := (tendsto_exp_first c).eventually (ge_mem_nhds (EReal.coe_lt_coe_iff.mp hcb))
  filter_upwards [eventually_gt_atTop 0, Sound.regular hx hy hj hc, ht] with k hk h' he
  exact (exposure_le_exp hk h'.le).trans he

lemma Affordable.upper (h : B.Affordable x y) (hx : B.op.Mild x) (hy : B.Mild y) :
    ∃ b : ℝ, ∀ᶠ j in atTop, B.exposure j x y ≤ b := by
  obtain ⟨b, hb, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (h 1 one_pos))
  exact ⟨_, eventually_exposure_le hx hy one_pos hb⟩

namespace Admissible

lemma le_q (h : B.Admissible x y) (hj : 0 < j) :
    (B.d x y : EReal) ≤ B.q j x y := by
  by_contra! he
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real he
  apply (EReal.coe_lt_coe_iff.mp hb').not_ge
  refine limsup_le_of_le ?_ (eventually_exposure_le h.left h.right hj hb)
  exact IsBoundedUnder.isCoboundedUnder_le (show atTop.IsBoundedUnder (· ≥ ·) _ from h.lower)

lemma le_D (h : B.Admissible x y) (hj : 0 < j) :
    B.d x y ≤ B.exposure j x y :=
  le_exposure hj (h.aff _ hj) (h.le_q hj)

lemma tendsto (h : B.Admissible x y) :
    Tendsto (fun j => B.exposure j x y) atTop (𝓝 (B.d x y)) := by
  refine tendsto_order.mpr ⟨fun _ hb => ?_, fun _ hb => ?_⟩
  · exact (eventually_gt_atTop 0).mono fun _ hj => hb.trans_le (h.le_D hj)
  · exact eventually_lt_of_limsup_lt hb (h.aff.upper h.left h.right)

lemma trend (h : B.Admissible x y) : B.Trend x y (B.d x y) := by
  have hbot {j} (hj : 0 < j) : B.q j x y ≠ ⊥ :=
    ((EReal.bot_lt_coe _).trans_le (h.le_q hj)).ne'
  have hc {j} (hj : 0 < j) : (B.charge j x y : EReal) = B.q j x y :=
    EReal.coe_toReal (h.aff _ hj) (hbot hj)
  have he {j} (hj : 0 < j) :
      B.Qr j x y = Real.exp (B.charge j x y / j) := by
    rw [Qr, B.Q_escalate, ← hc hj, escalate_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hl {j} (hj : 0 < j) : B.d x y ≤ B.charge j x y := by
    rw [← EReal.coe_le_coe_iff, hc hj]
    exact h.le_q hj
  have hu {j} (hj : 0 < j) : B.charge j x y ≤ B.exposure j x y :=
    le_exposure hj (h.aff _ hj) (hc hj).le
  have hlim : Tendsto (fun j => B.charge j x y) atTop (𝓝 (B.d x y)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tendsto
      ((eventually_gt_atTop 0).mono fun _ hj => hl hj)
      ((eventually_gt_atTop 0).mono fun _ hj => hu hj)
  refine {
    q_ne_top hj := h.aff _ hj
    q_ne_bot := hbot
    coe_charge := hc
    ofReal_Qr hj := ENNReal.ofReal_toReal (h.aff.Q hj)
    Qr_pos hj := by rw [he hj]; exact Real.exp_pos _
    Qr_eq := he
    le_charge := hl
    charge_le := hu
    le_exposure := h.le_D
    tendsto_charge := hlim
    tendsto_exposure := h.tendsto
    tendsto_Qr := ?_
  }
  rw [← Real.exp_zero]
  exact (hlim.div_atTop tendsto_id).rexp.congr'
    ((eventually_gt_atTop 0).mono fun _ hj => (he hj).symm)

end Admissible

lemma Good.trend (h : B.Good y) : B.Trend (L.o 1 A) y (B.v y) :=
  h.adm.trend

/-! ## Calculus on affordable pairs -/

section

omit [CharZero K] [a.Air] [B.Sound]

lemma Affordable.of_le (h : B.Affordable x y)
    (hle : ∀ {j : ℝ}, 0 < j → B.q j x' y' ≤ B.q j x y) :
    B.Affordable x' y' :=
  fun _ hj => ne_top_of_le_ne_top (h _ hj) (hle hj)

lemma Affordable.congr (h : B.Affordable x y)
    (he : ∀ {j : ℝ}, 0 < j → B.q j x' y' = B.q j x y) :
    B.Affordable x' y' :=
  h.of_le (fun hj => (he hj).le)

lemma Admissible.of_le (h : B.Admissible x y)
    (hx' : B.op.Mild x') (hy' : B.Mild y') (ha : B.Affordable x' y')
    (hle : ∀ {j : ℝ}, 0 < j → B.q j x y ≤ B.q j x' y') :
    B.Admissible x' y' := by
  obtain ⟨b, hb⟩ := h.lower
  refine ⟨hx', hy', ha, b, ?_⟩
  filter_upwards [hb, eventually_gt_atTop 0] with j hb hj
  exact hb.trans (exposure_le hj ha (hle hj))

lemma Admissible.congr (h : B.Admissible x y)
    (hx' : B.op.Mild x') (hy' : B.Mild y')
    (he : ∀ {j : ℝ}, 0 < j → B.q j x' y' = B.q j x y) :
    B.Admissible x' y' :=
  h.of_le hx' hy' (h.aff.congr he) fun hj => (he hj).ge

lemma admissible_of_tendsto (hx : B.op.Mild x) (hy : B.Mild y) (ha : B.Affordable x y)
    {b : ℝ} (h : Tendsto (fun j => B.exposure j x y) atTop (𝓝 b)) :
    B.Admissible x y :=
  let ⟨_, hc⟩ := exists_lt b
  ⟨hx, hy, ha, _, h.eventually (le_mem_nhds hc)⟩

lemma d_eq_of_tendsto {b : ℝ} (h : Tendsto (fun j => B.exposure j x y) atTop (𝓝 b)) :
    B.d x y = b :=
  h.limsup_eq

lemma d_congr (he : ∀ {j : ℝ}, 0 < j → B.q j x y = B.q j x' y') :
    B.d x y = B.d x' y' :=
  limsup_congr ((eventually_gt_atTop 0).mono fun _ hj => exposure_congr (he hj))

end

lemma admissible_d_le (h : B.Admissible x y) (h' : B.Admissible x' y')
    (hle : ∀ {j : ℝ}, 0 < j → B.q j x y ≤ B.q j x' y') :
    B.d x y ≤ B.d x' y' :=
  le_of_tendsto_of_tendsto h.tendsto h'.tendsto
    ((eventually_gt_atTop 0).mono fun _ hj => exposure_le hj h'.aff (hle hj))

variable (B)

lemma origin (hj : 0 < j) (w r A) : B.q j (L.o w A) (R.o r A) = 0 :=
  Sound.origin hj w r A

omit [CharZero K] [a.Air] [B.Sound] in
lemma d_zero_of_q (hz : ∀ {j : ℝ}, 0 < j → B.q j x y = 0) : B.d x y = 0 :=
  d_eq_of_tendsto <| tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun _ hj => (exposure_zero (hz hj)).symm)

lemma admissible_o (w r A) : B.Admissible (L.o w A) (R.o r A) :=
  ⟨B.left.mild_o w A, B.right.mild_o r A,
    fun _ hj => by simp [B.origin hj],
    0, (eventually_gt_atTop 0).mono fun _ hj => (exposure_zero (B.origin hj ..)).ge⟩

lemma good_o (r A) : B.Good (R.o r A) :=
  (B.admissible_o 1 r A).good

lemma d_o (w r A) : B.d (L.o w A) (R.o r A) = 0 :=
  B.d_zero_of_q (fun hj => B.origin hj ..)

lemma v_o (r A) : B.v (R.o r A) = 0 := B.d_o ..

lemma mono (hj : 0 < j) {x' : L.T w A} {y' : R.T r A} (hx : x ≤ x') (hy : y ≤ y') :
    B.q j x y ≤ B.q j x' y' :=
  (B.right.mono hj x hy).trans (B.left.mono hj y' hx)

variable {B}

lemma v_mono {z : R.T r A} (hy : B.Good y) (hz : B.Good z) (hle : y ≤ z) :
    B.v y ≤ B.v z :=
  admissible_d_le hy.adm hz.adm (fun hj => B.right.mono hj _ hle)

lemma Affordable.mono {x' : L.T w A} {y' : R.T r A}
    (h : B.Affordable x' y') (hx : x ≤ x') (hy : y ≤ y') :
    B.Affordable x y :=
  h.of_le (fun hj => B.mono hj hx hy)

lemma Proper.mono {z : R.T r A} (h : B.Proper z) (hy : y ≤ z) :
    B.Proper y :=
  h.aff.mono le_rfl hy

lemma Affordable.via (h : B.Affordable x y) (e : Rack.Iso r r') :
    B.Affordable x (R.via e y) :=
  h.congr fun hj => B.right.via hj ..

lemma Proper.via (h : B.Proper y) (e : Rack.Iso r r') :
    B.Proper (R.via e y) :=
  h.aff.via e

lemma Admissible.via (h : B.Admissible x y) (e : Rack.Iso r r') :
    B.Admissible x (R.via e y) :=
  h.congr h.left (B.right.mild_via e h.right) (fun hj => B.right.via hj ..)

lemma Good.via (h : B.Good y) (e : Rack.Iso r r') :
    B.Good (R.via e y) :=
  (h.adm.via e).good

lemma v_via (e : Rack.Iso r r') : B.v (R.via e y) = B.v y :=
  d_congr fun hj => B.right.via hj ..

variable (B)

lemma Qr_via (hj : 0 < j) (e : Rack.Iso r r') (x : L.T w A) (y : R.T r A) :
    B.Qr j x (R.via e y) = B.Qr j x y :=
  Qr_congr (B.right.via hj ..)

/-! ## Shift -/

lemma Q_shift (hj : 0 < j) (x : L.T w A) (y : R.T r A) (s : ℝ) :
    B.Q j x (R.shift y s) = B.Q j x y * ENNReal.ofReal (Real.exp (s / j)) := by
  rw [Q_escalate, B.right.shift hj, escalate_add hj]
  rfl

lemma Qr_shift (hj : 0 < j) (x : L.T w A) (y : R.T r A) (s : ℝ) :
    B.Qr j x (R.shift y s) = B.Qr j x y * Real.exp (s / j) := by
  rw [Qr, Q_shift _ hj, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Qr]

lemma exposure_shift (hj : 0 < j) (x : L.T w A) (y : R.T r A) (s : ℝ) :
    B.exposure j x (R.shift y s) =
      Real.exp (s / j) * B.exposure j x y + j * (Real.exp (s / j) - 1) := by
  rw [exposure, Qr_shift _ hj, exposure]
  ring

lemma exposure_shift_left (hj : 0 < j) (x : L.T w A) (s : ℝ) (y : R.T r A) :
    B.exposure j (L.shift x s) y =
      Real.exp (s / j) * B.exposure j x y + j * (Real.exp (s / j) - 1) :=
  B.op.exposure_shift hj y x s

variable {B}

lemma Affordable.shift (h : B.Affordable x y) (s : ℝ) :
    B.Affordable x (R.shift y s) := by
  refine affordable_of_Q (fun hj => ?_)
  rw [B.Q_shift hj]
  exact ENNReal.mul_ne_top (h.Q hj) ENNReal.ofReal_ne_top

lemma Proper.shift (h : B.Proper y) (s : ℝ) :
    B.Proper (R.shift y s) :=
  h.aff.shift s

lemma Admissible.tendsto_shift (h : B.Admissible x y) (s : ℝ) :
    Tendsto (fun j => B.exposure j x (R.shift y s)) atTop (𝓝 (B.d x y + s)) := by
  have ht : Tendsto (fun j => Real.exp (s / j)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    exact (tendsto_const_nhds.div_atTop tendsto_id).rexp
  rw [← one_mul (B.d x y)]
  exact ((ht.mul h.tendsto).add (tendsto_exp_first s)).congr'
    ((eventually_gt_atTop 0).mono fun _ hj => (B.exposure_shift hj x y s).symm)

lemma Admissible.shift (h : B.Admissible x y) (s : ℝ) :
    B.Admissible x (R.shift y s) :=
  admissible_of_tendsto h.left (B.right.mild_post _ h.right)
    (h.aff.shift s) (h.tendsto_shift s)

lemma Admissible.d_shift (h : B.Admissible x y) (s : ℝ) :
    B.d x (R.shift y s) = B.d x y + s :=
  d_eq_of_tendsto (h.tendsto_shift s)

lemma Good.v_shift (h : B.Good y) (s : ℝ) :
    B.v (R.shift y s) = B.v y + s :=
  h.adm.d_shift s

/-! ## Tensor -/

lemma Q_ten (hj : 0 < j)
    (h : B.q j x y ≠ ⊤ ∨ B.q j x' y' ≠ ⊥)
    (h' : B.q j x y ≠ ⊥ ∨ B.q j x' y' ≠ ⊤) :
    B.Q j (L.ten x x') (R.ten y y') = B.Q j x y * B.Q j x' y' := by
  rw [Q_escalate, Sound.ten hj x x' y y' h h', escalate_add hj]
  rfl

lemma Affordable.ten (h : B.Affordable x y) (h' : B.Affordable x' y') :
    B.Affordable (L.ten x x') (R.ten y y') := by
  refine affordable_of_Q (fun hj => ?_)
  rw [Q_ten hj (.inl (h _ hj)) (.inr (h' _ hj))]
  exact ENNReal.mul_ne_top (h.Q hj) (h'.Q hj)

lemma Affordable.Qr_ten (h : B.Affordable x y) (h' : B.Affordable x' y') (hj : 0 < j) :
    B.Qr j (L.ten x x') (R.ten y y') = B.Qr j x y * B.Qr j x' y' := by
  rw [Qr, Q_ten hj (.inl (h _ hj)) (.inr (h' _ hj)), ENNReal.toReal_mul]
  rfl

lemma Affordable.exposure_ten (h : B.Affordable x y) (h' : B.Affordable x' y') (hj : 0 < j) :
    B.exposure j (L.ten x x') (R.ten y y') =
      B.exposure j x y * B.Qr j x' y' + B.exposure j x' y' := by
  rw [exposure, h.Qr_ten h' hj, exposure, exposure]
  ring

lemma Admissible.tendsto_ten (h : B.Admissible x y) (h' : B.Admissible x' y') :
    Tendsto (fun j => B.exposure j (L.ten x x') (R.ten y y')) atTop
      (𝓝 (B.d x y + B.d x' y')) := by
  rw [← mul_one (B.d x y)]
  exact ((h.tendsto.mul h'.trend.tendsto_Qr).add h'.tendsto).congr'
    ((eventually_gt_atTop 0).mono fun _ hj => (h.aff.exposure_ten h'.aff hj).symm)

lemma Admissible.ten (h : B.Admissible x y) (h' : B.Admissible x' y') :
    B.Admissible (L.ten x x') (R.ten y y') :=
  admissible_of_tendsto (B.left.mild_ten h.left h'.left)
    (B.right.mild_ten h.right h'.right)
    (h.aff.ten h'.aff) (h.tendsto_ten h')

lemma Admissible.d_ten (h : B.Admissible x y) (h' : B.Admissible x' y') :
    B.d (L.ten x x') (R.ten y y') = B.d x y + B.d x' y' :=
  d_eq_of_tendsto (h.tendsto_ten h')

lemma q_origin_ten (B : Bilateral L R) [B.Sound] (hj : 0 < j)
    (z : R.T r (A * A')) :
    B.q j (L.o 1 (A * A')) z = B.q j (L.ten (L.o 1 A) (L.o 1 A')) z := by
  rw [L.ten_o, ← L.via_o (Rack.Iso.rightUnit 1)]
  exact B.left.via hj ..

lemma Proper.ten (h : B.Proper y) (h' : B.Proper y') :
    B.Proper (R.ten y y') :=
  (h.aff.ten h'.aff).congr (fun hj => B.q_origin_ten hj _)

lemma Good.ten (h : B.Good y) (h' : B.Good y') :
    B.Good (R.ten y y') :=
  ((h.adm.ten h'.adm).congr (B.left.mild_o ..)
    (B.right.mild_ten h.mild h'.mild) (fun hj => B.q_origin_ten hj _)).good

lemma Good.v_ten (h : B.Good y) (h' : B.Good y') :
    B.v (R.ten y y') = B.v y + B.v y' :=
  (d_congr (fun hj => B.q_origin_ten hj _)).trans (h.adm.d_ten h'.adm)

/-! ## Direct sum -/

section Sum

variable {z : L.T w A'} {v : R.T r A'}

lemma Affordable.sum (m : Row.Match a.U A A') (h : B.Affordable x y) (h' : B.Affordable z v) :
    B.Affordable (L.sum x z) (R.sum y v) := by
  refine affordable_of_P (fun hj => ?_)
  rw [Sound.sum hj m]
  exact ENNReal.add_ne_top.mpr ⟨h.P hj, h'.P hj⟩

lemma Affordable.exposure_sum (m : Row.Match a.U A A')
    (h : B.Affordable x y) (h' : B.Affordable z v) (hj : 0 < j) :
    B.exposure j (L.sum x z) (R.sum y v) =
      Row.prop a.U A A' * B.exposure j x y + Row.prop a.U A' A * B.exposure j z v := by
  rw [Row.prop_eq_iff, wt_exposure, wt_exposure, wt_exposure, m.wt_add,
    Sound.sum hj m, ENNReal.toReal_add (h.P hj) (h'.P hj)]
  ring

lemma Admissible.tendsto_sum (m : Row.Match a.U A A')
    (h : B.Admissible x y) (h' : B.Admissible z v) :
    Tendsto (fun j => B.exposure j (L.sum x z) (R.sum y v)) atTop
      (𝓝 (Row.prop a.U A A' * B.d x y + Row.prop a.U A' A * B.d z v)) :=
  ((h.tendsto.const_mul _).add (h'.tendsto.const_mul _)).congr'
    ((eventually_gt_atTop 0).mono fun _ hj => (h.aff.exposure_sum m h'.aff hj).symm)

lemma Admissible.sum (m : Row.Match a.U A A')
    (h : B.Admissible x y) (h' : B.Admissible z v) :
    B.Admissible (L.sum x z) (R.sum y v) :=
  admissible_of_tendsto (B.left.mild_sum h.left h'.left)
    (B.right.mild_sum h.right h'.right)
    (h.aff.sum m h'.aff) (h.tendsto_sum m h')

lemma Admissible.d_sum (m : Row.Match a.U A A')
    (h : B.Admissible x y) (h' : B.Admissible z v) :
    B.d (L.sum x z) (R.sum y v) =
      Row.prop a.U A A' * B.d x y + Row.prop a.U A' A * B.d z v :=
  d_eq_of_tendsto (h.tendsto_sum m h')

end Sum

end OAI.NumberTheory.BSD.C02.Bilateral
