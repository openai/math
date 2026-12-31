module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Mark
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.Signed
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ledger
import OAI.NumberTheory.Langlands.AllLength

/-!
Selection for B pass. Pair common sector charge = −4 times signed count.
Deficit on a record is charge * rank tally − degree tally.
Signed-count lemma makes aggregate first term small (also at top,
exactly zero); second term lower bounded from combined-trace inequality
on cuts and pre-existing A accuracy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Gap Recording MatchRecord

namespace Second

open Probability.Langlands

abbrev K := Fin 2 × Bool
abbrev Roll (I : Type) := Both (I × K)
abbrev desired : K → Bool := Prod.snd

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable {I σ : Type} [Fintype I]

def common (z : Roll I) : ℝ := -4 * ∑ j, bipolar (z.left j)

variable [Finite σ] (m : Match I σ) {A : Room (I × K) C} (P : A.PairLayers Bool)
variable {l : ℕ}

def mass (X : σ → C) (z : Roll I) := len C (bipro (out m P X z))

variable {X : σ → C} (d : FlagChain (Sb (bipro X)) l)

def rank (z : Roll I) (j : Fin (l+1)) := (len C).sb (printCut m P z (d.cut j))

/-- Input and output degree vectors (A centered, combined trace respectively)
certify total inequality through B-tiles. -/
structure Pays (q : Fin (l+1) → ℝ) (t : Roll I → Fin (l+1) → ℝ) : Prop where
  bot : q 0 = 0
  top : q (Fin.last _) = 0
  lo z : t z 0 = 0
  hi z : t z (Fin.last _) = common z * mass m P X z
  bound z j : t z j ≤ common z * rank m P d z j
  total j : q j * len C A.slot ≤ ∑ z, t z j

variable (s : Fin l → ℝ)

def loss (t : Roll I → Fin (l+1) → ℝ) (z : Roll I) :=
  common z * tally s (rank m P d z) - tally s (t z)

variable {m P d s}

lemma Pays.nonneg {q t} (h : Pays m P d q t) (hp : ∀ i j, (P i j).Valid)
    (hs : Antitone s) (z) : 0 ≤ loss m P d s t z := by
  rw [loss, ← tally_mul]
  refine sub_nonneg.mpr (tally_mono hs ?_ ?_ (h.bound z))
  · rw [h.lo, rank, d.cut_zero, (printCut_ok m hp z).2.1, Length.sb_bot, mul_zero]
  · rw [h.hi, rank, d.cut_last, (printCut_ok m hp z).2.2, Length.sb_top]
    rfl

def whole (X : σ → C) (A : Room (I × K) C) := len C (bipro X ⊗ₒ A.slot)

lemma whole_pos (hx : 0 < len C (bipro X)) (ha : A.Pos) : 0 < whole X A := by
  simp only [whole, Room.slot, len_tObj, len_tAll]
  exact mul_pos hx (mul_pos (Finset.prod_pos (fun _ _ => ha.1 _))
    (Finset.prod_pos (fun _ _ => ha.2 _)))

variable [Nonempty I]

lemma sq_pos : 0 < √(Fintype.card I) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

lemma common_eq (z : Roll I) :
    common z = -(8 * √(Fintype.card I)) * signedCount z := by
  rw [signedCount, show (Fintype.card (I × K) : ℝ) = 2^2 * Fintype.card I by simp [K]; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), common]
  have : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  ring

lemma cancel (hw : 0 < whole X A) (h : Halves m P) :
    ∑ z, common z * mass m P X z = 0 := by
  classical
  let := Fintype.ofFinite σ
  have hc : ∑ z, weight m P X z * signedCount z = 0 := by
    rw [Record.integrate_record X (rep m K) P (labels m K)]
    simp [h.sum_chance, labels, Both.label, expect_signedCount]
  suffices h : _ / whole X A = 0 by exact (div_eq_zero_iff.mp h).resolve_right hw.ne'
  simp_rw [Finset.sum_div, common_eq, mul_div_assoc]
  change (∑ z, -(8 * √(Fintype.card I)) * signedCount z * weight m P X z) = 0
  simp_rw [mul_assoc, mul_comm (signedCount _) (weight ..), ← Finset.mul_sum]
  rw [hc, mul_zero]

variable [LengthComplete C]

omit [Nonempty I] in
lemma paid_rank (hp : ∀ i j, (P i j).Valid) (hs : Antitone s) (z) :
    tally s (rank m P d z) / whole X A =
      weight m P X z * (grade m P (d.score s) z).nmean := by
  rw [grade_mean m d hs hp]
  change _ = (mass m P X z / _) * (tally s (rank m P d z) / mass m P X z)
  by_cases hz : mass m P X z = 0
  · have e : rank m P d z = fun _ => 0 :=
      funext fun _ => le_antisymm ((Length.sb_le ..).trans_eq hz) ((len C).nonneg _)
    simp [e]
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hz]
  rfl

lemma signed_budget (hp : ∀ i j, (P i j).Valid) (hs : Antitone s) (hf : Halves m P)
    {δ : ℝ} (hc : Close m P (d.score s) δ) (hd : 0 ≤ δ) :
    ∑ z, common z * tally s (rank m P d z) / whole X A ≤ 8 * √(Fintype.card I) * δ := by
  simp_rw [common_eq, mul_div_assoc, paid_rank hp hs, mul_assoc,
    mul_left_comm (signedCount _) (weight ..), ← Finset.mul_sum]
  nlinarith only [(abs_le.mp (hc.signed_bound hd hf)).1, sq_pos (I := I)]

lemma budget (hp : ∀ i j, (P i j).Valid) (hs : Antitone s) (hf : Halves m P)
    {δ : ℝ} (hc : Close m P (d.score s) δ) (hd : 0 ≤ δ)
    (hw : 0 < whole X A) {q t} (h : Pays m P d q t)
    (hpre : -(δ * √(Fintype.card I)) * len C (bipro X) ≤ tally s q) :
    ∑ z, loss m P d s t z / whole X A ≤ 9 * √(Fintype.card I) * δ := by
  have hm : -(δ * √(Fintype.card I)) ≤ ∑ z, tally s (t z) / whole X A := by
    rw [← Finset.sum_div, le_div_iff₀ hw, whole, len_tObj, ← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right hpre ((len C).nonneg _))
    rw [mul_comm, ← tally_mul, sum_tally]
    apply tally_mono hs
    · simp only [h.bot,h.lo,mul_zero,Finset.sum_const_zero]
    · simp only [h.top,h.hi,mul_zero,cancel hw hf]
    · intro j
      rw [mul_comm]
      exact h.total _

  simp only [loss, sub_div, Finset.sum_sub_distrib]
  linarith only [hm, signed_budget hp hs hf hc hd]

omit [Tensor C] [TensorMeasured C] in
lemma density [DecidableEq I] {F : Score (Sb (bipro X))} {H n}
    (h : Strong m F n H) {ε : ℝ} (he : 0 ≤ ε) :
    (ε / (2 * H)) * √(Fintype.card I) ≤ ε * √m.r := by
  have hd := h.density
  rw [MatchRecord.density, ← mul_div_assoc, le_div_iff₀ sq_pos, one_mul] at hd
  have hh := mul_pos (by norm_num : (0:ℝ) < 2) (one_pos.trans_le h.one)
  rw [div_mul_eq_mul_div, div_le_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_left hd he]

theorem select [DecidableEq I] (hp : ∀ i j, (P i j).Valid) (hs : Antitone s)
    (hf : Halves m P) {δ : ℝ} (hc : Close m P (d.score s) δ) (hd : 0 ≤ δ)
    (ha : A.Pos) (hx : 0 < len C (bipro X)) {q t} (h : Pays m P d q t)
    (hpre : -(δ * √(Fintype.card I)) * len C (bipro X) ≤ tally s q)
    {c ε H : ℝ} (he : 0 ≤ ε) (hh : 1 ≤ H) (bound : 9 * δ < ε / (2 * H) * c)
    {n : ℕ}
    (hg : c ≤ ∑ z, (good m P (d.score s) desired n H).indicator (weight m P X) z) :
    ∃ z, Strong (outMatch m desired z) ((printChain m d hp z).score s) n H ∧
      loss m P d s t z ≤ ε * √(outMatch m desired z).r * mass m P X z := by
  classical
  have hw := whole_pos hx ha
  have hb := budget hp hs hf hc hd hw h hpre
  let f := ε / (2 * H) * √(Fintype.card I)

  have hf0 : 0 ≤ f := by
    have := one_pos.trans_le hh
    unfold f
    positivity
  have hb' : 9 * √(Fintype.card I) * δ < f * c := by
    unfold f
    linarith only [mul_lt_mul_of_pos_right bound (sq_pos (I := I))]
  rw [indicator_sum] at hg
  obtain ⟨z,hz,_,hz'⟩ := pay (fun z => div_nonneg (h.nonneg hp hs z) hw.le)
    hf0 hg (hb.trans_lt hb')
  have hz : Strong (outMatch m desired z) ((printChain m d hp z).score s) n H := by
    rw [score_print]
    rw [Set.mem_toFinset] at hz
    exact hz
  refine ⟨z,hz, le_trans ?_ (mul_le_mul_of_nonneg_right (density hz he) hz.mass.le)⟩
  change loss m P d s t z / _ ≤ f * (mass m P X z / whole X A) at hz'
  rw [← mul_div_assoc] at hz'
  exact (div_le_div_iff_of_pos_right hw).mp hz'

end Second
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
