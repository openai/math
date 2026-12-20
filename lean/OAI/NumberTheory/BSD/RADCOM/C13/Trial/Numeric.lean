module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Markers
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap

/-!
# Selecting cheap cone thresholds
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

/-! ### Common range calculations

`s` is slack for enlarging vertical width. Take tail thresholds
`s/6` (vertical), `A/2` (horizontal).
-/

variable {d n : ℕ} {p : Fin d → Post n}
    {B : Box} {w A s a c : ℚ} {L r : ℝ} {N : ℕ}

structure Plan (d : ℕ) (B : Box) (w A s a c : ℚ) (L r : ℝ) (N : ℕ) : Prop where
  dp : 0 < d
  height : 0 < B.h
  Ap : 0 < A
  slack : (B.nuLo * s) ∈ Set.Icc (2 * (A : ℝ)) (3 * (A : ℝ))
  vertical : A ≤ B.nuLo * w
  wide : (d : ℝ) * A ≤ B.nuLo * a
  horiz : c ∈ Set.Icc A (2 * A)
  slope : B.nuHi ≤ L
  rp : 0 < r
  small : r ≤ (A : ℝ)/100
  depth : 8 * B.nuLo * d * a ≤ 2^N * r

namespace Plan

variable (h : Plan d B w A s a c L r N)
include h

lemma pos : (0:ℝ) < A := Rat.cast_pos.mpr h.Ap
lemma one : (1:ℝ) ≤ d := by exact_mod_cast h.dp

lemma sp : 0 < s := by
  have := (mul_pos (by norm_num) h.pos).trans_le h.slack.1
  exact Rat.cast_pos.mp (pos_of_mul_pos_right this B.nuLo_pos.le)

lemma tail_v {v : ℚ} (hv : A ≤ B.nuLo * v) : s/6 < v := by
  rw [← Rat.cast_lt (K := ℝ), ← mul_lt_mul_iff_right₀ B.nuLo_pos]
  push_cast
  linarith only [h.pos, h.slack.2, hv]

lemma tail_max : ((s/6 : ℚ) : ℝ) ≤ 2 * A / B.nuLo := by
  push_cast
  apply (le_div_iff₀' B.nuLo_pos).mpr
  linarith only [h.pos, h.slack.2]

lemma wide' : A ≤ B.nuLo * a :=
  (le_mul_of_one_le_left h.pos.le h.one).trans h.wide

lemma tw : s/6 < w := h.tail_v h.vertical
lemma ta : s/6 < a := h.tail_v h.wide'
lemma tA : A/2 < A := half_lt_self h.Ap
lemma tc : A/2 < c := h.tA.trans_le h.horiz.1

lemma ap : 0 < a := (div_pos h.sp (by norm_num)).trans h.ta
lemma cp : 0 < c := h.Ap.trans_le h.horiz.1

lemma safe {e : ℝ} (he : 0 < e) (her : e ≤ r) : Safe B (s/6) (A/2) e L := by
  have hs := h.sp
  have ha := h.Ap
  refine ⟨by positivity, by positivity, h.slope, he, ?_⟩
  push_cast
  refine lt_of_lt_of_le ?_ (half_min_le_cap (by positivity) (by positivity) _)
  rw [lt_div_iff₀ (by norm_num), lt_min_iff]
  rw [show Real.exp B.lo = B.nuLo from rfl]
  constructor <;> linarith only [h.pos, her.trans h.small, h.slack.1]

lemma depth_ok : B.nuHi * ((d : ℝ) * (a + (s : ℝ))) ≤ 2^N * r := by
  have hs := h.sp
  have ha := h.ap
  have le : a + (s : ℝ) ≤ 4 * (a : ℝ) :=
    (mul_le_mul_iff_right₀ B.nuLo_pos).mp (by linarith only [h.slack.2, h.wide'])
  apply le_trans _ h.depth
  calc
    _ ≤ (2 * B.nuLo) * ((d : ℝ) * (4 * a)) := by
      gcongr; exact B.nuHi_lt_two_mul_nuLo.le
    _ = _ := by ring

lemma params (hp : Spread p) :
    CostParams (Y d) (Y d) (zs p) (mate p) B
      (vw d a) (vw d (a+s)) (hw p c) L r N where
  left := Finset.Subset.refl _
  nonempty := Y_nonempty h.dp
  bij := mate_bij hp
  axes := (frames_valid p).color_mark
  height := h.height
  dp := vw_dp h.ap
  enlarged := vw_dp (add_pos h.ap h.sp)
  horiz := hw_dp hp h.cp
  slope := h.slope
  pos := h.rp
  small i hi := by
    rw [vw_diag _ hi, hw_diag hp _ (mate_mem p hi)]
    exact (le_div_iff₀' (by norm_num)).mpr ((h.safe h.rp le_rfl).small_mono
      (Rat.cast_le.mpr h.ta.le) (Rat.cast_le.mpr h.tc.le) le_rfl).le
  wide i hi := by
    rw [vw_diag _ hi, hw_diag hp _ (mate_mem p hi), vw_diag _ hi, Rat.cast_add]
    have : (c : ℝ) ≤ 2 * A := by exact_mod_cast h.horiz.2
    exact add_le_add le_rfl ((div_le_iff₀' B.nuLo_pos).mpr (this.trans h.slack.1))
  fixed _ hi hn := False.elim (hn hi)
  depth := by
    rw [Finset.sum_congr rfl (fun _ hi => vw_diag _ hi), Finset.sum_const,
      card_Y, nsmul_eq_mul, Rat.cast_add]
    exact h.depth_ok

lemma ratio : (∏ i ∈ Y d, (vw d (a+s)).diagonal i / (vw d a).diagonal i) ≤ Real.exp 3 := by
  have hd := h.one
  have ha := h.ap
  have hs := h.sp
  rw [Finset.prod_congr rfl (fun _ hi => congrArg₂ (· / ·) (vw_diag _ hi) (vw_diag _ hi)),
    Finset.prod_const, card_Y, Rat.cast_add]
  calc
    _ ≤ (Real.exp (3 / d))^d := by
      gcongr
      apply le_trans _ (Real.add_one_le_exp _)
      rw [add_div, div_self (by positivity), add_comm _ 1, add_le_add_iff_left]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      apply (mul_le_mul_iff_right₀ B.nuLo_pos).mp
      linarith only [h.wide, mul_le_mul_of_nonneg_right h.slack.2 (Nat.cast_nonneg (α := ℝ) d)]
    _ = _ := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

end Plan

def factor (K : ℝ) := 10000 * (K + 1) * Real.exp 3

lemma factor_nn {K : ℝ} (k : 0 ≤ K) : 0 ≤ factor K := by unfold factor; positivity

abbrev need (B : Box) (r : ℝ) (N : ℕ) (F : ℝ) :=
  F + (B.nuLo * B.h / B.ell + r) * ((N : ℝ) + 1)^2

lemma need_nn {F} (nn : 0 ≤ F) (hr : 0 < r) : 0 ≤ need B r N F := by
  have := B.h_nonneg
  unfold need
  positivity

lemma Plan.bound (h : Plan d B w A s a c L r N) {K F} (k : 0 ≤ K) (nn : 0 ≤ F) :
    costBound K (Y d) B (vw d a) (vw d (a+s)) r N F ≤ factor K * need B r N F :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.ratio (by positivity))
    (need_nn nn h.rp)

/-! ### Plans for the two applications -/

lemma slack (B : Box) (hp : 0 < A) :
    ∃ s : ℚ, (B.nuLo * s) ∈ Set.Icc (2 * (A : ℝ)) (3 * (A : ℝ)) := by
  obtain ⟨s,h,g⟩ := exists_rat_btwn
    (show 2 * A / B.nuLo < 3 * A / B.nuLo by gcongr; norm_num)
  exact ⟨s, ((div_lt_iff₀' B.nuLo_pos).mp h).le, ((lt_div_iff₀' B.nuLo_pos).mp g).le⟩

lemma unary_plan (hp : 0 < A) (ht : 0 < B.h) (low : B.nuLo = A) :
    ∃ s, Plan 1 B 1 A s 1 A (2 * A) (A/100) 10 := by
  obtain ⟨s,h⟩ := slack B hp
  refine ⟨s, ?_, ht, hp, h, ?_, ?_, ⟨le_rfl, ?_⟩, ?_, ?_, le_rfl, ?_⟩
  · decide
  · simp [low]
  · simp [low]
  · linarith
  · rw [← low]; exact B.nuHi_lt_two_mul_nuLo.le
  · positivity
  · rw [low]
    push_cast
    linarith only [Rat.cast_pos (K := ℝ) |>.mpr hp]

lemma amplify_plan (dp : 0 < d) (ht : 0 < B.h) (hp : 0 < A)
    (sl : B.nuHi ≤ L) (hr : 0 < r) (sm : r ≤ (A : ℝ) / 100)
    (depth : 10^10 * (d : ℝ)^3 * A ≤ 2^N * r)
    (large : Amp.threshold d A B.nuLo ≤ w)
    (ch : Amp.Choice d B.nuLo w A a c) :
    ∃ s, Plan d B w A s a c L r N := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast dp
  have ha : (0:ℝ) ≤ A := by positivity
  have big : (d : ℝ) * A ≤ 10^8 * (d : ℝ)^2 * A :=
    mul_le_mul_of_nonneg_right ((le_self_pow₀ hd (by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) ha
  obtain ⟨s,h⟩ := slack B hp
  refine ⟨s, dp, ht, hp, h, ?_, ?_, ⟨ch.h_lo, ?_⟩, sl, hr, sm, ?_⟩
  · exact (le_mul_of_one_le_left ha hd).trans (big.trans ((div_le_iff₀' B.nuLo_pos).mp large))
  · exact big.trans ((div_le_iff₀' B.nuLo_pos).mp ch.v_lo)
  · apply ch.h_hi.trans (mul_le_mul_of_nonneg_right _ hp.le)
    have : (1:ℚ) ≤ d := by exact_mod_cast dp
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
      (show (1:ℚ) ≤ 20 * d by linarith only [this])]
  · apply le_trans _ depth
    have hi := ch.v_hi
    rw [Amp.threshold, ← mul_div_assoc, le_div_iff₀ B.nuLo_pos] at hi
    linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) d),
      show 0 ≤ (d : ℝ)^3 * A by positivity]

/-! ### Scalar bounds -/

def unaryK (E : Curve) (K : ℝ) :=
  10^7 * factor K * (E.jetRate 0 + 200)

lemma unary_flux (E : Curve) {K C : ℝ} (k : 0 ≤ K) (hu : unaryK E K ≤ C)
    {p : Fin 1 → Post n} (hp : Spread p) (thin : B.h ≤ B.ell) (low : B.nuLo = A)
    (h : Plan 1 B 1 A s 1 A (2 * A) (A/100) 10) :
    (A : ℝ)/100 * costBound K (Y 1) B (vw 1 1) (vw 1 (1+s)) (A/100) 10
        (horizontalFee E (hw p A) (zs p) 0) ≤
      (0.001000001 * (A : ℝ) - 0.001 * A) * (C * A) := by
  have eq : horizontalFee E (hw p A) (zs p) 0 = A * E.jetRate 0 := by
    change ∑ i ∈ zs p, (hw p A).diagonal i * E.jetRate 0 = _
    rw [Finset.sum_congr rfl (fun _ hi =>
      congrArg₂ (· * ·) (hw_diag hp _ hi)
        (show _ = E.jetRate 0 from rfl)), Finset.sum_const, card_zs hp, one_smul]
  have pos := h.pos
  have le : B.nuLo * B.h / B.ell ≤ A := by
    rw [low, div_le_iff₀ B.ell_pos]
    gcongr
  have need_le : need B (A/100) 10 (A * E.jetRate 0) ≤ A * (E.jetRate 0 + 200) := by
    unfold need
    push_cast
    linarith only [pos, le]
  rw [eq]
  calc
    _ ≤ (A : ℝ)/100 * (factor K * (A * (E.jetRate 0 + 200))) :=
      mul_le_mul_of_nonneg_left ((h.bound k (mul_nonneg pos.le (E.jetRate_nonneg _))).trans
        (mul_le_mul_of_nonneg_left need_le (factor_nn k))) h.rp.le
    _ = (0.001000001 * (A : ℝ) - 0.001 * A) * (unaryK E K * A) := by unfold unaryK; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu pos.le)
      linarith only [pos]

lemma amplify_flux {K C : ℝ} (k : 0 ≤ K) (hc : 4 * factor K ≤ C)
    (h : Plan d B w A s a c L r N) {F} (nn : 0 ≤ F) :
    r * costBound K (Y d) B (vw d a) (vw d (a+s)) r N F ≤
      (r - r/2) * (C * need B r N F / 2) :=
  calc
    _ ≤ r * (factor K * need B r N F) := mul_le_mul_of_nonneg_left (h.bound k nn) h.rp.le
    _ = (r - r/2) * ((4 * factor K) * need B r N F / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (need_nn nn h.rp)) (by norm_num))
      (by linarith only [h.rp])

/-! ### Use of average estimates -/

open MeasureTheory Filter

variable {D : Coh}

lemma pick {J F x y : ℝ} {X : D.C.Ob} {U : ℝ → D.G.Cut} {P : ℝ → Prop}
    (mean : D.MeanFee r X U (J * D.r X))
    (ae : ∀ᵐ e ∂(volume.restrict (Set.Ioc 0 r)), P e)
    (le : r * J ≤ (y - x) * F) (hx : 0 ≤ x) (hy : y ≤ r) (lt : x < y) :
    ∃ e ∈ Set.Ioo x y, 0 < e ∧ e ≤ r ∧ P e ∧ CostLE X (U e) F := by
  have scale : r * (J * D.r X) ≤ (y - x) * (F * D.r X) := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right le (D.r_nonneg X)
  obtain ⟨e,he,pe,b⟩ := mean.select hx hy lt ae scale
  exact ⟨e,he,hx.trans_lt he.1,he.2.le.trans hy,pe,b.reg,b.le⟩

lemma horizontal_congr {Λ : Type*} (X : D.G.Ob) {f g : ℕ → Λ → ℝ → D.G.Cut} {Z}
    (h : ∀ i ∈ Z, f i = g i) : X.horizontal f Z = X.horizontal g Z := by
  funext k t
  have eq : (fun d : ℕ → ℝ => fjoin ⊥ Z fun i => f i (k i) (d i)) =
      fun d => fjoin ⊥ Z fun i => g i (k i) (d i) := by
    funext d
    exact fjoin_congr fun i hi => by rw [h i hi]
  unfold Sheet.Ob.horizontal
  rw [eq]

variable [D.Coords] {Ps : GoodSet} [D.RRegular Ps]

lemma fee_literal [MarkerAPI] {T : Tower} [T.Laws] [T.CoreBridge]
    {M : Mix T D n} [M.Core] [M.Energy] [M.Transfer]
    (q : PacketRF D Ps T.E) (h : Plan d B w A s a c L r N) (hp : Spread p)
    {S} {ι : Type} {u : Finset ι} {τ U F}
    (bud : Budget M (zs p) A S u τ U r F) {e} (he : e ∈ Set.Icc 0 r) :
    D.Fee (D.horiz T.E (hw p c) * S)
      ((raw p q a c).horizontalTest (zs p) (D.η.ob S) u τ U e)
      (F * D.r (D.horiz T.E (hw p c) * S)) := by
  have k := bud c h.horiz e he
  rw [← hw_eq hp] at k
  dsimp only at k
  rw [show M.obj ⟨zs p, ∅⟩ (hw p c) = _ from literal M p c] at k
  unfold Sheet.Ob.horizontalTest at k
  rw [horizontal_congr _ (fun _ hi => literal_packet hp M h.cp hi)] at k
  exact ⟨k.reg, k.le⟩

public theorem numeric [CostTheory] [Amp.Service] [MarkerAPI] : Numeric := by
  constructor
  intro T _ _ D _ _ _ Ps _ n M _ _ _ K k
  let C := max 1 (max (unaryK T.E K) (4 * factor K))
  have unaryC : unaryK T.E K ≤ C := le_max_of_le_right (le_max_left ..)
  have ampC : 4 * factor K ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨C, le_max_left .., ?_⟩
  intro good d p q R l w A dp hp full retro _ Ap law freight
  refine ⟨law, ?_, ?_⟩
  · rintro rfl rfl B ht thin low
    obtain ⟨s,h⟩ := unary_plan Ap ht low
    have est := CostTheory.cone good full retro (h.params hp) 0
    obtain ⟨e,he,he₀,her,-,cheap⟩ := pick est (Eventually.of_forall (fun _ => True.intro))
      (unary_flux T.E k unaryC hp thin low h) (by positivity)
      (by linarith only [h.pos]) (by linarith only [h.pos])
    refine ⟨e,he,?_⟩
    rw [← Pairing.offset_zero]
    exact freight.single ht (h.safe he₀ her) h.tw h.tA cheap
  · intro B S ι u τ U r F L N ht slope spectator rank cuts rp small nn bud depth large
    obtain ⟨a,c,ch⟩ := Amp.Service.exists_choice dp B.nuLo_pos Ap large
    obtain ⟨s,h⟩ := amplify_plan dp ht Ap slope rp small depth large ch
    have prm := h.params hp
    have est := CostTheory.paired good full retro prm spectator cuts nn
      (τ := τ) (fun _ he => fee_literal q h hp bud he)
    have ae : ∀ᵐ e ∂(volume.restrict (Set.Ioc 0 r)), ∀ j ∈ u,
        D.Reg (basis p R T.E B a c) (cone p (raw p q a c) B e L (τ j)) :=
      (eventually_all_finset u).mpr fun j _ =>
        (CostTheory.cone good full retro prm (τ j)).ae_reg
    obtain ⟨e,he,he₀,her,reg,cheap⟩ := pick est ae (amplify_flux k ampC h nn)
      (by positivity) le_rfl (half_lt_self rp)
    have result := freight.amplify ht (h.safe he₀ her) h.tw h.tA h.tail_max ch
      h.ta h.tc spectator rank cuts reg cheap
    rw [mul_div_cancel₀ _ (by norm_num)] at result
    exact ⟨e, he, result⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
