module
public import OAI.NumberTheory.HeckeWeil.EN.Tag
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Rare
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.BookData
open OAI.NumberTheory.HeckeWeil Ent Information
open Finset Filter Real
open scoped Classical BigOperators

section

variable {A B : Type} [Fintype A] [Nonempty A]

def factor (f : A → B) (h t : ℝ) (a : A) :=
  exp (t * (-log (mass f (f a)) - h))

lemma moment (f : A → B) {h : ℝ} (hh : info f < h) :
    ∃ t : ℝ, 0 < t ∧ (𝔼 a, factor f h t a) < 1 := by
  let g (a : A) := -log (mass f (f a)) - h
  have der : HasDerivAt (fun t => 𝔼 a, factor f h t a) (𝔼 a, g a) 0 := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    apply HasDerivAt.div_const
    refine HasDerivAt.fun_sum (A := fun a t => exp (t * g a)) (fun a _ => ?_)
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (g a)).exp
  have dn : (𝔼 a, g a) < 0 := by
    simpa [g, expect_sub_distrib, info_eq_expect] using sub_neg.mpr hh
  obtain ⟨t, he, ht⟩ := ((der.tendsto_slope_zero_right.eventually
    (gt_mem_nhds dn)).and eventually_mem_nhdsWithin).exists
  change 0 < t at ht
  change t⁻¹ * (_ - _) < 0 at he
  have hz : (𝔼 a, factor f h 0 a) = 1 := by simp [factor]
  rw [hz, zero_add] at he
  exact ⟨t, ht, sub_neg.mp (neg_of_mul_neg_right he (by positivity))⟩

variable {ι : Type} [Fintype ι]

def Good (f : A → B) (h : ℝ) (b : ι → B) : Prop :=
  1 ≤ exp (Fintype.card ι * h) * ∏ i, mass f (b i)

lemma good_card [Fintype B] (f : A → B) (h : ℝ) :
    (Nat.card {b : ι → B // Good f h b} : ℝ) ≤ exp (Fintype.card ι * h) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  calc
    _ ≤ ∑ b : ι → B, exp (Fintype.card ι * h) * ∏ i, mass f (b i) := by
      refine sum_le_sum fun b _ => ?_
      split
      · assumption
      · exact mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => mass_nonneg ..)
    _ = _ := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : ι) b => mass f b)]
      simp [sum_mass_of]

omit [Nonempty A] in
lemma bad_prob (f : A → B) (h : ℝ) {t : ℝ} (ht : 0 < t) :
    prob (fun a : ι → A => ¬Good f h (fun i => f (a i))) ≤
      (𝔼 a, factor f h t a) ^ Fintype.card ι := by
  rw [prob_eq_expect]
  calc
    _ ≤ 𝔼 a : ι → A, ∏ i, factor f h t (a i) := by
      refine expect_le_expect fun a _ => ?_
      simp only [factor, ← exp_sum, ← mul_sum]
      split
      case isFalse => exact (exp_pos _).le
      next hb =>
        have hp : 0 < ∏ i, mass f (f (a i)) := prod_pos fun _ _ => mass_pos ..
        have l : log (exp (Fintype.card ι * h) * ∏ i, mass f (f (a i))) < 0 :=
          log_neg (mul_pos (exp_pos _) hp) (lt_of_not_ge hb)
        rw [log_mul (exp_pos _).ne' hp.ne', log_exp,
          log_prod (fun _ _ => (mass_pos _ _).ne')] at l
        refine one_le_exp_iff.mpr (mul_nonneg ht.le ?_)
        rw [sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul]
        linarith only [l]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
        ← Fintype.prod_sum (fun (_ : ι) a => factor f h t a)]
      simp

def Bad (f : A → B) (h : ℝ) (a : ι → A) : Prop :=
  ¬Good f h (fun i => f (a i))

def Thin (f : A → B) (h : ℝ) (L m : ℕ) : Prop :=
  Nat.card {a : Fin L × Fin m → A // Bad f h a} * Nat.card (Fin m → B) ^ 2 ≤
    Nat.card (Fin L × Fin m → A)

lemma thin (f : A → B) {h : ℝ} (hh : info f < h) :
    ∃ L, 0 < L ∧ ∀ m, Thin f h L m := by
  obtain ⟨t,ht,he⟩ := moment f hh
  let r := 𝔼 a, factor f h t a
  have nn : 0 ≤ r := expect_nonneg fun _ _ => (exp_pos _).le
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one nn he).mul_const
    ((Nat.card B : ℝ) ^ 2)
  rw [zero_mul] at lim
  obtain ⟨L,hl,hL⟩ := ((lim.eventually (ge_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨L,hL,fun m => ?_⟩
  let I := Fin L × Fin m
  have hs : prob (fun a : I → A => Bad f h a) * (Nat.card (Fin m → B) : ℝ)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (bad_prob (ι := I) f h ht) (sq_nonneg _)).trans ?_
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, ← pow_mul,
       Nat.mul_comm m 2, pow_mul, show Fintype.card I = L*m by simp [I],
       pow_mul, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg nn _) (sq_nonneg _)) hl
  rw [prob_def, div_mul_eq_mul_div,
    div_le_one (by exact_mod_cast Nat.card_pos)] at hs
  unfold Thin; exact_mod_cast hs

end

variable (G : Geo .single) (A B : Reg .single)

def mainPart {ι : Type} [Fintype ι] (f : A () → B ()) (h : ℝ) (a : ι → A ()) : ι → B () :=
  if Good f h (fun j => f (a j)) then fun i => f (a i) else 0

lemma mainBound (ι : Type) [Fintype ι] (f : A () → B ()) {h : ℝ} (hh : 0 < h) :
    kick G (RegPi ι A) (RegPi ι B) (mainPart A B f h) ≤
      8 * √(Fintype.card ι * h + log 2) := by
  let := Fintype.ofFinite (A ())
  let := Fintype.ofFinite (B ())
  let S := {b : ι → B () // Good f h b}
  let w (a : ι → A ()) : Option S :=
    if ha : Good f h (fun j => f (a j)) then some ⟨_,ha⟩ else none
  have read (a) : ((w a).elim 0 (fun b => b.1)) = mainPart A B f h a := by
    unfold w mainPart; split <;> rfl
  refine (kick_le G (RegPi ι A) (RegPi ι B) (Reg.make (Option S)) w
    (fun b : Option S => b.elim 0 Subtype.val) read).trans ?_
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by norm_num)
  change log (Nat.card (Option S)) ≤ _
  rw [log_le_iff_le_exp (by exact_mod_cast Nat.card_pos), exp_add, exp_log (by norm_num),
    Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    ← Nat.card_eq_fintype_card, mul_two]
  exact add_le_add (good_card f h) (one_le_exp (by positivity))

variable {L m : ℕ}

def tail (f : A () → B ()) (h : ℝ) (k : Fin L)
    (a : Fin L × Fin m → A ()) : Fin L × Fin m → B () :=
  if Bad f h a then fun i => if i.1 = k then f (a i) else 0 else 0

lemma tailBound (f : A () → B ()) {h : ℝ} (th : Thin f h L m) (k : Fin L) :
    kick G (RegPi (Fin L × Fin m) A) (RegPi (Fin L × Fin m) B)
        (tail A B f h k) ≤ 16 * √(log 2) := by
  refine kick_rare G _ _ (RegPi (Fin m) B) _
    (fun a j => f (a (k,j))) (fun b i => if i.1 = k then b i.2 else 0)
    (Bad f h) th ?_
  intro a
  unfold tail
  split
  next ha =>
    refine fun _ => ⟨ha, funext ?_⟩
    rintro ⟨k',j⟩
    simp only
    split
    · subst k'; rfl
    · rfl
  next => exact fun hn => (hn rfl).elim

lemma split_word (L m : ℕ) (f : A () → B ()) (h : ℝ) :
    (fun (a : Fin L × Fin m → A ()) i => f (a i)) =
      mainPart A B f h + ∑ k, tail A B f h k := by
  funext a i
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases ha : Good f h (fun j => f (a j)) <;>
    simp [mainPart, tail, Bad, ha]

lemma kick_block (f : A () → B ()) {h : ℝ} (hp : 0 < h) (th : Thin f h L m) :
    √(L*m) * kick G A B f ≤
      8 * √(L*m*h + log 2) + L * (16 * √(log 2)) := by
  let I := Fin L × Fin m
  have nn : 0 ≤ kick G A B f := disp_nonneg _ _ _
  have e := congrArg sqrt (kick_pi G A B f I)
  rw [sqrt_sq (show 0 ≤ kick .. from disp_nonneg _ _ _),
    sqrt_mul (by positivity), sqrt_sq nn, show Fintype.card I = L*m by simp [I],
    Nat.cast_mul] at e
  rw [← e, split_word A B L m f h]
  refine (kick_add ..).trans (add_le_add ?_ ?_)
  · simpa [I] using mainBound G A B I f hp
  · refine ((kick_sum ..).trans (sum_le_sum fun k _ => tailBound G A B f th k)).trans ?_
    simp

lemma kick_base (f : A () → B ()) {h : ℝ} (hh : info f < h) :
    kick G A B f ≤ 8 * √h := by
  let := Fintype.ofFinite (A ())
  obtain ⟨L,hL,th⟩ := thin f hh
  have hp := (info_nonneg f).trans_lt hh
  have big : Tendsto (fun m : ℕ => (L:ℝ)*m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have sq : Tendsto (fun m : ℕ => √(L*m)) atTop atTop := tendsto_sqrt_atTop.comp big
  have lim := (((big.const_div_atTop (log 2)).const_add h).sqrt.const_mul 8).add
    (sq.const_div_atTop (L * (16 * √(log 2))))
  rw [add_zero, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have pos : 0 < (L:ℝ)*m := by positivity
  apply (mul_le_mul_iff_right₀ (sqrt_pos_of_pos pos)).mp
  rw [mul_add, mul_div_cancel₀ _ (sqrt_pos_of_pos pos).ne',
    mul_left_comm _ (8:ℝ), ← sqrt_mul pos.le, mul_add, mul_div_cancel₀ _ pos.ne']
  exact kick_block G A B f hp (th m)

lemma kick_info (f : A () → B ()) :
    kick G A B f ≤ 8 * √(info f) := by
  have lim : Tendsto (fun t => t) (nhdsWithin (info f) (Set.Ioi (info f))) (nhds (info f)) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  exact ge_of_tendsto (lim.sqrt.const_mul 8)
    (eventually_mem_nhdsWithin.mono fun _ ht => kick_base G A B f ht)

public lemma tag_close [Conical G] {α : Type} [AddCommGroup α]
    {f g : A () → α} (hf : Uniform f) (hg : Uniform g) :
    dist (tag G A f) (tag G A g) ≤ 8 * √(info (fun a => f a - g a)) := by
  have := hf.finite
  exact (dist_tag (B := Reg.of α) G hf hg).trans (kick_info G A (Reg.of α) (fun a => f a - g a))

end OAI.NumberTheory.BSD.RADCOM.BookData
