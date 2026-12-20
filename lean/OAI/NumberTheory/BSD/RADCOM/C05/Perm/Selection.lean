module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.SlotWidth
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.WidthSupport
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.WidthMean
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignWidth

/-!
# Slot selection via low deletion influence
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

open Finset
variable {n g h D : ℕ}
local notation "P" => Slots g h
local notation "R" => (Fintype.card P : ℝ)
local notation "M₀" => (count g h : ℝ)
local notation "I" => Positions g h

variable (L : Layout n g h D)

def individual (y : Board n g h) (p : P) (i : Fin D) (t : Fin n)
    (x : Board n g h) : ℝ :=
  signVal (x (p,t)) * signVal (y (L.π i p,t))

variable (y : Board n g h)

theorem moments (p : P) (i : Fin D) (s : Finset (Fin n)) :
    let u := fun x => ∑ t ∈ s, individual L y p i t x
    (𝔼 x, u x ^ 2) = s.card ∧ (𝔼 x, u x ^ 4) ≤ 3*s.card^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    let v := individual L y p i
    let u x := ∑ a ∈ s, v a x
    let w x := ∑ a ∈ insert t s, v a x
    let e := Equiv.addRight (fun z : P × Fin n => if z.2 = t then (1 : ZMod 2) else 0)
    have base (x) : w x = v t x + u x := sum_insert ht
    have toggled (x) : w (e x) = -v t x + u x := by
      rw [base]
      have z : u (e x) = u x :=
        sum_congr rfl fun a ha => by simp [v, individual, e, ne_of_mem_of_not_mem ha ht]
      rw [z]
      simp [v, individual,e,signVal_add]
    have sqv (x) : v t x ^ 2 = 1 := by simp [v,individual,mul_pow]
    have i2 : (𝔼 x, u x ^ 2) = s.card := ih.1
    have i4 : (𝔼 x, u x ^ 4) ≤ 3*s.card^2 := ih.2
    dsimp only
    rw [card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
    constructor
    · have k (x) : (w x ^ 2 + w (e x) ^ 2)/2 = u x ^ 2 + 1 := by
        rw [toggled, base]
        linarith [sqv x]
      change (𝔼 x, w x ^ 2) = _
      rw [expect_pair e]
      simp_rw [k, expect_add_distrib, i2, expect_const univ_nonempty]
    · have k (x) : (w x ^ 4 + w (e x) ^ 4)/2 = u x ^ 4 + 6*u x ^ 2 + 1 := by
        rw [toggled, base]
        linear_combination (v t x ^ 2 + 1 + 6*u x^2) * sqv x
      change (𝔼 x, w x ^ 4) ≤ _
      rw [expect_pair e]
      simp_rw [k, expect_add_distrib, ← mul_expect, i2, expect_const univ_nonempty]
      linarith

def trimmed (B : ℝ) (x y : Board n g h) (p : P) (i : Fin D) : ℝ :=
  if |slot L x y p i| ≤ B / √M₀ then slot L x y p i else 0

def tail (B : ℝ) (x y : Board n g h) (p : P) : Fin D → ℝ :=
  slot L x y p - trimmed L B x y p

theorem tail_orth (B : ℝ) {p q : P} (ne : p ≠ q) (i : Fin D) :
    (𝔼 x, tail L B x y p i * tail L B x y q i) = 0 := by
  let e := Equiv.addRight (fun z : P × Fin n => if z.1 = p then (1 : ZMod 2) else 0)
  rw [expect_pair e, ← expect_const (ι := Board n g h) univ_nonempty (a := (0 : ℝ))]
  apply expect_congr rfl
  intro x _
  have a : slot L (e x) y p i = -slot L x y p i := by
    simp [slot,e,rawSlot,signVal_add, neg_div]
  have b : slot L (e x) y q i = slot L x y q i := by
    simp [slot,e,rawSlot,ne.symm]
  simp only [tail, trimmed, Pi.sub_apply, a, b, abs_neg]
  split <;> ring

variable [NeZero n] [NeZero g] [NeZero h]

theorem slot_fourth (p i) :
    (𝔼 x, slot L x y p i ^ 4) ≤ 3 / M₀^2 := by
  have k : (𝔼 x, rawSlot L x y p i ^ 4) ≤ 3*n^2 := by
    simpa [rawSlot,individual] using (moments L y p i univ).2
  have np : 0 < n := NeZero.pos _
  have fp : 0 < count g h := NeZero.pos _
  simp_rw [slot, div_pow, ← expect_div]
  refine (div_le_div_of_nonneg_right k (by positivity)).trans ?_
  have w : (√M₀ * √n)^4 = M₀^2 * (n:ℝ)^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      mul_pow]
  rw [w, mul_div_mul_right _ _ (by positivity)]

theorem tail_second {B} (hB : 0 < B) (s : Finset P) (i) :
    (𝔼 x, (∑ p ∈ s, tail L B x y p) i ^ 2) ≤ (2/B)^2 := by
  have fp : 0 < count g h := NeZero.pos _
  have step (p) : (B / √M₀)^2 * (𝔼 x, tail L B x y p i ^ 2) ≤ 3 / M₀^2 := by
    rw [mul_expect]
    refine le_trans (expect_le_expect fun x _ => ?_) (slot_fourth L y p i)
    rw [tail, Pi.sub_apply, trimmed]
    split
    · rw [sub_self, zero_pow (by decide), mul_zero]; positivity
    · rename_i h
      rw [sub_zero, show 4=2+2 from rfl, pow_add]
      gcongr 1
      rw [← sq_abs (slot ..)]
      gcongr
      exact (not_le.mp h).le
  have eq : (𝔼 x, (∑ p ∈ s, tail L B x y p) i ^ 2) =
      ∑ p ∈ s, 𝔼 x, tail L B x y p i ^ 2 := by
    simp only [Finset.sum_apply, sq, sum_mul_sum, expect_sum_comm]
    refine sum_congr rfl fun p hp => sum_eq_single_of_mem p hp fun q _ ne => ?_
    exact tail_orth L y B ne.symm i
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < (B / √M₀)^2 by positivity)
  rw [mul_sum]
  apply (sum_le_sum fun p _ => step p).trans
  rw [sum_const, nsmul_eq_mul]
  have sz : s.card ≤ count g h :=
    (card_le_univ s).trans (Nat.le_mul_of_pos_left _ (by decide))

  rw [div_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ M₀ * (4 / M₀^2) := by gcongr; norm_num
    _ = _ := by field_simp; ring

section
omit [NeZero n] [NeZero g]

private theorem delete_expect (f : Select g h → Fin h → ℝ) (i : Fin g)
    (indep : ∀ s t, (∀ k, k ≠ i → s k = t k) → f s = f t) :
    (𝔼 s, ∑ j, f s j) = h * (𝔼 s, f s (s i)) := by
  have k (j : Fin h) : (𝔼 s, f s (s i + j)) = 𝔼 s, f s (s i) := by
    let e := Equiv.addRight (fun k => if k = i then j else 0)
    refine Fintype.expect_equiv e _ _ fun s => ?_
    rw [← indep s (e s) (by intro t ne; simp [e,ne])]
    simp [e]
  have m (s : Select g h) : ∑ j, f s j = ∑ j, f s (s i + j) :=
    (Equiv.sum_comp (Equiv.addLeft (s i)) _).symm
  simp_rw [m, expect_sum_comm, k]
  simp

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Sheet
variable {C : Sheet} [C.Length] [C.Complete] (S : C.Stack (Fin D))

/-- A family of flags indexed by selectors, stable in d1 against deleting
the choice at one group (bound on total influence). -/
def LowInfluence (c : ℝ) (X : Select g h → S.total.Flag) : Prop :=
  ∃ e : Select g h → Fin g → S.total.Flag,
    (∀ i s t, (∀ k, k ≠ i → s k = t k) → e s i = e t i) ∧
    (∀ s, ∑ i, d1 (X s) (e s i) ≤ c)

variable (X : Select g h → S.total.Flag) {c : ℝ}

theorem selected_control (low : LowInfluence S c X)
    (v : P → Fin D → ℝ) (B : ℝ) (b : 0 ≤ B) (bound : ∀ p, ‖v p‖ ≤ B) :
    (𝔼 s, S.width (X s) (∑ p, v p)) ≤
      h * (𝔼 s, S.width (X s) (∑ p ∈ selected s, v p)) + 4 * h * B * c := by
  obtain ⟨e, indep, low⟩ := low
  obtain ⟨ℓ, eq, supp, lip⟩ := S.exists_width_support (∑ p, v p)
  have step (i : Fin g) :
      (𝔼 s, ∑ j, ℓ (X s) (v (i,j))) ≤
        h * (𝔼 s, ℓ (X s) (v (i,s i))) + 4*h*B * (𝔼 s, d1 (X s) (e s i)) := by
    have bd (s j) : |ℓ (X s) (v (i,j)) - ℓ (e s i) (v (i,j))| ≤ 2*B * d1 (X s) (e s i) :=
      (lip ..).trans (mul_le_mul_of_nonneg_right (by gcongr; exact bound _) (d1_nonneg ..))
    have t := expect_le_expect (s := univ) fun s _ =>
      sum_le_sum (s := univ) fun j _ => (abs_le.mp (bd s j)).2
    simp only [sum_sub_distrib, expect_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_expect] at t
    rw [delete_expect (fun s j => ℓ (e s i) (v (i,j))) i
      (by intro s t h'; rw [indep i s t h'])] at t
    have u := expect_le_expect (s := univ) fun s _ => (abs_le.mp (bd s (s i))).1
    rw [expect_neg_distrib, ← mul_expect, expect_sub_distrib] at u
    linarith only [t, mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) h)]
  have k := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← expect_sum_comm,
      ← expect_sum_comm, ← expect_sum_comm] at k
  conv_lhs =>
    arg 2
    ext s
    rw [← eq, Fintype.sum_prod_type, map_sum]
    simp only [map_sum]
  apply k.trans
  refine add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun s _ => ?_) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [sum_selected, ← map_sum]
    exact supp ..
  · exact (expect_le_expect (fun s _ => low s)).trans (expect_const univ_nonempty _).le

end

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Sheet
variable {C : Sheet} [C.Length] [C.Complete] (S : C.Stack (Fin D))

theorem discrete_width (Z : S.total.Flag) : Discrete.Width (S.width Z) where
  add := S.width_add_le Z
  smul := S.width_smul Z
  const t := by simpa using S.width_add_const Z 0 t
  submod v w := by simp only [Stack.width_eq]; exact S.blocks.width_submodular ..

def finalWidth (s : Select g h) (Z : S.total.Flag) : ℝ :=
  𝔼 z, S.width Z (fullCharge L s z)

omit [NeZero g] [NeZero h] in
theorem finalWidth_le (s : Select g h) (Z : S.total.Flag) (cap : InCap (-0.5) 0.5 Z) :
    finalWidth L S s Z ≤ S.total.rk := by
  have np : 0 < n := NeZero.pos _
  have v (i) : (𝔼 z, fullCharge L s z i ^ 2) ≤ 1 := by
    simp_rw [fullCharge, div_pow]
    rw [← expect_div, sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity), one_mul]
    exact expect_pooled_sq_le _
  exact (S.expect_width_le cap _ v).trans (by norm_num)

def trimmedWidth (B : ℝ) (Z : S.total.Flag) (s : Finset P) : ℝ :=
  𝔼 y, 𝔼 x, S.width Z (∑ p ∈ s, trimmed L B x y p)


theorem trimmed_error {B} (b : 0 < B) (Z : S.total.Flag) (cap : InCap (-0.5) 0.5 Z)
    (s : Finset P) :
    |(𝔼 y, 𝔼 x, S.width Z (∑ p ∈ s, slot L x y p)) - trimmedWidth L S B Z s| ≤
      2/B * S.total.rk := by
  simp only [trimmedWidth, ← expect_sub_distrib]
  apply (abs_expect_le ..).trans
  refine le_trans (expect_le_expect (g := fun _ => 2/B * S.total.rk) fun y _ => ?_)
    (expect_const univ_nonempty _).le
  apply (abs_expect_le ..).trans
  have e := S.expect_width_le cap _ (tail_second L y b s)
  rw [sqrt_sq (by positivity), show (2:ℝ)*0.5 = 1 by norm_num, one_mul] at e
  refine le_trans (expect_le_expect fun x _ => ?_) e
  apply (S.width_sub ..).trans
  rw [← sum_sub_distrib]
  exact le_rfl

variable {c : ℝ} (X : Select g h → S.total.Flag)

omit [NeZero n] [NeZero g] in
theorem trimmed_control {B} (b : 0 < B) (low : LowInfluence S c X) :
    (𝔼 s, trimmedWidth L S B (X s) univ) ≤
      h * (𝔼 s, trimmedWidth L S B (X s) (selected s)) + 4*h*(B/√M₀)*c := by
  have r : 0 ≤ B/√M₀ := by positivity

  have bound (x y p) : ‖trimmed L B x y p‖ ≤ B/√M₀ := by
    refine (pi_norm_le_iff_of_nonneg r).mpr fun i => ?_
    rw [Real.norm_eq_abs, trimmed]
    split
    · assumption
    · rwa [abs_zero]
  have q := expect_le_expect (s := univ) fun y _ => expect_le_expect (s := univ) fun x _ =>
    selected_control S X low _ _ r (bound x y)
  simp only [expect_add_distrib, expect_const univ_nonempty, ← mul_expect] at q
  have swap (f : Select g h → Board n g h → Board n g h → ℝ) :
      (𝔼 s, 𝔼 y, 𝔼 x, f s y x) = 𝔼 y, 𝔼 x, 𝔼 s, f s y x := by
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm ..
  unfold trimmedWidth
  rw [swap, swap]
  exact q

theorem finalWidth_bound {B} (b : 0 < B) (low : LowInfluence S c X)
    (cap : ∀ s, InCap (-0.5) 0.5 (X s)) (a : Fin D → ZMod 2) :
    (𝔼 s, S.width (X s) (signVec a)) / 10^10 ≤
      h * ((𝔼 s, finalWidth L S s (X s)) + 2/B * S.total.rk) +
      4*h*(B/√M₀)*c + 2/B * S.total.rk := by
  calc
    _ ≤ 𝔼 s, (trimmedWidth L S B (X s) univ + 2/B * S.total.rk) := by
      rw [expect_div]
      refine expect_le_expect fun s _ => ?_
      apply (width_slot L (discrete_width S _) a).trans
      linarith [(abs_le.mp (trimmed_error L S b _ (cap s) univ)).2]
    _ ≤ _ := by
      rw [expect_add_distrib, expect_const univ_nonempty]
      apply (add_le_add (trimmed_control L S X b low) le_rfl).trans
      gcongr
      rw [← expect_const (ι := Select g h) univ_nonempty (2/B * S.total.rk), ← expect_add_distrib]
      refine expect_le_expect fun s _ => ?_
      unfold finalWidth
      refine le_trans ?_ (add_le_add (width_full L (discrete_width S _) s) le_rfl)
      linarith [(abs_le.mp (trimmed_error L S b _ (cap s) (selected s))).1]

def clipRate (h : ℕ) : ℝ := 10^24*h

def shiftRate (h : ℕ) : ℝ := clipRate h ^ 2


theorem clipRate_pos (h : ℕ) [NeZero h] : 0 < clipRate h :=
  mul_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos _))

theorem shiftRate_pos (h : ℕ) [NeZero h] : 0 < shiftRate h :=
  pow_pos (clipRate_pos h) _

def slack (g h : ℕ) := shiftRate h / √(count g h)

theorem slack_pos (g h : ℕ) [NeZero g] [NeZero h] : 0 < slack g h :=
  div_pos (shiftRate_pos h) (sqrt_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _)))

theorem finalWidth_large (low : LowInfluence S (S.total.rk / slack g h) X)
    (cap : ∀ s, InCap (-0.5) 0.5 (X s)) (a : Fin D → ZMod 2)
    (large : S.total.rk / 10^10 ≤ 𝔼 s, S.width (X s) (signVec a)) :
    S.total.rk / 10^21 ≤ h * (𝔼 s, finalWidth L S s (X s)) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (NeZero.pos h)
  have fp : 0 < count g h := NeZero.pos _
  have Rn := S.total.rk_nonneg
  have q := (div_le_div_of_nonneg_right large (by positivity : (0:ℝ) ≤ 10^10)).trans
    (finalWidth_bound L S X (clipRate_pos h) low cap a)
  have e : 4*h*(clipRate h/√M₀)*(S.total.rk/slack g h) =
      4*S.total.rk/10^24 := by
    unfold slack shiftRate clipRate
    field_simp

  have t : h * (2/clipRate h * S.total.rk) = 2*S.total.rk/10^24 := by
    unfold clipRate
    field_simp
  rw [e, mul_add, t] at q
  have : 0 ≤ 2/clipRate h * S.total.rk :=
    mul_nonneg (div_nonneg (by norm_num) (clipRate_pos h).le) Rn
  linarith [mul_le_mul_of_nonneg_right h1 this]

omit [NeZero n] [NeZero g] in
theorem select_aux (t : ℝ) (w d : Select g h → ℝ) (tn : 0 ≤ t)
    (large : t / 10^21 ≤ h * (𝔼 s, w s))
    (small : (𝔼 s, d s) ≤ 1000 * t)
    (bound : ∀ s, w s ≤ t) (nn : ∀ s, 0 ≤ d s) :
    ∃ s, (1 / clipRate h) * t ≤ w s ∧ d s ≤ shiftRate h ^ 2 * t := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (NeZero.pos h)
  let f (s) := h * w s - d s / 10^27
  have q : t / 10^24 ≤ 𝔼 s, f s := by
    rw [expect_sub_distrib, ← mul_expect, ← expect_div]
    linarith
  obtain ⟨s,-,max⟩ := exists_max_image univ f univ_nonempty
  have fs : t / 10^24 ≤ h * w s - d s / 10^27 :=
    q.trans ((expect_le_expect max).trans (expect_const univ_nonempty _).le)
  refine ⟨s, ?_, ?_⟩
  · rw [clipRate, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith [nn s]
  · calc
      _ ≤ 10^27 * h * t := by
        linarith [mul_le_mul_of_nonneg_left (bound s) (Nat.cast_nonneg (α := ℝ) h)]
      _ ≤ _ := by
        rw [shiftRate, clipRate, ← pow_mul, mul_pow]
        gcongr
        · norm_num
        · exact le_self_pow₀ h1 (by decide)

theorem select_good (low : LowInfluence S (S.total.rk / slack g h) X)
    (cap : ∀ s, InCap (-0.5) 0.5 (X s)) (a : Fin D → ZMod 2)
    (large : S.total.rk / 10^10 ≤ 𝔼 s, S.width (X s) (signVec a))
    (d : Select g h → ℝ) (nn : ∀ s, 0 ≤ d s) (small : (𝔼 s, d s) ≤ 1000 * S.total.rk) :
    ∃ s, (1 / clipRate h) * S.total.rk ≤ finalWidth L S s (X s) ∧
      d s ≤ shiftRate h ^ 2 * S.total.rk :=
  select_aux _ (fun s => finalWidth L S s (X s)) d S.total.rk_nonneg
    (finalWidth_large L S X low cap a large) small
    (fun s => finalWidth_le L S _ _ (cap s)) nn

end OAI.NumberTheory.BSD.RADCOM.Permutations
