module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token.Node.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.PowerGate

@[expose] public section
noncomputable section

/-!
# Scale bounds and deposit costs at internal node

All coefficients at scale s bounded by
`((N²)^s/(s+1))^C`. This potential has room to spare at each branching,
paying for the polynomial overhead of a deposit purchase. Also the
total token ticket cost is at most 1/N.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token

def C := Clock.cost 155

structure Purse (W : Type) [CommRing W] [Shop W] where
  N : ℝ
  rich : base W ≤ N
  enough : C ≤ N

variable {W : Type} [CommRing W] [Shop W]

namespace Purse

variable (P : Purse W)

lemma huge : 1000 ≤ P.N := Shop.base_ge.trans P.rich

lemma two : 2 ≤ P.N := le_trans (by norm_num) P.huge

lemma one : 1 ≤ P.N := one_le_two.trans P.two

lemma pos : 0 < P.N := zero_lt_one.trans_le P.one

def bound (s : ℕ) := ((P.N^2)^s / (s+1))^C

@[simp] lemma bound_zero : P.bound 0 = 1 := by simp [bound]

lemma bound_ge (s) : 1 ≤ P.bound s := by
  refine one_le_pow₀ ((one_le_div (by positivity : (0:ℝ) < s+1)).mpr ?_)
  have h : s+1 ≤ (2:ℝ)^s := by exact_mod_cast (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
  exact h.trans (pow_le_pow_left₀ (by norm_num)
    (P.two.trans (le_self_pow₀ P.one (by decide))) _)

lemma bp (s) : 0 < P.bound s := zero_lt_one.trans_le (P.bound_ge s)

lemma bound_le (s) : P.bound s ≤ ((P.N^2)^s)^C := by
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_self (by positivity) (by simp)

/-- Budget through scales < s. -/
def spent (s : ℕ) := 1/P.N - 1/(P.N*(s+1))

@[simp] lemma spent_zero : P.spent 0 = 0 := by simp [spent]

lemma spent_le (s) : P.spent s ≤ 1/P.N := by
  have := P.pos; exact sub_le_self _ (by positivity)

lemma spend (s) : 1/(P.N*(s+1))^2 ≤ P.spent (s+1) - P.spent s := by
  have p := P.pos
  have e : P.spent (s+1) - P.spent s = 1/(P.N*(s+1)*(s+1+1)) := by
    unfold spent
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [e, sq]
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (b := (2:ℝ)*(s+1)) ?_ (mul_le_mul_of_nonneg_right P.two (by positivity))
  linarith

variable (n : Node)

def clock : Clock W :=
  .start (P.N*(n.s+1))
    (P.rich.trans (le_mul_of_one_le_right P.pos.le (by simp)))

local notation "M" => P.clock n

lemma zero : M 0 = P.N*(n.s+1) := Clock.start_zero ..

lemma more : P.N ≤ M 0 := by
  rw [P.zero]; exact le_mul_of_one_le_right P.pos.le (by simp)

lemma count : n.s + 1 ≤ M 0 := by
  rw [P.zero]; exact le_mul_of_one_le_left (by positivity) P.one

lemma size : (n.s:ℝ) ≤ M 0 := (le_add_of_nonneg_right zero_le_one).trans (P.count n)

lemma pay : 1/(M 1) ≤ P.spent (n.s+1) - P.spent n.s := by
  refine le_trans ?_ (P.spend _)
  rw [← P.zero n]
  exact one_div_le_one_div_of_le (pow_pos ((M).pos _) _) ((M).step (by decide) (by decide))

lemma knob : 1/(M 1) ≤ n.knob.h := by
  have hs := n.pos
  change (1:ℝ)/_ ≤ 1/(10*n.s)
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul (le_trans (by norm_num) ((M).huge 0)) (P.size n)
    (by positivity) ((M).nn _)).trans ((M).step_mul (by decide))

lemma card : Fintype.card n.Idx ≤ M 1 := by
  simp only [Node.Idx,Slot,Fintype.card_prod,Fintype.card_fin]
  push_cast
  apply le_trans _ ((M).step (show 0 < 1 by decide) (show 3 ≤ 100 by decide))
  rw [pow_succ',pow_two]
  exact mul_le_mul (le_trans (by norm_num) ((M).huge _))
    (mul_self_le_mul_self (by positivity) (P.size n)) (by positivity) ((M).nn _)

lemma nom {s} (h : s < n.s) : (M).Nom 1 (P.bound s) := by
  refine ⟨P.bound_ge s,(Real.log_le_log (P.bp _) (P.bound_le _)).trans ?_⟩
  rw [Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  calc
    _ ≤ M 0 * (M 0 * (M 0 * M 0)) := by
      have := Real.log_nonneg P.one
      have := (M).nn 0
      gcongr
      · exact P.enough.trans (P.more n)
      · exact (Nat.cast_le.mpr h.le).trans (P.size n)
      · exact (M).two _
      · exact (Real.log_le_self P.pos.le).trans (P.more n)
    _ = M 0 ^ 4 := by ring
    _ ≤ _ := (M).step (by decide) (by decide)

def price (a : n.Idx) := P.bound a.2.1.val

lemma word_fits (one : Small (1:W) 1) {c : ℕ → ℕ → W}
    (h : ∀ s < n.s, ∀ k, Small (c s k) (P.bound s)) (a) :
    (M).Fits 1 (n.word c a) (P.price n a) := by
  have hx := h _ a.2.1.isLt a.2.2.val
  have b := P.nom n a.2.1.isLt
  unfold price Node.word twist
  split
  · refine ⟨b,?_⟩
    have hy : Small (if a.2.2.val = 0 then (3:W) else 0) 3 := by
      split
      · simpa using one.natCast_mul 3
      · exact Shop.zero.mono (by norm_num)
    refine (hy.sub (hx.add hx)).mono ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((M).huge _) b.nn)
    linarith only [b.ge]
  · exact b.fits hx

private lemma gain {s t : ℕ} (h : t < s) {y : ℝ} (hy : 0 < y)
    (w : ((s:ℝ)+1)^2 ≤ 400*y) :
    (P.N^2)^t / y * (P.N*(s+1)) ≤ (P.N^2)^s / (s+1) := by
  have p := P.pos
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hy (by positivity)]
  calc
    _ = (P.N^2)^t * P.N * ((s:ℝ)+1)^2 := by ring
    _ ≤ (P.N^2)^t * P.N * (P.N*y) := mul_le_mul_of_nonneg_left (w.trans
      (mul_le_mul_of_nonneg_right (le_trans (by norm_num) P.huge) hy.le)) (by positivity)
    _ = (P.N^2)^(t+1) * y := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ P.one) h) hy.le

lemma growth {f} (g : n.knob.Allowed f) :
    (∏ i, P.bound (n.child f i)) * M 155 ≤ P.bound n.s := by
  have e : M 155 = (P.N*(n.s+1))^C := Clock.start_read _ 155
  unfold bound
  rw [e, Finset.prod_pow, ← mul_pow]
  have p := P.pos
  apply pow_le_pow_left₀ (by positivity)
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
  exact P.gain (n.sum_lt _) (Finset.prod_pos (by intros; positivity)) (n.product_ge g)

lemma price_prod (f) (m) :
    ∏ i, P.price n (n.addrs f m i) ≤ ∏ i, P.bound (n.child f i) := by
  unfold price Node.addrs
  refine Finset.prod_le_prod₀ (fun i _ => (P.bp _).le) ?_
  intro i _
  rcases n.addr_scale f i (m i) with e|e
  · rw [e,P.bound_zero]; exact P.bound_ge _
  · rw [e]

lemma group_count (f) (k) :
    (group (n.child f) k).card ≤ M 154 := by
  refine (Nat.cast_le.mpr (card_group _ k)).trans ?_
  push_cast
  calc
    _ ≤ ∏ _i : Slot, M 0 := Finset.prod_le_prod₀ (by intros; positivity)
      (fun i _ => le_trans (by exact_mod_cast n.child_lt f i) (P.size n))
    _ = M 0 ^ 3 := by simp [Slot]
    _ ≤ _ := (M).step (by decide) (by decide)

lemma small_update (H : Hoard n.Idx W) {b} (hb : Small b 1)
    (card : H.deck.card ≤ M 154)
    (w : ∀ d q, (M).Fits 154 (H.out d q) (∏ i, P.price n (q i))) (k) :
    Small (n.update H b k) (P.bound n.s) := by
  unfold Node.update
  split
  · exact hb.mono (P.bound_ge _)
  have cnt : (n.kept H).card ≤ M 154 :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_univ _)) card
  have p := (M).pos 154
  have eq : M 154 * (P.bound n.s / M 154) = P.bound n.s := mul_div_cancel₀ _ p.ne'
  rw [← eq]
  refine small_sum (div_nonneg (P.bp _).le p.le) cnt ?_
  intro d hd
  let B := ∏ i, P.bound (n.child (H.frac d) i)
  have bnn : 0 ≤ B := Finset.prod_nonneg (fun i _ => (P.bp _).le)
  have cost : M 154 * (B * M 154) ≤ P.bound n.s / M 154 := by
    rw [le_div_iff₀ p,mul_left_comm,mul_assoc,← pow_two,← pow_succ]
    exact (mul_le_mul_of_nonneg_left
      ((M).step (show 154 < 155 by decide) (by decide)) bnn).trans
      (P.growth n ((n.mem_kept H d).mp hd))
  exact (small_sum (mul_nonneg bnn p.le) (P.group_count n _ k) (fun m _ =>
    (w d _).small.mono (mul_le_mul_of_nonneg_right (P.price_prod n _ m) p.le))).mono cost

end Purse

def expense := 10000000 * (2 + 2*C)

lemma C_le : C ≤ expense := by unfold expense; omega

namespace Purse

variable (P : Purse W)

lemma tail {D : ℕ} (hd : P.N ^ expense ≤ (D : ℝ)) {m} (hm : 0 < m) :
    8^root m * (D:ℝ)^(root m-m) * P.bound (root m) ≤ (D:ℝ)^root m / P.N := by
  have p := P.pos
  have a : P.N ≤ P.N ^ root m := le_self_pow₀ P.one (hm.trans_le (root_ge m)).ne'
  have h : 8^root m * P.bound (root m) * P.N ≤ (D:ℝ)^m :=
    calc
      _ ≤ P.N^root m * (((P.N^2)^root m)^C) * P.N^root m :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num)
          (le_trans (by norm_num) P.huge) _) (P.bound_le _) (P.bp _).le (by positivity))
          a p.le (by positivity)
      _ = (P.N^expense)^m := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        unfold root expense
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hd _
  rw [le_div_iff₀ p,mul_comm (8^_),mul_assoc _ (8^_),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (by rw [← pow_add,Nat.sub_add_cancel (root_ge _)])

end Purse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token
