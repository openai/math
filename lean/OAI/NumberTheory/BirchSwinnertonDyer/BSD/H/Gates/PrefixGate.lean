module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Prefix

@[expose] public section
noncomputable section

/-!
# Prefix gate purchase

Size m, cost m/N, output wire width at most (B N^C)^m. Root
tag margin 1/N. For ternary powering only: assume log B ≤ N.

The width potential at a node covering s inputs is
(B N^C)^s/(N s)^C, allowing extra precision higher up the tree.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Gates.PrefixGate

def cost := 4 * (1 + powerCost)

structure Frame where
  p : ℕ
  hp : PrimeChoice p
  N : ℝ
  huge : 1000 ≤ N
  enough : cost ≤ N
  B : ℝ
  ge : 1 ≤ B
  log : p = 3 → Real.log B ≤ N

namespace Frame

variable (F : Frame) {s : ℕ}

lemma np : 0 < F.N := lt_of_lt_of_le (by norm_num) F.huge

lemma bp : 0 < F.B := zero_lt_one.trans_le F.ge

def width (s : ℕ) := (F.B * F.N^cost)^s / (F.N*s)^cost

@[simp] lemma width_one : F.width 1 = F.B := by
  simp [width,ne_of_gt F.np]

def M (s : ℕ) := (F.N*s/3)^4

lemma ns (hs : 0 < s) : F.N ≤ F.N*s :=
  le_mul_of_one_le_right F.np.le (by exact_mod_cast hs)

lemma high (hs : 0 < s) : (F.N*s)^3 ≤ F.M s := by
  have h : 81 ≤ F.N*s := le_trans (by norm_num) (F.huge.trans (F.ns hs))
  rw [M,div_pow,pow_succ _ 3,le_div_iff₀ (by norm_num : (0:ℝ) < 3^4)]
  norm_num
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (F.np.le.trans (F.ns hs)) _)

lemma one : 1 ≤ F.N := le_trans (by norm_num) F.huge

lemma n3 (hs : 0 < s) : F.N^3 ≤ F.M s :=
  (pow_le_pow_left₀ F.np.le (F.ns hs) _).trans (F.high hs)

lemma n (hs : 0 < s) : F.N ≤ F.M s :=
  (le_self_pow₀ F.one (by decide : 3 ≠ 0)).trans (F.n3 hs)

lemma mp (hs : 0 < s) : 0 < F.M s := F.np.trans_le (F.n hs)

lemma fine (hs : 0 < s) : Fine (1/F.M s) :=
  ⟨one_div_pos.mpr (F.mp hs), one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) F.huge 3).trans (F.n3 hs)))⟩

lemma margin (hs : 0 < s) : 1/F.M s*s ≤ (1/F.N)/10000 := by
  have h := F.huge.trans (F.ns hs)
  rw [div_mul_eq_mul_div,div_div,
    div_le_div_iff₀ (F.mp hs) (mul_pos F.np (by norm_num))]
  have a := pow_le_pow_left₀ (by norm_num) h 2
  have k := mul_le_mul_of_nonneg_right (le_trans (show (10000:ℝ) ≤ _ by norm_num) a)
    (F.np.le.trans (F.ns hs))
  linarith only [k,F.high hs]

lemma width_pos (hs : 0 < s) : 0 < F.width s := by
  have := F.np; have := F.bp; unfold width; positivity

lemma width_le (hs : 0 < s) : F.width s ≤ (F.B * F.N^cost)^s := by
  have := F.np; have := F.bp
  exact div_le_self (by positivity) (one_le_pow₀ (F.one.trans (F.ns hs)))

lemma width_log (hs : 0 < s) (e : F.p = 3) :
    Real.log (F.width s) ≤ F.M s := by
  refine (Real.log_le_log (F.width_pos hs) (F.width_le hs)).trans ?_
  rw [Real.log_pow,Real.log_mul F.bp.ne' (pow_ne_zero _ F.np.ne'),Real.log_pow]
  calc
    _ ≤ s * (F.N + F.N*F.N) := mul_le_mul_of_nonneg_left (add_le_add (F.log e)
      (mul_le_mul F.enough (Real.log_le_self F.np.le) (Real.log_nonneg F.one) F.np.le))
      (by positivity)
    _ = F.N*s * (1 + F.N) := by ring
    _ ≤ (F.N*s)^3 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (le_trans (by nlinarith [F.huge])
        (pow_le_pow_left₀ F.np.le (F.ns hs) _)) (F.np.le.trans (F.ns hs))
    _ ≤ _ := F.high hs

lemma growth (hs : 0 < s) :
    F.M s * (F.width s ^ F.p * F.M s ^ powerCost) ≤ F.width (F.p*s) := by
  have := F.np; have := F.bp; have := F.hp.prime.pos
  rw [mul_left_comm]
  have e : F.M s * F.M s ^ powerCost = (F.N*s/3)^cost := by
    rw [M,cost,pow_mul,pow_add,pow_one]
  rw [e,width,width,div_pow,div_mul_eq_mul_div,Nat.cast_mul,
    div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_mul (F.B * F.N^cost),Nat.mul_comm s,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_pow,pow_right_comm]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ F.N*s/3 * (F.N * (3 * s)) := by gcongr; exact F.hp.three
    _ = (F.N*s)^2 := by ring
    _ ≤ _ := pow_le_pow_right₀ (F.one.trans (F.ns hs)) F.hp.prime.two_le

lemma growth_one (hs : 0 < s) (hw : 1 ≤ F.width s) :
    1 ≤ F.width (F.p*s) :=
  le_trans (one_le_mul_of_one_le_of_one_le (F.one.trans (F.n hs))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw)
      (one_le_pow₀ (F.one.trans (F.n hs))))) (F.growth hs)

def fee (s : ℕ) := ((s:ℝ)-1)/F.N

lemma fee_ok (hs : 0 < s) :
    F.p*(1/F.M s) ≤ F.fee (F.p*s) - F.p*F.fee s := by
  have e : F.fee (F.p*s) - F.p*F.fee s = (F.p-1 : ℝ)/F.N := by
    unfold fee
    rw [Nat.cast_mul]
    ring
  rw [e, ← mul_div_assoc,mul_one,div_le_div_iff₀ (F.mp hs) F.np]
  refine le_trans ?_ (le_mul_of_one_le_left (F.mp hs).le (by linarith [F.hp.two]))
  calc
    _ ≤ F.N^2 * F.N :=
      mul_le_mul_of_nonneg_right (F.hp.three.trans (le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) F.huge 2))) F.np.le
    _ ≤ _ := by rw [← pow_succ]; exact F.n3 hs

variable {W : Type} [CommRing W] [Shop W] {π : W}

/-- Multiplication by powers doesn't need a bound for 1. -/
private lemma times (hπ : Small π F.N) {y A} (hy : Small y A) (k : ℕ) :
    Small (π^k*y) (F.N^k*A) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',pow_succ',mul_assoc,mul_assoc]; exact hπ.mul ih

lemma small_combine (hs : 0 < s) (hπ : Small π F.N) {b : Fin F.p → W}
    (hb : ∀ i, Small (b i) (F.width s ^ F.p * F.M s ^ powerCost)) :
    Small (combine π b) (F.width (F.p*s)) := by
  let A := F.width s ^ F.p * F.M s ^ powerCost
  have ann : 0 ≤ A := by have := F.width_pos hs; have := F.mp hs; unfold A; positivity
  have h (i : Fin F.p) : Small (π^i.val*b i) (F.N^2*A) := by
    have three : F.p ≤ 3 := by exact_mod_cast F.hp.three
    exact (F.times hπ (hb i) _).mono (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ F.one (by omega)) ann)
  refine (Shop.Small.total h).mono (le_trans ?_ (F.growth hs))
  rw [Fintype.card_fin, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (F.n3 hs)) ann
  rw [pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_right
    (F.hp.three.trans (le_trans (by norm_num) F.huge)) (sq_nonneg _)

variable [Digits W]

def Can (π : W) (s : ℕ) :=
  1 ≤ F.width s ∧ ∀ (x : Fin s → W), (∀ i, Small (x i) F.B) →
    tickets.Buys (F.fee s) (fun u => ∃ y, Small y (F.width s) ∧
      ∀ t ∈ u, Valid F.p F.N (t π) (fun i => t (x i)) (t y))

omit [Digits W] in
lemma single : F.Can π 1 := by
  rw [Can,F.width_one]
  exact ⟨F.ge,fun x hx => .pure (by simp [fee]) ⟨_,hx 0,fun _ _ => PrefixGate.single _⟩⟩

lemma step (hn : base W ≤ F.N) (hπ : Small π F.N)
    (hs : 0 < s) (h : F.Can π s) : F.Can π (F.p*s) := by
  refine ⟨F.growth_one hs h.1,?_⟩
  intro x hx
  have subs := Ticket.Buys.several (fun i : Fin F.p =>
    h.2 (fun j : Fin s => x (finProdFinEquiv (i,j))) (fun _ => hx _))
  rw [Fintype.card_fin] at subs
  refine subs.bind ?_
  intro u hu
  choose v hv a wa va using hu
  have pw := Ticket.Buys.several (fun i => powerGate F.hp (hn.trans (F.n hs))
    (F.fine hs) le_rfl h.1 (F.width_log hs) (wa i))
  rw [Fintype.card_fin] at pw
  refine ((pw.le (F.fee_ok hs)).map ?_)
  intro u' hu'
  choose v' hv' b wb vb using hu'
  refine ⟨_, F.small_combine hs hπ wb,?_⟩
  intro t ht
  have e : t (combine π b) = combine (t π) (fun i => t (b i)) := by
    simp [combine]
  rw [e]
  exact PrefixGate.step F.huge hs F.hp (F.fine hs) (F.margin hs)
    (fun i => va i t (hv i ht.1)) (fun i => vb i t (hv' i ht.2))

lemma can (hn : base W ≤ F.N) (hπ : Small π F.N) (k : ℕ) :
    F.Can π (F.p^k) := by
  induction k with
  | zero => rw [pow_zero]; exact F.single
  | succ k ih =>
    rw [pow_succ']
    exact F.step hn hπ (pow_pos F.hp.prime.pos _) ih

end Frame
end BSD.H.Gates.PrefixGate

namespace BSD.H.Gates

open PrefixGate

def prefixCost := PrefixGate.cost

/-- Purchase a powering prefix with width `(B*N^c)^m`, cost `m/N`. -/
theorem prefixGate {W : Type} [CommRing W] [Shop W] [Digits W]
    {p} (hp : PrimeChoice p) {m} (hm : ∃ k : ℕ, m = p^k)
    {N} (hn : base W ≤ N) (hc : prefixCost ≤ N)
    {π : W} (hπ : Small π N)
    {B} (hb : 1 ≤ B) (hl : p = 3 → Real.log B ≤ N)
    {x : Fin m → W} (hx : ∀ i, Small (x i) B) :
    tickets.Buys ((m:ℝ)/N) (fun u =>
      ∃ y, Small y ((B*N^prefixCost)^m) ∧
        ∀ t ∈ u, Valid p N (t π) (fun i => t (x i)) (t y)) := by
  obtain ⟨k,rfl⟩ := hm
  let F : Frame := ⟨p,hp,N,Shop.base_ge.trans hn,hc,B,hb,hl⟩
  have fee : F.fee (p^k) ≤ ((p^k:ℕ):ℝ)/F.N :=
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) F.np.le
  refine (((F.can hn hπ k).2 x hx).le fee).map ?_
  rintro u ⟨y,hy,v⟩
  exact ⟨_,hy.mono (F.width_le (pow_pos hp.prime.pos _)),v⟩

end BSD.H.Gates

end OAI.NumberTheory.BirchSwinnertonDyer
