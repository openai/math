module

public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Jets.Peel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Shape

inductive Fiber
  | three | four | six
deriving DecidableEq

namespace Fiber

def s (F : Fiber) : Shape := if F = four then .square else .hex

def k (F : Fiber) : ℕ := if F = three then 1 else 2

def d (F : Fiber) : ℝ := (F.k : ℝ) * (F.s.n : ℝ)

def q : Fiber → ℝ
  | .three => 15/8
  | .four => 21/8
  | .six => 31/8

lemma k_pos (F : Fiber) : 0 < F.k := by unfold k; split <;> decide

lemma d_pos (F : Fiber) : 0 < F.d := by cases F <;> simp [d, s, k, n]

lemma one_lt_q (F : Fiber) : 1 < F.q := by cases F <;> norm_num [q]

/-- Baseline loss. -/
def loss (F : Fiber) (p : ℕ) : ℝ :=
  F.s.vd p + if F = six ∧ p = 2 then 1 else 0

/-- Does the second root also see a short flag? -/
def same (F : Fiber) : Bool := decide (F = three)

def minM (F : Fiber) : ℝ := if F = four then 4 else 3

def cap : Fiber → ℝ
  | .three => 1
  | .four => 5/6
  | .six => 2/3

def unitGain (F : Fiber) (M : ℝ) (short : Bool) : ℝ :=
  score F.q (F.s.weightLog short) 1 ((M-1)/M)

/-- A numeric criterion for (valuation threshold M, gain slope j). -/
structure Valid (F : Fiber) (M j : ℝ) : Prop where
  lower : F.minM ≤ M
  capped : j ≤ F.cap * ((M-1)/M)
  tame : 2 * j ≤ F.unitGain M true + F.unitGain M F.same

/-- The second root is the negative when k=2; duplicated when k=1. -/
def mate {K : Type*} [Neg K] (F : Fiber) (a : K) : K :=
  if F = three then a else -a

lemma mate_pow {K : Type*} [Ring K] (F : Fiber) (a : K) :
    (F.mate a) ^ F.k = a ^ F.k := by
  unfold mate k
  split <;> simp

section
variable {p : ℕ} [Fact p.Prime]

/-- X has valuation x ≥ 0. Its relative jet loss is at most 1,
and also at most tax + x / d. -/
structure Pays (F : Fiber) (X : PadicAlgCl p) (x tax : ℝ) : Prop where
  nonneg : 0 ≤ x
  one : JExact X x (x - 1)
  rebate : JExact X x (x - (tax + x / F.d))

variable {F : Fiber} {M j : ℝ} {X Y : PadicAlgCl p} {x g : ℝ}

lemma Pays.neg {c : ℝ} (h : F.Pays X x c) : F.Pays (-X) x c :=
  ⟨h.nonneg, h.one.neg, h.rebate.neg⟩

lemma Pays.mono {c₁ c₂ : ℝ} (h : F.Pays X x c₁) (le : c₁ ≤ c₂) : F.Pays X x c₂ :=
  ⟨h.nonneg, h.one, h.rebate.mono (by gcongr)⟩

/-- Local input data: gain g, before subtracting baseline loss. -/
inductive Input (F : Fiber) (M j : ℝ) (X Y : PadicAlgCl p) (g : ℝ) : Prop where
  | mk {t x y tax : ℝ}
      (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
      (ht : JExact (X - Y) t (t - 1)) (hm : t = 0 ∨ M ≤ t)
      (nonneg : 0 ≤ tax) (le : g ≤ j * t - tax)

lemma Input.padMin (h : F.Input M j X Y g) {a b : PadicAlgCl p}
    (ha : a ^ F.k = X) (hb : b ^ F.k = Y) :
    F.s.padMin a b = 0 := by
  subst X Y
  obtain ⟨hx,hy,cop,-,-,-,-⟩ := h
  have vx := hx.one.val.of_pow F.k_pos.ne'
  have vy := hy.one.val.of_pow F.k_pos.ne'
  rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
  rw [cop, zero_div, mul_zero]

end

/-- The valuation of k. -/
private def u (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0

/-- Total wild depth loss in the worst branch. -/
private def offset (F : Fiber) (p : ℕ) : ℝ :=
  F.u p + F.s.wild p + F.s.vd p

/-- Small table of wild inequalities.
Cost bounds for inactive primes; depth loss bounds and estimate compensating
for the cost of using a smaller test scale at active primes. -/
@[mk_iff]
private structure Safe (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ F.u p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + F.u p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ F.offset p
  off1 : F.offset p ≤ F.minM - 1
  compensate : F.cap * F.offset p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same

private lemma safe (F : Fiber) (p : ℕ) : Safe F p := by
  rw [safe_iff]
  cases F <;>
    simp [u, offset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num

variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}

private lemma inactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.safe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.u p.val) := by
    unfold k u
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x-y) (x-y - (tax + (x+y)/F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, d]
    linarith only [S.cost]

lemma Valid.min_three (h : F.Valid M j) : 3 ≤ M :=
  le_trans (by unfold minM; split <;> norm_num) h.lower

/-- Scale the pair of unit score-tests by z=t−offset/(1−1/M),
so even in the wild branches both tests fit their depth budgets. -/
private lemma active_scale (h : F.Valid M j) (ht : M ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - F.u p.val) (t - F.u p.val - 1) →
        F.s.Local p F.q r (g b)) ∧
      2 * (j*t - F.loss p.val) ≤ g true + g F.same := by
  have S := F.safe p.val
  let D := (M-1)/M
  let O := F.offset p.val
  let z := t - O/D
  have hm := h.min_three
  have pm : 0 < M := by linarith only [hm]
  have pd : 0 < D := div_pos (by linarith only [hm]) pm
  have leD : D ≤ 1 := (div_le_one pm).mpr (by linarith)
  have md : M * D = M - 1 := mul_div_cancel₀ _ pm.ne'
  have off : O ≤ M-1 := S.off1.trans (by gcongr; exact h.lower)
  have pz : 0 ≤ z := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ pd]
    exact off.trans (by rw [← md]; gcongr)
  have od : O / D * D = O := div_mul_cancel₀ _ pd.ne'
  refine ⟨fun b => 2*F.s.vf p.val b + z*F.unitGain M b, ?_, ?_⟩
  · intro b r hr
    have dep : t - O ≤ F.s.depth p.val b (t - F.u p.val) := by
      unfold O offset depth
      linarith only [S.vf b]
    refine Local.scaled b z D (F.unitGain M b) hr.bound ?_ pz pd.le leD ?_ ?_ le_rfl le_rfl
    · unfold O offset at off
      linarith only [off,ht]
    · exact le_trans (sub_le_sub_left (le_div_self S.off0 pd leD) t) dep
    · unfold z
      linarith only [dep, od, md,
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr leD)]
  · have e : O/D*j ≤ F.cap * O := calc
      _ ≤ O/D * (F.cap * D) :=
        mul_le_mul_of_nonneg_left h.capped (div_nonneg S.off0 pd.le)
      _ = _ := by rw [mul_left_comm, od]
    have e' := e.trans S.compensate
    have tame := mul_le_mul_of_nonneg_left h.tame pz
    unfold z at *
    linarith only [tame,e']

/-- Mean local gain on the two roots. -/
lemma Input.gain (h : F.Valid M j) {g : ℝ} (inp : F.Input M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  obtain @⟨t,x,y,tax,hx,hy,cop,ht,hm,nn,le⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactive hx hy cop nn hr,
      inactive hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    rw [h0] at le
    linarith only [le]
  have ht3 := h.min_three.trans hm
  -- X and Y are units here.
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      linarith only [ht3, ht.val.unique e]
  have close : JExact (r ^ F.k - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale h hm p
  have enough : 2 * (g - F.loss p.val) ≤ G true + G F.same :=
    (show _ ≤ 2 * (j*t - F.loss p.val) from by linarith only [le, nn]).trans total
  unfold k at close
  unfold u at good
  unfold same at enough
  unfold mate
  by_cases eq : F = three
  · simp only [ite_eq_left eq, pow_one] at close
    simp only [ite_eq_left eq, sub_zero] at good
    rw [decide_eq_true eq] at enough
    rw [ite_eq_left eq]
    exact ⟨_, _, good true r close, good true r close, enough⟩
  · rw [ite_eq_right eq] at close good ⊢
    rw [decide_eq_false eq] at enough
    let v := VExact.two (p := p.val)
    rcases close.peel_sq_one v (by linarith only [ht3,v.two_le])
        (by linarith only [ht3,v.two_le]) with ⟨e,_⟩|⟨e,_⟩
    · exact ⟨_, _, good true r e,
        good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩
    · rw [add_comm (G true)] at enough
      exact ⟨_, _, good false r (by simpa [ε] using e),
        good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩

end Fiber

end OAI.NumberTheory.Beal.Cyclic
