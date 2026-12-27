module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.SumCost
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Order.Zorn
import Mathlib.Tactic.Positivity

/-!
# Extending tensor budgets

Isolate the Hahn-Banach portion of H2, maximal-height argument. Work on
a commutative tensor monoid (orbits of symmetry). A budget is a tensor-
closed family of upper bounds majorizing a superadditive real-or-infinite
demand `F`. Maximal budgets produce additive prices characterized by lower
witnesses. The witness iteration trick enforcing grade inequalities is
also purely monoidal, assuming one binary inequality on demand.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Budgeting
open scoped NNReal

variable {M : Type*} [CommMonoid M]

structure Demand (F : M → WithTop ℝ) : Prop where
  nonneg (x) : 0 ≤ F x
  mul (x y) : F x + F y ≤ F (x*y)

structure Budget (F : M → WithTop ℝ) (B : M → ℝ → Prop) : Prop where
  neutral : B 1 0
  tensor ⦃x y a b⦄ : B x a → B y b → B (x*y) (a+b)
  covers ⦃x a⦄ : B x a → F x ≤ ↑a

/-- Additive prices from maximal budgets. -/
structure Price (F h : M → WithTop ℝ) : Prop where
  neutral : h 1 = 0
  tensor (x y) : h (x*y) = h x + h y
  covers (x) : F x ≤ h x
  witness ⦃x : M⦄ ⦃a : ℝ⦄ : ↑a < h x →
    ∃ (k : ℕ) (y : M) (b : ℝ), k ≠ 0 ∧ h y ≤ ↑b ∧ ↑(k*a+b) < F (x^k*y)

variable {F : M → WithTop ℝ} {B : M → ℝ → Prop}

theorem extend_budget (b : Budget F B) :
    ∃ B', B ≤ B' ∧ Maximal (Budget F) B' := by
  apply zorn_le_nonempty₀ { B | Budget F B } _ B b
  intro c hc ht t ht'
  refine ⟨fun x a => ∃ t ∈ c, t x a, ⟨⟨t,ht',(hc ht').neutral⟩, ?_, ?_⟩, ?_⟩
  · rintro x y r s ⟨u,hu,hr⟩ ⟨v,hv,hs⟩
    obtain ⟨w,hw,h₁,h₂⟩ := ht.directedOn u hu v hv
    exact ⟨w,hw,(hc hw).tensor (h₁ _ _ hr) (h₂ _ _ hs)⟩
  · rintro x r ⟨u,hu,hr⟩
    exact (hc hu).covers hr
  · intro u hu x r hr
    exact ⟨u,hu,hr⟩

/-- Test for adjoining a bound to a maximal family, leading to witnesses. -/
theorem mem_of_trials (b : Maximal (Budget F) B) {x : M} {a : ℝ}
    (ha : ∀ (k : ℕ) (y : M) (r : ℝ), k ≠ 0 → B y r →
      F (x^k*y) ≤ ↑(k*a+r)) : B x a := by
  let D := fun z s => ∃ (k : ℕ) (y : M) (r : ℝ),
    B y r ∧ x^k*y = z ∧ k*a+r = s
  have sub : B ≤ D := fun z s hs => ⟨0,z,s,hs,by simp,by simp⟩
  have d : Budget F D := by
    refine ⟨sub _ _ b.1.neutral, ?_, ?_⟩
    · rintro _ _ _ _ ⟨i,y,r,hr,rfl,rfl⟩ ⟨j,z,s,hs,rfl,rfl⟩
      exact ⟨i+j,y*z,r+s,b.1.tensor hr hs,
        by rw [pow_add, mul_mul_mul_comm],
        by rw [Nat.cast_add, add_mul, add_add_add_comm]⟩
    · rintro _ _ ⟨i,y,r,hr,rfl,rfl⟩
      by_cases hi : i = 0
      · simpa [hi] using b.1.covers hr
      · exact ha i y r hi hr
  exact b.2 d sub x a ⟨1,1,0,b.1.neutral,by simp,by simp⟩

theorem Budget.pow (b : Budget F B) {x a} (ha : B x a) (k : ℕ) : B (x^k) (k*a) := by
  induction k with
  | zero => simpa using b.neutral
  | succ k ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact b.tensor ih ha

private theorem graph (b : Maximal (Budget F) B) (x : M) :
    ∃ c : WithTop ℝ, ∀ a : ℝ, B x a ↔ c ≤ ↑a := by
  let s := insert (⊤ : WithTop ℝ) ((↑) '' {a | B x a})
  have gl : IsGLB s (sInf s) := by
    refine isGLB_csInf ⟨⊤, .inl rfl⟩ ?_
    refine ⟨F x, ?_⟩
    rintro _ (rfl | ⟨a,ha,rfl⟩)
    · exact le_top
    · exact b.1.covers ha
  refine ⟨_, fun a => ⟨fun ha => gl.1 (.inr ⟨a,ha,rfl⟩), fun ha => mem_of_trials b ?_⟩⟩
  intro k y r hk hr
  have hk' : 0 < (k:ℝ) := by positivity
  refine Cost.lower fun t ht => ?_
  rw [WithTop.coe_le_coe, ← sub_le_iff_le_add, ← div_le_iff₀' hk', ← WithTop.coe_le_coe]
  apply le_trans _ ha
  apply gl.2
  rintro _ (rfl | ⟨u, hu, rfl⟩)
  · exact le_top
  · rw [WithTop.coe_le_coe, div_le_iff₀' hk', sub_le_iff_le_add, ← WithTop.coe_le_coe]
    exact ht.le.trans (b.1.covers (b.1.tensor (b.1.pow hu k) hr))

theorem Demand.pow (f : Demand F) {x : M} {a : ℝ} (ha : ↑a ≤ F x) (k : ℕ) :
    ↑(k*a) ≤ F (x^k) := by
  induction k with
  | zero => simpa using f.nonneg (1:M)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]
    exact (add_le_add ih ha).trans (f.mul ..)

theorem price_exists (f : Demand F) (b₀ : Budget F B) :
    ∃ h, Price F h ∧ ∀ ⦃x a⦄, B x a → h x ≤ ↑a := by
  obtain ⟨C,sub,b⟩ := extend_budget b₀
  choose h g using graph b
  have cov (x) : F x ≤ h x :=
    Cost.upper fun a e => b.1.covers ((g _ _).mpr e.le)
  have wit {x : M} {a : ℝ} (ha : ↑a < h x) :
      ∃ (k : ℕ) (y : M) (c : ℝ), k ≠ 0 ∧ C y c ∧ ↑(k*a+c) < F (x^k*y) := by
    by_contra! neglect
    exact ha.not_ge ((g _ _).mp (mem_of_trials b neglect))
  refine ⟨h, ⟨le_antisymm ((g _ _).mp b.1.neutral) ((f.nonneg _).trans (cov _)), ?_, cov, ?_⟩,
    fun x a hx => (g _ _).mp (sub _ _ hx)⟩
  · intro x y
    refine le_antisymm (Cost.upper_add fun r s hr hs =>
      (g _ _).mp (b.1.tensor ((g _ _).mpr hr.le) ((g _ _).mpr hs.le))) ?_
    refine Cost.lower_add fun r s hr hs => Cost.upper fun t ht => ?_
    obtain ⟨k,u,a,hk,hu,ha⟩ := wit hr
    obtain ⟨l,v,c,hl,hv,hc⟩ := wit hs
    have lower := (add_le_add (f.pow ha.le l) (f.pow hc.le k)).trans (f.mul ..)
    rw [mul_pow,mul_pow,mul_mul_mul_comm, ← pow_mul, ← pow_mul,
      mul_comm l k, ← mul_pow, ← WithTop.coe_add] at lower
    have upper := b.1.covers (b.1.tensor (b.1.pow ((g _ _).mpr ht.le) (k*l))
      (b.1.tensor (b.1.pow hu l) (b.1.pow hv k)))
    have hreal := WithTop.coe_le_coe.mp (lower.trans upper)
    rw [Nat.cast_mul] at hreal
    have pos : 0 < (k:ℝ) * l := by positivity
    exact WithTop.coe_le_coe.mpr ((mul_le_mul_iff_right₀ pos).mp (by linarith only [hreal]))
  · intro x a ha
    obtain ⟨k,y,c,hk,hc,hl⟩ := wit ha
    exact ⟨k,y,c,hk,(g _ _).mp hc,hl⟩

variable {h : M → WithTop ℝ}

theorem Price.pow (H : Price F h) (x : M) (n : ℕ) :
    h (x^n) = (n : ℝ≥0) • h x := by
  induction n with
  | zero => simp [H.neutral]
  | succ n ih => rw [pow_succ, H.tensor, ih, Nat.cast_succ, add_smul, one_smul]

/-- Binary balancing engine used twice. `e` is expected final absolute
mismatch given left count i, right count j and m remaining. No explicit
binomial sums. -/
theorem burn (N : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (P : ℕ → ℕ → ℕ → ℝ → Prop)
    (leaf : ∀ i j, i+j=N → P i j 0 |(i:ℝ) - p*N|)
    (node : ∀ i j m a b, i+j+(m+1)=N → P (i+1) j m a → P i (j+1) m b →
      P i j (m+1) (p*a+q*b)) :
    ∃ e, e^2 ≤ (N:ℝ) ∧ P 0 0 N e := by
  have inter (m i j : ℕ) (h : i+j+m=N) :
      ∃ e, e^2 ≤ ((i:ℝ) - p*((N:ℝ)-m))^2 + m ∧ P i j m e := by
    induction m generalizing i j with
    | zero => exact ⟨_, by simp [sq_abs], leaf _ _ (by omega)⟩
    | succ m ih =>
      obtain ⟨a,ha,pa⟩ := ih (i+1) j (by omega)
      obtain ⟨b,hb,pb⟩ := ih i (j+1) (by omega)
      refine ⟨_, ?_, node _ _ _ _ _ h pa pb⟩
      obtain rfl : q = 1 - p := by linarith
      rw [Nat.cast_add, Nat.cast_one] at ha ⊢
      have slack := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (a-b))
      linarith only [mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb hq,
        slack, sq_nonneg (p-1/2)]
  simpa using inter N 0 0 (by omega)

private theorem absorb {r s n i j : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : i+j=n*(r+s)) :
    ∃ t ≤ n, r*t ≤ i ∧ s*t ≤ j ∧ (n:ℝ)-t ≤ |(i:ℝ) - (r:ℝ)*n| := by
  rw [mul_comm n _, add_mul] at h
  have aux (a b l k : ℕ) (ha : 0 < a) (hle : l ≤ a*n) (hsum : l+k=a*n+b*n) :
      ∃ t ≤ n, a*t ≤ l ∧ b*t ≤ k ∧ n ≤ t+(a*n-l) := by
    let d := a*n-l
    refine ⟨n-d, Nat.sub_le _ _, ?_, ?_, by omega⟩
    · have hd : d ≤ a*d := Nat.le_mul_of_pos_left d ha
      rw [Nat.mul_sub]
      omega
    · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by omega)
  rcases le_total i (r*n) with hi | hi
  · obtain ⟨t,h₁,h₂,h₃,h₄⟩ := aux r s i j hr hi h
    refine ⟨t,h₁,h₂,h₃, ?_⟩
    have hint : n+i ≤ t+r*n := by omega
    have : (n:ℝ)+i ≤ t+r*n := by exact_mod_cast hint
    exact (show (n:ℝ)-t ≤ -_ from by linarith).trans (neg_le_abs _)
  · obtain ⟨t,h₁,h₂,h₃,h₄⟩ := aux s r j i hs (by omega) (by omega)
    refine ⟨t,h₁,h₃,h₂, ?_⟩
    have hint : n+r*n ≤ t+i := by omega
    have : (n:ℝ)+r*n ≤ t+i := by exact_mod_cast hint
    apply le_trans _ (le_abs_self _)
    linarith

theorem vanish {a C L : ℝ}
    (h : ∀ n : ℕ, ∃ e : ℝ, e^2 ≤ n*L ∧ n*a ≤ C*e) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C^2*L/a^2))
  obtain ⟨hn,hn'⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ (sq_pos_of_pos ha)] at hn'
  obtain ⟨e,he,h'⟩ := h n
  have ha' := pow_le_pow_left₀ (mul_nonneg hn.le ha.le) h' 2
  linarith only [mul_lt_mul_of_pos_left hn' hn,
    mul_le_mul_of_nonneg_left he (sq_nonneg C), ha']

/-- Abstract grade propagation through witnesses, one batch. -/
private theorem batch (f : Demand F) (H : Price F h)
    {x y z : M} {p q : ℝ≥0} (hsum : p+q=1) {g : ℝ}
    (split : ∀ v, p • F (y*v) + q • F (z*v) + ↑g ≤ F (x*v))
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hp : (p:ℝ) * ((r:ℝ)+s) = r)
    {u : M} {b w c : ℝ} (hb : h u ≤ ↑b)
    (hw : ↑w ≤ F (y^r*z^s*u)) (hc : h x ≤ ↑c) :
    w + ((r:ℝ)+s)*g ≤ ((r:ℝ)+s)*c + b := by
  refine sub_nonpos.mp (vanish (C:= |w|) (L:=(r:ℝ)+s) fun n => ?_)
  let N := n*(r+s)
  have hN : (N:ℝ) = n*((r:ℝ)+s) := by simp [N]
  let v (i j m : ℕ) := y^i*z^j*x^m*u^n
  let P (i j m : ℕ) (e : ℝ) := ↑(n*w + m*g - |w| *e) ≤ F (v i j m)
  have hone : (p:ℝ)+q = 1 := by exact_mod_cast hsum
  have leaf : ∀ i j, i+j=N → P i j 0 |(i:ℝ) - p*N| := by
    intro i j hn
    obtain ⟨t,ht,h₁,h₂,h₃⟩ := absorb hr hs hn
    have hd : (y^r*z^s*u)^t ∣ v i j 0 := by
      dsimp [v]
      rw [pow_zero,mul_one,mul_pow,mul_pow,← pow_mul,← pow_mul]
      exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ h₁) (pow_dvd_pow _ h₂)) (pow_dvd_pow _ ht)
    unfold P
    rw [hN, mul_comm (n:ℝ) ((r:ℝ)+s), ← mul_assoc (p:ℝ), hp]
    apply le_trans _ ((f.pow hw t).trans _)
    · have : 0 ≤ (n:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast ht)
      rw [WithTop.coe_le_coe,Nat.cast_zero]
      linarith only [mul_le_mul_of_nonneg_left (le_abs_self w) this,
        mul_le_mul_of_nonneg_left h₃ (abs_nonneg w)]
    · obtain ⟨a,ha⟩ := hd
      rw [ha]
      exact (le_add_of_nonneg_right (f.nonneg a)).trans (f.mul ..)
  obtain ⟨e,he,low⟩ := burn N p.coe_nonneg q.coe_nonneg hone P leaf (by
    intro i j m a b hm h₁ h₂
    unfold P at *
    rw [show v i j (m+1) = x * v i j m by unfold v; rw [pow_succ]; ac_rfl]
    rw [show v (i+1) j m = y * v i j m by unfold v; rw [pow_succ]; ac_rfl] at h₁
    rw [show v i (j+1) m = z * v i j m by unfold v; rw [pow_succ]; ac_rfl] at h₂
    apply le_trans _ (split _)
    apply le_trans _ (add_le_add (add_le_add (Cost.smul_le h₁ p) (Cost.smul_le h₂ q)) le_rfl)
    rw [Cost.smul_coe, Cost.smul_coe, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_le_coe, Nat.cast_succ, show (q:ℝ) = 1 - p by linarith only [hone]]
    exact le_of_eq (by ring))
  unfold P v at low
  rw [pow_zero,pow_zero,mul_one,one_mul] at low
  refine ⟨e, by rwa [hN] at he, ?_⟩
  have hi := low.trans (H.covers _)
  rw [H.tensor,H.pow,H.pow] at hi
  have t := hi.trans (add_le_add (Cost.smul_le hc _) (Cost.smul_le hb _))
  rw [Cost.smul_coe,Cost.smul_coe, NNReal.coe_natCast, NNReal.coe_natCast,
    ← WithTop.coe_add, WithTop.coe_le_coe, hN] at t
  linarith only [t]

/-- Binary grade recurrence for demand implies the same inequality for any
maximal price, via witnesses, independent-trial batching and a
variance-controlled boundary loss. -/
theorem Price.grade (H : Price F h) (f : Demand F) {r s : ℕ}
    {x y z : M} {p q : ℝ≥0} (hsum : p+q=1)
    (hr : 0 < r) (hs : 0 < s) (hp : ((r:ℝ≥0)+s)*p = r) {g : ℝ}
    (split : ∀ v, p • F (y*v) + q • F (z*v) + ↑g ≤ F (x*v)) :
    p • h y + q • h z + ↑g ≤ h x := by
  have nz : (r:ℝ≥0)+s ≠ 0 := by positivity
  have hq : ((r:ℝ≥0)+s)*q = s := by
    apply add_left_cancel (a := (r:ℝ≥0))
    calc
      _ = ((r:ℝ≥0)+s)*(p+q) := by rw [mul_add,hp]
      _ = _ := by rw [hsum,mul_one]
  refine Cost.upper fun c hc => (Cost.smul_le_iff nz).mp ?_
  rw [smul_add, smul_add, ← mul_smul, ← mul_smul, hp, hq, ← H.pow, ← H.pow, ← H.tensor,
    Cost.smul_coe, Cost.smul_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_natCast]
  refine Cost.lower_add fun a t ha ht => ?_
  obtain ⟨k,u,b,hk,hb,hw⟩ := H.witness ha
  rw [mul_pow, ← pow_mul, ← pow_mul] at hw
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  have hp' : (p:ℝ) * (((r*k:ℕ):ℝ)+ ↑(s*k:ℕ)) = ↑(r*k:ℕ) := by
    have : (p:ℝ) * ((r:ℝ)+s) = (r:ℝ) := by rw [mul_comm]; exact_mod_cast hp
    rw [Nat.cast_mul,Nat.cast_mul, ← add_mul, ← mul_assoc, this]
  have lim := batch f H hsum split (Nat.mul_pos hr hk') (Nat.mul_pos hs hk')
    hp' hb hw.le hc.le
  rw [Nat.cast_mul,Nat.cast_mul] at lim
  rw [WithTop.coe_lt_coe] at ht
  have hkR : 0 < (k:ℝ) := by positivity
  rw [WithTop.coe_le_coe]
  exact (mul_le_mul_iff_right₀ hkR).mp (by linarith only [lim,mul_lt_mul_of_pos_left ht hkR])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Budgeting
