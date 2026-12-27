module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Field

/-!
# An explicit denominator

One reference network suffices. From there we land at a controlled
further cutoff; returning from that costs an explicit power of the
pin prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P4.Fax
open SharedCat

def price (p : Nat.Primes) (D : ℕ) (s : Cut ℝ) (c : ℝ) :=
  D * p.val ^ (D * ⌈(1 + s.val / Real.exp c)^2⌉₊)

lemma price_pos (p : Nat.Primes) {D} (h : 0 < D) (s c) : 0 < price p D s c :=
  Nat.mul_pos h (pow_pos p.2.pos _)

lemma mul_price_dvd (p : Nat.Primes) {D E k : ℕ} (h : 0 < E) (dvd : k*D ∣ E) (s c) :
    k * price p D s c ∣ price p E s c := by
  have le := Nat.le_of_dvd h ((dvd_mul_left ..).trans dvd)
  rw [price,← mul_assoc]
  exact mul_dvd_mul dvd (pow_dvd_pow _ (Nat.mul_le_mul_right _ le))

lemma price_dvd (p : Nat.Primes) {D E} (h : 0 < E) (dvd : D ∣ E) (s c) :
    price p D s c ∣ price p E s c := by
  simpa using mul_price_dvd p (D := D) (k := 1) h (by simpa) s c

namespace Msg

/-- Have the lift with this denominator. -/
def Quote (m : Msg) (C : Context) (s : Cut ℝ) (c : ℝ) (d : ℕ) :=
  ∀ (W : WX C) [Subsingleton W.α] [Nonempty W.α] (i : W.I), ∃! f : m.Blank W i s c, Copies d f

/-- The explicit denominator works. -/
def Bid (m : Msg) (C : Context) (D : ℕ) :=
  ∀ s c, m.Quote C s c (price m.p D s c)

def Fair (m : Msg) (C : Context) :=
  ∃ D, 0 < D ∧ m.Bid C D

variable {m : Msg} {C : Context} {s : Cut ℝ} {c : ℝ} {d e : ℕ}

lemma Quote.mono (q : m.Quote C s c d) (dvd : d ∣ e) : m.Quote C s c e := by
  obtain ⟨k,rfl⟩ := dvd
  rw [mul_comm]
  intro W _ _ i
  obtain ⟨f,a,-⟩ := q W i
  exact ⟨_,a.mul k,fun _ b => Copies.eq b (a.mul k)⟩

lemma Bid.mono (b : m.Bid C d) (pos : 0 < e) (dvd : d ∣ e) : m.Bid C e :=
  fun s c => (b s c).mono (price_dvd _ pos dvd s c)

open Real

private lemma dilate_estimate (p : Nat.Primes) {w : ℝ} (hw : 0 ≤ w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Cut ℝ) c z, c ≤ z → z = log (s.val + exp c) + w →
      dilate p c z ≤ B * (1 + s.val / exp c) := by
  have l := log_pos (by norm_num : (1 : ℝ) < 2)
  have l4 := log_pos (by norm_num : (1 : ℝ) < 4)
  refine ⟨(log 4 + 1 + w) / log 2 + 1,by positivity,fun s c z le eq => ?_⟩
  let r := 1 + s.val / exp c
  have r1 : 1 ≤ r := le_add_of_nonneg_right (div_nonneg s.2 (exp_pos _).le)
  have pos := zero_lt_one.trans_le r1
  have gap : z-c = log r + w := by
    have e : s.val + exp c = r * exp c := by
      simp [r,add_mul,add_comm]
    rw [eq,e,log_mul pos.ne' (exp_pos _).ne',log_exp]; ring
  refine (dilate_bound ..).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr le),gap,add_mul,one_mul, div_mul_eq_mul_div]
  refine add_le_add (div_le_div_of_nonneg_right ?_ l.le) r1
  rw [← add_assoc,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add (le_mul_of_one_le_right l4.le r1) (log_le_self pos.le))
    (le_mul_of_one_le_right hw r1)

private lemma cost (m : Msg) {w : ℝ} (hw : 0 ≤ w) :
    ∃ K : ℕ, ∀ (s : Cut ℝ) c z, c ≤ z → z = log (s.val + exp c) + w →
      ∀ d : ℕ, K ≤ d →
      m.fare s c z ∣ m.p.val ^ (d * ⌈(1 + s.val / exp c)^2⌉₊) := by
  obtain ⟨B,b,g⟩ := dilate_estimate m.p hw
  refine ⟨⌈B*16*m.degree⌉₊,fun s c z le eq d large => pow_dvd_pow _ ?_⟩
  let r := 1 + s.val / exp c
  have rpos : 0 ≤ r := add_nonneg zero_le_one (div_nonneg s.2 (exp_pos _).le)
  have slices_le : (slices c z s.val : ℝ) ≤ 16 * r := by
    refine (slices_bound c z s.val s.2).trans ?_
    rw [min_eq_left le]; unfold r; linarith
  rw [← Nat.cast_le (α := ℝ),repay,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (B*r) * (16*r) * m.degree := by
      gcongr
      exact g s c z le eq
    _ = (B*16*m.degree) * r^2 := by ring
    _ ≤ _ := mul_le_mul (Nat.ceil_le.mp large) (Nat.le_ceil _) (sq_nonneg _) (Nat.cast_nonneg _)

private lemma clears_large {P : ℕ → Prop} (h : ∀ᶠ n in clears, P n) (K : ℕ) :
    ∃ d, 0 < d ∧ K ≤ d ∧ P d := by
  obtain ⟨n,pos,g⟩ := clears_iff.mp h
  exact ⟨n*(K+1),by positivity,(Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ pos),
    g _ (dvd_mul_right ..)⟩

lemma fair_of_score (a : m.ToUnit) (test : ∃ ℓ, a.Residual ℓ)
    (b : ∀ h : Cut ℝ, (1 : ℝ) ≤ h.val → ∀ᶠ d in clears, Score C m h d) :
    m.Fair C := by
  obtain ⟨h,h1,⟨n⟩,w,hw,land⟩ := Network.setup a test C.R.b
  obtain ⟨K,k⟩ := cost m hw
  obtain ⟨D,pos,large,sc,armed⟩ := clears_large ((b h h1).and n.arm) K
  refine ⟨D,pos,fun s c => ?_⟩
  obtain ⟨g,z,mass⟩ := land s c
  obtain ⟨v,vpos,a⟩ := clears_pos (clears_mul D g.arm)
  let r := m.p.val ^ (D * ⌈(1 + s.val / exp c)^2⌉₊)
  have dvd : m.fare s c g.z ∣ r := k s c g.z g.rise z D large
  intro W _ _ i
  refine copy_high vpos ?_ ?_
  · rw [price, ← mul_assoc,mul_comm (v*D)]
    exact a.arrived.mul r
  · rw [price, ← mul_assoc,mul_comm (v*D)]
    exact sc.high n armed g mass a dvd

end Msg
end BSD.P4.Fax

end OAI.NumberTheory.BirchSwinnertonDyer
