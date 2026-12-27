module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wave

@[expose] public section
noncomputable section

/-!
Common bookkeeping for asymptotic packet transport.

Scale T (large fixed; η accuracy), regular ternary side and
multiplicity with width per stamp controlled by T. A port
will support a variety of requests at this common side.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Real

structure Dial where
  z : ℕ
  big : 10000 ≤ z

namespace Dial
variable (τ : Dial)

def T : ℝ := τ.z
def η := 1 / τ.T^2

lemma large : 10000 ≤ τ.T := by unfold T; exact_mod_cast τ.big
lemma one : 1 ≤ τ.T := by linarith [τ.large]
lemma pos : 0 < τ.T := by linarith [τ.large]
lemma η_pos : 0 < τ.η := one_div_pos.mpr (pow_pos τ.pos _)
lemma tiny : τ.η ≤ 1/100000000 :=
  one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) τ.large 2))
lemma eq : τ.η * τ.T^2 = 1 :=
  one_div_mul_cancel (pow_ne_zero _ τ.pos.ne')

end Dial

structure Port (τ : Dial) where
  m : ℕ
  n : ℕ
  large : τ.T ≤ m
  safe : 0 < n
  dvd : 3^m ∣ n
  lower : τ.T/2 ≤ log n / m
  upper : log n / m ≤ 8 * τ.T

namespace Port

variable {τ : Dial} (p : Port τ) (S : Surface)

lemma pos : (0 : ℝ) < p.m := τ.pos.trans_le p.large
lemma mp : 0 < p.m := Nat.cast_pos.mp p.pos

def width := log p.n / p.m

lemma span : log p.n = p.m * p.width := (mul_div_cancel₀ _ p.pos.ne').symm

def band (a : ℝ) := stretch (p.m*a)

def req (a : ℝ) (I : Band) (c : Sector) : Request :=
  ⟨c,⟨p.band a I,p.m⟩,p.n⟩

def vol (c : Sector) := p.m * c.share

lemma vol_nonneg (c) : 0 ≤ p.vol c := mul_nonneg p.pos.le c.share_nonneg

lemma vol_full (e) : p.vol (.full e) = p.m := by rw [vol,Sector.share_full,mul_one]

def bill (a s : ℝ) (I : Band) (c : Sector) :=
  S.bill (p.req a I c) a s

variable {a s : ℝ} {I : Band}

lemma len (ha : 0 < a) (I c) :
    (p.req a I c).stamp.len = p.m * I.len := by
  simp [req,Stamp.len,band,stretch_len (mul_pos p.pos ha)]

lemma mass (ha : 0 < a) (I c) :
    a * (p.req a I c).stamp.mass = I.mass := by
  simp only [req,Stamp.mass,band, stretch_mass (mul_pos p.pos ha)]
  field_simp [p.pos.ne']

lemma floor (ha : 0 < a) (I c) :
    S.floor (p.req a I c) a = I.mass / S.d := by
  rw [Surface.floor,← mul_div_assoc,p.mass ha]

lemma ideal (ha : 0 < a) (I c) :
    (p.req a I c).U S.d = p.vol c * (S.d * p.width - I.len) := by
  rw [Request.U,p.len ha]
  change c.share * (S.d * log p.n - _) = _
  rw [p.span,vol]
  ring

lemma regular (ha : 0 < a) (hi : Mild I) (c) : (p.req a I c).Regular :=
  ⟨p.safe,3,Nat.prime_three,p.dvd,(hi.stretch_two (mul_pos p.pos ha)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Band.pos _).le)⟩

lemma ideal_unit (hi : Mild I) : 0 ≤ S.d * p.width - I.len :=
  sub_nonneg.mpr (hi.len_le.trans (one_le_mul_of_one_le_of_one_le S.one_le_d
    (le_trans (by linarith [τ.large]) p.lower)))

lemma E_le {c q} (h : S.feasible (p.req a I c) q) :
    q.E ≤ p.vol c * (S.d * (8*τ.T)) := by
  apply (S.E_le h p.safe).trans
  change c.share * (S.d * log p.n) ≤ _
  rw [p.span, mul_left_comm S.d, ← mul_assoc, mul_comm c.share]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.upper S.pos.le)
    (p.vol_nonneg c)

lemma nonneg (ha : 0 ≤ a) (hs : 0 ≤ s) (I c) : 0 ≤ p.bill S a s I c :=
  S.bill_nonneg ha hs p.safe

/-- Ticket for moving from one request to another, possibly changing port.
Height factor g, entropy factor g*r. -/
structure Relay (t : Port τ) (i j : Band) (c d : Sector) (g r : ℝ) : Prop where
  source : Mild i
  target : Mild j
  pos : 0 < g
  nonneg : 0 ≤ r
  mass : i.mass ≤ r * j.mass + 10000 * τ.η
  len : i.len ≤ j.len + 10000 * τ.η
  width : t.width ≤ p.width + 10000 * τ.η * τ.T
  low : (1-10000*τ.η) * t.vol d ≤ g*r * p.vol c
  high : g * p.vol c ≤ 2 * t.vol d

namespace Relay
variable {p} {t : Port τ} {i j : Band} {c d : Sector} {g r : ℝ}
  (h : p.Relay t i j c d g r)
include h

lemma ideal_le (ha : 0 < a) :
    (t.req a j d).U S.d ≤ g*r * (p.req a i c).U S.d +
      100000 * (τ.η * τ.T * S.d * t.vol d) := by
  have vi := t.vol_nonneg d
  have sd := S.pos
  have η := τ.η_pos
  have one := one_le_mul_of_one_le_of_one_le τ.one S.one_le_d
  have unit : S.d * p.width - i.len ≤ S.d * (8*τ.T) :=
    le_trans (sub_le_self _ i.len_pos.le) (mul_le_mul_of_nonneg_left p.upper sd.le)
  rw [t.ideal S ha,p.ideal S ha]
  linear_combination
    mul_le_mul_of_nonneg_right h.low (p.ideal_unit S h.source) +
    (S.d * t.vol d) * h.width + (t.vol d) * h.len +
    (10000 * τ.η * t.vol d) * unit +
    (10000 * τ.η * t.vol d) * one

lemma excess_le (ha : 0 < a) {q q'} (hq : S.feasible (p.req a i c) q)
    (height : q'.h ≤ g * q.h)
    (entropy : g*r*q.E ≤ q'.E + τ.η * τ.T * S.d * t.vol d) :
    a * (t.req a j d).X S.d q' ≤ g * (a * (p.req a i c).X S.d q) +
      160004 * (τ.η * τ.T * S.d * t.vol d) := by
  have sd := S.pos
  have v := t.vol_nonneg d
  have η := τ.η_pos
  have T := τ.pos
  have f : i.mass / S.d ≤ r * (j.mass / S.d) + 10000 * τ.η := by
    apply (div_le_div_of_nonneg_right h.mass sd.le).trans
    rw [add_div,mul_div_assoc]
    exact add_le_add le_rfl (div_le_self (by positivity) S.one_le_d)
  have small := (div_le_self j.mass_pos.le S.one_le_d).trans h.target.mass_le
  have g0 := h.pos
  have jm := j.mass_pos
  have e := S.E_nonneg hq
  simp only [Request.X, mul_sub, ← mul_assoc, ← mul_div_assoc, p.mass ha, t.mass ha]
  linear_combination
    a * height + (j.mass/S.d) * entropy + (τ.η*τ.T*S.d*t.vol d) * small +
    (g * q.E) * f + (g * 10000 * τ.η) * p.E_le S hq +
    (10000 * τ.η * S.d * (8*τ.T)) * h.high

lemma transfer (ha : 0 < a)
    {s' : ℝ} (hs : 0 ≤ s') (hs' : s' ≤ τ.T) (charge : s' * r ≤ s)
    (map : ∀ q, S.feasible (p.req a i c) q →
      ∃ q', S.feasible (t.req a j d) q' ∧ q'.h ≤ g*q.h ∧
        g*r*q.E ≤ q'.E + τ.η * τ.T * S.d * t.vol d) :
    t.bill S a s' j d ≤ g * p.bill S a s i c + 300000 * S.d * t.vol d := by
  rw [← sub_le_iff_le_add, ← div_le_iff₀' h.pos]
  refine S.le_bill p.safe fun q hq => (div_le_iff₀' h.pos).mpr ?_
  rw [sub_le_iff_le_add]
  obtain ⟨u, hu, height, entropy⟩ := map q hq
  apply (S.bill_le ha.le hs hu).trans
  have dx := h.excess_le S ha hq height entropy
  let err := τ.η * τ.T * S.d * t.vol d
  have dd : (t.req a j d).D S.d u ≤ g*r * (p.req a i c).D S.d q + 100001 * err := by
    unfold Request.D err
    linear_combination h.ideal_le S ha + entropy
  have nn := S.D_nonneg hq (p.regular ha h.source _)
  have err0 : 0 ≤ err := mul_nonneg
    (mul_nonneg (mul_nonneg τ.η_pos.le τ.pos.le) S.pos.le) (t.vol_nonneg d)
  rw [Surface.cost, Surface.cost,
    posPart_eq_self.mpr (S.D_nonneg hu (t.regular ha h.target _)),
    posPart_eq_self.mpr nn]
  have large : 160004 + 100001*s' ≤ 300000 * τ.T := by linarith [τ.one]
  have bulk := mul_le_mul_of_nonneg_right large err0
  unfold err at *
  have g0 := h.pos
  linear_combination dx + s' * dd + (g * (p.req a i c).D S.d q) * charge +
    bulk + (300000 * S.d * t.vol d) * τ.eq

end Relay

lemma log3_low : (1:ℝ)/2 ≤ log 3 := by
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)]

lemma log3_high : log 3 ≤ 2 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

/-- Port available for a ternary side, with a small relative allowance. -/
lemma ternary {m n : ℕ} (hm : τ.T ≤ m)
    {u : ℝ} (hu : u ≤ τ.T)
    (low : m * τ.T ≤ n)
    (high : (n:ℝ) ≤ m * (τ.T + u)) :
    ∃ p : Port τ, p.m = m ∧ p.n = 3^n ∧
      τ.T * log 3 ≤ p.width ∧ p.width ≤ (τ.T + u) * log 3 := by
  have d : m ≤ n := by exact_mod_cast le_trans (le_mul_of_one_le_right (by positivity) τ.one) low
  have mp := τ.pos.trans_le hm
  have eq : log ((3^n:ℕ):ℝ) / m = (n/m) * log 3 := by
    push_cast
    rw [log_pow]
    ring
  have left : τ.T * log 3 ≤ log ((3^n:ℕ):ℝ) / m :=
    eq.symm ▸ mul_le_mul_of_nonneg_right ((le_div_iff₀' mp).mpr low) (by positivity)
  have right : log ((3^n:ℕ):ℝ) / m ≤ (τ.T + u) * log 3 :=
    eq.symm ▸ mul_le_mul_of_nonneg_right ((div_le_iff₀' mp).mpr high) (by positivity)
  refine ⟨⟨m,3^n,hm,by positivity,pow_dvd_pow _ d,le_trans ?_ left,right.trans ?_⟩,rfl,rfl,left,right⟩
  · linarith only [mul_le_mul_of_nonneg_left log3_low τ.pos.le]
  · calc
      _ ≤ (τ.T + τ.T) * 2 := mul_le_mul (by gcongr) log3_high (by positivity) (add_nonneg τ.pos.le τ.pos.le)
      _ ≤ 8 * τ.T := by linarith [τ.pos]

lemma pair {m k r b : ℕ} (hm : τ.T ≤ m) (hk : τ.T ≤ k)
    (low : (m:ℝ) ≤ (r:ℝ) * k) (high : (r:ℝ) * k ≤ (1+τ.η)*m)
    (hb : b ≤ τ.η * k) :
    ∃ p t : Port τ,
      p.m = k ∧ p.n = 3^(k*τ.z) ∧ t.m = m ∧ t.n = 3^(r*(k*τ.z+b)) ∧
      t.width ≤ p.width + 10000 * τ.η * τ.T := by
  have eq : k * τ.T = (k*τ.z : ℕ) := by rw [Nat.cast_mul]; rfl
  obtain ⟨p,a,c,w,_⟩ := ternary hk τ.pos.le eq.le (by rw [← eq,add_zero])
  have T := τ.pos
  have η := τ.η_pos
  have low' : m * τ.T ≤ (r*(k*τ.z+b) : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_add,← eq]
    linear_combination τ.T * low + (r:ℝ) * Nat.cast_nonneg (α := ℝ) b
  have tiny : 3*τ.η * τ.T ≤ τ.T := mul_le_of_le_one_left T.le (by linarith [τ.tiny])
  have high' : ((r*(k*τ.z+b):ℕ):ℝ) ≤ m * (τ.T + 3*τ.η * τ.T) := by
    rw [Nat.cast_mul,Nat.cast_add,← eq]
    have u : 1 + τ.η ≤ 2 * τ.T := by linarith [τ.tiny,τ.one]
    linear_combination (r:ℝ) * hb + (τ.T + τ.η) * high + (m * τ.η) * u
  obtain ⟨t,d,e,_,f⟩ := ternary hm tiny low' high'
  refine ⟨p,t,a,c,d,e,?_⟩
  have h : 3 * log 3 ≤ 10000 := by linarith [log3_high]
  linear_combination f + w + (τ.η * τ.T) * h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Port
