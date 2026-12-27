module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Surface

@[expose] public section
noncomputable section

/-!
Interface between the concrete gates/capsules and numerical argument.
The spool combines "slot" packets into a higher-multiplicity packet.
A dyadic round buys a new target at the new price from (one of) the
old target and (m of) the slots; also refunds (m of) the slot at old price.

All the field-dependent estimates feed into this interface with
one (absolute) sufficiently large C. The field-dependent parameter R
should be thought of as a log height; it matters that the slack in
the spool's width can be linear in R.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

/-- Potential per lane, tested on quotes. -/
def Φ (a P : ℝ) (q : Quote) := a*q.h - P*q.E

/-- Spool parameters.

`slot`: multiplicity s, width v base-p digits, slightly enlarged input band.
`target`: multiplicity m*s, width m*(v+b) base-p digits.
b denotes slack digits (precision price).
-/
structure Spool (C : ℕ) (R : ℝ) (p s : ℕ) where
  e : Axis
  m : ℕ
  v : ℕ
  b : ℕ
  I : Band
  J : Band
  N : ℝ
  prime : p = 2 ∨ p = 3
  power : ∃ k : ℕ, m = p^k
  base : 10000 * Real.exp R ≤ N
  cost : C ≤ N
  ternary : p = 3 → v * Real.log p + R ≤ N
  width : (4 : ℝ) * N ^ C ≤ p ^ b
  left : m * I.a < (1-1/N) * J.a
  right : (1+1/N) * J.b < m * I.b

variable {C : ℕ} {R : ℝ} {p s : ℕ}

namespace Spool

variable (w : Spool C R p s)
def side := p ^ (w.m * (w.v+w.b))

def slot : Request := ⟨.full w.e,⟨w.I,s⟩,p^w.v⟩

def target : Request := ⟨.full w.e,⟨w.J,w.m*s⟩,w.side⟩

include w in
lemma prime_pos : 0 < p := by have := w.prime; omega

lemma m_pos : 0 < w.m := by
  obtain ⟨k,e⟩ := w.power
  exact e.symm ▸ pow_pos w.prime_pos _

lemma side_pos : 0 < w.side := pow_pos w.prime_pos _

end Spool

/-- Normalized octaves with room to spare. -/
structure Mild (I : Band) : Prop where
  lower : 0.3 ≤ I.a
  upper : I.b ≤ 3
  ratio : I.b ≤ 1.95 * I.a

def stretch (a : ℝ) (I : Band) : Band :=
  if h : 0 < a then
    ⟨a*I.a,a*I.b,mul_pos h I.pos,mul_lt_mul_of_pos_left I.lt h⟩
  else I

/-- Dyadic round with n markers per basis coordinate (n can be 0).
`r` is a log-precision for markers. -/
structure Spin (C : ℕ) (R : ℝ) extends Spool C R 2 1 where
  a : ℝ
  pos : 0 < a
  mild : ∃ K : Band, Mild K ∧ J = stretch (m*a) K
  r : ℕ
  rp : 0 < r
  fine : C ≤ (2 : ℝ)^r
  precision : (2 : ℝ)^r ≤ N
  P : ℝ
  P' : ℝ
  prices : 0 ≤ P ∧ P ≤ P'
  n : ℕ
  limit : n ≤ m * b + r
  earn : 0 < n → C * r ≤ v ∧ C * r ≤ P

namespace Spin
variable (w : Spin C R)

def Q : ℕ := 2^w.r

lemma qval : (w.Q : ℝ) = 2^w.r := by simp [Q]

lemma qpos : 0 < w.Q := pow_pos (by decide) _

def enlarged := w.target.resize ((w.Q+10)*w.side)

def loss (d : ℝ) := C * (w.m + d*w.n) * (1+w.P') / w.Q

def saving (d : ℝ) := d * w.n * (w.P' - w.P) * Real.log 2

end Spin

/-- The three operations instantiated in the market. -/
structure Rig (S : Surface) (C : ℕ) (R : ℝ) : Prop where
  big : 10000 ≤ C
  grain : 1 ≤ R
  /-- Ordinary sensor. -/
  unit (e : Axis) (I : Band) (hn : I.b ≤ 2 * I.a) (n : ℕ) (npos : 0 < n) :
    let r : Request := ⟨.full e,⟨I,1⟩,n⟩
    ∃ q, S.feasible r q ∧ r.D S.d q ≤ 0 ∧ I.a * r.X S.d q ≤ 4*R
  /-- Multiply multiplicity in a slot quote. -/
  raise {p s : ℕ} (w : Spool C R p s) {q} (hq : S.feasible w.slot q) :
    ∃ t, S.feasible w.target t ∧ t.h ≤ w.m * q.h ∧ w.m * q.E - w.m / w.N ≤ t.E
  /-- Dyadic upgrade comparison with a refund quote z. -/
  round (w : Spin C R) {q t} (hq : S.feasible w.slot q) (ht : S.feasible w.target t) :
    ∃ y z, S.feasible w.enlarged y ∧ S.feasible w.slot z ∧
      Φ w.a w.P' y + w.m * Φ w.a w.P z ≤
        Φ w.a w.P t + w.m * Φ w.a w.P' q + w.loss S.d - w.saving S.d

section

variable {a : ℝ} {I J : Band}

lemma stretch_a (ha : 0 < a) (I : Band) : (stretch a I).a = a*I.a := by simp [stretch,ha]
lemma stretch_b (ha : 0 < a) (I : Band) : (stretch a I).b = a*I.b := by simp [stretch,ha]

lemma stretch_ratio (ha : 0 < a) (I : Band) :
    (stretch a I).b / (stretch a I).a = I.b / I.a := by
  rw [stretch_a ha,stretch_b ha,mul_div_mul_left _ _ ha.ne']

lemma stretch_len (ha : 0 < a) (I : Band) :
    (stretch a I).len = I.len := by rw [Band.len,Band.len,stretch_ratio ha]

lemma stretch_mass (ha : 0 < a) (I : Band) :
    (stretch a I).mass = I.mass/a := by
  rw [Band.mass,Band.mass,stretch_a ha,stretch_b ha]
  ring

lemma stretch_sub (ha : 0 < a) : (stretch a I).sub (stretch a J) ↔ I.sub J := by
  simp [Band.sub,stretch_a ha,stretch_b ha,mul_le_mul_iff_right₀ ha]

namespace Mild
variable (h : Mild I)
include h

lemma two : I.b ≤ 2 * I.a := by linarith [h.ratio,I.pos]

lemma stretch_two (ha : 0 < a) : (stretch a I).b ≤ 2 * (stretch a I).a := by
  rw [stretch_a ha,stretch_b ha,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.two ha.le

lemma mass_le : I.mass ≤ 4 := calc
  _ ≤ 1/I.a := sub_le_self _ (one_div_nonneg.mpr I.pos_b.le)
  _ ≤ 4 := (div_le_iff₀ I.pos).mpr (by linarith [h.lower])

lemma len_le : I.len ≤ 1 := by
  have ratio := (div_le_iff₀ I.pos).mpr h.two
  apply (Real.log_le_sub_one_of_pos (div_pos I.pos_b I.pos)).trans
  linarith

omit h in
private lemma tip {x y δ : ℝ} (hx : 0.3 ≤ x) (hy : 0.3 ≤ y)
    (hδ : 0 ≤ δ) (hd : y ≤ x + δ) :
    1/x - 1/y ≤ 12 * δ ∧ Real.log y - Real.log x ≤ 4 * δ := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  constructor
  · rw [div_sub_div _ _ xp.ne' yp.ne', div_le_iff₀ (by positivity)]
    linarith [show 12 * δ * (0.3*0.3) ≤ 12 * δ * (x*y) from by gcongr]
  · rw [← Real.log_div yp.ne' xp.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ xp]
    nlinarith

lemma widen (g : Mild J) {δ : ℝ} (hδ : 0 ≤ δ)
    (l : I.a ≤ J.a + δ) (r : J.b ≤ I.b + δ) :
    J.mass ≤ I.mass + 24*δ ∧ J.len ≤ I.len + 8*δ := by
  obtain ⟨e,f⟩ := tip g.lower h.lower hδ l
  obtain ⟨u,v⟩ := tip (h.lower.trans I.lt.le) (g.lower.trans J.lt.le) hδ r
  rw [Band.mass,Band.mass,Band.len,Band.len,Real.log_div J.pos_b.ne' J.pos.ne',
    Real.log_div I.pos_b.ne' I.pos.ne']
  constructor <;> linarith

end Mild
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
