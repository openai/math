module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Interface: detecting one trace
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set
open Complex (I)

/-- The inputs to a one-trace detector, besides data. -/
structure Lens where
  y : ℝ
  b : ℕ
  d : ℕ
  h : ℕ
  n : ℕ
  N : ℕ
  p : ℕ

/-- The setting of box decoding. -/
structure Scene where
  M : ℕ
  Y : ℝ
  L : ℝ
  R : ℝ
  D : ℝ
  k : ℝ
  β : ℝ

/-- Allowing the slacker BL error. -/
def Scene.Holds (s : Scene) (T : Target) (o : Observation) : Prop :=
  Prior T.m s.M s.Y s.L ∧ Fits T.m (box s.Y s.R s.D) s.k (2*s.β) o

namespace Lens

variable (l : Lens)

def t : ℝ := log l.n

def w : ℝ := l.t + l.h + 1
def lo : ℝ := l.t - l.h - 1

def bulk (M : ℕ) : ℝ := 10^5 * ((M:ℝ)+10)

/-- A successful focus. -/
structure Sharp (s : Scene) (j : ℕ) : Prop where
  prime : l.p.Prime
  jp : 0 < j
  power : l.n = l.p ^ j
  h1 : 1 ≤ l.h
  low : 1 ≤ l.lo
  center : |l.y - s.Y| ≤ 1
  cover : l.b + |l.y - s.Y| ≤ s.R
  left : l.d ≤ s.D
  height : l.b ≤ exp s.L
  wide : bulk s.M * s.L ≤ (l.b : ℝ)*l.h
  deep : bulk s.M * s.L ≤ l.lo*l.d
  cut : exp l.w ≤ l.N
  size : 2^14 * (l.N : ℝ) ≤ l.b
  nonneg : 0 ≤ s.k
  sparse : 2^19 * s.k * l.N ≤ l.b
  error : 2*10^9 * s.β * l.w * exp (l.t + l.w/2) ≤ l.b

abbrev Packet := ℚ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Tape

def pack (y : ℚ) (a : Tape) : Packet := (y,l.b,l.d,l.h,l.n,l.N,l.p,a)

structure Reliable (s : Scene) (j : ℕ) (f : Packet → ℤ) : Prop where
  unique (o T U) : s.Holds T o → s.Holds U o → T.t l.p j = U.t l.p j
  short (o T) : s.Holds T o → o.length ≤ s.k → T.t l.p j = 0
  digital (a T) (y : ℚ) : y = l.y → s.Holds T (observation a) → f (l.pack y a) = T.t l.p j

def Works (f : Packet → ℤ) : Prop :=
  ∀ l s j, Sharp l s j → Reliable l s j f

def Detectors : Prop := ∃ f, FP.F f ∧ Works f

theorem tw : l.t ≤ l.w := by rw [w]; linarith
theorem lw : l.lo ≤ l.w := by rw [w,lo]; linarith

namespace Sharp

variable {l} {s : Scene} {j : ℕ} (q : Sharp l s j)
include q

theorem np : 0 < l.n := q.power ▸ pow_pos q.prime.pos _

theorem np' : (0:ℝ) < l.n := by exact_mod_cast q.np

theorem et : exp l.t = l.n := exp_log q.np'

theorem logp : 1/2 ≤ log l.p :=
  (show 1/2 ≤ log 2 by linarith [Real.log_two_gt_d9]).trans
  (log_le_log (by norm_num) (by exact_mod_cast q.prime.two_le))

theorem h1' : (1:ℝ) ≤ l.h := by exact_mod_cast q.h1
theorem hp : (0:ℝ) < l.h := lt_of_lt_of_le zero_lt_one q.h1'


theorem w4 : 4 ≤ l.w := by
  rw [w]
  linarith [show 1 ≤ l.t - l.h - 1 from q.low, q.h1']

theorem included : l.n ≤ l.N := by
  exact_mod_cast q.cut.trans' (q.et ▸ exp_le_exp.mpr l.tw)

theorem Np : 0 < l.N := q.np.trans_le q.included
theorem N1 : (1:ℝ) ≤ l.N := by exact_mod_cast (show 1 ≤ l.N from q.Np)
theorem Nb' : (l.N:ℝ) ≤ l.b :=
  q.size.trans' (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem Nb : l.N ≤ l.b := by exact_mod_cast q.Nb'
theorem b1 : (1:ℝ) ≤ l.b := q.N1.trans q.Nb'
theorem bp : (0:ℝ) < l.b := lt_of_lt_of_le zero_lt_one q.b1
theorem bpos : 0 < l.b := q.Np.trans_le q.Nb

theorem small : l.w ≤ log l.b :=
  (le_log_iff_exp_le q.bp).mpr (q.cut.trans q.Nb')

theorem logb : log l.b ≤ s.L :=
  (log_le_iff_le_exp q.bp).mpr q.height

theorem L4 : 4 ≤ s.L := (q.w4.trans q.small).trans q.logb

theorem Lp : 0 < s.L := by linarith [q.L4]

theorem dp : (0:ℝ) < l.d :=
  pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by unfold bulk; positivity) q.Lp) q.deep)
    (by linarith [q.low])

end Sharp

theorem one_trace (s : Scene) (j : ℕ)
    (hp : l.p.Prime) (hj : 0 < j) (hn : l.n = l.p^j)
    (h : ℝ) (hh : 1 ≤ h)
    (ht : h+3 ≤ l.t)
    (ex : s.R ≤ exp s.L)
    (wide : 10^6 *((s.M:ℝ)+10)*s.L ≤ s.R*h)
    (deep : 10^6 *((s.M:ℝ)+10)*s.L ≤ s.D*(l.t-h-1))
    (many : 10^6 *((s.M:ℝ)+10)*exp (l.t+h) ≤ s.R)
    (hk : 0 ≤ s.k) (hb : 0 ≤ s.β)
    (sparse : 10^10 * s.k * exp (l.t+h) ≤ s.R)
    (small : 10^10 * s.β * l.t * exp (h/2 + 3*l.t/2) ≤ s.R)
    (cen : |l.y - s.Y| ≤ 1)
    (bl : 4*s.R/5 ≤ l.b) (bu : l.b ≤ s.R - 1)
    (dl : s.D/3 ≤ l.d) (du : l.d ≤ s.D)
    (hl : h/3 ≤ l.h) (hu : l.h ≤ h)
    (nl : 3*exp (l.t+h) ≤ l.N) (nu : l.N ≤ 6*exp (l.t+h)) :
    l.Sharp s j := by
  have ew : l.w ≤ l.t + h + 1 := by rw [w]; linarith
  have wp : 0 ≤ l.w := by rw [w]; linarith
  have rp : 0 ≤ s.R := le_trans (by positivity) many
  have tp : 0 ≤ l.t := by linarith
  refine ⟨hp,hj,hn,?_,by rw [lo]; linarith,cen,by linarith,du,by linarith,?_,?_,?_,?_,hk,?_,?_⟩
  · exact Nat.pos_of_ne_zero fun e => by rw [e,Nat.cast_zero] at hl; linarith
  · have e := mul_le_mul bl hl (by linarith) (by positivity)
    unfold bulk
    linarith [mul_nonneg rp (show 0 ≤ h by linarith)]
  · have lo : l.t - h - 1 ≤ l.lo := by rw [lo]; linarith
    have e := mul_le_mul dl lo (by linarith) (by positivity)
    have dp := le_trans (by positivity) du
    unfold bulk
    linarith [mul_nonneg dp (show 0 ≤ l.t - h - 1 by linarith)]
  · grw [ew, exp_add (l.t+h), exp_one_lt_three]
    linarith
  · linarith [mul_nonneg (show 0 ≤ (s.M:ℝ) by positivity) (exp_pos (l.t+h)).le]
  · grw [nu]
    linarith
  · have ew' : l.t + l.w/2 ≤ h/2 + 3*l.t/2 + log 2 := by linarith [log_two_gt_d9]
    have ww : l.w ≤ 2*l.t := by linarith
    grw [exp_le_exp.mpr ew',ww,exp_add _ (log 2),exp_log (by norm_num : (0:ℝ) < 2)]
    linarith

end Lens

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
