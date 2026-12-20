module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Choosing thin vertical slots in crossed pairs

Fix large duration coefficient d (duration d*n at frequency n),
before even choosing the packet-bearing drum. Tape width w=0.9*d.
We can now take slots on a tiny fixed log bandwidth at all frequencies,
giving a pair at n and q*n:

* both receive through desired duration with packet score 1.01*d;
* both have very tight upper bounds on full cost and width cost;
* they cross through ρ log q, with ρ chosen **before** q; high slot
  has rank 0.9 times low.

In particular box thickness can be taken small even in terms of the
drum's bound constant and the first prime.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet C14

/-- Coefficient d suitably large, in terms of mixed cone cost C. -/
structure Large (C d : ℝ) : Prop where
  one : 1 ≤ C
  high : 10^80 * C ≤ d

def width (d : ℝ) : ℝ := 0.9*d

def price (d n : ℝ) : ℝ := (width d - 2)*n

variable {W : Coh}

/-- Thin slot with required economics. -/
structure Trim (D : Drum W) (d n : ℝ) (B : Box) : Prop extends Thin B n where
  small : B.mass ≤ width d
  score : d * n ≤ B.lowDepth D.p (1.01*d)
  low : price d n ≤ B.lowDepth D.p (width d - B.mass)
  high : B.highDepth D.p (width d - B.mass) ≤ price d n + 1/10^71 * (d*n)
  full : W.d (D.S B (width d)) ≤
    (price d n + 1/10^71 * (d*n)) * W.r (D.S B (width d))

structure Link (D : Drum W) (q : Nat.Primes) (h : ℝ) (A B : Box) : Prop
    extends D.Down q h A B where
  ratio : A.mass = 0.9 * B.mass

variable {D : Drum W} {C d n : ℝ} {B : Box}

theorem Thin.npos (t : Thin B n) : 0 < n := t.lo ▸ B.nuLo_pos

namespace Large

variable (l : Large C d)
include l

theorem high' : 10^80 ≤ d := by linarith [l.high, l.one]
theorem pos : 0 < d := lt_of_lt_of_le (by positivity) l.high'
theorem width_pos : 0 < width d := mul_pos (by norm_num) l.pos

private theorem unit_bound :
    (1 + 1/10^220) * (width d + 1) ≤ width d - 2 + 1/10^71 * d := by
  unfold width
  linarith [l.high']

private theorem nu_bound (t : Thin B n) :
    B.nuHi * (width d + 1) ≤ price d n + 1/10^71 * (d*n) := by
  apply le_trans (mul_le_mul_of_nonneg_right t.hi (by linarith [l.width_pos]))
  unfold price
  linear_combination mul_le_mul_of_nonneg_right l.unit_bound t.npos.le

private theorem of_thin [W.Here] (g : D.Good)
    (t : Thin B n) (hp : B.h * logPrime D.p ≤ 1)
    (hb : W.d (D.S B (width d)) ≤ D.ρ * B.vol * (width d + 1)) :
    Trim D d n B := by
  have mass : B.mass ≤ 1 := B.mass_le_h.trans (t.le.trans (by linarith [B.ell_le]))
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · unfold width
    linarith [l.high']
  · refine le_trans ?_ (B.sub_le_lowDepth D.p)
    rw [t.lo]
    exact mul_le_mul_of_nonneg_right (by linarith [l.high']) t.npos.le
  · refine le_trans ?_ (B.sub_le_lowDepth D.p)
    rw [t.lo, price]
    exact mul_le_mul_of_nonneg_right (by linarith) t.npos.le
  · rw [Box.highDepth, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left
      (by linarith [B.mass_nonneg] : _ ≤ width d + 1) B.nuHi_pos.le) (l.nu_bound t)
  · rw [g.rank_S]
    refine le_trans hb (le_trans ?_
      (mul_le_mul_of_nonneg_right (l.nu_bound t) (mul_nonneg g.pos.le B.mass_nonneg)))
    linear_combination mul_le_mul_of_nonneg_left B.vol_le
      (mul_nonneg g.pos.le (by linarith [l.width_pos] : 0 ≤ width d + 1))

end Large

private def ell : ℝ := 1/10^221
private lemma ep : 0 < ell := by unfold ell; positivity
private lemma es : ell ≤ 0.54 := by norm_num [ell]

private theorem thin_of (lo : B.nuLo = n) (e : B.ell = ell)
    (h : 0 < B.h) (hs : B.h ≤ ell) : Thin B n := by
  refine ⟨lo, B.nuHi_lt.le.trans ?_, h, e ▸ hs, e ▸ (by norm_num [ell])⟩
  rw [mul_comm, ← lo, e]
  exact mul_le_mul_of_nonneg_right (by norm_num [ell]) B.nuLo_pos.le

variable [W.Here]

private theorem thickness (l : Large C d) (g : D.Good) :
    ∃ H : ℝ, 0 < H ∧ ∀ {n} {B : Box}, B.nuLo = n → B.ell = ell → 0 < B.h → B.h ≤ H →
      Trim D d n B := by
  obtain ⟨K,b⟩ := g.rf.bound
  let k := max 1 (max K (logPrime D.p))
  have k1 : 1 ≤ k := le_max_left ..
  have kp : 0 < k := lt_of_lt_of_le one_pos k1
  refine ⟨ell/k, div_pos ep kp, ?_⟩
  intro n B lo e h hs
  have small : B.h*k ≤ ell := (le_div_iff₀ kp).mp hs
  apply l.of_thin g
  · exact thin_of lo e h (by nlinarith)
  · calc
      _ ≤ B.h * k := mul_le_mul_of_nonneg_left
        ((le_max_right ..).trans (le_max_right ..)) h.le
      _ ≤ 1 := small.trans (by linarith [es])
  · have ka : k * B.allowance ≤ 1 := by
      apply (mul_le_mul_iff_right₀ B.ell_pos).mp
      rw [mul_left_comm, mul_one]
      apply le_trans (mul_le_mul_of_nonneg_left B.ell_mul_allowance_le kp.le)
      rwa [mul_comm,e]
    have Ka : K * B.allowance ≤ 1 := le_trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
        B.allowance_nonneg) ka
    exact le_trans (b B (width d))
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg g.pos.le B.vol_nonneg))

/-- Low slot B and duration coefficient chosen before second prime q,
and high slot A after. -/
theorem Large.pair (l : Large C d) (g : D.Good) (hn : 0 < n) :
    ∃ B ρ, Trim D d n B ∧ 0 < ρ ∧ ρ ≤ 0.0001 ∧
      ∀ q ∈ D.primes, ∃ A, Trim D d (q.val*n) A ∧ Link D q (ρ * logPrime q) A B := by
  obtain ⟨H,h,t⟩ := thickness l g
  let B : Box := ⟨Band.ofEll (Real.log n) ell ep es, H, h.le⟩
  have bh : B.h = H := rfl
  have be : B.ell = ell := Band.ell_ofEll _ _ ep es
  have bn : B.nuLo = n := Real.exp_log hn
  let ρ := min (0.1 * n * H) 0.0001
  have rp : 0 < ρ := lt_min (by positivity) (by norm_num)
  refine ⟨B,ρ,t bn be h le_rfl,rp,min_le_right ..,?_⟩
  intro q hq
  let A : Box := ⟨B.band.translate (logPrime q), 0.9 * H, by positivity⟩
  have ah : A.h = 0.9 * H := rfl
  have ab : A.band = B.band.translate (logPrime q) := rfl
  have ae : A.ell = ell := by rw [ab, Band.ell_translate, be]
  have q1 : (1 : ℝ) < q.val := by exact_mod_cast q.prop.one_lt
  have an : A.nuLo = q.val*n := by
    rw [ab, Band.nuLo_translate, bn, logPrime, Real.exp_log (by linarith), mul_comm]
  have eq : A.band.translate (-logPrime q) = B.band := by
    rw [ab, Band.translate_translate, add_neg_cancel, Band.translate_zero]
  refine ⟨A,t an ae (by rw [ah]; positivity) (by rw [ah]; linarith), ?_⟩
  refine ⟨⟨hq,mul_nonneg rp.le (logPrime_pos _).le,
    ⟨⟨-1,by simpa⟩, by rw [ah,bh]; linarith, ?_⟩,eq⟩, ?_⟩
  · rw [an,bn,min_eq_right (by nlinarith),ah,bh]
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) (logPrime_pos _).le)
    exact le_of_eq (by ring)
  · rw [Box.mass, Box.mass, ae, be, ah, bh, mul_assoc]

end OAI.NumberTheory.BSD.RADCOM.Compare
