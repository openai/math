module

public import Mathlib.Topology.Instances.Real.Lemmas
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The three-label gain calculation

Polynomial bookkeeping for the slope argument.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Diagonal

/-- Depth step. The three labels will have depths `[y,t]` (test cut),
`z` (companion), `s` (third). -/
public structure Step (a : ℝ) where
  y : ℝ
  t : ℝ
  hy : 0 ≤ y
  lt : y < t
  ht : t < a

namespace Step

variable {a : ℝ} (w : Step a)

@[expose] public section

def s := w.t - w.y

def z := a - w.t

def η := w.s ^ 2

theorem hs : 0 < w.s := sub_pos.mpr w.lt

theorem hz : 0 < w.z := sub_pos.mpr w.ht

theorem he : 0 < w.η := sq_pos_of_pos w.hs

theorem ht0 : 0 < w.t := w.hy.trans_lt w.lt

theorem y_mem : w.y ∈ Icc 0 a := ⟨w.hy, (w.lt.trans w.ht).le⟩

theorem t_mem : w.t ∈ Icc 0 a := ⟨w.ht0.le, w.ht.le⟩

theorem s_mem : w.s ∈ Icc 0 a := ⟨w.hs.le, (sub_le_self _ w.hy).trans w.ht.le⟩

theorem z_lt : w.z < a := sub_lt_self _ w.ht0

theorem z_mem : w.z ∈ Icc 0 a := ⟨w.hz.le, w.z_lt.le⟩

/-- Gain from contacts between first and companion, per unit contact.
`b` lower frequency; `k` ambient rank divided by span; `x` rank of
the test cut. Same formula whether on a grade or the whole ambient. -/
def first (b k x : ℝ) : ℝ :=
  b * (x * w.z - k * (w.s^2/2 + a*w.η))

/-- Gain from contacts with third, per unit contact. Use with
`d` equal to y or z respectively. Allowed to be negative. -/
def third (d b k x : ℝ) : ℝ :=
  b * (d - w.s - w.η) * (k*w.t - x)

def gain (b k x l m n : ℝ) : ℝ :=
  l * w.first b k x + (m * w.third w.y b k x + n * w.third w.z b k x)

theorem gain_add (b k k' x x' l m n : ℝ) :
    w.gain b (k+k') (x+x') l m n = w.gain b k x l m n + w.gain b k' x' l m n := by
  cash only unfold [gain, first, third]

theorem gain_zero (b l m n : ℝ) :
    w.gain b 0 0 l m n = 0 := by simp [gain, first, third]

theorem gain_div (b k x l m n r : ℝ) :
    w.gain b k x l m n / r = w.gain b k x (l/r) (m/r) (n/r) := by
  unfold gain; rw [add_div, add_div, mul_div_right_comm _ _ r,
    mul_div_right_comm m, mul_div_right_comm n]

theorem tendsto_gain {ι : Type*} {F : Filter ι} {x l m n : ι → ℝ} {x' l' m' n' : ℝ}
    (b k : ℝ) (hx : Tendsto x F (𝓝 x')) (hl : Tendsto l F (𝓝 l'))
    (hm : Tendsto m F (𝓝 m')) (hn : Tendsto n F (𝓝 n')) :
    Tendsto (fun i => w.gain b k (x i) (l i) (m i) (n i)) F
      (𝓝 (w.gain b k x' l' m' n')) :=
  (hl.mul (((hx.mul_const _).sub_const _).const_mul _)).add
    ((hm.mul ((hx.const_sub _).const_mul _)).add (hn.mul ((hx.const_sub _).const_mul _)))

/-- Increment limit upper bound as a function of companion ratio.
`c` is the piece's upper frequency (will not need a larger one here). -/
def bill (b c H k x r : ℝ) : ℝ :=
  c * a * H * (x + k*w.z * r^2) - w.gain b k x ((1+r)^2 * H) H (r^2 * H)

/-- Coefficient for quadratic error, uniform up to depth `d < a` and max frequency `C`. -/
def coeff (a d C H : ℝ) : ℝ :=
  let R := a / (a-d)
  H * (a*(a+a*R^2) +
    C*((1+R)^2*(1/2+a) + ((2+a)+R^2*(1+a))))

end

variable {b c H k x : ℝ}

private lemma core (r : ℝ) (er : w.t = r*w.z) :
    (1+r)^2 * (x*w.z) + (w.t + r^2*w.z) * (k*w.t - x) =
      a * (x + k*w.z*r^2) := by
  have ea : a = w.t + w.z := by cash only unfold [z]
  -- avoid rewriting a dependent parameter
  calc
    _ = (w.t + w.z) * (x + k*w.z*r^2) := by rw [er]; cash only
    _ = _ := by rw [← ea]

private lemma bill_eq (r : ℝ) (er : w.t = r*w.z) :
    w.bill b c H k x r = H * (
      (c-b) * (a*(x + k*w.z*r^2)) +
      b * ((1+r)^2 * (k * w.s^2 * (1/2+a)) +
        w.s * ((2+w.s)+r^2*(1+w.s)) * (k*w.t - x))) := by
  have f := w.core (x:=x) (k:=k) r er
  unfold bill gain first third η
  rw [show w.y = w.t - w.s from (sub_sub_cancel _ _).symm]
  rw [← sub_eq_zero]
  convert (mul_eq_zero_of_right (-(b*H)) (sub_eq_zero.mpr f)) using 1
  cash only

private lemma bill_bound {d C : ℝ}
    (hd : d < a) (ht : w.t ≤ d) (hb : 0 < b) (hbc : b ≤ c)
    (hc : c ≤ C) (hw : c-b ≤ w.s^2)
    (hH : 0 < H) (hk : 0 ≤ k)
    (hx : k*w.y ≤ x) (hx' : x ≤ k*w.t) :
    w.bill b c H k x (w.t / w.z) ≤ k * coeff a d C H * w.s^2 := by
  set r := w.t / w.z
  let R := a / (a-d)
  have er : w.t = r*w.z := (div_mul_cancel₀ _ w.hz.ne').symm
  have hr : 0 < r := div_pos w.ht0 w.hz
  have ha := w.ht0.trans w.ht
  have hz := w.hz
  have hs := w.hs
  have hx0 := le_trans (mul_nonneg hk w.hy) hx
  have hx1 := hx'.trans (mul_le_mul_of_nonneg_left w.ht.le hk)
  have hR : r ≤ R :=
    div_le_div₀ ha.le w.ht.le (sub_pos.mpr hd) (sub_le_sub le_rfl ht)
  have h1 := sub_nonneg.mpr hbc
  have h2 := sub_nonneg.mpr hx'
  have h3 : k*w.t - x ≤ k*w.s := by cash only [hx] unfold [s]
  rw [w.bill_eq r er]
  calc
    _ ≤ H * (
         w.s^2 * (a*(k*a + k*a*R^2)) +
         C * ((1+R)^2 * (k * w.s^2 * (1/2+a)) +
           w.s * ((2+a)+R^2*(1+a)) * (k*w.s))) := by
      have := hbc.trans hc
      have := hb.le.trans this
      have := w.z_mem.2
      have := w.s_mem.2
      gcongr
    _ = _ := by
      change _ = k * (H * (a*(a+a*R^2) + C*((1+R)^2*(1/2+a) + ((2+a)+R^2*(1+a))))) * w.s^2
      cash -zeta only

/-- With bills for arbitrary positive rational ratio, optimize the companion height. -/
public theorem settle {d C q : ℝ}
    (hd : d < a) (ht : w.t ≤ d) (hb : 0 < b) (hbc : b ≤ c)
    (hc : c ≤ C) (hw : c-b ≤ w.s^2)
    (hH : 0 < H) (hk : 0 ≤ k)
    (hx : k*w.y ≤ x) (hx' : x ≤ k*w.t)
    (h : ∀ r : ℚ, 0 < r → q ≤ w.bill b c H k x r) :
    q ≤ k * coeff a d C H * w.s^2 := by
  have g (r : ℝ) : r ≤ 0 ∨ q ≤ w.bill b c H k x r := by
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · have hb' : Continuous (w.bill b c H k x) := by
        unfold bill gain
        fun_prop
      exact isClosed_Iic.union (isClosed_le continuous_const hb')
    · exact fun r => (le_or_gt (r : ℝ) 0).imp_right fun hr => h _ (by exact_mod_cast hr)
  exact ((g _).resolve_left (div_pos w.ht0 w.hz).not_ge).trans
    (w.bill_bound hd ht hb hbc hc hw hH hk hx hx')

public theorem le_bill {ι : Type*} {F : Filter ι} [NeBot F]
    {r : ℝ} {s X P Q L M N U V : ι → ℝ} {u v : ℝ}
    (hs : Tendsto s F atTop)
    (hx : Tendsto X F (𝓝 x))
    (hp : Tendsto (fun i => P i / s i) F (𝓝 H))
    (hq : Tendsto (fun i => Q i / s i) F (𝓝 (r^2*H)))
    (hl : Tendsto (fun i => L i / s i) F (𝓝 ((1+r)^2*H)))
    (hm : Tendsto (fun i => M i / s i) F (𝓝 H))
    (hn : Tendsto (fun i => N i / s i) F (𝓝 (r^2*H)))
    (hu : Tendsto (fun i => U i / s i) F (𝓝 u))
    (hv : Tendsto (fun i => V i / s i) F (𝓝 v))
    (K : ℝ)
    (h : ∀ᶠ i in F, U i - V i ≤
      c*a*(P i * X i + Q i * (k*w.z)) + K - w.gain b k (X i) (L i) (M i) (N i)) :
    u - v ≤ w.bill b c H k x r := by
  have hk : Tendsto (fun i => K / s i) F (𝓝 0) := tendsto_const_nhds.div_atTop hs
  unfold bill
  rw [show c*a*H*(x+k*w.z*r^2) = c*a*(H*x+r^2*H*(k*w.z))+0 by cash only]
  apply le_of_tendsto_of_tendsto (hu.sub hv)
    (((((hp.mul hx).add (hq.mul_const _)).const_mul _).add hk).sub
      (w.tendsto_gain _ _ hx hl hm hn))
  filter_upwards [h, hs.eventually (eventually_ge_atTop 0)] with i hi hs'
  rw [← gain_div, ← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div (Q i), ← add_div,
    ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right hi hs'

end Step

/-- `n` equal steps in depth. -/
public theorem depth {a d : ℝ} (hd0 : 0 < d) (hd : d < a)
    (q : ℝ → ℝ) (h0 : q 0 = 0) {n : ℕ} (hn : 0 < n) (k : ℝ)
    (step : ∀ w : Step a, w.t ≤ d → w.s = d / n →
      q w.t - q w.y ≤ k * w.s^2) :
    q d ≤ k * d^2 / n := by
  have hn' : 0 < (n : ℝ) := by positivity
  let s := d / n
  have hs : 0 < s := div_pos hd0 hn'
  have e : n*s = d := mul_div_cancel₀ d hn'.ne'
  have f (i : ℕ) (hi : i ≤ n) : q (i*s) ≤ k*(i*s)*s := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have ht : i.succ * s ≤ d := by cash -zeta only [hi, hs, e]
      let w : Step a :=
        ⟨i*s, i.succ*s, by positivity, by cash -zeta only [hs], ht.trans_lt hd⟩
      have hws : w.s = s := by
        change i.succ*s-i*s=s
        cash -zeta only
      have h := step w ht hws
      rw [hws] at h
      change q (i.succ*s) - q (i*s) ≤ _ at h
      cash -zeta only [h, ih (Nat.le_of_succ_le hi)]
  have g := f n le_rfl
  rw [e] at g
  cash only [g] unfold [s]

end OAI.NumberTheory.BSD.Diagonal
