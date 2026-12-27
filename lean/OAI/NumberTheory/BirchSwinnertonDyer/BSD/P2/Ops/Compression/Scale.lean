module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Bend
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Compression parameters

Polylogarithmic budget in the mesh index N, a logarithmic power
of two M, a power of two n comparable to N, and a polynomial
clearing denominator D. We count costs in units of 1/D.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Ops.Compression

open Filter Real

def bulb (N : ℕ) := N.log2 + 64

lemma bulb_big (N) : 64 ≤ bulb N := Nat.le_add_left ..

lemma bulb_top : Tendsto bulb atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k), eventually_gt_atTop 0] with N h h'
  exact ((Nat.le_log2 h'.ne').mpr h).trans (Nat.le_add_right ..)

section
variable (K : Type) [Fintype K]

def param (N : ℕ) := bulb N ^ (Fintype.card K + 10)
def gauge (N : ℕ) := param K N ^ 30

lemma bulb_le (N) : bulb N ≤ param K N :=
  Nat.le_self_pow (Nat.succ_ne_zero _) _

lemma param_big (N) : 64 ≤ param K N := (bulb_big N).trans (bulb_le _ _)

lemma param_top : Tendsto (param K) atTop atTop :=
  tendsto_atTop_mono (bulb_le K) bulb_top

lemma param_small (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N in atTop, (param K N : ℝ)^p ≤ c * N := by
  let q := (Fintype.card K + 10) * p
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt q
    (show (1 : ℝ) < 2 by norm_num)).eventually
    (ge_mem_nhds (show 0 < c / 2^64 by positivity))
  filter_upwards [bulb_top.eventually ht, eventually_gt_atTop 0] with N h hN
  unfold param; rw [Nat.cast_pow,← pow_mul]
  calc
    _ ≤ c / 2^64 * 2^bulb N := (div_le_iff₀ (by positivity)).mp h
    _ = c * 2^N.log2 := by unfold bulb; rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact_mod_cast Nat.log2_self_le hN.ne'
end

/-- The power used for basis expansion. -/
def zoom (N : ℕ) := 2 ^ (⌊log N⌋₊.log2 + 1)

private lemma zoom_lb (N : ℕ) : log N < zoom N := by
  rw [← Nat.floor_lt' (show zoom N ≠ 0 by unfold zoom; positivity)]
  exact Nat.lt_log2_self

lemma zoom_range : ∀ᶠ N : ℕ in atTop, log N < zoom N ∧ (zoom N : ℝ) ≤ 2 * log N := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N h
  change 1 ≤ log N at h
  refine ⟨zoom_lb N, ?_⟩
  rw [zoom, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact le_trans (Nat.cast_le.mpr (Nat.log2_self_le
    (Nat.floor_pos.mpr h).ne')) (Nat.floor_le (by linarith))

lemma zoom_top : Tendsto zoom atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop k]
    with N h
  exact Nat.cast_le.mp (h.trans (zoom_lb N).le)

private lemma logpow (k : ℕ) : log (2 ^ k) ≤ k := by
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity)
    ((log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num))

lemma zoom_small : ∀ᶠ N in atTop, zoom N ≤ 2 * bulb N := by
  filter_upwards [zoom_range, eventually_gt_atTop 0] with N h hN
  suffices (zoom N : ℝ) ≤ 2 * bulb N by exact_mod_cast this
  apply h.2.trans
  gcongr
  calc
    _ ≤ log (2 ^ bulb N) := by
      apply log_le_log (by positivity)
      exact_mod_cast Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide)
        (show N.log2+1 ≤ bulb N by unfold bulb; omega))
    _ ≤ _ := logpow _

/-- Internal parameter pack. -/
structure Scale where
  N : ℕ
  t : ℕ
  M : ℕ
  d : ℕ
  n : ℕ
  D : ℕ
  big : 64 ≤ t
  small : t ^ 30 ≤ N
  depth : d + 8 ≤ t
  pow : 2 ^ d = n
  lo : N ≤ n
  hi : n < 2 * N
  Mbig : 2 ≤ M
  Mdvd : M ∣ n
  large : n ^ 6 ∣ D
  Dpos : 0 < D
  ceiling : D ≤ N ^ 7

lemma scales (K : Type) [Fintype K] {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ N in atTop, ∃ s : Scale, s.N = N ∧ s.t = param K N ∧
      s.M = zoom N ∧ s.D = s.n ^ 6 * Q := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2^6*Q),
    param_small K 30 zero_lt_one, param_small K 1 (show (0:ℝ) < 1/2 by norm_num),
    zoom_top.eventually_ge_atTop 2, zoom_small] with N hN hQ' hs hs' hM hz
  let d := Nat.clog 2 N
  let n := 2^d
  have hl : N ≤ n := Nat.le_pow_clog (by decide) _
  have hu : n < 2 * N := by
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) hN) (by decide : 0 < 2))
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (show d ≤ d.pred + 1 by rw [Nat.pred_eq_sub_one]; omega)
  refine ⟨⟨N,param K N,zoom N,d,n,n^6*Q,param_big _ _,?_,?_,rfl,
    hl,hu,hM,?_,dvd_mul_right ..,by unfold n; positivity,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [one_mul] at hs
    exact_mod_cast hs
  · have : d ≤ N.log2 + 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_log2_self.le
    apply le_trans _ (bulb_le K N)
    unfold bulb; omega
  · have le : zoom N ≤ n := by
      apply hz.trans
      refine (Nat.mul_le_mul_left _ (bulb_le K N)).trans (le_trans ?_ hl)
      exact_mod_cast show (2:ℝ) * param K N ≤ N by linarith
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  · calc
      _ ≤ (2 * N)^6 * Q := by gcongr
      _ = N^6 * (2^6*Q) := by ring
      _ ≤ _ := by rw [pow_succ N 6]; gcongr

namespace Scale

variable (s : Scale)

lemma fits : s.t ≤ s.N := (Nat.le_self_pow (by decide) _).trans s.small
lemma thick : 2 ≤ s.N := le_trans (by decide) (s.big.trans s.fits)
lemma Npos : 0 < s.N := Nat.lt_trans (by decide) s.thick
lemma tpos : 0 < s.t := lt_of_lt_of_le (by decide) s.big
lemma npos : 0 < s.n := s.Npos.trans_le s.lo
lemma N0 : 0 < (s.N : ℝ) := by exact_mod_cast s.Npos
lemma t0 : 0 < (s.t : ℝ) := by exact_mod_cast s.tpos
lemma n0 : 0 < (s.n : ℝ) := by exact_mod_cast s.npos
lemma D0 : 0 < (s.D : ℝ) := by exact_mod_cast s.Dpos
lemma big' : (64:ℝ) ≤ s.t := by exact_mod_cast s.big
lemma t1 : (1:ℝ) ≤ s.t := by exact_mod_cast Nat.succ_le_iff.mpr s.tpos

lemma logn : log s.n ≤ s.t := by
  rw [← s.pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (logpow s.d).trans (Nat.cast_le.mpr ((Nat.le_add_right ..).trans s.depth))

lemma ndvd : s.n ∣ s.D := (dvd_pow_self _ (by decide)).trans s.large

/-- Amount in chips for a row on the binomial tree. -/
def row := s.D / s.n

lemma row_pos : 0 < s.row := Nat.div_pos (Nat.le_of_dvd s.Dpos s.ndvd) s.npos
lemma row_le : s.row ≤ s.D := Nat.div_le_self ..
lemma row_mul : s.row * s.n = s.D := Nat.div_mul_cancel s.ndvd
lemma row_mul' : (s.row : ℝ) * s.n = s.D := by exact_mod_cast s.row_mul

lemma dvd_row {j} (h : j ≤ s.d + 1) : 2 ^ j ∣ s.row := by
  rw [← Nat.mul_dvd_mul_iff_right s.npos, s.row_mul]
  have hd : s.d ≠ 0 := fun hd => by
    have := s.thick.trans s.lo
    rw [← s.pow,hd] at this; contradiction
  refine dvd_trans ?_ s.large
  rw [← s.pow, ← pow_add, ← pow_mul]
  exact pow_dvd_pow 2 (by omega)

lemma mass_le {j} (h : j ≤ s.d + 1) : 2 ^ j ≤ 2 * s.n := by
  rw [← s.pow, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

/-- The least power of two strictly above a surcharge. -/
def boost (w : ℕ) := if w = 0 then 0 else w.log2 + 1

lemma boosted (w) : w < 2 ^ boost w := by
  unfold boost; split
  · subst w; decide
  · exact Nat.lt_log2_self

lemma boost_bound {w} (hw : w ≤ s.N * s.t ^ 30 * s.D) :
    2 ^ boost w ≤ s.N ^ 10 := by
  unfold boost
  split
  · exact Nat.succ_le_iff.mpr (pow_pos s.Npos _)
  next h =>
    rw [pow_succ]
    calc
      _ ≤ (s.N * s.t ^ 30 * s.D) * s.N :=
        Nat.mul_le_mul ((Nat.log2_self_le h).trans hw) s.thick
      _ ≤ (s.N * s.N * s.N ^ 7) * s.N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s.small) s.ceiling)
      _ = _ := by ring

end Scale
end BSD.P2.Ops.Compression

/-!
## Fixed-depth parameters

For extraction of residuals over an interior cover, we will
follow a fixed number of levels, chosen per cover. Budget
losses by

* a fixed cost per level-node in the binary tree;
* the maximal terminal diameter times the shares arriving.

This suffices to find an interval from the cover.
-/

namespace BSD.P2.Ops.Compression

def visits (L : ℕ) : ℕ := 2^(L+1)-1

lemma visits_succ (L) : visits (L+1) = visits L + visits L + 1 := by
  have : 0 < 2^(L+1) := by positivity
  rw [visits,visits,pow_succ (n:=L+1)]; omega

lemma pow_le_visits (L) : 2^L ≤ visits L := by
  have : 0 < 2^L := by positivity
  rw [visits,pow_succ]; omega

lemma visits_pos (L) : 0 < visits L := lt_of_lt_of_le (by positivity) (pow_le_visits _)

/-- Diameter cap b, depth remaining L, step u, total incoming quantity q. -/
def Scale.loss (s : Scale) (b L u q : ℕ) :=
  q*b + u*s.n*(2*s.t)*visits L

lemma Scale.loss_next {s : Scale} {b L u q r p : ℕ} (hp : p ≤ u*(2*s.t)) :
    s.loss b L u q + s.loss b L u r + p*s.n ≤ s.loss b (L+1) u (q+r+p) := by
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)
  unfold Scale.loss; rw [visits_succ]
  linarith [Nat.zero_le (p*b)]

variable {m : ℕ}

/-- Ready to extract over S, with L levels. -/
def Alarm (s : Scale) (S : Fin m → Bend) (L : ℕ) : Prop :=
  visits L ≤ s.t ∧ ∃ b, b * 2^L = s.n ∧ ∀ u j k : ℕ,
    0 < u → j+k ≤ u*s.n*s.n →
    u*s.n*s.n ≤ j+k + s.loss b L u (u*s.n) →
    ∃ i, ↑(u*s.n*s.n) * ((S i).a : ℝ) ≤ j ∧
      ↑(u*s.n*s.n) * ((S i).b : ℝ) ≤ k

private lemma cap (s : Scale) (L : ℕ) (h : visits L ≤ s.t) :
    ∃ b, b * 2^L = s.n ∧ 2*s.t*visits L ≤ b := by
  have hl := (pow_le_visits L).trans h
  have hL : L ≤ s.d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (s.pow.symm ▸ hl.trans (s.fits.trans s.lo))
  obtain ⟨b,hb⟩ : 2^L ∣ s.n := s.pow ▸ pow_dvd_pow 2 hL
  refine ⟨b,by rw [hb,mul_comm],?_⟩
  rw [← Nat.mul_le_mul_left_iff (show 0 < 2^L by positivity),← hb]
  calc
    _ ≤ s.t * (s.t*s.t*s.t) := by gcongr; exact le_trans (by decide) s.big
    _ = s.t^4 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right s.tpos (by decide)).trans (s.small.trans s.lo)

lemma alarm_limit {S : Fin m → Bend} (h : Interiors S) :
    ∃ L, ∀ s : Scale, visits L ≤ s.t → Alarm s S L := by
  obtain ⟨ε,hε,catcher⟩ := h.capture
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (2/ε) (show (1:ℝ) < 2 by norm_num)
  refine ⟨L,fun s h => ?_⟩
  obtain ⟨b,hb,hb'⟩ := cap s L h
  refine ⟨h,b,hb,fun u j k hu lo hi => ?_⟩
  let Q := u*s.n*s.n
  have hp : (0:ℝ) < Q := by have := s.npos; unfold Q; positivity
  have le : s.loss b L u (u*s.n) ≤ 2*(u*s.n*b) := by
    unfold Scale.loss
    rw [mul_assoc _ (2*s.t),two_mul (u*s.n*b)]
    gcongr
  have e : Q = (u*s.n*b) * 2^L := by rw [mul_assoc _ b,hb]
  have budget : ((s.loss b L u (u*s.n) : ℕ) : ℝ) ≤ ε * Q := by
    apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr le)
    rw [e,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul _ (2^L),Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_comm (↑(u*s.n*b) : ℝ), ← mul_assoc]
    gcongr
    rw [mul_comm]; exact (div_le_iff₀ hε).mp hL.le
  have max : (j:ℝ)/Q + k/Q ≤ 1 := by
    rw [← add_div,div_le_one hp]
    exact_mod_cast lo
  have min : 1 - ε ≤ (j:ℝ)/Q + k/Q := by
    have high : (Q:ℝ) ≤ j+k + (s.loss b L u (u*s.n):ℕ) := by exact_mod_cast hi
    rw [← add_div,le_div_iff₀ hp]; linarith
  obtain ⟨i,a,c⟩ := catcher (by positivity) (by positivity) max min
  exact ⟨i, by rw [mul_comm]; exact (le_div_iff₀ hp).mp a,
    by rw [mul_comm]; exact (le_div_iff₀ hp).mp c⟩

end BSD.P2.Ops.Compression

end OAI.NumberTheory.BirchSwinnertonDyer
