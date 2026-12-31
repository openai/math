module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Group.PiLex
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags

/-!
# Returning stations

Paper 5, `detec:station` and `detec:return`. For detection we use special lags:
successive coordinates grow successively faster (so reverse lex order controls
asymptotics). We require also divisibility and universal phase returns.

The structure called `Station` stores just two lists of integers; constraints for
being a station in the manuscript (for given primes and tolerance) are imposed in
`Station.Valid`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

/-- Reverse lex order on weights. -/
abbrev Weight (I : Type*) := Lex (Iᵒᵈ → ℝ)

variable {I : Type*}

def Weight.of (x : I → ℝ) : Weight I := toLex fun i => x (OrderDual.ofDual i)
def Weight.get (w : Weight I) (i : I) : ℝ := ofLex w (OrderDual.toDual i)

namespace Weight

variable (v w : Weight I) (i : I)

@[simp] lemma get_of (x : I → ℝ) : get (of x) i = x i := rfl
@[simp] lemma get_zero : get (0 : Weight I) i = 0 := rfl
@[simp] lemma get_add : get (v + w) i = get v i + get w i := rfl
@[simp] lemma get_neg : get (-w) i = -get w i := rfl
lemma ext (h : ∀ i, v.get i = w.get i) : v = w := ofLex.injective (funext h)

lemma pos_iff [LinearOrder I] :
    0 < w ↔ ∃ j, (∀ i, j < i → 0 = get w i) ∧ 0 < get w j := Iff.rfl

/-- Dot product with an exponent vector. -/
def wt [Fintype I] (k : I → ℤ) : ℝ := ∑ i, w.get i * k i

end Weight

/-- Exponents for transport, `k` at prime p and `l` at prime q. -/
@[ext]
structure Station (I : Type*) where
  k : I → ℤ
  l : I → ℤ

namespace Station

variable (s : Station I)

instance : Zero (Station I) := ⟨⟨0, 0⟩⟩
@[simp] lemma zero_k : (0 : Station I).k = 0 := rfl
@[simp] lemma zero_l : (0 : Station I).l = 0 := rfl

/-- Absolute times. -/
def time (p : ℕ) (i : I) : ℝ := s.k i * Real.log p

/-- Clock error. -/
def δ (p q : ℕ) (i : I) : ℝ := s.time p i - s.l i * Real.log q

/-- The constraints for a station. -/
structure Valid [LinearOrder I] (p q : ℕ) (ε : ℝ) : Prop where
  nonneg_k : 0 ≤ s.k
  mono_k : Monotone s.k
  nonneg_l : 0 ≤ s.l
  mono_l : Monotone s.l
  gap : ∀ i, |s.δ p q i| < ε

/-- Multiple of a station. -/
def mul (n : ℕ) : Station I := ⟨n • s.k, n • s.l⟩

/-- Divide the exponents by n, rounding down (n>0). -/
def div (n : ℕ) : Station I := ⟨fun i => s.k i / n, fun i => s.l i / n⟩

@[simp] lemma mul_zero : s.mul 0 = 0 := by ext <;> simp [mul]

lemma mul_delta (n p q : ℕ) (i) : (s.mul n).δ p q i = n * s.δ p q i := by
  simp [mul, δ, time]; ring

end Station

variable {X : Type*} [Fintype I] [LinearOrder I]

/-- Null convergence of an exponent sequence, also after division:
divisibility and universal phase returns. -/
structure Echo (L : Filter X) (f : X → ℤ) : Prop where
  dvd (d : ℕ) (hd : 0 < d) : ∀ᶠ x in L, (d : ℤ) ∣ f x
  power_div (d : ℕ) (hd : 0 < d)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (g : G) : Tendsto (fun x => g ^ (f x / d : ℤ)) L (𝓝 1)

/-- Phase returns, exponents strongly separated in increasing order. -/
structure Rising (L : Filter X) (k : X → I → ℤ) : Prop where
  echo (i : I) : Echo L (fun x => k x i)
  tall {w : Weight I} : 0 < w → Tendsto (fun x => w.wt (k x)) L atTop

/-- Strong returns used in detection. -/
structure Returns (p q : ℕ) (L : Filter X) (s : X → Station I) : Prop where
  lt_p : 1 < p
  lt_q : 1 < q
  k : Rising L (fun x => (s x).k)
  l : Rising L (fun x => (s x).l)
  gap (i : I) : Tendsto (fun x => (s x).δ p q i) L (𝓝 0)

variable {L : Filter X} {f : X → ℤ} {d : ℕ}

lemma Echo.power (h : Echo L f) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (g : G) :
    Tendsto (fun x => g ^ (f x)) L (𝓝 1) := by simpa using h.power_div 1 Nat.one_pos g

lemma Echo.div (h : Echo L f) (hd : 0 < d) : Echo L (fun x => f x / d) where
  dvd n hn := (h.dvd (d * n) (mul_pos hd hn)).mono fun x hx =>
    Int.dvd_ediv_of_mul_dvd (by simpa using hx)
  power_div n hn _ _ _ _ _ g := by
    simpa only [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg d), Nat.cast_mul] using
      h.power_div (d * n) (mul_pos hd hn) g

namespace Rising

variable {k : X → I → ℤ}

lemma high (h : Rising L k) (i) : Tendsto (fun x => k x i) L atTop := by
  have hp : 0 < Weight.of (Pi.single i 1) :=
    (Weight.pos_iff ..).mpr ⟨i, fun j h => by simp [ne_of_gt h], by simp⟩
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa [Weight.wt, Pi.single_apply, ite_mul] using h.tall hp

lemma sep (h : Rising L k) (i j) (hij : i < j) :
    Tendsto (fun x => k x j - k x i) L atTop := by
  have hp : 0 < Weight.of (Pi.single j 1 - Pi.single i 1) :=
    (Weight.pos_iff ..).mpr ⟨j, fun k hk => by
      simp [ne_of_gt hk, ne_of_gt (hij.trans hk)], by simp [ne_of_gt hij]⟩
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa [Weight.wt, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul] using h.tall hp

lemma escapes {V : UFrame X} (h : Rising V.f k) : Lags.Escapes V k :=
  Lags.escapes_of_lt h.high h.sep

lemma eventually_nonneg (h : Rising L k) : ∀ᶠ x in L, 0 ≤ k x :=
  eventually_all.mpr fun i => tendsto_atTop.mp (h.high i) 0

lemma eventually_mono (h : Rising L k) : ∀ᶠ x in L, Monotone (k x) := by
  have : ∀ᶠ x in L, ∀ i j, i < j → 0 ≤ k x j - k x i := by
    simp only [eventually_all]
    exact fun i j hij => tendsto_atTop.mp (h.sep i j hij) 0
  filter_upwards [this] with x hx
  exact monotone_iff_forall_lt.mpr fun i j hij => sub_nonneg.mp (hx i j hij)

lemma eventually_dvd (h : Rising L k) (hd : 0 < d) : ∀ᶠ x in L, ∀ i, (d : ℤ) ∣ k x i :=
  eventually_all.mpr fun i => (h.echo i).dvd d hd

lemma div (h : Rising L k) (hd : 0 < d) : Rising L (fun x i => k x i / d) where
  echo i := (h.echo i).div hd
  tall {w} hw := by
    refine ((h.tall hw).atTop_div_const (Nat.cast_pos.mpr hd)).congr' ?_
    filter_upwards [h.eventually_dvd hd] with x hx
    unfold Weight.wt
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_div (hx i), Int.cast_natCast, div_eq_mul_inv, mul_assoc]
    positivity

end Rising

namespace Returns

variable {p q : ℕ} {s : X → Station I}

lemma div_mul (h : Returns p q L s) (hd : 0 < d) :
    ∀ᶠ x in L, ((s x).div d).mul d = s x := by
  filter_upwards [h.k.eventually_dvd hd, h.l.eventually_dvd hd] with x hk hl
  ext i <;> simp [Station.mul, Station.div, Int.mul_ediv_cancel', hk, hl]

lemma div (h : Returns p q L s) (hd : 0 < d) : Returns p q L (fun x => (s x).div d) where
  lt_p := h.lt_p
  lt_q := h.lt_q
  k := h.k.div hd
  l := h.l.div hd
  gap i := by
    have H := (h.gap i).div_const (d : ℝ)
    rw [zero_div] at H
    refine H.congr' ?_
    filter_upwards [h.div_mul hd] with x hx
    rw [div_eq_iff (by positivity), mul_comm, ← Station.mul_delta, hx]

lemma eventually_valid_mul (h : Returns p q L s) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ x in L, ((s x).mul n).Valid p q ε := by
  have g : ∀ᶠ x in L, ∀ i, |((s x).mul n).δ p q i| < ε := by
    refine eventually_all.mpr fun i => ?_
    have H := ((h.gap i).const_mul (n : ℝ)).abs
    simpa [Station.mul_delta] using H.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [h.k.eventually_nonneg, h.l.eventually_nonneg,
    h.k.eventually_mono, h.l.eventually_mono, g] with x hk hl mk ml gx
  exact ⟨nsmul_nonneg hk _, fun _ _ h => nsmul_le_nsmul_right (mk h) _,
    nsmul_nonneg hl _, fun _ _ h => nsmul_le_nsmul_right (ml h) _, gx⟩

lemma eventually_valid (h : Returns p q L s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in L, (s x).Valid p q ε := by simpa [Station.mul] using h.eventually_valid_mul hε 1

end Returns

/-- Principal lags with strong returns; the index has just the `k` coordinates. -/
structure Principal (I : Type) [Fintype I] [LinearOrder I] (p q : ℕ) where
  u : UFrame (I → ℤ)
  l : (I → ℤ) → I → ℤ
  returns' : Returns p q u.f (fun k => ⟨k, l k⟩)

namespace Principal

variable {J : Type} [Fintype J] [LinearOrder J] {p q : ℕ} (P : Principal J p q)

def station (k : J → ℤ) : Station J := ⟨k, P.l k⟩

lemma returns : Returns p q P.u.f P.station := P.returns'

def lags : Lags J := ⟨P.u, P.returns.k.escapes⟩

instance [Nonempty J] : P.u.CI := inferInstanceAs P.lags.u.CI

end Principal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
