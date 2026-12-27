module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Chord
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The two frame charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open PowerSeries Filter Real
open scoped Classical

variable (P : Pencil)

inductive Lens (P : Pencil)
| x0
| y0
deriving DecidableEq, Fintype

/-- The very ample coordinates. -/
abbrev Ray := P.HMon P.very

def star (i : P.Ray) := P.uMon i.1

lemma at_star (i) : P.At P.very (P.star i) := Grid.uMon_pure i

namespace Lens
variable {P} (e : P.Lens)

def m : P.HMon 1 :=
  match e with
  | .x0 => ⟨P.mX, by simp⟩
  | .y0 => ⟨P.mY, by simp⟩

def edge := P.uMon e.m.1

lemma at_edge : P.At 1 e.edge := Grid.uMon_pure _
lemma at_pow (k) : P.At k (e.edge ^ k) := e.at_edge.power_one _

abbrev FieldOfView := {x : P.Point // P.uVal x e.edge ≠ 0}

def other : P.Lens := match e with
  | .x0 => .y0
  | .y0 => .x0

variable (x : e.FieldOfView)

def unit := P.uExpansion x e.edge
def scale := P.uVal x e.edge

lemma constant_unit : constantCoeff (e.unit x) = e.scale x := by
  rw [scale, uVal_eq]; rfl

lemma ne_scale : e.scale x ≠ 0 := x.2

def raw (k : ℕ) : P.USec →ₗ[Qbar] Qbar⟦X⟧ :=
  LinearMap.mulLeft Qbar ((e.unit x)⁻¹ ^ k) ∘ₗ (P.uExpansion x).toLinearMap

lemma raw_eq (k s) :
    e.raw x k s = (e.unit x)⁻¹ ^ k * P.uExpansion x s := rfl

lemma raw_pow_mul (k s) :
    (e.unit x) ^ k * e.raw x k s = P.uExpansion x s := by
  rw [raw_eq, ← mul_assoc, ← mul_pow,
    PowerSeries.mul_inv_cancel _ (by rw [constant_unit]; exact e.ne_scale x),
    one_pow, one_mul]

lemma raw_pow (k : ℕ) : e.raw x k (e.edge ^ k) = 1 := by
  rw [raw_eq, map_pow, ← unit, ← mul_pow,
    PowerSeries.inv_mul_cancel _ (by rw [constant_unit]; exact e.ne_scale x), one_pow]

lemma raw_edge : e.raw x 1 e.edge = 1 := by simpa using e.raw_pow x 1

lemma raw_mul (k n s t) :
    e.raw x (k+n) (s*t) = e.raw x k s * e.raw x n t := by
  rw [raw_eq, raw_eq, raw_eq, pow_add, map_mul]; ring


lemma constant_raw (k s) :
    constantCoeff (e.raw x k s) = (e.scale x ^ k)⁻¹ * P.uVal x s := by
  rw [raw_eq, map_mul, map_pow, constantCoeff_inv, constant_unit, inv_pow, uVal_eq]

lemma constant_raw_zero (k s) :
    constantCoeff (e.raw x k s) = 0 ↔ P.uVal x s = 0 := by
  simp [constant_raw, pow_ne_zero _ (e.ne_scale x)]

lemma order_raw (k s) : (e.raw x k s).order = s.order () x := by
  have h : (e.unit x ^ k).order = 0 := by
    by_contra h
    rw [← Ne.eq_def, order_ne_zero_iff_constCoeff_eq_zero, map_pow, constant_unit] at h
    exact pow_ne_zero _ (e.ne_scale x) h
  rw [P.order_unit, ← raw_pow_mul e x k, order_mul, h, zero_add]

def beam (i) := e.raw x P.very (P.star i)

def c (i) := constantCoeff (e.beam x i)

lemma raw_mon {k} (i : P.HMon k) :
    e.raw x k (P.uMon i.1) =
      e.raw x (P.start i.1.gen) (P.uGen i.1.gen) *
      (e.raw x 1 P.uX) ^ i.1.x * (e.raw x 1 P.uY) ^ i.1.y := by
  obtain ⟨i, rfl⟩ := i
  simp only [raw_eq, uX, uY, uGen, uExpansion_uMon,
    term_mX, term_mY, PencilData.term_mGen, pow_one, mul_pow, PencilData.weight, pow_add]
  unfold PencilData.term
  ring


lemma raw_short {k} (hk : k ≤ P.very) (i : P.HMon k) :
    ∃ j, ∀ y, e.raw y k (P.uMon i.1) = e.beam y j := by
  obtain ⟨n, hn⟩ := Nat.le.dest hk
  obtain ⟨j, hj, hj'⟩ :
      ∃ j : P.Mon, P.weight j = P.very ∧
      ∀ y, P.uExpansion y (P.uMon i.1 * e.edge ^ n) = P.uExpansion y (P.uMon j) := by
    cases e with
    | x0 =>
      refine ⟨PencilMon.shift n 0 i.1, by rw [P.weight_shift, i.2, hn, add_zero], fun y ↦ ?_⟩
      simp [edge, m, P.term_shift]
    | y0 =>
      refine ⟨PencilMon.shift 0 n i.1, by rw [P.weight_shift, i.2, add_zero, hn], fun y ↦ ?_⟩
      simp [edge, m, P.term_shift]
  refine ⟨⟨j, hj⟩, fun y ↦ ?_⟩
  unfold beam star
  rw [raw_eq (k := P.very), ← hj', ← raw_eq, ← hn, raw_mul, raw_pow, mul_one]

lemma beam_one : ∃ i, ∀ y, e.beam y i = 1 := by
  obtain ⟨i, hi⟩ := e.raw_short P.very_pos e.m
  exact ⟨i, fun y ↦ by rw [← hi, ← edge, raw_edge]⟩


def binary : P.Ray := (e.raw_short P.very_pos e.other.m).choose

lemma beam_binary : e.beam x e.binary = e.raw x 1 e.other.edge :=
  ((e.raw_short P.very_pos e.other.m).choose_spec x).symm

lemma decompose {k} (i : P.HMon k) :
    ∃ j, ∃ n ≤ k, ∀ y, e.raw y k (P.uMon i.1) = e.beam y j * e.beam y e.binary ^ n := by
  let g := i.1.gen
  obtain ⟨j, hj⟩ := e.raw_short (k := P.start g)
    (le_trans (Finset.le_sup (Finset.mem_univ _)) (by unfold very; omega)) ⟨P.mGen g, rfl⟩
  have := i.2
  unfold PencilData.weight at this
  cases e with
  | x0 =>
    refine ⟨j, i.1.y, by omega, fun y ↦ ?_⟩
    have h : x0.raw y 1 P.uX = 1 := x0.raw_edge y
    rw [← hj, beam_binary, raw_mon, h, one_pow, mul_one]
    rfl
  | y0 =>
    refine ⟨j, i.1.x, by omega, fun y ↦ ?_⟩
    have h : y0.raw y 1 P.uY = 1 := y0.raw_edge y
    rw [← hj, beam_binary, raw_mon, h, one_pow, mul_one]
    rfl


def Normal (v : AbsPlace) : Prop := e.scale x = P.normalizer v x

lemma normal_iff (v : AbsPlace) :
    e.Normal x v ↔ P.nVal v 1 x e.edge = 1 := by
  rw [nVal_eq, pow_one, inv_mul_eq_one₀ (P.normalizer_ne v x), eq_comm]; rfl

lemma exists_normal (v : AbsPlace) (y : P.Point) :
    ∃ (d : P.Lens) (hy : P.uVal y d.edge ≠ 0), d.Normal ⟨y, hy⟩ v := by
  obtain ⟨d, hd⟩ : ∃ d : P.Lens, P.nVal v 1 y d.edge = 1 :=
    (P.chart v y).elim (fun h ↦ ⟨y0, h⟩) (fun h ↦ ⟨x0, h.1⟩)
  refine ⟨d, ?_, (d.normal_iff ..).mpr hd⟩
  rw [Ne, ← P.nVal_eq_zero v 1, hd]
  exact one_ne_zero


lemma normal_near (full : P.IsFull) {v : AbsPlace} (hv : ¬ v.IsArch) (y : P.Point) :
    ∃ d : P.Lens, ∀ z, P.chord v y z < 1 →
      ∃ hz : P.uVal z d.edge ≠ 0, d.Normal ⟨z, hz⟩ v := by
  have iff (z) (h : P.chord v y z < 1) :
      (v.abs (P.nY v y) < 1 ↔ v.abs (P.nY v z) < 1) := by
    have dif : v.abs (P.nY v y - P.nY v z) < 1 :=
      (full.lipschitz hv P.pure_uY (P.whole_uMon v _) y z).trans_lt h
    constructor
    · intro a
      rw [← sub_sub_cancel (P.nY v y) (P.nY v z)]
      exact (NA.sub hv ..).trans_lt (max_lt a dif)
    · intro a
      rw [← sub_add_cancel (P.nY v y) (P.nY v z)]
      exact (NA.add hv ..).trans_lt (max_lt dif a)
  let d : P.Lens := if v.abs (P.nY v y) < 1 then x0 else y0
  refine ⟨d, fun z hz ↦ ?_⟩
  have hn : P.nVal v 1 z d.edge = 1 := by
    unfold d
    simp only [iff z hz]
    rcases P.chart v z with h|⟨h,h'⟩
    · rw [_root_.ite_eq_right (by simp [h])]
      exact h
    · rw [_root_.ite_eq_left h']
      exact h
  exact ⟨by rw [Ne, ← P.nVal_eq_zero v 1, hn]; exact one_ne_zero,
    (d.normal_iff ..).mpr hn⟩

namespace Normal

variable {e x} {v : AbsPlace} (hx : e.Normal x v)

include hx

lemma constant (k s) :
    constantCoeff (e.raw x k s) = P.nVal v k x s := by
  rw [constant_raw, hx, nVal_eq]

lemma c_eq (i) : e.c x i = P.coord v x i := hx.constant ..

lemma c_le (i) : v.abs (e.c x i) ≤ exp (P.lFee (.inl v)) := by
  rw [hx.c_eq]
  exact (P.nVal_uMon_le ..).trans (P.nG_le ..)

lemma binary_le : v.abs (e.c x e.binary) ≤ 1 := by
  rw [c, beam_binary, hx.constant]
  generalize e.other = d
  cases d
  · exact P.abs_nX ..
  · exact P.abs_nY ..

end Normal

/-! Differential and principal coordinate difference -/

def deriv (i) := coeff 1 (e.beam x i)

def diff (i) := P.star i - e.c x i • e.edge ^ P.very

lemma at_diff (i) : P.At P.very (e.diff x i) :=
  (P.at_star i).sub ((e.at_pow _).smul _)

def T (i) := e.beam x i - C (e.c x i)

lemma raw_diff (y i) : e.raw y P.very (e.diff x i) = e.beam y i - C (e.c x i) := by
  rw [diff, map_sub, map_smul, raw_pow, Algebra.smul_def, mul_one]
  rfl

lemma constant_T (i) : constantCoeff (e.T x i) = 0 := by simp [T, c]

lemma coeff_one_T (i) : coeff 1 (e.T x i) = e.deriv x i := by
  simp [T, deriv]


lemma diff_zero (i) : P.uVal x (e.diff x i) = 0 := by
  rw [← e.constant_raw_zero x P.very, raw_diff]
  exact e.constant_T ..

lemma order_diff {i} (hi : e.deriv x i ≠ 0) :
    (e.diff x i).order () x = 1 := by
  rw [← order_raw e x P.very, raw_diff, ← T, ← Nat.cast_one, order_eq_nat, coeff_one_T]
  exact ⟨hi, by simpa using e.constant_T x i⟩

lemma exists_regular (full : P.IsFull) : ∃ i, e.deriv x i ≠ 0 := by
  obtain ⟨s, hs, h0, h1⟩ := full.jet x 0 1
  have h : (e.raw x P.very s).order = 1 := by
    rw [order_raw, P.order_one_iff, h1]
    exact ⟨h0, one_ne_zero⟩
  rw [← Nat.cast_one, order_eq_nat] at h
  by_contra! hn
  exact h.1 (hs.zero (coeff 1 ∘ₗ e.raw x _) hn)

end Lens

/-! Cotangent metric -/

/-- Wronskians with respect to the original trivialization and local parameter. -/
def wr (x : P.Point) (ij : P.Ray × P.Ray) :=
  P.uVal x (P.star ij.1) * P.uJet x 1 (P.star ij.2) -
  P.uVal x (P.star ij.2) * P.uJet x 1 (P.star ij.1)

/-- growth of the Wronskian vector after removing the metric of the line bundle part -/
def beta (x : P.Point) :=
  Pole.vecGrowth (P.wr x) - (2 * P.very : ℝ) • P.baseGrow x

def omegaHt (x : P.Point) := (P.beta x).width


lemma pin_beta (x) : (P.beta x).IsPin := by
  intro z
  rw [beta, Pole.sub_apply, Pole.smul_apply,
    Pole.pin_vecGrowth _ z, P.baseGrow_pin x z, mul_zero, sub_self]

namespace Lens

variable {P} (e : P.Lens) (x : e.FieldOfView)

lemma wr (i j) :
    P.wr x (i,j) = e.scale x ^ (2 * P.very) *
      (e.c x i * e.deriv x j - e.c x j * e.deriv x i) := by
  change constantCoeff (P.uExpansion x (P.star i)) * coeff 1 (P.uExpansion x (P.star j)) -
    constantCoeff (P.uExpansion x (P.star j)) * coeff 1 (P.uExpansion x (P.star i)) = _
  simp only [← raw_pow_mul e x P.very, coeff_one_mul, map_mul, map_pow,
    constant_unit, c, deriv, beam]
  ring


lemma deriv_wr (i) : ∃ j, P.wr x (j,i) = e.scale x ^ (2 * P.very) * e.deriv x i := by
  obtain ⟨j, hj⟩ := e.beam_one
  exact ⟨j, by simp [wr, c, deriv, hj]⟩

lemma wr_ne (full : P.IsFull) : ∃ ij, P.wr x ij ≠ 0 := by
  obtain ⟨i, hi⟩ := e.exists_regular x full
  obtain ⟨j, hj⟩ := e.deriv_wr x i
  exact ⟨(j,i), by rw [hj]; exact mul_ne_zero (pow_ne_zero _ (e.ne_scale x)) hi⟩

private lemma abs_vec {ι : Type} [Fintype ι] (f : ι → Qbar) (i) (v : AbsPlace) :
    v.abs (f i) ≤ exp (Pole.vecGrowth f (.inl v)) := by
  by_cases h : f i = 0
  · rw [h, map_zero]; exact exp_nonneg _
  have hi : i ∈ Finset.univ.filter (fun j ↦ f j ≠ 0) := by simp [h]
  rw [← log_le_iff_le_exp (v.abs.pos h), ← Pole.growth_inl]
  unfold Pole.vecGrowth; dsimp
  rw [_root_.dite_eq_left ⟨i,hi⟩]
  exact Finset.le_sup' (f := fun j ↦ Pole.growth (f j)) hi _


lemma Normal.deriv_le {e : P.Lens} {x} {v} (hx : e.Normal x v) (i) :
    v.abs (e.deriv x i) ≤ exp (P.beta x (.inl v)) := by
  obtain ⟨j, hj⟩ := e.deriv_wr x i
  rw [beta, Pole.sub_apply, Pole.smul_apply, P.baseGrow_inl,
    ← hx, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    exp_sub, le_div_iff₀' (exp_pos _), exp_nat_mul, exp_log (v.abs.pos (e.ne_scale x)),
    ← map_pow, ← map_mul, ← hj]
  exact abs_vec ..

end Lens

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
