module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Price

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T Filter Real

variable {R : Type} [Nonempty R]
variable (v : Studio R)

/-- Wire dimension. -/
def d (_ : Studio R) : ℝ := Nat.card R

/-- Log dimension. -/
def L : ℝ := log v.d

/-- Excess root parameter. -/
def D : ℝ := 2 * log (2 + v.L)

/-- Dilution. -/
def ν : ℝ := rexp (-v.D)

/-- Root parameter. -/
def δ : ℝ := v.L + v.D

section

variable [Finite R]

lemma d_one : 1 ≤ v.d := by
  unfold d; exact_mod_cast (show 1 ≤ Nat.card R from Nat.card_pos)

lemma d_pos : 0 < v.d := one_pos.trans_le v.d_one

lemma L_nonneg : 0 ≤ v.L := log_nonneg v.d_one

lemma D_one : 1 ≤ v.D := by
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (le_add_of_nonneg_right v.L_nonneg)
  have k := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [log_inv] at k; unfold D; linarith

lemma D_pos : 0 < v.D := one_pos.trans_le v.D_one

lemma δ_one : 1 ≤ v.δ := v.D_one.trans (le_add_of_nonneg_left v.L_nonneg)

lemma δ_pos : 0 < v.δ := one_pos.trans_le v.δ_one

omit [Finite R] [Nonempty R] in
lemma ν_pos : 0 < v.ν := Real.exp_pos _

lemma ν_pow : v.ν = ((2 + v.L) ^ 2)⁻¹ := by
  rw [ν, D, exp_neg, two_mul, exp_add, exp_log (by linarith [v.L_nonneg]), sq]

lemma ν_le : v.ν ≤ 1 / 4 := by
  rw [ν_pow, ← one_div]; apply one_div_le_one_div_of_le (by norm_num); nlinarith [v.L_nonneg]

lemma δν : v.δ * v.ν ≤ 1 := by
  have := v.L_nonneg
  rw [δ, D, ν_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + v.L)]

lemma density : v.d * rexp (-v.δ) = v.ν := by
  rw [δ, neg_add, exp_add, ← mul_assoc, exp_neg, L, exp_log v.d_pos,
    mul_inv_cancel₀ v.d_pos.ne', one_mul]; rfl

/-- Rest-scale log partition function (all occupancies). -/
def Rlog : ℝ := v.d * log ((1 - rexp (-v.δ))⁻¹)

lemma exp_small : rexp (-v.δ) ≤ v.ν :=
  (le_mul_of_one_le_left (exp_pos _).le v.d_one).trans_eq v.density

lemma exp_lt : rexp (-v.δ) < 1 := by linarith [v.exp_small, v.ν_le]

lemma R_bulk : 0 ≤ v.Rlog ∧ v.Rlog ≤ 2 * v.ν := by
  have h := exp_pos (-v.δ)
  have p := sub_pos.mpr v.exp_lt
  constructor
  · exact mul_nonneg v.d_pos.le (log_nonneg (by rw [one_le_inv₀ p]; linarith))
  · rw [Rlog, ← v.density, mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ v.d_pos.le
    refine (log_le_sub_one_of_pos (inv_pos.mpr p)).trans ?_
    rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ p]
    nlinarith [v.exp_small, v.ν_le]

/-- Occupation postage. -/
def B := v.W * v.δ

/-- Flash postage. -/
def b := v.W * v.D

/-- Budget for postage GHZ. -/
def toll := 6 * v.W * v.ν

/-- Reference score per occupation. -/
def t (J : ℝ) := -(J * v.δ)

lemma ready_late (c : ℝ) : ∀ᶠ J in atTop, v.ready (v.t J + c) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [eventually_gt_atTop ((v.strike i + c) / v.δ)] with J h
  unfold t; linarith [(div_lt_iff₀ v.δ_pos).mp h]

end

open scoped ENNReal in
private lemma sandwich {w : ℝ} (hw : 0 < w) {DX DY : EReal}
    {FX FY NX NY s : ℝ} {R : ℝ≥0∞}
    (hx : DX ≤ FX + (s : EReal)) (hy : (FY : EReal) ≤ DY + (s : EReal))
    (mx : mass w DX = R + mass w NX)
    (my : mass w DY = R + mass w NY) :
    rexp (NX / w) - rexp (NY / w) ≤ rexp ((FX + s) / w) - rexp ((FY - s) / w) := by
  rw [← EReal.coe_add] at hx
  have hy' : ((FY - s : ℝ) : EReal) ≤ DY := by
    have := add_le_add_left hy ((-s : ℝ) : EReal)
    rwa [add_assoc, ← EReal.coe_add s, add_neg_cancel, EReal.coe_zero, add_zero,
      ← EReal.coe_add, ← sub_eq_add_neg] at this
  have sx := (mass_strict hw).monotone hx
  have sy := (mass_strict hw).monotone hy'
  rw [mx, mass_coe, mass_coe] at sx; rw [my, mass_coe, mass_coe] at sy
  rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (add_le_add_right sy _).trans ?_
  rw [← add_assoc, add_comm _ R]
  exact add_le_add_left sx _

variable [Fintype R]
variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI] [Price.ScoreRules]
variable (P : Price Site T)

lemma stamp_price (h : 0 < v.W) :
    sale P (v.postage K v.B v.b) ≤ v.toll := by
  let f (m : Option Bool) := m.elim 0 (fun _ => -v.b)
  let g (_ : Bool) (_ : R) (n : ℕ) : ℝ := n * (-v.B)
  have e : bill (R := R) v.B v.b =
      fun p => f p.1 + ∑ i, ∑ z, g i z (p.2 i z) := by
    ext p
    simp [bill, load, deg, f, g, Finset.sum_mul, add_mul]
  have F : sale P (ghz K v.Cne f) = ↑(v.W * log (1 + (v.ν + v.ν))) := by
    refine ghz_hasSum P _ h ?_
    have a : -v.b / width v.C = -v.D := by
      change -(v.W * v.D) / v.W = _
      field_simp
    simpa [Fintype.sum_option, f, a, ν, two_mul] using
      hasSum_fintype (fun i => rexp (f i / width v.C))
  have G (i z) : sale P (ghz K v.Cne (g i z)) =
      ↑(v.W * log ((1 - rexp (-v.δ))⁻¹)) := by
    refine ghz_hasSum P _ h ?_
    refine (hasSum_geometric_of_lt_one (exp_pos _).le v.exp_lt).congr_fun ?_
    intro n
    rw [← exp_nat_mul]
    congr 1
    change n * (-(v.W * v.δ)) / v.W = _
    field_simp
  rw [postage, e, sale_ghz_prod _ _ _ (fun n : Notes R => ∑ i, ∑ z, g i z (n i z)), F,
    sale_ghz_pi (J := fun _ : Bool => R → ℕ) _ _ (fun i n => ∑ z, g i z (n z))]
  simp_rw [sale_ghz_pi, G, Fintype.sum_bool, Finset.sum_const]
  rw [← EReal.coe_nsmul, ← EReal.coe_add, ← EReal.coe_add, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  apply EReal.coe_le_coe
  rw [mul_left_comm (Nat.card R : ℝ)]
  change v.W * _ + (v.W * v.Rlog + v.W * v.Rlog) ≤ 6 * v.W * v.ν
  rw [← mul_add, ← mul_add, mul_comm 6, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.le
  linarith [v.R_bulk.2, log_le_sub_one_of_pos (show 0 < 1 + (v.ν + v.ν) by linarith [v.ν_pos])]

/-- Adjusted tape mass. -/
def throw (x) (c l J : ℝ) := rexp ((v.amount x J (v.t J + c) + l) / v.w J)

/-- Adjusted flash mass. -/
def catchUp (x) (k J : ℝ) := rexp ((P.hubReal v.r (v.dial K x) J + (v.t J + k)) / v.w J)

lemma equation [MaskAPI] (pos : 0 < v.W) {x y} (hx : v.Covers x) (hy : v.Covers y) :
    ∀ᶠ J in atTop, 0 < v.w J →
      v.catchUp P x (v.B - v.b) J - v.catchUp P y (-v.B - -v.b) J ≤
      v.throw x v.B v.toll J - v.throw y (-v.B) (-v.toll) J := by
  filter_upwards [v.ready_late v.B, v.ready_late (-v.B)] with J ex ey hw
  have p := v.duplex_le P (J := J) (t := v.t J) hx v.B v.b
  have q := v.tape_le P (J := J) (t := v.t J) hy v.B v.b
  rw [tape_price _ _ _ _ ex] at p; rw [tape_price _ _ _ _ ey] at q
  unfold catchUp throw
  rw [← sub_eq_add_neg _ v.toll]
  exact sandwich hw
    (p.trans (add_le_add_right (v.stamp_price P pos) _))
    (q.trans (add_le_add_right (v.stamp_price P pos) _))
    (v.duplex_mass P hx hw)
    (v.duplex_mass P hy hw)

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
