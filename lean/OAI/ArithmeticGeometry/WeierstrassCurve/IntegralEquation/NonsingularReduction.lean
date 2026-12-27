module

public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.LocalFactors
public import OAI.AlgebraicGeometry.EllipticCurve.AffinePoint.Chord
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Points of nonsingular reduction over the p-adic numbers

For every integral equation the points of nonsingular reduction form a subgroup.
If the generic fiber is elliptic, that subgroup has finite index. Neither result
requires the equation to be minimal.
-/

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

@[expose] public noncomputable section

open _root_.WeierstrassCurve Affine

open OAI.AlgebraicGeometry.EllipticCurve.AffinePoint

/-! ## Reduction tests -/

open scoped Classical
open IsLocalRing

variable {p : ℕ} [Fact p.Prime]
variable (M : WeierstrassCurve ℤ_[p])

local notation "W" => toAffine (WeierstrassCurve.baseChange M ℚ_[p])
local notation "kW" => toAffine (M.map (residue ℤ_[p]))
local notation "ρ" => residue ℤ_[p]

theorem residue_zero_iff (x : ℤ_[p]) : ρ x = 0 ↔ ‖(x : ℚ_[p])‖ < 1 :=
  (residue_eq_zero_iff x).trans PadicInt.not_isUnit_iff

theorem special_equation (x y : ℤ_[p])
    (h : Equation W x y) : Equation kW (ρ x) (ρ y) :=
  Equation.map ρ ((map_equation M.toAffine (f := algebraMap ℤ_[p] ℚ_[p])
    (fun _ _ => PadicInt.ext) x y).mp h)

theorem neg_generic (x y : ℤ_[p]) :
    (M.toAffine.negY x y : ℚ_[p]) = negY W x y :=
  (map_negY (W' := M.toAffine) (algebraMap ℤ_[p] ℚ_[p]) x y).symm

theorem neg_special (x y : ℤ_[p]) :
    ρ (M.toAffine.negY x y) = negY kW (ρ x) (ρ y) :=
  (map_negY (W' := M.toAffine) ρ x y).symm

theorem hasNonsingularReduction_zero : HasNonsingularReduction M ℚ_[p] 0 := trivial

theorem HasNonsingularReduction.neg {P : (M.baseChange ℚ_[p]).toAffine.Point} (h : HasNonsingularReduction M ℚ_[p] P) :
    HasNonsingularReduction M ℚ_[p] (-P) := by
  cases P with
  | zero => exact hasNonsingularReduction_zero M
  | some x y hxy =>
    intro X Y hX hY
    rw [PadicInt.algebraMap_apply] at hX hY
    have he : (M.toAffine.negY X Y : ℚ_[p]) = y := by
      rw [neg_generic, hX, hY, negY_negY]
    have hred := h X (M.toAffine.negY X Y) hX he
    rwa [neg_special, nonsingular_neg] at hred

lemma bad_partial {z t : ℤ_[p]} (h : Equation W z t)
    (hs : ¬ Nonsingular kW (ρ z) (ρ t)) :
    ‖evalPartialX W z t‖ < 1 ∧ ‖evalPartialY W z t‖ < 1 := by
  rw [nonsingular_iff_partial, and_iff_right (special_equation M z t h)] at hs
  push Not at hs
  have hx : ρ (evalPartialX M.toAffine z t) = 0 := (evalPartialX_map _ _ _ ρ).symm.trans hs.1
  have hy : ρ (evalPartialY M.toAffine z t) = 0 := (evalPartialY_map _ _ _ ρ).symm.trans hs.2
  let i := algebraMap ℤ_[p] ℚ_[p]
  change ‖evalPartialX (M.toAffine.map i) (i z) (i t)‖ < 1 ∧ ‖evalPartialY (M.toAffine.map i) (i z) (i t)‖ < 1
  rw [evalPartialX_map, evalPartialY_map]
  exact ⟨(residue_zero_iff _).mp hx, (residue_zero_iff _).mp hy⟩

private lemma norm_add_le' {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

private lemma norm_sub_le' {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact norm_add_le' hx (by rwa [norm_neg])

private lemma norm_mul_le' {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

private lemma norm_bound_of_sq {y b c : ℚ_[p]} {r : ℝ} (hr : 1 ≤ r)
    (h : y ^ 2 = c - b * y) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ r) :
    ‖y‖ ≤ r := by
  by_contra! hy
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ := by
    rw [← norm_pow, h]
    exact norm_sub_le' (hc.trans hy.le) (norm_mul_le' hb le_rfl)
  have hy' : 1 < ‖y‖ := hr.trans_lt hy
  nlinarith

theorem norm_y_le {x y : ℚ_[p]} (h : Equation W x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  rw [equation_iff] at h
  let e := M.baseChange ℚ_[p]
  have hp (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  apply norm_bound_of_sq (b := e.a₁ * x + e.a₃)
    (c := x ^ 3 + e.a₂ * x ^ 2 + e.a₄ * x + e.a₆) le_rfl
  · rw [add_mul, eq_sub_iff_add_eq, ← add_assoc]
    exact h
  · exact norm_add_le' (norm_mul_le' M.a₁.2 hx) M.a₃.2
  · exact norm_add_le' (norm_add_le' (norm_add_le' (hp _) (norm_mul_le' M.a₂.2 (hp _)))
      (norm_mul_le' M.a₄.2 hx)) M.a₆.2

lemma bad_far {z t : ℤ_[p]} (h : Equation W z t) (hs : ¬ Nonsingular kW (ρ z) (ρ t))
    {x y : ℚ_[p]} {hn : Nonsingular W x y}
    (hx : HasNonsingularReduction M ℚ_[p] (.some x y hn)) :
    1 ≤ ‖(z : ℚ_[p]) - x‖ := by
  by_contra! hlt
  have xin : ‖x‖ ≤ 1 := by
    rw [← sub_sub_cancel (z : ℚ_[p]) x]
    exact norm_sub_le' z.2 hlt.le
  let X : ℤ_[p] := ⟨x, xin⟩
  let Y : ℤ_[p] := ⟨y, norm_y_le M hn.1 xin⟩
  have hred := hx X Y rfl rfl
  have he : ρ z = ρ X := by
    rw [← sub_eq_zero, ← map_sub, residue_zero_iff]
    exact hlt
  apply hs
  rw [he]
  by_cases ht : ρ t = negY kW (ρ X) (ρ Y)
  · rwa [ht, nonsingular_neg]
  · rwa [Y_eq_of_Y_ne (special_equation M z t h) hred.1 he ht]

lemma slope_bound {x u z l : ℚ_[p]} {r : ℝ}
    (hl : l ^ 2 = ((z + u) + x + (M.a₂ : ℚ_[p])) - (M.a₁ : ℚ_[p]) * l)
    (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hu : ‖u‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖l‖ ≤ r :=
  norm_bound_of_sq hr hl M.a₁.2
    (norm_add_le' (norm_add_le' (norm_add_le' hz hu) hx) (M.a₂.2.trans hr))

lemma reduces_neg_add {x y u v : ℚ_[p]} (h : Nonsingular W x y)
    (h' : Nonsingular W u v)
    (hx : HasNonsingularReduction M ℚ_[p] (.some x y h))
    (hu : HasNonsingularReduction M ℚ_[p] (.some u v h')) :
    HasNonsingularReduction M ℚ_[p] (-(Point.some x y h + Point.some u v h')) := by
  by_cases h0 : Point.some x y h + Point.some u v h' = 0
  · rw [h0, neg_zero]; exact hasNonsingularReduction_zero M
  obtain ⟨l, z, t, hz, he, hl, hd, -, -⟩ := exists_chord W h h' h0
  rw [he]
  rintro Z T rfl rfl
  simp only [PadicInt.algebraMap_apply] at hd
  by_contra hs
  -- Along the chord at Z, the norm of the derivative has this value by
  -- factorization. The previous two lemmas show that having singular
  -- reduction gives a strictly better bound from the partials.
  let r := ‖(Z : ℚ_[p]) - x‖ * ‖(Z : ℚ_[p]) - u‖
  have bx := bad_far M hz.1 hs hx
  have bu := bad_far M hz.1 hs hu
  have bx' : ‖(Z : ℚ_[p]) - x‖ ≤ r := le_mul_of_one_le_right (norm_nonneg _) bu
  have bu' : ‖(Z : ℚ_[p]) - u‖ ≤ r := le_mul_of_one_le_left (norm_nonneg _) bx
  have hr : 1 ≤ r := bx.trans bx'
  have bz : ‖(Z : ℚ_[p])‖ ≤ r := Z.2.trans hr
  have bl : ‖l‖ ≤ r := slope_bound M hl hr
    (by simpa using norm_sub_le' bz bx') (by simpa using norm_sub_le' bz bu') bz
  obtain ⟨fxlt, fylt⟩ := bad_partial M hz.1 hs
  apply lt_irrefl r
  calc
    r = ‖evalPartialX W Z T + l * evalPartialY W Z T‖ := by rw [hd, norm_neg, norm_mul]
    _ < r := by
      refine (IsUltrametricDist.norm_add_le_max ..).trans_lt
        (max_lt (fxlt.trans_le hr) ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right bl (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_right (by linarith) fylt)

theorem HasNonsingularReduction.add {P Q : (M.baseChange ℚ_[p]).toAffine.Point}
    (h : HasNonsingularReduction M ℚ_[p] P) (h' : HasNonsingularReduction M ℚ_[p] Q) :
    HasNonsingularReduction M ℚ_[p] (P + Q) := by
  rcases P with (_|⟨x, y, hxy⟩)
  · rwa [← Point.zero_def, zero_add]
  rcases Q with (_|⟨u, v, huv⟩)
  · rwa [← Point.zero_def, add_zero]
  rw [← neg_neg (Point.some x y hxy + Point.some u v huv)]
  exact HasNonsingularReduction.neg M (reduces_neg_add M hxy huv h h')

def nonsingularReductionSubgroup : AddSubgroup ((M.baseChange ℚ_[p]).toAffine.Point) where
  carrier := {P | HasNonsingularReduction M ℚ_[p] P}
  zero_mem' := hasNonsingularReduction_zero M
  neg_mem' := HasNonsingularReduction.neg M
  add_mem' := HasNonsingularReduction.add M

theorem hasNonsingularReductionIndex_subgroup : HasNonsingularReductionIndex M ℚ_[p] (nonsingularReductionSubgroup M).index :=
  ⟨_, fun _ => Iff.rfl, rfl⟩

theorem hasNonsingularReductionIndex_iff (n : ℕ) : HasNonsingularReductionIndex M ℚ_[p] n ↔ n = (nonsingularReductionSubgroup M).index := by
  refine ⟨?_, fun h => h.symm ▸ hasNonsingularReductionIndex_subgroup M⟩
  rintro ⟨H, h, rfl⟩
  exact congrArg AddSubgroup.index (AddSubgroup.ext h)

/-! ## Separation and compactness -/

def gradientMaxNorm (x y : ℚ_[p]) : ℝ := max ‖evalPartialX W x y‖ ‖evalPartialY W x y‖

lemma gradientMaxNorm_pos {x y : ℚ_[p]} (h : Nonsingular W x y) : 0 < gradientMaxNorm M x y := by
  rw [nonsingular_iff_partial] at h
  rw [gradientMaxNorm, lt_max_iff, norm_pos_iff, norm_pos_iff]
  exact h.2

/-- Nearby integral points differ by an element with nonsingular reduction.
If not, on the chord through (x, y) and the negative of (u, v) all three
points are integral, so the slope is integral by Vieta. The chord slope
equation bounds evalPartialY in terms of distance. For evalPartialX, apply the derivative
identity at (x, y). -/
lemma gradientMaxNorm_le_dist_of_sum {x y u v : ℚ_[p]}
    (h : Nonsingular W x y) (h' : Nonsingular W u v) (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hbad : ¬ HasNonsingularReduction M ℚ_[p] (Point.some x y h - Point.some u v h')) :
    gradientMaxNorm M x y ≤ max ‖x - u‖ ‖y - v‖ := by
  let q := negY W u v
  have hq : Nonsingular W u q := (nonsingular_neg u v).mpr h'
  rw [sub_eq_add_neg, Point.neg_some] at hbad
  have hne : Point.some x y h + Point.some u q hq ≠ 0 :=
    fun e => hbad (e.symm ▸ hasNonsingularReduction_zero M)
  obtain ⟨l, z, t, hz, he, hl, -, hd, hv⟩ := exists_chord W h hq hne
  have bz : ‖z‖ ≤ 1 := by
    by_contra hgt
    have hred : HasNonsingularReduction M ℚ_[p] (.some z t hz) := by
      rintro Z _ rfl _
      exact (hgt Z.2).elim
    have hred' := HasNonsingularReduction.neg M hred
    rw [← he, neg_neg] at hred'
    exact hbad hred'
  have bl : ‖l‖ ≤ 1 := slope_bound M hl le_rfl hx hu bz
  have e : evalPartialY W x y = (y - q) + (y - v) + M.a₁ * (x - u) := by
    rw [evalPartialY, evalEval_polynomialY]
    unfold q negY
    change 2 * y + (M.a₁ : ℚ_[p]) * x + _ =
      (y - (-v - (M.a₁ : ℚ_[p]) * u - _)) + (y - v) + (M.a₁ : ℚ_[p]) * (x - u)
    ring
  have b : ‖evalPartialY W x y‖ ≤ max ‖x - u‖ ‖y - v‖ := by
    rw [e, hv]
    exact norm_add_le' (norm_add_le' (norm_mul_le' bl (le_max_left ..))
      (le_max_right ..)) (norm_mul_le' M.a₁.2 (le_max_left ..))
  refine max_le ?_ b
  rw [← eq_sub_iff_add_eq] at hd
  rw [hd, mul_comm (x - u)]
  refine norm_sub_le' ?_ (norm_mul_le' bl b)
  rw [norm_neg]
  exact norm_mul_le' (norm_sub_le' hx bz) (le_max_left ..)

variable [(M.baseChange ℚ_[p]).IsElliptic]

theorem finite_quotient_nonsingularReductionSubgroup : Finite ((M.baseChange ℚ_[p]).toAffine.Point ⧸ nonsingularReductionSubgroup M) := by
  let s : Set (ℚ_[p] × ℚ_[p]) :=
    Metric.closedBall 0 1 ∩ {P | Nonsingular W P.1 P.2}
  have hcompact : IsCompact s := by
    refine (isCompact_closedBall _ _).inter_right ?_
    simp_rw [← equation_iff_nonsingular, equation_iff]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  let B (P : s) := Metric.ball P.val (gradientMaxNorm M P.val.1 P.val.2)
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover B (fun _ => Metric.isOpen_ball)
    (fun P hP => Set.mem_iUnion.mpr ⟨⟨P, hP⟩, Metric.mem_ball_self (gradientMaxNorm_pos M hP.2)⟩)
  let f (P : s) : (M.baseChange ℚ_[p]).toAffine.Point ⧸ nonsingularReductionSubgroup M :=
    QuotientAddGroup.mk (Point.some P.val.1 P.val.2 P.property.2)
  apply Set.finite_univ_iff.mp
  apply (((Finset.finite_toSet t).image f).insert 0).subset
  rintro ⟨Q⟩ _
  by_cases h : Q ∈ nonsingularReductionSubgroup M
  · exact Set.mem_insert_iff.mpr (.inl ((QuotientAddGroup.eq_zero_iff _).mpr h))
  right
  rcases Q with (_|⟨u, v, huv⟩)
  · exact (h (hasNonsingularReduction_zero M)).elim
  change ¬ HasNonsingularReduction M ℚ_[p] (.some u v huv) at h
  rw [HasNonsingularReduction] at h
  push Not at h
  have bu : ‖u‖ ≤ 1 := by
    obtain ⟨U, _, rfl, -⟩ := h
    exact U.2
  have hmem : (u, v) ∈ s := by
    refine ⟨?_, huv⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le bu (norm_y_le M huv.1 bu)
  obtain ⟨P, hP, hball⟩ := Set.mem_iUnion₂.mp (ht hmem)
  refine ⟨P, hP, QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
  unfold B at hball
  rw [Metric.mem_ball, dist_comm, Prod.dist_eq,
    dist_eq_norm, dist_eq_norm] at hball
  have bP := P.property.1
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at bP
  by_contra hn
  exact hball.not_ge (gradientMaxNorm_le_dist_of_sum M P.property.2 huv (max_le_iff.mp bP).1 bu hn)

theorem nonsingularReductionSubgroup_index_pos : 0 < (nonsingularReductionSubgroup M).index := by
  have := finite_quotient_nonsingularReductionSubgroup M
  exact Nat.card_pos (α := (M.baseChange ℚ_[p]).toAffine.Point ⧸ nonsingularReductionSubgroup M)


end

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
