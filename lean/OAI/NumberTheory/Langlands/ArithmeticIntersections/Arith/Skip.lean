module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Crackle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Static
public import OAI.NumberTheory.Langlands.WireSys.Cartridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Local-global skip test

One high-motion slot against storage; finite quantitative step.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith} [R.Compatible]
  (A B : R.N)

theorem wires_pylon (P : R.wires.pred A) (u : R.wires.pred B) :
    R.wires.pylon P u = Sb.boxPlus (X := (R.ofN A).gen) (Y := (R.ofN B).gen) P u := by
  rw [WireSys.pylon, wires_cyl, wires_lcyl]
  rfl

variable [R.Excess] [DeviationAPI] {ι : Type*} {v : ι → R.Place}
  (h : Pairwise fun i j => (v i).Coprime (v j))
  (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
  (t : Finset ι) (a b : ι → ℝ)

local notation "D" => (∑ i ∈ t, Place.weight (v i) * width (a i) (b i))
local notation "cuts" X:max => (R.wires.pred X)
local notation:max "sg" i:max X:max => (Specialization.sp (s i) (a i) (b i) (R.ofN X))
local notation "cost" X:max x:max => (-EReal.toReal (Bundle.d (R.ofN X) x))
local notation "slot" => R.wires.pylon

omit [R.Excess] [DeviationAPI] in
private theorem wires_mass : R.wires.mass A = (R.ofN A).rank := by
  change Ranked.rk (⊤ : (R.ofN A).Cut) = _
  rw [Sb.rk_top]; rfl

include h

/-- Skip test without perturbation. -/
theorem skip_finite {e y r : ℝ} (he : 0 < e) (heu : e ≤ 1) (hy : 0 < y) (hr : 0 < r)
    (hB : R.wires.mass B = 1) (hd : (1 + e) * y ≤ D)
    {P : cuts A} (hp : (R.ofN A).Rational P)
    (hm : R.wires.mass A - Ranked.rk P = r)
    (hs : ((R.ofN A).drop P).dPlus y ≤ r * e ^ 2 * y)
    {K : cuts (A ⊗ₒ B)} (hk : (R.ofN (A ⊗ₒ B)).Rational K)
    (hK : cost (A ⊗ₒ B) K ≤ r * e ^ 2 * y)
    {u : cuts B} (hu : (R.ofN B).Rational u)
    (hU : cost B u ≤ e ^ 2 * y)
    (hc : ∑ i ∈ t, gap (sg i (A ⊗ₒ B) K) (sg i (A ⊗ₒ B) (slot P u)) ≤
      4 * r * e ^ 2 * D) :
    gap K (slot P u) ≤ 11 * e * r := by
  have o := Bundle.order_box h s t a b (R.ofN A) (R.ofN B) (R.neutral_ofN A)
    (R.neutral_ofN B) hp hu hk y
  rw [← wires_pylon A B P u, ← wires_mass B, ← wires_mass A, hB, hm, one_mul] at o
  have hg : e * y ≤ D - y := by linarith
  have hz := lt_of_lt_of_le (mul_pos he hy) hg
  apply le_of_mul_le_mul_left _ hz
  refine (o.trans (add_le_add (add_le_add hK
    (add_le_add hs (mul_le_mul_of_nonneg_left hU hr.le))) hc)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hr.le he.le),
    mul_le_mul_of_nonneg_left heu (mul_nonneg (mul_nonneg hr.le he.le) hz.le)]

variable [R.wires.Independent]

theorem skip {e y r : ℝ} (he : 0 < e) (heu : e ≤ 1) (hy : 0 < y) (hr : 0 < r)
    (hB : R.wires.mass B = 1) (hd : (1 + e) * y ≤ D)
    {P : cuts A} (hp : (R.ofN A).Rational P)
    (hm : R.wires.mass A - Ranked.rk P = r)
    (hs : ((R.ofN A).drop P).dPlus y ≤ r * e ^ 2 * y)
    (K : cuts (A ⊗ₒ B))
    (hk : ∃ K', (R.ofN (A ⊗ₒ B)).Rational K' ∧ rdist K K' ≤ r * e ^ 2 ∧
      cost (A ⊗ₒ B) K' ≤ r * e ^ 2 * y)
    (u : cuts B)
    (hu : ∃ u', (R.ofN B).Rational u' ∧ rdist u u' ≤ e ^ 2 ∧ cost B u' ≤ e ^ 2 * y)
    (hc : ∑ i ∈ t, gap (sg i (A ⊗ₒ B) K) (sg i (A ⊗ₒ B) (slot P u)) ≤
      r * (2 * e ^ 2 * D)) :
    gap K (slot P u) ≤ 13 * e * r := by
  obtain ⟨K', hk', ek, hK⟩ := hk
  obtain ⟨u', hu', eu, hU⟩ := hu
  have ep : rdist (slot P u) (slot P u') ≤ r * e ^ 2 := by
    rw [rdist, WireSys.gap_pylon, WireSys.gap_pylon, hm, ← mul_add]
    exact mul_le_mul_of_nonneg_left eu hr.le
  have perturb {x y : cuts (A ⊗ₒ B)} (hh : rdist x y ≤ r * e ^ 2) :
      ∑ i ∈ t, gap (sg i (A ⊗ₒ B) x) (sg i (A ⊗ₒ B) y) ≤ D * (r * e ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      ((s i).gap_sp_le ..).trans (mul_le_mul_of_nonneg_left ((gap_le_rdist _ _).trans hh)
        (mul_nonneg (v i).weight_pos.le (le_max_right _ _)))
  have g : gap K' (slot P u') ≤ 11 * e * r := by
    refine skip_finite A B h s t a b he heu hy hr hB hd hp hm hs hk' hK hu' hU ?_
    refine le_trans ?_ ((add_le_add (perturb ((rdist_comm K' K).le.trans ek))
      (add_le_add hc (perturb ep))).trans (le_of_eq (by ring)))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => (gap_triangle ..).trans
      (add_le_add le_rfl (gap_triangle ..))
  refine (gap_triangle K K' _).trans ((add_le_add ((gap_le_rdist _ _).trans ek)
    ((gap_triangle K' (slot P u') _).trans
      (add_le_add g ((gap_le_rdist _ _).trans ((rdist_comm ..).le.trans ep))))).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left heu (mul_nonneg hr.le he.le)]

omit h [R.Excess] [DeviationAPI] [R.wires.Independent] in
theorem gap_le_slot [SpCylAPI] {v : R.Place} (f : Specialization v) [f.Good]
    (a b : ℝ) (P Q : cuts A) (u w : cuts B)
    (K : cuts (A ⊗ₒ B)) (hk : K ≤ slot Q w)
    (h : f.sp a b (R.ofN A) Q ≤ f.sp a b (R.ofN A) P) :
    gap (f.sp a b (R.ofN (A ⊗ₒ B)) K) (f.sp a b (R.ofN (A ⊗ₒ B)) (slot P u)) ≤
      (R.wires.mass A - Ranked.rk P) * gap (f.sp a b (R.ofN B) w) (f.sp a b (R.ofN B) u) := by
  rw [wires_pylon] at hk ⊢
  rw [wires_mass, ← f.gap_box]
  exact gap_mono_left ((f.sp_mono a b (R.ofN (A ⊗ₒ B)) hk).trans
    (f.box_mono a b (R.ofN A) (R.ofN B) h _)) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
