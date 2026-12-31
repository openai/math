module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-!
# Test prism algebra

Also exponent ranges (`PrismWindow`), the chart in test parameters,
and computation of the probe detection delay from `probeLag`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Ray

/-- Ranges of the prism weights. Holds usually as part of the
results in `ProbeAPI`. -/
class PrismWindow [Epoch] : Prop where
  alpha (i) : prismAlpha i ∈ Set.Icc (0.9 * α) (1.1 * α)
  x (i) : prismX i ∈ Set.Icc (10 * l) j
  p (i) : prismP i ∈ Set.Icc (10 * l) j

variable [Epoch]

@[simp] theorem prismX_zero : prismX 0 = j := rfl
@[simp] theorem prismX_succ (i) : prismX i.succ = j * prismAlpha i :=
  X.cons_succ _ _ _

@[simp] theorem prismR_zero : prismR 0 = l := rfl
@[simp] theorem prismR_succ (i) : prismR i.succ = prismX i :=
  X.cons_succ _ _ _

theorem PrismWindow.r [PrismWindow] (i) : prismR i ∈ Set.Icc l j := by
  have h : l ≤ 10 * l := le_mul_of_one_le_left (Epoch.tiny_pos _).le (by norm_num)
  induction i using Fin.cases with
  | zero => exact ⟨le_rfl, h.trans (x 0).1⟩
  | succ i =>
    rw [prismR_succ]
    exact ⟨h.trans (x i).1, (x i).2⟩

namespace Prism
variable {x y : ℋ (X 4)}

theorem time (h : Prism x) : K.Bd (-l) (x 0) := h 0

theorem pos (h : Prism x) : PrismPos (X.tail x) := fun i => by
  rw [← prismR_succ]; exact h i.succ

theorem mk (h : K.Bd (-l) (x 0)) (g : PrismPos (X.tail x)) : Prism x := by
  intro i
  induction i using Fin.cases with
  | zero => exact h
  | succ i => rw [prismR_succ]; exact g i

theorem cons {t : ℋ ℝ} {v : ℋ (X 3)} (h : K.Bd (-l) t) (g : PrismPos v) :
    Prism (X.cons t v) := mk h (by simpa only [X.tail_cons] using g)

theorem zero : Prism 0 := fun _ => .zero

theorem add (h : Prism x) (g : Prism y) : Prism (x + y) := fun i => (h i).add (g i)
theorem neg (h : Prism x) : Prism (-x) := fun i => (h i).neg
theorem sub (h : Prism x) (g : Prism y) : Prism (x - y) := fun i => (h i).sub (g i)

theorem smul (h : Prism x) {s : ℋ ℝ} (hs : K.Bd 0 s) : Prism (s • x) := fun i =>
  (hs.mul (h i)).mono (zero_add _).le

theorem congr (h : Prism x) (g : Ev (x = y)) : Prism y := fun i =>
  (h i).congr (by evt [g]; rw [g])

theorem bd [PrismWindow] (h : Prism x) : K.Bd (-l) x := /-impl-/ .pi fun i =>
  (h i).mono (neg_le_neg (PrismWindow.r i).1)

theorem of_bd [PrismWindow] (h : K.Bd (-j) x) : Prism x := /-impl-/ fun i =>
  (h.coord i).mono (neg_le_neg (PrismWindow.r i).2)

end Prism

theorem PrismPos.bd [PrismWindow] {x : ℋ (X 3)} (h : PrismPos x) :
    K.Bd (-(10 * l)) x := /-impl-/ .pi fun i => (h i).mono (neg_le_neg (PrismWindow.x i).1)

theorem TestDir.bd [PrismWindow] {ξ : ℋ (X 3)} (h : TestDir ξ) :
    K.Bd 0 ξ := /-impl-/ by
  apply Scale.Bd.pi
  intro i
  induction i using Fin.cases with
  | zero => exact h.mag.1
  | succ i =>
    refine (h.angle i).mono (neg_nonpos.mpr (le_trans ?_ (PrismWindow.p i).1))
    exact mul_nonneg (by norm_num) (Epoch.tiny_pos _).le

theorem TestDir.smul {ξ : ℋ (X 3)} (h : TestDir ξ) {s : ℋ ℝ}
    (hs : K.Mag 0 s) (hp : Ev (0 < s)) : TestDir (s • ξ) where
  neg := by evt [hp, h.neg] with a b; exact mul_neg_of_pos_of_neg a b
  mag := by rw [← zero_add (0 : ℝ)]; exact hs.mul h.mag
  angle i := (hs.1.mul (h.angle i)).mono (zero_add _).le

namespace TestBox

variable {z w : ℋ (Phase 3)}

theorem event (h : TestBox z) {t : ℋ ℝ} (ht : K.Bd (-l) t) :
    Prism (Ray.event t z) := Prism.cons ht h.pos

theorem dil (h : TestBox z) {s : ℋ ℝ}
    (hs : K.Mag 0 s) (hp : Ev (0 < s)) : TestBox (Ray.dil s z) :=
  ⟨h.pos, h.dir.smul hs hp⟩

theorem congr (h : TestBox z) (g : Ev (z = w)) : TestBox w where
  pos i := (h.pos i).congr (by evt [g]; rw [g])
  dir := {
    neg := by evt [g, h.dir.neg] with g h'; rw [← g]; exact h'
    mag := h.dir.mag.congr (by evt [g]; rw [g])
    angle := fun i => (h.dir.angle i).congr (by evt [g]; rw [g])
  }

end TestBox

/-! ## Test parameters -/

section
variable [Cur]

@[simp] theorem test_zero (a) : (test a).2 0 = -1 := rfl
theorem test_pos (a) (i) :
    (test a).1 i = K.val ^ (-prismX i) * a (i.castAdd 2) := rfl
theorem test_angle (a) (i) :
    (test a).2 i.succ = K.val ^ (-prismP i) * a (i.natAdd 3) := by
  simp only [test, X.cons_succ]

@[simp] theorem testInv_pos (z) (i) :
    testInv z (i.castAdd 2) = K.val ^ prismX i * z.1 i := Fin.append_left _ _ _
@[simp] theorem testInv_angle (z) (i) :
    testInv z (i.natAdd 3) = K.val ^ prismP i * z.2 i.succ / (-z.2 0) :=
  Fin.append_right _ _ _

omit [Epoch] in
private theorem undo {r s : ℝ} (h : r + s = 0) (x : ℝ) :
    K.val ^ r * (K.val ^ s * x) = x := by
  rw [← mul_assoc, ← Real.rpow_add K.pos, h, Real.rpow_zero, one_mul]

@[simp] theorem testInv_test (a) : testInv (test a) = a := by
  funext i
  induction i using Fin.addCases (m := 3) (n := 2) with
  | left i => rw [testInv_pos, test_pos, undo (add_neg_cancel _)]
  | right i => rw [testInv_angle, test_angle, test_zero, neg_neg, div_one, undo (add_neg_cancel _)]

theorem test_testInv (z) (hz : z.2 0 ≠ 0) :
    dil (-z.2 0) (test (testInv z)) = z := by
  apply Prod.ext
  · funext i
    change (test (testInv z)).1 i = _
    rw [test_pos, testInv_pos, undo (neg_add_cancel _)]
  · funext i
    change (-z.2 0) * (test (testInv z)).2 i = _
    induction i using Fin.cases with
    | zero => rw [test_zero, neg_mul_neg, mul_one]
    | succ i =>
      rw [test_angle, testInv_angle, ← mul_div_assoc, mul_div_cancel₀ _ (neg_ne_zero.mpr hz),
        undo (neg_add_cancel _)]

end

theorem test_box {a : ℋ (X 5)} (ha : K.Bd 0 a) : TestBox (test a) := /-impl-/
  {
    pos i := ((K.pow_mag _).1.mul (ha.coord _)).mono (add_zero _).le
    dir := {
      neg := Ev.all (neg_lt_zero.mpr one_pos)
      mag := K.const_mag (neg_ne_zero.mpr one_ne_zero)
      angle := fun i => by
        simp only [test_angle]
        exact ((K.pow_mag _).1.mul (ha.coord _)).mono (add_zero _).le
    }
  }

theorem TestBox.bd_testInv {z : ℋ (Phase 3)} (h : TestBox z) : K.Bd 0 (testInv z) := /-impl-/ by
  apply Scale.Bd.pi
  intro i
  induction i using Fin.addCases (m := 3) (n := 2) with
  | left i =>
    simp only [testInv_pos]
    exact ((K.pow_mag _).1.mul (h.pos _)).mono (add_neg_cancel _).le
  | right i =>
    simp only [testInv_angle]
    refine (((K.pow_mag _).1.mul (h.dir.angle i)).div h.dir.mag.2.neg).mono ?_
    rw [sub_zero, add_neg_cancel]

/-! ## Lag -/

open Filter

theorem probeLag_bound [Cur] :
    mark probeLag ∈ Set.Ioc (j / κ * Real.log K.val - Δ) (j / κ * Real.log K.val) := by
  rw [div_mul_eq_mul_div, mark, probeLag, ← div_div]
  constructor
  · rw [sub_lt_iff_lt_add, ← add_one_mul, ← div_lt_iff₀ Δ_pos]
    exact Int.lt_floor_add_one _
  · rw [← le_div_iff₀ Δ_pos]
    exact Int.floor_le _

theorem probeLag_delay : Cv (delay probeLag) (j / κ) := /-impl-/ by
  have hb : Cv (j / κ - Δ / Real.log K.val) (j / κ) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := Δ)).div_atTop K.log_tendsto).const_sub (j / κ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds (Ev.all ?_) (Ev.all ?_)
  · intro _
    rw [delay, le_div_iff₀ (Real.log_pos K.one_lt), sub_mul,
      div_mul_cancel₀ _ (Real.log_pos K.one_lt).ne']
    exact probeLag_bound.1.le
  · intro _
    exact (div_le_iff₀ (Real.log_pos K.one_lt)).mpr probeLag_bound.2

theorem probeLag_large (c : ℝ) : Ev (c < mark probeLag) := /-impl-/ by
  have hj : 0 < j / κ := div_pos (Epoch.tiny_pos _) κ_pos
  evt [tendsto_atTop.mp K.log_tendsto ((c + Δ) / (j / κ))] with h
  exact lt_of_le_of_lt (le_sub_iff_add_le.mpr ((div_le_iff₀' hj).mp h)) probeLag_bound.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
