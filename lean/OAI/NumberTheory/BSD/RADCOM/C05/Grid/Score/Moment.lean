module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.TestBox
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HasMom
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom

/-!
# Moment comparison forcing a positive score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

open TestBox MeasureTheory Gauss

/-- Evaluations against (1,0), (0,1), (1,1). -/
def probe (U : Block) : Fin 3 → ℝ :=
  ![U.a, U.b, U.a + U.b + 2 * U.x]

/-- Dot product after swapping axes. -/
def cross : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 1], ![1, 0, 1], ![1, 1, 2]]

/-- Formal moment differences, scaled shifts. -/
structure DeltaLaw (δ : (Duo → ℝ) → ℝ) (B : ℝ) : Prop where
  add (f g : Duo → ℝ) : δ (fun d => f d + g d) = δ f + δ g
  sub (f g : Duo → ℝ) : δ (fun d => f d - g d) = δ f - δ g
  scale (c : ℝ) (f : Duo → ℝ) : δ (fun d => c * f d) = c * δ f
  const (c : ℝ) : δ (fun _ => c) = 0
  first (b : Bool) (i) : δ (fun d => probe (d b) i) = 0
  pure (b : Bool) (i j) : δ (fun d => probe (d b) i * probe (d b) j) = 0
  mixed (i j) : δ (fun d => probe (d false) i * probe (d true) j) = B * (cross i j) ^ 2

namespace DeltaLaw

variable {δ : (Duo → ℝ) → ℝ} {B : ℝ} (h : DeltaLaw δ B)

private def comb (s t u : ℝ) (V : Block) : ℝ :=
  s * probe V 0 + t * probe V 1 + u * probe V 2

private theorem x_comb (V : Block) :
    V.x = comb (-1/2) (-1/2) (1/2) V := by
  simp [comb, probe]
  ring

private theorem lin_comb (V : Block) :
    lin V = comb (7/64) (-17/1024) (1/64) V := by
  simp [lin, comb, probe]
  ring

include h

private theorem lin_zero (b) : δ (fun d => lin (d b)) = 0 := by
  simp only [lin_comb, comb, h.add, h.scale, h.first, mul_zero, add_zero]

private theorem left (b s t u) (g : Duo → ℝ) :
    δ (fun d => comb s t u (d b) * g d) =
      s * δ (fun d => probe (d b) 0 * g d) +
      t * δ (fun d => probe (d b) 1 * g d) +
      u * δ (fun d => probe (d b) 2 * g d) := by
  simp only [comb, add_mul, mul_assoc, h.add, h.scale]

private theorem right (b s t u) (g : Duo → ℝ) :
    δ (fun d => g d * comb s t u (d b)) =
      s * δ (fun d => g d * probe (d b) 0) +
      t * δ (fun d => g d * probe (d b) 1) +
      u * δ (fun d => g d * probe (d b) 2) := by
  simp only [comb, mul_add, show ∀ d r z, g d * (r * z) = r * (g d * z)
    from fun d r z => mul_left_comm .., h.add, h.scale]

private theorem det_zero (b) : δ (fun d => (d b).det) = 0 := by
  change δ (fun d => probe (d b) 0 * probe (d b) 1 - (d b).x ^ 2) = 0
  simp only [x_comb, sq, h.sub, h.left, h.right, h.pure, mul_zero, add_zero, sub_zero]

private theorem lin_mixed : δ (fun d => lin (d false) * lin (d true)) = B / 4096 := by
  simp only [lin_comb, h.left, h.right, h.mixed]
  simp [cross]
  ring

private theorem aff (c : ℝ) {f g : Duo → ℝ} (a : δ f = 0) (b : δ g = 0) :
    δ (fun d => (c + f d) * (c + g d)) = δ (fun d => f d * g d) := by
  have eq : (fun d => (c + f d) * (c + g d)) =
      (fun d => c^2 + c * (f d + g d) + f d * g d) := by funext; ring
  rw [eq, h.add, h.add, h.const, h.scale, h.add, a, b, add_zero, mul_zero, zero_add, zero_add]

theorem quad_delta : δ quad = -(B / 4096) := by
  unfold quad
  simp only [Pi.add_apply, base, Block.add_a, Block.add_b, h.sub, h.add]
  have a : δ (fun d => (center.a + (d false).a) * (center.a + (d true).a)) =
      B * (cross 0 0)^2 :=
    (h.aff center.a (h.first false 0) (h.first true 0)).trans (h.mixed _ _)
  have b : δ (fun d => (center.b + (d false).b) * (center.b + (d true).b)) =
      B * (cross 1 1)^2 :=
    (h.aff center.b (h.first false 1) (h.first true 1)).trans (h.mixed _ _)
  rw [a, b, h.aff _ (h.lin_zero false) (h.lin_zero true), h.lin_mixed,
    h.scale, h.add, h.det_zero, h.det_zero]
  simp [cross]

end DeltaLaw

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def delta (μ : Measure X) (ν : Measure Y) (f : X → Duo) (g : Y → Duo)
    (w : Duo → ℝ) : ℝ :=
  avg ν (fun y => w (g y)) - avg μ (fun x => w (f x))

theorem delta_law {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Duo} {g : Y → Duo} {B : ℝ}
    (first : ∀ b i, delta μ ν f g (fun d => probe (d b) i) = 0)
    (pure : ∀ b i j, delta μ ν f g (fun d => probe (d b) i * probe (d b) j) = 0)
    (mixed : ∀ i j, delta μ ν f g (fun d => probe (d false) i * probe (d true) j) =
      B * (cross i j)^2) :
    DeltaLaw (delta μ ν f g) B where
  add _ _ := by simp only [delta, avg_add]; ring
  sub _ _ := by simp only [delta, avg_sub]; ring
  scale _ _ := by simp only [delta, avg_const_mul]; ring
  const _ := by simp only [delta, avg_const, sub_self]
  first := first
  pure := pure
  mixed := mixed

structure Moment3 (μ : Measure X) (f : X → ℝ) (m : ℝ) : Prop where
  mom : HasMom μ f
  le : avg μ (fun x => |f x|^3) ≤ m

structure Bounded (μ : Measure X) (f : X → Duo) (m : ℝ) : Prop where
  a (b) : Moment3 μ (fun x => (f x b).a) m
  b (b) : Moment3 μ (fun x => (f x b).b) m
  x (b) : Moment3 μ (fun x => (f x b).x) m

variable {μ : Measure X} {ν : Measure Y} {f : X → Duo} {g : Y → Duo} {m : ℝ}

theorem Moment3.abs_cube {u : X → ℝ} (h : Moment3 μ u m) :
    HasMom μ (fun x => |u x|^3) :=
  h.mom.comp (show Pleasant (fun r : ℝ => |r|^3) by fun_prop)

theorem Bounded.fuel_int (h : Bounded μ f m) :
    Integrable (fun x => fuel (f x)) μ := by
  have hb (b) : HasMom μ (fun x => cost3 (f x b)) :=
    (((h.a b).abs_cube.add (h.b b).abs_cube).add (h.x b).abs_cube)
  exact ((hb false).add (hb true)).integrable

theorem Bounded.fuel_le (h : Bounded μ f m) :
    avg μ (fun x => fuel (f x)) ≤ 6 * m := by
  simp only [fuel, cost3, avg_add]
  linarith only [(h.a false).le, (h.a true).le, (h.b false).le,
    (h.b true).le, (h.x false).le, (h.x true).le]

private theorem sub_mom {u v : X → ℝ} (h : HasMom μ u) (j : HasMom μ v) :
    HasMom μ (fun x => u x - v x) :=
  (h.prodMk j).comp (show Pleasant (fun p : ℝ × ℝ => p.1 - p.2) by fun_prop)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Bounded.quad_int (h : Bounded μ f m) :
    Integrable (fun x => quad (f x)) μ := by
  have cst (r : ℝ) : HasMom μ (fun _ => r) := .const r
  have ma b := (cst center.a).add (h.a b).mom
  have mb b := (cst center.b).add (h.b b).mom
  have ml b : HasMom μ (fun x => center.gap + lin (f x b)) :=
    (cst _).add ((sub_mom ((cst _).mul (h.a b).mom) ((cst _).mul (h.b b).mom)).add
      ((cst _).mul (h.x b).mom))
  have md b : HasMom μ (fun x => (f x b).det) := by
    simp only [Block.det, sq]
    exact sub_mom ((h.a b).mom.mul (h.b b).mom) ((h.x b).mom.mul (h.x b).mom)
  simp only [quad, Pi.add_apply, base, Block.add_a, Block.add_b]
  apply HasMom.integrable
  exact sub_mom (((ma _).mul (ma _)).add ((mb _).mul (mb _)))
    (sub_mom ((ml _).mul (ml _)) ((cst _).mul ((md _).add (md _))))

omit [IsProbabilityMeasure μ] in
private theorem avg_le' {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (le : ∀ᵐ x ∂μ, u x ≤ v x) : avg μ u ≤ avg μ v := by
  rw [avg_eq hu, avg_eq hv]
  exact integral_mono_ae hu hv le

def observed (f : X → Duo) (K : X → Duo → ℝ) (x : X) : ℝ :=
  K x (base + f x)

structure Sample (μ : Measure X) (f : X → Duo) (m : ℝ) (K : X → Duo → ℝ) : Prop where
  bounds : Bounded μ f m
  law (x) : KLaw (K x)
  integrable : Integrable (observed f K) μ

variable {K : X → Duo → ℝ} {H : Y → Duo → ℝ}

theorem Sample.lower (h : Sample μ f m K)
    (exactK : ∀ x (u : Duo), u.Small 5 → K x u = u.model) :
    avg μ (fun x => quad (f x)) ≤ avg μ (observed f K) + C * (6 * m) := by
  calc
    _ ≤ avg μ (fun x => observed f K x + C * fuel (f x)) :=
      avg_le' h.bounds.quad_int (h.integrable.add (h.bounds.fuel_int.const_mul C))
        (.of_forall fun x => lane_lower (h.law x) (exactK x) (f x))
    _ ≤ _ := by
      rw [avg_add, avg_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bounds.fuel_le C_pos.le)

theorem Sample.upper (h : Sample μ f m K)
    {p : X → ℝ} (ip : Integrable p μ)
    (small : ∀ᵐ x ∂μ, 0 ≤ p x ∧ ∀ e, K x (test e) - (test e).model ≤ p x) :
    avg μ (observed f K) ≤ avg μ (fun x => quad (f x)) + avg μ p + C * (6 * m) := by
  calc
    _ ≤ avg μ (fun x => quad (f x) + p x + C * fuel (f x)) :=
      avg_le' h.integrable
        ((h.bounds.quad_int.add ip).add (h.bounds.fuel_int.const_mul C))
        (small.mono fun x h' => step_bound (h.law x) h'.1 h'.2 (f x))
    _ ≤ _ := by
      rw [avg_add, avg_add, avg_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bounds.fuel_le C_pos.le)

theorem positive
    {ε price β B : ℝ}
    (he : 0 < ε) (hp : 0 < price)
    (margin : ε + price * β + C * (12 * m) < B / 4096)
    (law : DeltaLaw (delta μ ν f g) B)
    (lane : Sample μ f m K) (step : Sample ν g m H)
    (exactK : ∀ x (u : Duo), u.Small 5 → K x u = u.model)
    (compare : avg μ (observed f K) ≤ avg ν (observed g H))
    {cost : Y → ℝ} (ic : Integrable cost ν) (cheap : avg ν cost ≤ β)
    (nn : ∀ᵐ y ∂ν, 0 ≤ cost y)
    {P : Y → Prop} (ae : ∀ᵐ y ∂ν, P y) :
    ∃ e y, P y ∧ ε ≤ (H y (test e) - (test e).model) - price * cost y := by
  by_contra! bad
  have upper := step.upper ((integrable_const ε).add (ic.const_mul price)) (by
    refine (ae.and nn).mono fun y hy => ?_
    change 0 ≤ ε + price * cost y ∧
      ∀ e, H y (test e) - (test e).model ≤ ε + price * cost y
    exact ⟨add_nonneg he.le (mul_nonneg hp.le hy.2),
      fun e => sub_le_iff_le_add.mp (bad e y hy.1).le⟩)
  simp only [Pi.add_def, avg_add, avg_const_mul, avg_const] at upper
  have shift := law.quad_delta
  unfold delta at shift
  linarith only [shift, lane.lower exactK, compare, upper, margin,
    mul_le_mul_of_nonneg_left cheap hp.le]

theorem choose_scale {β : ℝ} (hβ : 0 < β) (M : ℝ) :
    ∃ (n : ℕ), 0 < (n : ℝ) ∧
      ∃ price > (0 : ℝ), ∃ ε > (0 : ℝ),
      ε + price * β + C * (12 * (((n : ℝ)⁻¹)^3 * M)) <
        (((n : ℝ)⁻¹)^2 * β) / 4096 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((8192 * C * 12 * M) / β))
  have p := (le_max_left ..).trans_lt hn
  have r := (div_lt_iff₀ hβ).mp ((le_max_right ..).trans_lt hn)
  have t := inv_pos.mpr p
  have q : 0 < ((n : ℝ)⁻¹)^2 / 16384 := div_pos (pow_pos t _) (by norm_num)
  refine ⟨n, p, _, q, _, mul_pos q hβ, ?_⟩
  have h := mul_lt_mul_of_pos_left r (pow_pos t 3)
  rw [← mul_assoc _ (n : ℝ) β, pow_succ, mul_assoc _ _ (n : ℝ),
    inv_mul_cancel₀ p.ne', mul_one] at h
  linarith only [h]


end OAI.NumberTheory.BSD.RADCOM.C05.Four
