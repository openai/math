module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Label
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Moving pole order from parameter to weight

The simple inequality behind Mixed propagation estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD
namespace Depth

/-- Below the prescribed slopes, the missed depth also controls
the growth of the negative part. -/
theorem Label.negPart_le (l : Label) (x y : ℝ) :
    y⁻ ≤ Real.exp l.b * (x⁻ + |l.phi x y| * l.K) := by
  rcases le_total 0 y with hy | hy
  · rw [negPart_eq_zero.mpr hy]
    have := l.pos
    have := negPart_nonneg x
    positivity
  · rw [negPart_of_nonpos hy, abs_of_nonpos (l.phi_nonpos ..), Label.phi, neg_neg,
      div_mul_cancel₀ _ l.pos.ne', l.s_of_nonpos hy]
    rw [← div_le_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    linarith [neg_le_negPart x, le_max_left (x - Real.exp (-l.b) * y) 0]

end Depth
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
namespace P3.Vol

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y : ∀ i, C i}

/-- A contribution to the parameter may always be charged to the
weight instead at polynomial loss. -/
theorem Weight.defer {u w : I → ℝ} (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) {F : ∀ i, X i ⟶ Y i}
    (hf : Weight (fun i => |u i| + x i) w F) :
    ∃ P : Growth, Weight u (fun i => w i + P (x i)) F := by
  obtain ⟨P,hP⟩ := weight_iff.mp hf
  let Q := P.comp (2 * Growth.id)
  refine ⟨Q, weight_iff.mpr ⟨Q, fun i h hh => (ocost_mono _ ?_).trans (hP i h hh)⟩⟩
  have := hx i
  have hh' : 0 ≤ h := by linarith
  simp only [abs_of_nonneg (show 0 ≤ |u i| + x i by positivity), add_assoc,
    add_le_add_iff_left, Q, Growth.comp_apply, Growth.mul_apply,
    Growth.two_apply, Growth.id_apply, max_eq_right this,
    max_eq_right (show 0 ≤ |u i| + h by positivity)]
  rcases le_total (x i) (|u i| + h) with h | h
  · exact (P.mono_apply (show |u i| + (x i + _) ≤ 2 * (|u i| + _) by linarith)).trans
      (le_add_of_nonneg_left (P.nonneg _))
  · exact (P.mono_apply (show |u i| + (x i + _) ≤ 2 * x i by linarith)).trans
      (le_add_of_nonneg_right (P.nonneg _))

/-- Weight in all negative-depth gauges. Equivalently one can put a
polynomial debt at negative input instead of including it in the
parameter: see `Debt.exists_allowance`. -/
def Debt (u x y w : I → ℝ) (F : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ P : Growth, Weight (fun i => |u i| + |(x i)⁻|) (fun i => w i - P (y i)⁻) F

variable {u x y w : I → ℝ} {F : ∀ i, X i ⟶ Y i}

theorem Debt.exists_allowance (h : Debt u x y w F) (P : Growth) :
    ∃ Q : Growth, Weight u (fun i => w i - P (y i)⁻ + Q (x i)⁻) F :=
  Weight.defer _ (fun i => negPart_nonneg (x i)) (by
    simpa only [abs_of_nonneg (negPart_nonneg _)] using h P)

theorem Debt.weight (h : Debt u x y w F) :
    Weight (fun i => |u i| + |(x i)⁻|) w F := by
  simpa using h 0

theorem Debt.of_weight (hy : Poly (fun i => |u i| + |(x i)⁻|) (fun i => (y i)⁻))
    (hw : Weight (fun i => |u i| + |(x i)⁻|) w F) :
    Debt u x y w F := fun P => hw.of_le_add (hy.growth P) fun _ => (sub_add_cancel ..).symm.le

theorem Debt.reindex (hf : Debt u x y w F) {κ : Type*} (r : κ → I) :
    Debt (fun i => u (r i)) (fun i => x (r i)) (fun i => y (r i))
      (fun i => w (r i)) (fun i => F (r i)) := fun P => (hf P).reindex _

theorem Debt.of_allowance
    (h : ∀ P : Growth, ∃ Q : Growth, Weight u (fun i => w i - P (y i)⁻ + Q (x i)⁻) F) :
    Debt u x y w F := by
  intro P
  obtain ⟨Q,hQ⟩ := h P
  exact (hQ.mono (by growth_bound)).of_le_add (p := fun i => Q (x i)⁻)
    (by growth_bound) (fun _ => le_rfl)

section Rescale
variable (𝕜 : Type*) [RCLike 𝕜] [∀ i, Linear 𝕜 (C i)] [∀ i, CostLinear 𝕜 (C i)]

/-- Moving a scalar gauge to the weight. -/
theorem weight_exp_iff (s : I → ℝ) :
    Weight u w (fun i => (Real.exp (s i) : 𝕜) • F i) ↔
    Weight u (fun i => w i - s i) F := by
  constructor
  · intro hw
    have := hw.smul (b := fun i => -s i) (a := fun i => (Real.exp (-s i) : 𝕜)) (by intro; simp)
    simpa only [smul_smul, ← RCLike.ofReal_mul, ← Real.exp_add, sub_eq_add_neg,
      neg_add_cancel, add_neg_cancel, Real.exp_zero,
      RCLike.ofReal_one, one_smul, add_comm] using this
  · intro hw
    simpa using hw.smul (b := s) (a := fun i => (Real.exp (s i) : 𝕜)) (by intro; simp)

/-- Conjugation criterion. -/
theorem debt_iff :
    Debt u x y w F ↔
      ∀ P : Growth, ∃ Q : Growth, Weight u w (fun i =>
        (Real.exp (-Q (x i)⁻ - -P (y i)⁻) : 𝕜) • F i) := by
  simp_rw [weight_exp_iff, show ∀ a b c : ℝ, a - (-b - -c) = a - c + b by intros; ring]
  exact ⟨Debt.exists_allowance, Debt.of_allowance⟩

end Rescale

end P3.Vol
namespace Depth

variable {I : Type*} {u x y : I → ℝ} {l : I → Label}

theorem Label.poly_negPart (hx : Poly u (fun i => (x i)⁻))
    (hb : Poly u (fun i => Real.exp (l i).b))
    (hK : Poly u (fun i => (l i).K))
    (hp : Poly u (fun i => (l i).phi (x i) (y i))) :
    Poly u (fun i => (y i)⁻) := by
  refine (hb.mul (hx.add (hp.abs.mul hK))).of_le' ?_
  intro i
  simpa only [abs_of_nonneg (negPart_nonneg _)] using (l i).negPart_le (x i) (y i)

end Depth
end BSD

namespace BSD.P3.Vol
open Filter Topology
open scoped ENNReal

variable {D : Type*} [Category* D] [Preadditive D] [CostCat D]

/-- For a family with a fixed-parameter weight bound, convergence to
zero follows already if the "rank" bound controlling the cost of
shrinking tends to zero. Applied to partial sums of depth matrix products
with entries fixed. -/
theorem Weight.tendsto_zero_of_shrink {X Y : D} {I : Type*}
    {f : I → (X ⟶ Y)} {l : Filter I} {r : I → ℝ≥0∞}
    (hf : Weight (fun _ => 0) (fun _ => 0) f)
    (hr : ∀ i t δ, 0 ≤ δ →
      ocost (f i) t ≤ ocost (f i) (t+δ) + r i * ENNReal.ofReal (1+δ))
    (h : Tendsto r l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_ocost]
  intro t
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have hp : 0 < ε/2 := ENNReal.half_pos hε.ne'
  have hExp : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨s, hs, hs'⟩ :=
    ((eventually_ge_atTop 1).and (ENNReal.tendsto_nhds_zero.mp hExp _ hp)).exists
  obtain ⟨P, hP⟩ := weight_iff.mp hf
  let δ := P s + |t|
  have hd : Tendsto (fun i => r i * ENNReal.ofReal (1+δ)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h
      (Or.inr (ENNReal.ofReal_ne_top (r := 1+δ)))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hd _ hp] with i hi
  specialize hP i s hs
  simp only [abs_zero, zero_add] at hP
  refine (hr i t δ (by positivity)).trans ?_
  rw [← ENNReal.add_halves ε]
  exact add_le_add ((ocost_mono _ (show P s ≤ t+δ by dsimp [δ]; linarith [neg_le_abs t])).trans
    (hP.trans hs')) hi

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
