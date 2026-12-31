module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Marked
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh.Caliper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.BronzeHull

/-! Taking estimates down a marked panel sequence. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

namespace Auric.Inertial

open Filter Topology

variable {x : Auric K S A U} {X : x.Inertial} {w : Width} {μ : Mesh} {t : ℚ}
  {u : ℕ → (X.davit w).Act}

theorem Marked.closing (mark : X.Marked μ t u) (thin : μ.Thin)
    (P : (X.davit w).Act → ℝ → Prop)
    (test : ∀ a, x.Post t a → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ d : Width in comap Subtype.val (𝓝 0),
      d ≤ w → ∀ v, ((X.davit w).enter.obj v ≅ x.widen w d a) → P v (ε * d.val)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in μ.along, P (u j) (ε * (μ.d j).val) := by
  obtain ⟨a, post, c, hc, ev⟩ := mark
  intro ε pos
  obtain ⟨s, hs, h⟩ := test a post (ε / c) (div_pos pos hc)
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [ev, thin _ (div_pos hr hc)] with j im thin
  obtain ⟨d, le, eq, ⟨i⟩⟩ := im
  have sd : d.val ∈ s := ball (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos d.property, eq]
    exact (lt_div_iff₀' hc).mp thin)
  have scale : ε * (μ.d j).val = ε / c * d.val := by
    rw [eq, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  rw [scale]
  exact @h d sd le _ i

theorem Marked.quiet (mark : X.Marked μ t u) (thin : μ.Thin)
    (quiet : x.Fleeting X.fee) (rates : x.Rates X.fee) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in μ.along,
      |(X.davit w).y (u j)| ≤ ε * (μ.d j).val := by
  refine mark.closing thin (fun v z => |(X.davit w).y v| ≤ z) ?_
  intro a _ ε pos
  filter_upwards [(quiet a).abs.eventually
    (ge_mem_nhds (by simpa using mul_pos pos w.property : |(0:ℝ)| < ε * w.val))] with d h
  intro le v i
  change |X.fee w _| ≤ _
  rw [(rates.charge w).iso i, widen, rates.widens le, abs_mul, abs_of_pos (div_pos d.property w.property)]
  refine le_trans (mul_le_mul_of_nonneg_left h (div_pos d.property w.property).le) ?_
  apply le_of_eq
  field_simp [w.property.ne']
