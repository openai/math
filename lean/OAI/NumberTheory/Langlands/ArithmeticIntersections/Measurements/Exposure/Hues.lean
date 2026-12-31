module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Uniform
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Using bands to buy patch tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator OC
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {s : Scale} {f : Frame s}
local notation "D" => FixedScene f p N

open Page _root_.MeasureTheory Filter
open scoped Topology

def Tinted (c : Cell Plane) :=
  ∃ σ, (σ = 1 ∨ σ = -1) ∧ BandCell σ c

section
variable (d : Patch)
variable (l : ℝ) (hl : 0 < l) (σ : ℝ)

/-- Keep one band. -/
def tint (hl : 0 < l) (σ : ℝ) : Patch :=
  ⟨d.chart.sub (d := d.cell ⊓ Cell.halfCell ⟨0,-σ⟩ (-l)
    (neg_ne_zero.mpr hl.ne')) inf_le_left, d.b,d.nn⟩

lemma mem_tint (q) :
    q ∈ (tint d l hl σ).cell ↔ q ∈ d.cell ∧ l < σ * q.im := by
  change (_ ∧ q ∈ Cell.halfCell ⟨0,-σ⟩ (-l) _) ↔ _
  simp [mul_comm]

lemma tinted_tint (hs : σ = 1 ∨ σ = -1) :
    Tinted (tint d l hl σ).cell := by
  obtain ⟨u,hu⟩ := (tint d l hl σ).chart.compact
  obtain ⟨v,hv⟩ := exists_gt (max l u)
  refine ⟨σ,hs,l,v,hl, (le_max_left ..).trans_lt hv,
    fun q h => ⟨((mem_tint ..).mp h).2, ?_⟩⟩
  have h' : σ * q.im ≤ |q.im| := by
    rcases hs with h|h
    · simpa [h] using le_abs_self q.im
    · simpa [h] using neg_le_abs q.im
  exact ((h'.trans (hu q h)).trans (le_max_right ..)).trans_lt hv

lemma depth_tint (q) : (tint d l hl σ).depth q ≤ d.depth q := by
  by_cases h : q ∈ (tint d l hl σ).cell
  · rw [Patch.on _ h, d.on (((mem_tint ..).mp h).1)]
    exact le_rfl
  rw [Patch.off _ h]; exact d.nonneg q

def leftover :=
  ({q : Plane | q ∈ d.cell ∧ |q.im| ≤ l}).indicator (fun _ => ENNReal.ofReal d.b)

lemma remnant (q : Plane) (r : ℝ≥0∞)
    (hr : ∀ σ, σ = 1 ∨ σ = -1 → ENNReal.ofReal ((tint d l hl σ).depth q) ≤ r) :
    ENNReal.ofReal (d.depth q) - r ≤ leftover d l q := by
  by_cases h : q ∈ d.cell
  · rw [d.on h]
    by_cases hq : |q.im| ≤ l
    · simp [leftover,h,hq]
    apply (tsub_eq_zero_of_le ?_).trans_le zero_le
    obtain ⟨σ,hs,hl'⟩ : ∃ σ, (σ = 1 ∨ σ = -1) ∧ l < σ * q.im := by
      rcases lt_abs.mp (not_le.mp hq) with g|g
      · exact ⟨1,.inl rfl,by simpa⟩
      · exact ⟨-1,.inr rfl,by simpa⟩
    specialize hr σ hs
    rwa [Patch.on _ ((mem_tint d l hl σ q).mpr ⟨h,hl'⟩)] at hr
  simp [d.off h]

lemma small (m ε : ℝ) (he : 0 < ε) :
    ∃ l > 0, (∫⁻ q, ENNReal.ofReal m * leftover d l q ∂Λ Plane) ≤ ENNReal.ofReal ε := by
  obtain ⟨u,-,hu,e⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h : Tendsto (fun n => ∫⁻ q, leftover d (u n) q ∂Λ Plane) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ:=Λ Plane)]
    have hd := d.cell.isOpen.measurableSet
    refine tendsto_lintegral_of_dominated_convergence
      ((d.cell : Set Plane).indicator (fun _ => ENNReal.ofReal d.b))
      (fun _ => measurable_const.indicator (hd.inter (measurableSet_le (show Measurable (fun q : Plane => |q.im|) by fun_prop) measurable_const)))
      (fun _ => .of_forall (Set.indicator_le_indicator_of_subset (fun _ g => g.1) (fun _ => zero_le)))
      ?_ ?_
    · rw [lintegral_indicator hd,setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top d.chart.mass_lt.ne
    filter_upwards [strip_ae 0] with q hq
    apply tendsto_const_nhds.congr'
    filter_upwards [e.eventually (gt_mem_nhds (abs_pos.mpr hq))] with n hn
    simp [leftover,hn.not_ge]
  have g := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal m) h (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at g
  obtain ⟨n,hn⟩ := (g.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  exact ⟨u n,hu n,hn⟩
end

variable [Process] [Literal.Helpers] [VerticalSystem] [TestAPI] [Nontrivial N]

theorem common_tints {a : Apt N} {t : ℝ} {r : Reading p L} (hr : r.Valid)
    (hue : ∀ d : Patch, Tinted d.cell →
      Common (fun c : D => c.toLocalScene.test a t r d.depth))
    (d : Patch) : Common (fun c : D => c.toLocalScene.test a t r d.depth) := by
  refine Common.approx fun ε he => ?_
  obtain ⟨l,hl,hm⟩ := small d r.weight ε he
  let x σ := fun c : D => c.toLocalScene.test a t r (tint d l hl σ).depth
  let y := x 1 ⊔ x (-1)
  have hue' (σ) (h : σ = 1 ∨ σ = -1) : Common (x σ) := hue _ (tinted_tint _ _ _ _ h)
  have le (σ c) : x σ c ≤ c.toLocalScene.test a t r d.depth :=
    c.toLocalScene.test_mono a t hr (tint d l hl σ).isDepth
      (.of_forall fun _ => (depth_tint ..).trans (le_posPart _))
  refine ⟨y,(hue' 1 (.inl rfl)).sup (hue' (-1) (.inr rfl)),fun c => sup_le (le ..) (le ..),fun c => ?_⟩
  obtain _|_ := isEmpty_or_nonempty L
  · rw [Subsingleton.elim (y c) (c.toLocalScene.test ..),State.gap_self]
    exact zero_le
  have hx : c.toLocalScene.Held (y c) (0,t) id :=
    c.toLocalScene.held_iff.mpr (le_sup_of_le_left (c.toLocalScene.record_le_test ..))
  rw [← (c.toLocalScene.test ..).pull_id]
  refine ((c.toLocalScene.test_cost hx hr d.isDepth).trans (lintegral_mono_ae ?_)).trans hm
  filter_upwards [Λ_ae_ne_zero] with q hq
  refine mul_le_mul' le_rfl (remnant d l hl q _ fun σ h => ?_)
  have k : x σ c ≤ y c := by
    rcases h with rfl|rfl
    · exact le_sup_left
    · exact le_sup_right
  exact ((c.toLocalScene.test_le_iff_id hr (tint d l hl σ).isDepth).mp k).2 q hq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
