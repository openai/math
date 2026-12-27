module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Sun
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Amplification on positive times

Mass doesn't decrease under integer dilation on +. Doubling also
compares − to +. We work in log coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal

variable {μ ν : Measure ℝ}

lemma le_of_balls [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ x, ∀ᶠ r in 𝓝[>] (0:ℝ), μ (Metric.closedBall x r) ≤ ν (Metric.closedBall x r)) :
    μ ≤ ν := by
  have cmp : μ.rnDeriv μ ≤ᵐ[μ] ν.rnDeriv μ := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ μ,
      Besicovitch.ae_tendsto_rnDeriv ν μ] with x h₁ h₂
    exact le_of_tendsto_of_tendsto h₁ h₂ ((h x).mono fun _ hr => ENNReal.div_le_div_right hr _)
  exact le_trans (withDensity_one.ge.trans (withDensity_mono ((Measure.rnDeriv_self μ).symm.le.trans cmp)))
    (ν.withDensity_rnDeriv_le μ)

@[expose] public def zoom (μ : Measure ℝ) (a : ℝ) : Measure ℝ :=
  μ.comap fun x => Real.exp (a+x)

public lemma zoom_apply (μ : Measure ℝ) (a s) :
    zoom μ a s = μ ((fun x => Real.exp (a+x)) '' s) :=
  MeasurableEmbedding.comap_apply ((by fun_prop : Continuous _).measurableEmbedding
    (fun _ _ h => add_left_cancel (Real.exp_injective h))) μ s

public lemma translate_Icc (a l u : ℝ) :
    (a + ·) '' Icc l u = Icc (a+l) (a+u) := by
  rw [image_add_left]
  ext x
  simp only [mem_preimage,mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

public lemma zoom_Icc (μ : Measure ℝ) (a l u) :
    zoom μ a (Icc l u) = μ (Icc (Real.exp (a+l)) (Real.exp (a+u))) := by
  rw [zoom_apply, ← Real.image_exp_Icc, ← translate_Icc, image_image]

lemma zero_not {x : ℝ} (hx : 0 < x) {y} : 0 ∉ Icc x y := fun h => hx.not_ge h.1

public lemma Local.zoom_lf (h : Local μ) (a) : IsLocallyFiniteMeasure (zoom μ a) := by
  refine ⟨fun x => ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [zoom_Icc]
  exact h.finite isCompact_Icc (zero_not (Real.exp_pos _))

lemma zoom_step (h : Local μ) (k : Local ν) {n : ℝ} (hn : 0 < n)
    (cmp : ∀ x y, 0 < x → x ≤ y → y < 2*x → μ (Icc x y) ≤ ν (Icc (n*x) (n*y)))
    (a) : zoom μ a ≤ zoom ν (a + Real.log n) := by
  have := h.zoom_lf a
  have := k.zoom_lf (a + Real.log n)
  apply le_of_balls
  intro x
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), Real.exp (a+(x+r)) < 2 * Real.exp (a+(x-r)) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by
      simp; linarith [Real.exp_pos (a+x)]))
  have shift y : Real.exp (a + Real.log n + y) = n * Real.exp (a+y) := by
    rw [add_comm a,add_assoc, Real.exp_add, Real.exp_log hn]
  filter_upwards [ht,self_mem_nhdsWithin] with r hr (pos : 0 < r)
  rw [Real.closedBall_eq_Icc, zoom_Icc, zoom_Icc, shift, shift]
  exact cmp _ _ (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) hr

variable {M : Bool → Measure ℝ}

lemma Compose.step (h : Compose M)
    (i : Bool) {x y z t : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hzt : z ≤ t)
    (hy : y < x+z)
    (hle : M i (Icc x y) ≤ M i (Icc z t)) :
    M i (Icc x y) ≤ M false (Icc (x+z) (y+t)) := by
  have ht := h i i _ _ _ _ hxy hzt (zero_not hx)
    (zero_not (by linarith)) (zero_not (by linarith))
    (disjoint_left.mpr fun _ a b => hy.not_ge (b.1.trans a.2))
  rw [Bool.xor_self] at ht
  refine le_trans (le_min le_rfl (hle.trans (le_mul_of_one_le_left' ?_))) ht
  simpa using hx.le

public lemma Compose.amplify (h : Compose M) (l : Local (M false)) (a) (n : ℕ) (hn : 1 ≤ n) :
    zoom (M false) a ≤ zoom (M false) (a + Real.log n) := by
  refine zoom_step l l (by positivity) ?_ a
  intro x y hx hxy hy
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.cast_succ, add_comm _ 1]
    simp only [add_mul, one_mul]
    refine h.step false hx hxy (by gcongr) ?_ ih
    have : x ≤ (n : ℝ) * x := le_mul_of_one_le_left hx.le (by exact_mod_cast hn)
    linarith

/-- Doubling on −. -/
public lemma Compose.double_minus (h : Compose M) (l : ∀ i, Local (M i))
    {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    M true s ≤ M false ((2*·) '' s) := by
  have amp := zoom_step (l true) (l false) zero_lt_two (by
    intro x y hx hxy hy
    simpa [two_mul] using h.step true hx hxy hxy (by linarith) le_rfl) 0
  have t := amp (Real.log '' s)
  rw [zoom_apply, zoom_apply, image_image, image_image, zero_add] at t
  have left : (fun x => Real.exp (0 + Real.log x)) '' s = s :=
    (image_congr (g := id) fun _ hx => by rw [zero_add, Real.exp_log (hs hx)]; rfl).trans (image_id _)
  rwa [left, image_congr (g := (2*·)) (fun _ hx => by
    rw [Real.exp_add,Real.exp_log (hs hx), Real.exp_log zero_lt_two])] at t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
