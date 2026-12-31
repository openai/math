module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.Wave.AirCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# Clipped profiles for layouts

Each satisfies finite Λ budget, to use W's solo test.
Also, with the heat records present, it doesn't matter how
we clip off the tent band (as permitted in the layout).
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air

open Measurements MeasureTheory
open scoped ENNReal

variable {r : Range}

lemma audible {f : ℝ → ℝ} (hf : Continuous f) (hb : ∃ b, ∀ x, f x ≤ b)
    (hl : ∃ a > 0, ∀ x < a, f x = 0) :
    IsDepth (fun q => f q.re) ∧
      (∫⁻ q : Plane, ENNReal.ofReal (f q.re) ∂Λ Plane) < ∞ := by
  classical
  obtain ⟨a,ha,hl⟩ := hl
  let S := {q : Plane | a ≤ q.re}
  have hs : IsClosed S := isClosed_le continuous_const Complex.continuous_re
  have hS : Λ Plane S < ∞ := Λ_lt_top (by
    rw [hs.closure_eq]
    simpa only [S,Set.mem_ofPred_eq,Complex.zero_re,not_le] using ha)
  obtain ⟨b,hb⟩ := hb
  refine ⟨.of_continuous (hf.comp Complex.continuous_re), lt_of_le_of_lt (lintegral_mono
    (g := S.indicator (fun _ => ENNReal.ofReal b)) ?_) ?_⟩
  · intro q
    change ENNReal.ofReal (f q.re) ≤ _
    by_cases h : q ∈ S
    · rw [Set.indicator_of_mem h]
      exact ENNReal.ofReal_le_ofReal (hb q.re)
    · rw [hl q.re (lt_of_not_ge h), ENNReal.ofReal_zero]; exact zero_le
  rw [lintegral_indicator hs.measurableSet, setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS

lemma Wave.audible (w : Wave r) :
    IsDepth (fun q => w.cut q.re) ∧
      (∫⁻ q : Plane, ENNReal.ofReal (w.cut q.re) ∂Λ Plane) < ∞ :=
  Air.audible w.cut_lip.choose_spec.continuous w.cut_upper
    ⟨_, half_pos r.pos, fun _ hx => w.cut_low hx.le⟩

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N]
variable [VerticalSystem] [TestAPI]
variable {D : Type} [Finite D]

lemma Wave.replace (w : Wave r) {f : ℝ → ℝ} (hf : IsDepth (fun q => f q.re))
    (le : ∀ x, f x ≤ w.full x) (eq : ∀ x ∈ Set.Ioo r.lo r.hi, f x = w.full x)
    (c : LocalScene p N) (a : Apt N)
    {y : Measurements.Reading p D} (ok : y.Valid) (t)
    {I : Type} [Finite I] (u : I → D) :
    let h := (putHeat c a D t r.base).pull u
    h ⊔ c.test a t (y.pull u) (fun q => f q.re) =
      h ⊔ c.test a t (y.pull u) (fun q => w.cut q.re) := by
  intro h
  rw [c.test_pull _ _ _ ok hf, c.test_pull _ _ _ ok w.cut_depth, sup_left_comm h,
    sup_left_comm h]
  unfold h
  rw [← State.pull_sup, ← State.pull_sup, w.cut_test c a ok]
  suffices hp : putHeat c a D t r.base ⊔ c.test a t y (fun q => f q.re) =
      putHeat c a D t r.base ⊔ c.test a t y (fun q => w.full q.re) by
    rw [hp]
  have e := putRead_zero c a ok (rise 0) r.lo r.hi t r.base
  rw [putRead] at e
  calc
    _ = _ := congrArg (· ⊔ _) e.symm
    _ = _ := by
      rw [sup_assoc, ← c.test_max _ _ ok (isDepth_peak _ _ _ _ _) hf]
      congr 2
      funext q
      simp only [peak,zero_mul,add_zero]
      refine le_antisymm (sup_le (le_add_of_nonneg_right (w.nonneg _)) (le _)) ?_
      by_cases hq : q.re ∈ Set.Ioo r.lo r.hi
      · rw [eq _ hq]; exact le_sup_right
      · rw [Wave.full,w.vanish _ hq,add_zero]; exact le_sup_left

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air
