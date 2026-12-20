module

public import OAI.NumberTheory.HeckeWeil.Window.Profile

/-!
# Angular `Bdd` and `IsTap` API; in particular true taps have joins
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win

open Set MeasureTheory

theorem measurableSet_cell : MeasurableSet cell := measurableSet_Icc

theorem ae_cell : ∀ᵐ θ ∂ang, θ ∈ cell := ae_restrict_mem measurableSet_cell

theorem ae_ang {p : ℝ → Prop} (h : ∀ θ ∈ cell, p θ) : ∀ᵐ θ ∂ang, p θ :=
  ae_cell.mono h

@[simp] theorem ang_cell : ang cell = 1 := by simp [ang, cell]

@[simp] theorem angReal_cell : ang.real cell = 1 := by simp [Measure.real]

variable {f g : ℝ → ℝ}

namespace Bdd

theorem const (t : ℝ) : Bdd (fun _ => t) :=
  ⟨measurable_const, |t|, fun _ _ => le_rfl⟩

theorem zero : Bdd 0 := const 0

theorem of_continuousOn (hm : Measurable f) (hc : ContinuousOn f cell) : Bdd f := by
  refine ⟨hm, ?_⟩
  simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hc

theorem bound_nonneg (hf : Bdd f) : ∃ C, 0 ≤ C ∧ ∀ θ ∈ cell, |f θ| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨C, (abs_nonneg _).trans (hC 0 (by simp [cell])), hC⟩

theorem indicator (hf : Bdd f) {S} (hS : MeasurableSet S) : Bdd (S.indicator f) := by
  obtain ⟨C, h0, hC⟩ := hf.bound_nonneg
  refine ⟨hf.measurable.indicator hS, C, fun x hx => ?_⟩
  by_cases h : x ∈ S <;> simp [h, h0, hC x hx]

theorem comp₂ (hf : Bdd f) (hg : Bdd g) (v : ℝ × ℝ → ℝ) (hv : Continuous v) :
    Bdd (fun x => v (f x, g x)) := by
  obtain ⟨B, hB⟩ := hf.bdd
  obtain ⟨C, hC⟩ := hg.bdd
  have hk : IsCompact (Icc (-B) B ×ˢ Icc (-C) C) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨hv.measurable.comp (hf.measurable.prodMk hg.measurable), D, fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hD _ ⟨abs_le.mp (hB x hx), abs_le.mp (hC x hx)⟩

theorem add (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) :=
  hf.comp₂ hg (fun z => z.1 + z.2) (by fun_prop)

theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) :=
  hf.comp₂ hg (fun z => z.1 - z.2) (by fun_prop)

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd (f * g) :=
  hf.comp₂ hg (fun z => z.1 * z.2) (by fun_prop)

theorem sup (hf : Bdd f) (hg : Bdd g) : Bdd (f ⊔ g) :=
  hf.comp₂ hg (fun z => max z.1 z.2) (by fun_prop)

theorem inf (hf : Bdd f) (hg : Bdd g) : Bdd (f ⊓ g) :=
  hf.comp₂ hg (fun z => min z.1 z.2) (by fun_prop)

theorem abs (hf : Bdd f) : Bdd (fun x => |f x|) :=
  hf.comp₂ hf (fun z => |z.1|) (by fun_prop)

theorem neg (hf : Bdd f) : Bdd (-f) :=
  hf.comp₂ hf (fun z => -z.1) (by fun_prop)

theorem pow (hf : Bdd f) (n : ℕ) : Bdd (fun x => f x ^ n) :=
  hf.comp₂ hf (fun z => z.1 ^ n) (by fun_prop)

theorem smul (hf : Bdd f) (t : ℝ) : Bdd (t • f) :=
  (const t).mul hf

theorem add_const (hf : Bdd f) (t : ℝ) : Bdd (fun z => f z + t) :=
  hf.add (const t)

theorem integrable (hf : Bdd f) : Integrable f ang := by
  obtain ⟨C, hC⟩ := hf.bdd
  apply Integrable.of_bound hf.measurable.aestronglyMeasurable C
  simpa only [Real.norm_eq_abs] using ae_ang hC

end Bdd

namespace IsTap

theorem bdd (hf : IsTap f) : Bdd f :=
  Bdd.of_continuousOn hf.measurable hf.continuous

theorem affine (k b : ℝ) : IsTap (fun z => k * z + b) := by
  refine ⟨by fun_prop, ⟨convex_Icc _ _, ?_⟩, by fun_prop⟩
  intro x _ y _ a c _ _ hac
  simp only [smul_eq_mul]
  linear_combination -b * hac

theorem const (t : ℝ) : IsTap (fun _ => t) := by simpa using affine 0 t

theorem zero : IsTap 0 := const 0

theorem smul (hf : IsTap f) {t : ℝ} (ht : 0 ≤ t) : IsTap (t • f) :=
  ⟨hf.measurable.const_smul _, hf.convex.smul ht, hf.continuous.const_smul _⟩

theorem add (hf : IsTap f) (hg : IsTap g) : IsTap (f + g) :=
  ⟨hf.measurable.add hg.measurable, hf.convex.add hg.convex, hf.continuous.add hg.continuous⟩

theorem add_const (hf : IsTap f) (t : ℝ) : IsTap (fun z => f z + t) :=
  hf.add (const t)

theorem sup (hf : IsTap f) (hg : IsTap g) : IsTap (f ⊔ g) :=
  ⟨hf.measurable.sup hg.measurable, hf.convex.sup hg.convex, hf.continuous.sup hg.continuous⟩

end IsTap

end OAI.NumberTheory.HeckeWeil.Win
