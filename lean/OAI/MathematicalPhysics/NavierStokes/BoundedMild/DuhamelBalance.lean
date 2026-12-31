module

public import OAI.Analysis.HeatKernel.Definition
public import OAI.Analysis.VectorCalculus.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Notation for Duhamel formulas

We write them pointwise as a balance, with integral over an
open interval. Here in spatial dimension three.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

open _root_.MeasureTheory Set

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open scoped Analysis.VectorCalculus.FastVector

def tensor (g : R3 → R3) (x : R3) : Mat 3 3 := outer (g x) (g x)

def source (ν : ℝ) (v : ℝ → R3 → R3) (t r : ℝ) : R3 → R3 :=
  stokes (ν * (t - r)) (tensor (v r))

/-- An interval integral equals a difference. -/
structure Balance (s t : ℝ) (e g : R3) (h : ℝ → R3) : Prop where
  integrable : IntegrableOn h (Ioo s t)
  eq : e = g - ∫ r in Ioo s t, h r

namespace Balance

variable {s t : ℝ} {e g e' g' : R3} {h h' : ℝ → R3}

/-- A Duhamel balance records integrability together with the integral equation. -/
lemma iff_integrableOn_and_eq :
    Balance s t e g h ↔ IntegrableOn h (Ioo s t) ∧ e = g - ∫ r in Ioo s t, h r :=
  ⟨fun b => ⟨b.integrable, b.eq⟩, fun b => ⟨b.1, b.2⟩⟩

lemma congr (b : Balance s t e g h) (hg : g = g') (hh : EqOn h h' (Ioo s t)) :
    Balance s t e g' h' :=
  ⟨b.integrable.congr_fun hh measurableSet_Ioo, by
    rw [b.eq, hg, setIntegral_congr_fun measurableSet_Ioo hh]⟩

lemma sub (b : Balance s t e g h) (b' : Balance s t e' g' h') :
    Balance s t (e - e') (g - g') (fun r => h r - h' r) :=
  ⟨b.integrable.sub b'.integrable, by
    rw [b.eq, b'.eq, integral_sub b.integrable b'.integrable]
    abel⟩

lemma map (b : Balance s t e g h) (L : R3 →L[ℝ] R3) :
    Balance s t (L e) (L g) (fun r => L (h r)) :=
  ⟨L.integrable_comp b.integrable, by
    rw [b.eq, map_sub, L.integral_comp_comm b.integrable]⟩

lemma sum {ι : Type} [Fintype ι] {u v : ι → R3} {f : ι → ℝ → R3}
    (b : ∀ i, Balance s t (u i) (v i) (f i)) :
    Balance s t (∑ i, u i) (∑ i, v i) (fun r => ∑ i, f i r) :=
  ⟨integrable_finsetSum _ fun i _ => (b i).integrable, by
    rw [integral_finsetSum _ (fun i _ => (b i).integrable), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (b i).eq⟩

lemma clock {c d : ℝ} (b : Balance (d + c * s) (d + c * t) e g h)
    (hst : s ≤ t) (hc : 0 < c) :
    Balance s t e g (fun r => c • h (d + c * r)) := by
  have hl : d + c * s ≤ d + c * t := by gcongr
  constructor
  · have i := (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr b.integrable
    have hi := (i.comp_add_left d).comp_mul_left (c := c)
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne'] at hi
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mp (hi.smul c)
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_add_mul,
      intervalIntegral.integral_of_le hl, integral_Ioc_eq_integral_Ioo]
    exact b.eq

lemma shift {d : ℝ} (b : Balance (d + s) (d + t) e g h) (hst : s ≤ t) :
    Balance s t e g (fun r => h (d + r)) := by
  simpa using clock (d := d) (e := e) (g := g) (h := h) (by simpa) hst zero_lt_one
