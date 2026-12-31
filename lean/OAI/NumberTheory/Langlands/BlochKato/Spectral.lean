module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Form
public import OAI.NumberTheory.Langlands.BlochKato.Section.Sections
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ModelTwist
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Spectral degree definitions

Paper 9 sw:X1–2. An admissible model has finite Euler intercept χ after
arbitrary scalar shifts, with χ translation-bounded. Our convention for
translation-boundedness differs a little from the paper: we require a lower
bound when scalar twist has zero bidegree, bounded energy and bounded
variation masses. Thus a priori slightly weaker; we will also recover
the original convention. The spectral
degree of a regular cell in such a model will be characterized by a χ
twisting identity.

* `M.Admissible`: model admissibility
* `M.spectral x`: spectral degree on the prefix at x
* `M.SpectralOn x y v`: spectral degree on a cell, as relation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Surface

open Analysis.Langlands

theorem form_eq (B : Surface G) (d) : B.form d = quad (B.D.deg d) - ‖B.cls d‖ ^ 2 / 2 := (rfl)

theorem cross_eq_polar (B : Surface G) (d e) :
    B.cross d e = polar (B.D.deg d) (B.D.deg e) - ⟪B.cls d, B.cls e⟫ := (rfl)

variable (B : Surface G)

/-- Variation gauge used when testing boundedness below. -/
@[expose] def spread (d : B.D) : ℝ :=
  ‖B.cls d‖ + Age.H |B.age d| + Age.V |B.age d|

lemma norm_cls_le (d : B.D) : ‖B.cls d‖ ≤ B.spread d :=
  (le_add_of_nonneg_right (Age.H_nonneg (abs_nonneg _))).trans
    (le_add_of_nonneg_right (Age.V_nonneg (abs_nonneg _)))

lemma spread_nonneg (d : B.D) : 0 ≤ B.spread d :=
  (norm_nonneg _).trans (B.norm_cls_le d)

@[simp] lemma spread_zero : B.spread 0 = 0 := by simp [spread]

lemma spread_add (d e : B.D) : B.spread (d+e) ≤ B.spread d + B.spread e := by
  unfold spread
  rw [map_add, map_add]
  have hu := Age.H_mono (abs_add_le (B.age d) (B.age e))
  have hv := Age.V_mono (abs_add_le (B.age d) (B.age e))
  rw [map_add] at hu hv
  linarith [norm_add_le (B.cls d) (B.cls e)]

end Surface

namespace Section.Fam.Model

variable {B : Surface G} {F : Fam B.D}
variable (M : F.Model)

/-- Admissibility. -/
@[expose] def Admissible : Prop :=
  ∀ r : ℝ, ∃ c : ℝ, ∀ d : B.D, B.D.deg d = 0 → B.spread d ≤ r → ↑c ≤ (twist d M).chi

/-- Spectral degree on an interval: intercept expansion under arbitrary scalar twist. -/
@[expose] def SpectralOn (x y : F.Generic) (v : B.score.Space) : Prop :=
  ∀ d : B.D, ((twist d M).chiOn x y).toReal =
    (M.chiOn x y).toReal + polar (M.chargesOn x y) (B.D.deg d)
    - ⟪v, B.cls d⟫ + (rk y - rk x) * B.form d

open Classical in
/-- Prefix spectral degree. -/
def spectral (x : F.Generic) : B.score.Space :=
  if h : ∃ v, M.SpectralOn ⊥ x v then h.choose else 0

variable {M} {x y : F.Generic} {v w : B.score.Space}

lemma spectral_spec (h : ∃ v, M.SpectralOn ⊥ x v) : M.SpectralOn ⊥ x (M.spectral x) := by
  rw [spectral, dite_eq_left h]; exact h.choose_spec

lemma Admissible.finite (h : M.Admissible) : M.FiniteChi := by
  obtain ⟨c,hc⟩ := h 0
  have := hc 0 (map_zero _) (by simp)
  rw [twist_zero] at this
  exact ((EReal.bot_lt_coe _).trans_le this).ne'

lemma SpectralOn.unique (hd : DenseRange B.score.vec)
    (hv : M.SpectralOn x y v) (hw : M.SpectralOn x y w) : v = w := by
  apply ext_inner_right ℝ
  intro t
  induction t using (B.denseRange_cls hd).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih d => exact sub_right_inj.mp (add_right_cancel ((hv d).symm.trans (hw d)))

lemma spectral_eq (hd : DenseRange B.score.vec) (hv : M.SpectralOn ⊥ x v) :
    M.spectral x = v :=
  SpectralOn.unique hd (spectral_spec ⟨_, hv⟩) hv

end Section.Fam.Model

end OAI.NumberTheory.Langlands.BlochKato
