module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Whirl

/-! # Mark a cell by a static vertex -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

namespace Auric.Inertial

variable {x y : Auric K S A U} (X : x.Inertial) {w : Width}

/-- Effective input to a brake: one exact vertex and one depth ratio. -/
def Marked (μ : Mesh) (t : ℚ) (u : ℕ → (X.davit w).Act) : Prop :=
  ∃ a, x.Post t a ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in μ.along, ∃ d ≤ w, d.val = c * (μ.d j).val ∧
      Nonempty ((X.davit w).enter.obj (u j) ≅ x.widen w d a)

lemma Marked.whirl {X : x.Inertial} {μ : Mesh} {t : ℚ}
    {u : ℕ → (X.davit w).Act} (hu : X.Marked μ t u)
    {Y : y.Inertial} {v : Width} {F : (X.davit w).Act ⥤ (Y.davit v).Act}
    {π r} (h : Whirl F π r) : Y.Marked μ t (F.obj ∘ u) := by
  obtain ⟨a, ha, c, hc, hu⟩ := hu
  obtain ⟨b, hb, hπ⟩ := h.hangs ha
  refine ⟨b, hb, c, hc, hu.mono ?_⟩
  rintro j ⟨d, hd, dc, ⟨i⟩⟩
  exact ⟨d, hd.trans h.width, dc, ⟨(h.swings.agree _).some ≪≫ π.h.mapIso i ≪≫
    (hπ d hd).some⟩⟩

/-- Incoming arrivals are widened from smaller width, after moving
to the destination X. -/
structure Boosted {Z : Davit} (θ : Z.Act ⥤ (X.davit w).Act) : Prop where
  passes : Z.loom.Passes (X.davit w).loom θ
  spread : Spreads θ
  wide : ∃ d < w, ∀ u, ∃ v,
    Nonempty ((X.davit w).enter.obj (θ.obj u) ≅
      (x.tack d w).obj ((X.davit d).enter.obj v))

end Auric.Inertial
