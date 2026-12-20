module
public import OAI.NumberTheory.HeckeWeil.T.API
import OAI.NumberTheory.HeckeWeil.T.Arithmetic
import OAI.NumberTheory.HeckeWeil.T.Prices
import OAI.NumberTheory.HeckeWeil.T.Strip
import OAI.NumberTheory.HeckeWeil.T.Volume
import OAI.NumberTheory.HeckeWeil.T.Reduction
import OAI.NumberTheory.HeckeWeil.T.Comparison
import OAI.NumberTheory.HeckeWeil.T.Bridge.PF
import OAI.NumberTheory.HeckeWeil.T.Apply.Arch

/-!
# Aggregate proof

See Guide (T) and Guide (TSystem).
-/

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open scoped Classical

open NumberField

/-- Assemble a system from exact and thermal prices. -/
def make {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {H : ExactPrice Site K} (τ : ∀ {t : ℝ} (ht : 0 < t), Thermal H big ht) : System K where
  H := H
  localLaw := fun v => fun ht => (τ ht).localLaw v
  good := fun v => fun ht =>
    Law.good_of_backing _ (fun _ hp => ⟨((τ ht).compatible v _ hp).backing⟩)
      (fun hv hs => (τ ht).stationary_score v hv hs)
  upper_score_fin := fun v => fun hv => fun ht => fun hvw => fun _ => fun T =>
    (τ ht).upper_score_fin v hv hvw _ T
  upper_fin := fun _ => fun hv => fun ht => fun hg => (τ ht).upper_fin hv hg
  upper_inf := fun _ => fun hv => fun ht => fun hg => (τ ht).upper_inf hv (big_dense _ hv) hg
  pf := fun ht => fun r => fun hS => fun hg => fun hs => fun hi => fun tile =>
    (τ ht).pf r hS hg hs hi tile
  realized ht := ⟨τ ht, fun _ => Law.matches_prob _⟩

theorem systems : SystemAPI where
  exists_system K _ _ _ := by
    obtain ⟨H, p⟩ := extended K Site (by rw [Width.finrank_site]; decide)
    exact ⟨make (H := H) (fun ht => (p _ ht).some)⟩

/-- Price theorems and full toolkit, unconditional. -/
public theorem api : API where
  toTargetAPI := ⟨arithmetic, extended⟩
  toSystemAPI := systems
  toWidthAPI := inferInstance
  toScoreAPI := inferInstance
  toGetsAPI := inferInstance
  toVolAPI := inferInstance
  toStripAPI := inferInstance
  toReductionAPI := inferInstance
  toFeeAPI := inferInstance

end OAI.NumberTheory.HeckeWeil.T
