module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch

/-!
# Tuned law variation bounds

Here we retain separate inputs h (metric field) and M (scale coefficients).
To get the law linearization take `M = scaleCoeff h` (see Sixth.Channels.Tuned).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open ER Fourth.I Filter Topology

variable [Epoch]

/-- Exact linearity and support/regularity facts. -/
structure VariationExact [Cur] : Prop where
  smooth (h : TenF) (m : ℤ → ℝ) :
    COn ⊤ (varFreeze h m).a Set.univ ∧ COn ⊤ (varFreeze h m).f Set.univ

  off (h : TenF) {x} : x ∉ readPatch →
    (varFreeze h 0).data =ᶠ[𝓝 x] 0

  data_add {h g : TenF} (m n : ℤ → ℝ) :
    COn 2 h readPatch → COn 2 g readPatch →
    (varFreeze (h + g) (m + n)).data = (varFreeze h m).data + (varFreeze g n).data

  data_smul (h : TenF) (m : ℤ → ℝ) (r : ℝ) :
    (varFreeze (r • h) (r • m)).data = r • (varFreeze h m).data

  jet_add {h g : TenF} (m n : ℤ → ℝ) {x} :
    COn 2 h readPatch → COn 2 g readPatch →
    CAt 2 h x → CAt 2 g x →
    varJet (h + g) (m + n) =ᶠ[𝓝 x] varJet h m + varJet g n

  jet_smul (h : TenF) (m : ℤ → ℝ) (r : ℝ) :
    varJet (r • h) (r • m) = r • varJet h m

/-- Bounds with incidental loss ε. See Interior.LawAPI. -/
structure VariationBounds (ε : ℝ) : Prop where
  exact : Ev VariationExact

  /-- The feedback sees the metric input only on a patch in the wedge.
  Feedback output (including any scale bump) is slow. -/
  settings {h : ℋ TenF} {m : ℋ (ℤ → ℝ)} {γ : ℋ ℝ} {c : ℝ} :
    Weight γ → (wed 20 γ).Low 2 c h → (streamV γ).Bd c m →
    (globalV γ).Band 0 0 (c + ε) (varFreeze h m).data ∧
    (globalV γ).Band 0 0 (c + ε) (varFreeze h m).a ∧
    (globalV γ).Band 0 0 (c + ε) (varFreeze h m).f

  coeff {h : ℋ TenF} {γ : ℋ ℝ} {c : ℝ} :
    Weight γ → (wed 20 γ).Bd c h → (streamV γ).Bd (c - 0.01) (scaleCoeff h)

  /-- Bounded response at nominal frequencies, on any test domain
  between the wedge and the outer cylinder. (Still a local-in-time
  estimate in the sense that no growth beyond the input cost plus
  incidental losses is incurred, regardless of duration.) -/
  band {h : ℋ TenF} {m : ℋ (ℤ → ℝ)} {γ : ℋ ℝ} {x c : ℝ} {n : ℕ} {d : View K (X 4)} :
    Weight γ → (wed 20 γ).Sub d → d.Sub (full 55 γ) →
    2 ≤ n → n ≤ root → 2 * p ≤ x →
    d.Band n x c h → (streamV γ).Bd c m →
    d.Band n x (c + ε + 2 * x) (varJet h m) ∧
    d.Band n x (c + ε + 2 * x) (varF h m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
