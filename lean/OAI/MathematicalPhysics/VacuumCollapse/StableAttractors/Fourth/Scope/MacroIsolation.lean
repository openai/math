module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Isolation and zone inclusion
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope

set_option autoImplicit false
open scoped Dominance
variable [Epoch] {R : Region} {δ : ℋ ℝ} {S : Scale}

theorem zone (h : Scope R δ S) :
    Ev (∀ x, R.safeAt (0.25*δ) x → x ∈ R.scene.zone) := /-impl-/
  Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    (Forecast.horizon h x hx).zone

/-- An available invsubpower margin depending only on the scope. -/
theorem radius (h : Scope R δ S) : Margin S.val⁻¹ := /-impl-/
  ⟨Ev.all ⟨inv_pos.mpr S.pos, inv_le_one_of_one_le₀ S.one_lt.le⟩, by
    dominance only [h.sub, show Ev (0 < S.val) from Ev.all S.pos]⟩

theorem isolate (h : Scope R δ S) :
    Ev (∀ l ∈ R.rulings, ∀ k ∈ R.rulings, ∀ s ∈ l.times, ∀ t ∈ k.times,
      R.safeAt (0.25*δ) (l.pt s) → dist (l.pt s) (k.pt t) ≤ S.val⁻¹ → l = k) := /-impl-/ by
  simp only [dist_eq_norm, Ev.forall_iff, Ev.imp_iff]
  intro l hl k hk s hs t ht hp hd
  by_contra ne
  have hi := Forecast.isolated h hl hk hs ht (Ev.not_iff.mpr ne) hp
  dominance only [hi, hd]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope
