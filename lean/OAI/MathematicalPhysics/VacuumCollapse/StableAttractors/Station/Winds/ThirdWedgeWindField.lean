module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeMild

-- internal

/-!
# Comoving flow input bounds for Zoom

Tail estimates needed for label existence and comparison. Use the
aligned chord argument (for comparison: after replacing the metric,
and allowing a time weight for the error); see `Mild`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds

set_option autoImplicit false

public section

noncomputable section

open Wedge Cyl Ray

variable {c : Source.Config} {S : Station c} (h : S.Winds)
include h
variable {r u : ℋ ℝ} {q : ℋ (Phase 3)} {q₀ : Phase 3}

/-- The tail compactification estimates. -/
theorem zoom_field (hd : Cv (depth S.v r u) 0) (hq : Cv q q₀) (hn : q₀.2 0 < 0) :
    Ev (Ray.Good (S.zoom.moving r) 0 u q) ∧
      ordinary.Sym 5 (Function.uncurry (rhs (S.zoom.moving r) 0))
        (u, q) 1 (depth S.v r u ^ (0.4 * αs S.v 0)) := /-impl-/ by
  let v : Scan c S.v := ⟨h.rates, r, u, q, q₀, hd, hq, hn⟩
  exact v.field (by decide) (((h.main v).input 1).pass (v.ok _))

/-! ## Weak comparison -/

variable {T : ℋ (Station c)} (ht : Ev T.Winds) (hs : ∀ ε > 0, Ev (soft ε S T))
include ht hs

/-- In a softly converging sequence: the field and its first phase derivatives. -/
theorem field_soft (hd : Cv (depth S.v r u) 0) (hq : Cv q q₀) (hn : q₀.2 0 < 0)
    {w : ℋ (ℝ → ℝ)} (hw : Ev (HessNear w S T ∧ ∀ t, 0 ≤ w t)) :
    ordinary.Sym 1 (rhs (T.zoom.moving r) 0 u) q 1
      ((1+w u) * depth S.v r u ^ (0.4 * αs S.v 0)) := /-impl-/ by
  have m : Mild T S := ⟨h, ht, hs⟩
  let v : Scan c S.v := ⟨h.rates, r, u, q, q₀, hd, hq, hn⟩
  exact Scan.Ending.field (v := v) (Z := T.zoom) (m.ending v hw) m.same

theorem chart_soft (n : ℋ ℤ) {p : ℋ (X 4)} {p₀}
    (hp : Cv (p - X.cons (n*S.L) 0) p₀) :
    CvJet 3 (fun x => T.zoom.chart x - X.cons (n*S.L) 0) p S.zoom.chart p₀ ∧
      CvJet 3 (fun x => T.zoom.unchart x - X.cons (n*S.L) 0) p S.zoom.unchart p₀ := /-impl-/ by
  obtain ⟨a, b⟩ := Mild.charts ⟨h, ht, hs⟩ hp
  exact ⟨a.lower (by decide), b.lower (by decide)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds
