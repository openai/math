module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Linear solver requirement in optical correction

The frozen linearization uses a triangular value/normal cohomology equation.
Here are the right inverse properties needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Zoom]

/-- No patch (use toric frequency freedom); or an aperture patch
(free to change the target only there). -/
abbrev Patch := Option (Set (Label K))

def Allowed (k : Patch) (l : Note) (x : Label K) : Prop :=
  match k with
  | none => l.toric x
  | some s => x ∉ s → l x = 0

/-- Slice price: essential for e.g. splicing the freshly computed and
force-supported gauges. -/
def Slice {α : Type} [Prices α] (P : ScheduleZ (Label K))
    (p : ℝ) (h : Label K → α) (c : K) : Prop :=
  ∀ x ∈ P.dom, x.c = c → Price p (h x)

/-- Right inverses for value and normal cohomology. -/
structure Strings (P : ScheduleZ (Label K)) (fee : ℝ) (f : Note) (k : Patch) : Prop where
  value (h : Note) :
    Wage P h → (∀ x ∈ P.dom, Price 0 (h x)) →
    ∃ v l : Note, Wage P v ∧ Wage P l ∧
      (∀ x ∈ P.dom, difZ v x (f.X x) + l x = h x ∧ Allowed k l x ∧
        (k = none → v x.anchor = 0)) ∧
      (∀ p c, Slice P p h c → Slice P (p-fee) v c ∧ Slice P (p-fee) l c)
  normal (m : Label K → NM) (h : Label K → NK) :
    Wage P m → (∀ x ∈ P.dom, Cart.size (m x - NM.diag) ≤ 1e-12) →
    Wage P h → (∀ x ∈ P.dom, Price 0 (h x)) →
    ∃ w : Label K → NK, Wage P w ∧
      (∀ x ∈ P.dom, difZ w x (f.X x) + (m x).star.mul (w x) = h x) ∧
      (∀ p c, Slice P p h c → Slice P (p-fee) w c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
