module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
# Classical developments

Here "classical" means the C⁴⁰ class in `Dev`; this is also the class
of competitors for `MG`. Compare [V, §§A6.3–5].

* Existence of the maximal globally hyperbolic development at the same
  regularity, given a development.
* Universal property for other Cauchy sets once local identification
  has been established. This permits e.g. identifying a development
  by starting in a common past region, rather than through a prescribed
  initial hypersurface.
* Universal property also for developments of the restriction of data
  to a smaller region of the initial slice. We allow C³⁰ parametrization
  of the marked slice here, still with a C⁴⁰ metric.

For smooth maximal globally hyperbolic developments see `CBG`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Set Topology

namespace Lor

structure MG40 {N : Mfd 4} (g : Lor N) (U : Set N) (σ : V 3 → N) : Prop
    extends g.DevAt 40 U σ where
  terminal {M : Mfd 4} {h : Lor M} {W : Set M} {τ : V 3 → M} :
    h.DevAt 40 W τ → h.data τ = g.data σ →
    ∃ f : M → N, h.IsoEmb g 40 W U f ∧ f ∘ τ = σ

lemma MG.mg40 {N : Mfd 4} {g : Lor N} {U : Set N} {σ : V 3 → N}
    (h : g.MG U σ) : g.MG40 U σ :=
  ⟨h.of_le (by decide), h.terminal40⟩

end Lor

namespace Cau

class CBG40 : Prop where
  exists_mg40 {M : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M} :
    g.DevAt 40 U σ →
    ∃ (N : Mfd 4) (g' : Lor N) (τ : V 3 → N), g'.MG40 univ τ ∧ g'.data τ = g.data σ

  /-- Given an identification near a Cauchy set of each region, it extends globally
  if the target is a maximal globally hyperbolic development. -/
  transfer {M N : Mfd 4} {g : Lor M} {h : Lor N}
      {U D S : Set M} {W : Set N} {τ : V 3 → N} {f : M → N} :
    h.MG40 W τ → g.Vacuum 40 U →
    g.Cauchy U S → S ⊆ D → D ⊆ U → IsPreconnected D →
    g.IsoEmb h 1 D W f → h.Cauchy W (f '' S) →
    ∃ F, g.IsoEmb h 40 U W F ∧ EqOn F f D

  /-- Universal property for developments of restricted data. -/
  partial_terminal {M N : Mfd 4} {g : Lor M} {h : Lor N}
      {U : Set M} {W : Set N} {σ : V 3 → M} {τ : V 3 → N} {D : Set (V 3)} :
    h.MG40 W τ → g.Vacuum 40 U →
    IsOpen D → CdOn (flat 3) M 30 σ D → IsEmbedding (D.domRestrict σ) →
    g.Cauchy U (σ '' D) → EqOn (g.data σ) (h.data τ) D →
    ∃ f, g.IsoEmb h 40 U W f ∧ EqOn (f ∘ σ) τ D

end Cau

namespace Lor.DevAt
export Cau.CBG40 (exists_mg40)
end Lor.DevAt

namespace Lor.MG40
export Cau.CBG40 (transfer partial_terminal)
end Lor.MG40

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
