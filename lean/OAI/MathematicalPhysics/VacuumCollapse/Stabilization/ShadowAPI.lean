module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Assets
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open Stabilization

/-!
# Locality in the shadow of the sheet

The ray graph and the other site-mark requirements (including port hits)
are protected against changes exterior to the horizon. Used in the
reverse laser firewall.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching
open Stabilization.Branching

open Stabilization.Branching.Cal
open scoped Topology

class ShadowAPI [SiteCore] : Prop where
  marks {f : Env} {g a : Shell} {p rec₁ rec₂ : Hb.Program} {r : ℝ}
      (hg : Header f.farm r g)
      (ha : Header f.farm r a)
      (period : a.P = g.P)
      (sheet : a.sheet = g.sheet)
      (dirty : a.dirty = g.dirty)
      (eq : ∀ z, g.sheet.gap z ≤ 0 → a.i =ᶠ[𝓝 z] g.i)
      (eqf : ∀ z, g.sheet.gap z ≤ 0 → a.fi =ᶠ[𝓝 z] g.fi)
      (hm : SiteMarks f ⟨g, p, rec₁⟩)
      (hp : Hb.IsMarked (f.job a.P) a.i p) :
    SiteMarks f ⟨a, p, rec₂⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
