module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

/-!
# Taking symbols to the boundary

Smooth extensions of the same field on a region with dense
interior have the same symbol estimates, including at the boundary.
Only agreement near a point of study, to sufficiently high (but
finite) order for each estimate, matters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Filter Topology Set

/-- Thickness is local. -/
theorem thick_nhds {A : Type*} [TopologicalSpace A] {s t : Set A} {x : A}
    (hx : x ∈ closure (interior s)) (h : ∀ᶠ y in 𝓝 x, y ∈ s → y ∈ t) :
    x ∈ closure (interior t) := by
  rw [mem_closure_iff_frequently] at hx ⊢
  refine (hx.and_eventually h.eventually_nhds).mono ?_
  rintro y ⟨hy, he⟩
  rw [mem_interior_iff_mem_nhds] at hy ⊢
  exact (he.and hy).mono (fun _ hz => hz.1 hz.2)

namespace Gauge.Sym

variable {E I F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Gauge} {k : ℕ∞} {M : Mask I} {x : ℋ E} {c : ℋ (I → ℝ)} {s : ℋ ℝ}
  {f g : ℋ (E → F)}

/-- Transfer a symbol estimate between smooth extensions. -/
theorem via_thick (hf : G.Sym k f x c s M) (hg : UCAt k g x)
    {u : ℋ (Set E)} (hx : Ev (x ∈ closure (interior u)))
    (he : Ev (∀ᶠ y in 𝓝 x, y ∈ u → f y = g y)) :
    G.Sym k g x c s M := by
  refine ⟨hg, fun w hw hm => (hf.bound w hw hm).congr ?_⟩
  evt [hx, he, hf.uc _ hw, hg _ hw] with hx he hf hg
  exact pds_eq_boundary hx (eventuallyEq_nhdsWithin_iff.mpr he) w hf hg

theorem via_dense (hf : G.Sym k f x c s M) (hg : UCAt k g x)
    (he : Ev (x ∈ closure (interior {y | f y = g y}))) :
    G.Sym k g x c s M :=
  hf.via_thick hg he (Ev.all fun [Cur] => .of_forall fun _ h => h)

end Gauge.Sym

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
