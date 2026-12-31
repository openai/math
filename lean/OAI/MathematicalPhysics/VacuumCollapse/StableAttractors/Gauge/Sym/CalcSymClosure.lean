module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-! # Symbols on the closure -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym

set_option autoImplicit false

open Filter Topology

/-- A constant-price symbol estimate passes to the closure, given regularity there. -/
public theorem of_closure {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Gauge} {x : ℋ E} {f : ℋ (E → F)} {k : ℕ∞} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}
    {M : Mask ι} {u : ℋ (Set E)}
    (hx : Ev (x ∈ closure u)) (hf : UCAt k f x)
    (h : ∀ y : ℋ E, Ev (y ∈ u) → G.Sym k f y c s M) :
    G.Sym k f x c s M := /-impl-/ by
  refine ⟨hf, fun w hw hm => ?_⟩
  obtain ⟨L, hL, b⟩ := Gauge.Dom.uniform
    (p := fun y => y ∈ u) (x := StableAttractors.pds w f) (a := fun _ => s * (w.map c).prod)
    (fun y hy => (h y hy).bound w hw hm)
  apply hL.apply
  evt [hx, hf _ hw, b] with hx hf b
  exact le_of_tendsto_of_frequently ((hf.pds (l := 0) w (by simp)).continuousAt.norm)
    ((mem_closure_iff_frequently.mp hx).mono b.2)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym
