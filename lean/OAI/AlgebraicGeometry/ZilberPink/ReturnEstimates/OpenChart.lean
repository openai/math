module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ConnectedChart
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Components
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sector

/-!
# The area is open in the root chart
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period OAI.NumberTheory.Transcendence.Groups _root_.Topology Filter Set

variable {ι : Type} [Fintype ι] {i : FI}
variable {X : AffineSystem i} {π : i → ι} {j : X.patch} {r : Root ι} {x y : ι → ℂ}

omit [Fintype ι] in
theorem projects_sector (good : X.Good) {Z} (h : MapsTo (fun y => y ∘ π) Z X.base)
    (hx : x ∘ π ∈ X.U j) :
    ∀ᶠ y in 𝓝[Z] x, y ∘ π ∈ X.U j :=
  (continuous_pi fun k => continuous_apply (π k)).continuousWithinAt.tendsto_nhdsWithin h
    (sector_nhds good hx)

theorem Root.Represents.inArea {Z} (h : r.Represents Z)
    (good : X.Good) (hi : Function.Injective π)
    (hp : MapsTo (fun y => y ∘ π) Z X.base)
    (hx : x ∈ Z) (hxj : x ∘ π ∈ X.U j) :
    ∃ᶠ y in 𝓝 x, InArea X π j r y ∧ r.hull y = Z := by
  have ev := eventually_nhdsWithin_iff.mp (projects_sector good hp hxj)
  refine ((h.frequently hx).and_eventually ev).mono ?_
  rintro y ⟨⟨hy,rfl⟩,hyj⟩
  exact ⟨⟨hi,hy,hyj (r.mem_hull hy),hp⟩,rfl⟩

namespace InArea
variable (h : InArea X π j r x) (good : X.Good)
include h good

theorem germ : area X π j r x ∈ 𝓝[r.base] x := by
  have ev := projects_sector good h.projects h.sector
  rw [r.nhdsWithin_hull h.mem] at ev
  exact r.connected_germ h.mem (inter_mem self_mem_nhdsWithin ev)

theorem germ_hull : area X π j r x ∈ 𝓝[r.hull x] x := by
  rw [r.nhdsWithin_hull h.mem]
  exact h.germ good

theorem nhds_eq : 𝓝[area X π j r x] x = 𝓝[r.base] x :=
  le_antisymm (nhdsWithin_mono _ (fun _ => area_mem))
    (nhdsWithin_le_of_mem (h.germ good))

theorem germ_of_mem (hy : y ∈ area X π j r x) :
    area X π j r x ∈ 𝓝[r.base] y :=
  area_eq hy ▸ (h.repoint hy).germ good

theorem zcl_area : AG.zcl (area X π j r x) = r.hull x :=
  r.zcl_eq h.mem (h.germ good) area_hull

end InArea
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
