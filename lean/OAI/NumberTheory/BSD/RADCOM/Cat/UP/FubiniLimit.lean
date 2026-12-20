module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniOn

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.fubiniOn
open Filter Topology

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
variable {X : Type*} [TopologicalSpace X] {f : Ω → X} {g : ι → X} {x : X}

/-- Inner convergence implies flat convergence is equivalent to outer convergence. -/
theorem tendsto_iff [RegularSpace X]
    (h : ∀ᶠ i in U, Tendsto (fun j => f (z i j)) (V i) (𝓝 (g i))) :
    Tendsto f (fubiniOn U V z) (𝓝 x) ↔ Tendsto g U (𝓝 x) := by
  refine ⟨fun k => tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_, tendsto h⟩
  obtain ⟨t, ht, cl, sub⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [h, eventually.mp (k.eventually ht)] with i hi he using
    sub (cl.mem_of_tendsto hi he)

/-- With local compactness, flat convergence implies iterated convergence. -/
theorem tendsto_inner [RegularSpace X] [WeaklyLocallyCompactSpace X]
    (h : Tendsto f (fubiniOn U V z) (𝓝 x)) :
    ∃ g, (∀ᶠ i in U, Tendsto (fun j => f (z i j)) (V i) (𝓝 (g i))) ∧ Tendsto g U (𝓝 x) := by
  obtain ⟨s,c,hs⟩ := exists_compact_mem_nhds x
  have ev : ∀ᶠ i in U, ∃ y, Tendsto (fun j => f (z i j)) (V i) (𝓝 y) := by
    filter_upwards [eventually.mp (h.eventually hs)] with i hi
    obtain ⟨y,-,hy⟩ := c.ultrafilter_le_nhds ((V i).map (fun j => f (z i j)))
      (le_principal_iff.mpr hi)
    exact ⟨y,hy⟩
  obtain ⟨g,hg⟩ := ev.choice
  exact ⟨g,hg,(tendsto_iff hg).mp h⟩

end OAI.NumberTheory.BSD.RADCOM.fubiniOn
