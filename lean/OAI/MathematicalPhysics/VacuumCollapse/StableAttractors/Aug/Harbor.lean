module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Window
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI

-- internal

/-!
# Energy windows obtained from guarded domains

Given a spatially bounded closed spacetime domain (the "harbor"),
intersect its interior with a slab of times to get an energy window.
To prove the escape condition we can check barriers at the domain frontier.
With horizontal cones and a nondegenerate slab, energy conclusions on
the window closure reach all the way to the frontier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor

set_option autoImplicit false

public section

open Set Filter Topology Wave Wave.Energy

variable {D R : Set (X 4)} {a b : ℝ} {g : X 4 → Mat 4}

theorem window (hc : IsClosed D) (ht : D ⊆ Cyl.tube 1) :
    Window (Icc a b) (interior D ∩ slab (Icc a b)) := /-impl-/
  ⟨inter_subset_right, fun _ hx => inter_mem
    (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx.1)) self_mem_nhdsWithin,
   (compact_slab hc ht isCompact_Icc).isBounded.subset
     (inter_subset_inter interior_subset Subset.rfl)⟩

/-- Local barrier test. It suffices to check the frontier in the closure
of the restricting region (e.g., a speed cone). -/
theorem escape_local (hr : Escapes g 1 R)
    (hb : ∀ x ∈ closure R, x ∈ frontier D → Barrier D (g x) x) :
    Escapes g 1 (interior D ∩ R) := /-impl-/ by
  have hc : Escapes g 1 (interior D ∩ closure R) := by
    refine .of_barrier fun x hx hn => ?_
    have hd : interior D ∩ closure R ⊆ D := inter_subset_left.trans interior_subset
    have hm : x ∈ closure R := closure_minimal inter_subset_right isClosed_closure hx
    obtain ⟨f, hf, hs, hp⟩ := hb x hm ⟨closure_mono hd hx, fun hi => hn ⟨hi, hm⟩⟩
    exact ⟨f, hf, hs.filter_mono (nhdsWithin_mono x hd), by simpa only [one_mul]⟩
  have := hc.inter hr
  rwa [inter_assoc, inter_eq_self_of_subset_right subset_closure] at this

theorem slab_closed : IsClosed (slab (Icc a b)) := /-impl-/
  isClosed_Icc.preimage (continuous_apply 0)

theorem slab_escapes : Escapes g 1 (slab (Icc a b)) := /-impl-/
  fun _ hx hn => (hn (slab_closed.closure_subset hx)).elim

theorem escape
    (hb : ∀ x : X 4, x 0 ∈ Icc a b → x ∈ frontier D → Barrier D (g x) x) :
    Escapes g 1 (interior D ∩ slab (Icc a b)) := /-impl-/
  escape_local slab_escapes fun x hx => hb x (slab_closed.closure_subset hx)

theorem dense_window (h : ∃ δ > 0, HCones D δ) (hab : a < b) :
    D ∩ slab (Icc a b) ⊆ closure (interior (D ∩ slab (Icc a b))) := /-impl-/ by
  obtain ⟨δ, hδ, hd⟩ := h
  have hl : LipDomain (D ∩ slab (Icc a b)) :=
    hd.lip_slab hδ ordConnected_Icc
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rw [hl.closure_interior]
  exact subset_closure

theorem closure_window (hc : IsClosed D) (h : ∃ δ > 0, HCones D δ) (hab : a < b) :
    closure (interior D ∩ slab (Icc a b)) = D ∩ slab (Icc a b) := /-impl-/ by
  refine subset_antisymm ?_ ((dense_window h hab).trans (closure_mono ?_))
  · exact closure_minimal (inter_subset_inter interior_subset Subset.rfl) (hc.inter slab_closed)
  rw [interior_inter]
  exact inter_subset_inter Subset.rfl interior_subset

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor
