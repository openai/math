module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-! Local supports admit intersection. No need for a minimal support. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

variable {X : Type*} [MulAction Sym X] {x : X} {s t : Set Wire}

theorem Supports.inter (h : Supports s x) (h' : Supports t x)
    (hs : Local s) (ht : Local t) : Supports (s ∩ t) x := by
  intro g hg
  -- Move the extra part of the second support out of the way.
  obtain ⟨f, disj, fix⟩ := (ht.sdiff s).relocate_fix (hs.union (hs.smul g)) hs
    (Set.disjoint_left.mpr fun _ hw => hw.1.2)
  have hf : Supports (f • t) x := h f fix ▸ h'.smul f
  -- Adjust g away from s so that it fixes this moved support.
  obtain ⟨g', heq, hfix⟩ := hs.extend_fix ((ht.sdiff s).smul f)
    (fun i => g • (i : Wire))
    (fun _ _ e => Subtype.ext (smul_left_cancel _ e))
    (fun _ => rfl)
    (disj.symm.mono_left Set.subset_union_left)
    (fun i => Set.disjoint_left.mp disj.symm (.inr ⟨i, i.property, rfl⟩))
  rw [← h.smul_eq (g := g') (g' := g) (fun w hw => heq ⟨w,hw⟩)]
  apply hf
  rintro _ ⟨w, hw, rfl⟩
  by_cases hws : w ∈ s
  · dsimp only
    rw [fix w hws]
    exact (heq ⟨w,hws⟩).trans (hg w ⟨hws,hw⟩)
  · exact hfix _ ⟨w, ⟨hw,hws⟩, rfl⟩

/-- Local sets are their own least local support. -/
theorem Local.supports_iff (hs : Local s) (ht : Local t) : Supports s t ↔ t ⊆ s := by
  refine ⟨?_, (supports_self t).mono⟩
  intro h w hw
  by_contra hn
  obtain ⟨g, hd, hg⟩ := (Local.singleton w).relocate_fix ht hs
    (Set.disjoint_left.mpr (by rintro _ ⟨rfl,_⟩; exact hn))
  have : g • w ∈ t := by rw [← h g hg]; exact ⟨w,hw,rfl⟩
  exact Set.disjoint_left.mp hd ⟨w,rfl,rfl⟩ this

theorem Local.supports_wire_iff (hs : Local s) (w : Wire) : Supports s w ↔ w ∈ s := by
  have e : Supports s w ↔ Supports s ({w} : Set Wire) := by
    simp [Supports]
  rw [e, hs.supports_iff (.singleton w), Set.singleton_subset_iff]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
