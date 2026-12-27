module
public import OAI.NumberTheory.BirchSwinnertonDyer.Covers

/-!
# Fundamental groups of covers

We use the image of the fundamental group of the total space,
which is the stabilizer of a sheet.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate
open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient Function

@[expose] public noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : Y → Z} {x : X} {y : Y} {z : Z}

/-- Fundamental group map. -/
abbrev loopPush (hf : Continuous f) (ex : f x = y) :
    FundamentalGroup X x →* FundamentalGroup Y y :=
  FundamentalGroup.mapOfEq ⟨f,hf⟩ ex

abbrev loopSub (hf : Continuous f) (ex : f x = y) :=
  (loopPush hf ex).range


theorem loopPush_rfl (hf : Continuous f) (γ : PathQ x x) :
    loopPush hf rfl γ = γ.push hf := by
  rw [loopPush, FundamentalGroup.mapOfEq_apply, cast_rfl_rfl]
  rfl

theorem loopPush_comp (hf : Continuous f) (hg : Continuous g)
    (ex : f x = y) (ey : g y = z) :
    (loopPush hg ey).comp (loopPush hf ex) =
      loopPush (hg.comp hf) ((congrArg g ex).trans ey) := by
  subst y z; ext γ
  erw [MonoidHom.comp_apply, loopPush_rfl, loopPush_rfl,
    loopPush_rfl (hg.comp hf), PathQ.push_comp (γ : PathQ x x) hf hg]


theorem loopSub_comp (hf : Continuous f) (hg : Continuous g)
    (ex : f x = y) (ey : g y = z) :
    (loopSub hf ex).map (loopPush hg ey) =
      loopSub (hg.comp hf) ((congrArg g ex).trans ey) := by
  rw [loopSub, ← MonoidHom.range_comp, loopPush_comp]

theorem loopSub_comp_of_eq {t : X → Z}
    (hf : Continuous f) (hg : Continuous g) (ht : Continuous t)
    (ex : f x = y) (ey : g y = z) (et : t x = z)
    (w : g ∘ f = t) :
    (loopSub hf ex).map (loopPush hg ey) = loopSub ht et := by
  subst t; exact loopSub_comp hf hg ex ey

theorem loopSub_le_of_comp {t : X → Z}
    (hf : Continuous f) (hg : Continuous g) (ht : Continuous t)
    (ex : f x = y) (ey : g y = z) (et : t x = z)
    (w : g ∘ f = t) :
    loopSub ht et ≤ loopSub hg ey := by
  rw [← loopSub_comp_of_eq hf hg ht ex ey et w]
  rintro _ ⟨γ,-,rfl⟩
  exact ⟨γ,rfl⟩


theorem loopSub_homeo (h : X ≃ₜ Y) (hg : Continuous g)
    {t : X → Z} (ht : Continuous t) (w : g ∘ h = t)
    (et : t x = z) (ey : g (h x) = z) :
    loopSub ht et = loopSub hg ey := by
  refine le_antisymm (loopSub_le_of_comp h.continuous hg ht rfl ey et w)
    (loopSub_le_of_comp h.symm.continuous ht hg (h.symm_apply_apply _) et ey ?_)
  subst t; ext; simp

end
end BSD.Plate

namespace IsCoveringMap
open _root_.IsCoveringMap
open BSD.Plate Function

public noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Z} {g : Y → Z} {x : X} {y : Y} {z : Z}

theorem loopPush_injective (hf : IsCoveringMap f) (ex : f x = z) :
    Injective (loopPush hf.continuous ex) := by
  subst z
  intro a b h
  rw [loopPush_rfl, loopPush_rfl] at h
  exact hf.injective_path_homotopic_map x x h


theorem lift_of_loopSub_le [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hg : IsCoveringMap g) (hf : Continuous f)
    (ex : f x = z) (ey : g y = z)
    (h : loopSub hf ex ≤ loopSub hg.continuous ey) :
    ∃ v : X → Y, Continuous v ∧ g ∘ v = f ∧ v x = y := by
  subst z
  apply (hg.exists_lift_iff hf x ⟨y,ey⟩).mpr
  intro γ
  apply (hg.monodromy_eq_self_iff _ _).mpr
  exact h ⟨γ,loopPush_rfl hf γ⟩

private theorem orbit_size (hf : IsCoveringMap f) (ex : f x = z) :
    (loopSub hf.continuous ex).index =
      Nat.card {v : f ⁻¹' {z} // Joined x v} := by
  let u : f ⁻¹' {z} := ⟨x,ex⟩
  let := MulAction.compHom (f ⁻¹' {z}) (hf.monodromyPerm z)
  have hm : loopSub hf.continuous ex = MulAction.stabilizer (FundamentalGroup Z z) u := by
    ext γ
    exact (hf.monodromy_eq_self_iff γ u).symm
  rw [hm]
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ _).symm).trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ (hf.joined_iff u v).symm))


theorem loopSub_index [PathConnectedSpace X] (hf : IsCoveringMap f) (ex : f x = z) :
    (loopSub hf.continuous ex).index = Nat.card (f ⁻¹' {z}) := by
  rw [hf.orbit_size]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun v ↦ PathConnectedSpace.joined x v)

theorem loopSub_finiteIndex (hf : IsCoveringMap f) (ex : f x = z)
    (h : (f ⁻¹' {z}).Finite) :
    (loopSub hf.continuous ex).FiniteIndex := by
  have : Finite (f ⁻¹' {z}) := h
  have : Nonempty {v : f ⁻¹' {z} // Joined x v} := ⟨⟨⟨x,ex⟩,.refl _⟩⟩
  rw [Subgroup.finiteIndex_iff, hf.orbit_size]
  exact Nat.card_pos.ne'


/-- Degree and component criterion from one sheet. -/
theorem loopSub_eq_of_index [PathConnectedSpace Z]
    (hf : IsCoveringMap f) (ex : f x = z) (h : (f ⁻¹' {z}).Finite)
    (H : Subgroup (FundamentalGroup Z z))
    (hH : loopSub hf.continuous ex ≤ H)
    (hs : Nat.card (f ⁻¹' {z}) ≤ H.index) :
    PathConnectedSpace X ∧ loopSub hf.continuous ex = H := by
  classical
  have := hf.loopSub_finiteIndex ex h
  have : PathConnectedSpace X := by
    apply (hf.pathConnectedSpace_iff ⟨x,ex⟩).mpr
    intro v
    apply (hf.joined_iff ..).mp
    by_contra he
    have hh := hs.trans (Subgroup.index_antitone hH)
    let := h.fintype
    rw [hf.orbit_size, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hh
    exact (Fintype.card_subtype_lt (x := v) he).not_ge hh
  refine ⟨this, ?_⟩
  by_contra he
  exact (Subgroup.index_strictAnti (lt_of_le_of_ne hH he)).not_ge ((hf.loopSub_index ex).trans_le hs)

end
end IsCoveringMap

end OAI.NumberTheory.BirchSwinnertonDyer
