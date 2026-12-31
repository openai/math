module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutIvl

/-!
# Coordinate support and axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {S : PP Mat} {A B : Set Key} {K L : Finset Key} {k l : Key}
variable {R X Y : Cut S} {I : Ivl S} {x y : Pt S}

namespace Pt

theorem zero_in (A) : (0 : Pt S).In A := fun _ _ => rfl

theorem In.add (h : x.In A) (g : y.In A) : (x + y).In A := by
  intro k hk
  rw [add_apply, h k hk, g k hk, add_zero]

theorem In.inter (h : x.In A) (g : x.In B) : x.In (A ∩ B) := by
  intro k hk
  by_cases ha : k ∈ A
  · exact g _ (fun hb => hk ⟨ha, hb⟩)
  · exact h _ ha

theorem In.ext (h : x.In A) (g : y.In A) (e : ∀ k ∈ A, x k = y k) : x = y := by
  apply Pt.ext
  intro k
  by_cases hk : k ∈ A
  · exact e k hk
  · rw [h k hk, g k hk]

end Pt

namespace Frame

theorem in_single (k : Key) (u : S.model.El Mat.one) : ((single k).pack u).In {k} := by
  simpa only [range_single] using (single k).pack_in u

@[simp] theorem read_single (k : Key) (x : Pt S) : (single k).read x = x k := by
  simpa only [single_apply, S.model.matVec_one] using (single k).matVec_read x default

@[simp] theorem pack_single_same (k : Key) (u : S.model.El Mat.one) :
    (single k).pack u k = u := by
  simpa using (single k).pack_coord u default

theorem pack_single_other (h : l ≠ k) (u : S.model.El Mat.one) :
    (single k).pack u l = 0 := in_single k u l h

theorem pack_single_self (h : x.In {k}) : (single k).pack (x k) = x := by
  rw [← read_single k x, pack_read]
  rwa [range_single]

end Frame

namespace Cut

theorem in_bot (A) : (⊥ : Cut S).In A := by rintro _ rfl; exact Pt.zero_in _

theorem In.sup (h : X.In A) (g : Y.In A) : (X ⊔ Y).In A := by
  rintro _ ⟨_, hx, _, hy, rfl⟩; exact (h hx).add (g hy)

theorem In.inter (h : X.In A) (g : X.In B) : X.In (A ∩ B) := fun _ hx => (h hx).inter (g hx)

theorem in_empty : X.In ∅ ↔ X = ⊥ := by
  constructor
  · intro h
    refine le_bot_iff.mp fun x hx => Pt.ext fun k => h hx k (Set.notMem_empty k)
  · rintro rfl; exact in_bot _

theorem In.disjoint (h : X.In A) (g : Y.In B) (d : Disjoint A B) : Disjoint X Y := by
  rw [disjoint_iff, ← in_empty, ← Set.disjoint_iff_inter_eq_empty.mp d]
  exact (h.of_le inf_le_left).inter (g.of_le inf_le_right)

theorem in_sup_iff : (X ⊔ Y).In A ↔ X.In A ∧ Y.In A :=
  ⟨fun h => ⟨h.of_le le_sup_left, h.of_le le_sup_right⟩, fun h => h.1.sup h.2⟩

theorem Bare.sup (h : X.Bare) (g : Y.Bare) : (X ⊔ Y).Bare := In.sup h g

theorem Bare.of_le (h : Y.Bare) (l : X ≤ Y) : X.Bare := In.of_le h l

theorem keys_mono (h : X ≤ Y) : X.keys ⊆ Y.keys :=
  in_iff.mp (Y.in_keys.of_le h)

@[simp] theorem keys_bot : (⊥ : Cut S).keys = ∅ :=
  Finset.subset_empty.mp (in_iff.mp (in_bot _))

theorem in_axis (K : Finset Key) : (axis K : Cut S).In K := le_axis.mp le_rfl

@[gcongr] theorem axis_mono (h : K ⊆ L) : (axis K : Cut S) ≤ axis L :=
  le_axis.mpr ((in_axis _).mono h)

@[simp] theorem axis_empty : (axis ∅ : Cut S) = ⊥ := by
  apply in_empty.mp
  simpa using in_axis (S := S) ∅

theorem axis_singleton (k : Key) :
    (axis {k} : Cut S) = place (.single k) ⊤ := by ext; simp

theorem axis_singleton_zero : (axis {0} : Cut S) = unit := axis_singleton 0

@[simp] theorem mem_unit : x ∈ unit ↔ x.In {0} := by simp [unit]

theorem le_unit : X ≤ unit ↔ X.In {0} := by
  rw [unit, le_place_top, Frame.range_single]

theorem in_unit : (unit : Cut S).In {0} := le_unit.mp le_rfl

@[simp] theorem bare_unit : (unit : Cut S).Bare :=
  in_unit.mono (Set.singleton_subset_iff.mpr rfl)

theorem mem_place_single {p : S.pred Mat.one} :
    x ∈ place (.single k) p ↔ x.In {k} ∧ S.model.mem p (x k) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Frame.pack_single_same]
    exact ⟨Frame.in_single k u, hu⟩
  · rintro ⟨hx, h⟩; exact ⟨_, h, Frame.pack_single_self hx⟩

theorem in_place_single (k : Key) (p : S.pred Mat.one) :
    (place (.single k) p).In {k} := fun _ h => (mem_place_single.mp h).1

theorem place_single_le_axis (h : k ∈ K) (p : S.pred Mat.one) :
    place (.single k) p ≤ axis K :=
  le_axis.mpr ((in_place_single ..).mono (Set.singleton_subset_iff.mpr h))

section
variable [DecidableEq Key]

theorem axis_inter (K L : Finset Key) :
    (axis (K ∩ L) : Cut S) = axis K ⊓ axis L := by
  refine le_antisymm (le_inf (axis_mono Finset.inter_subset_left)
    (axis_mono Finset.inter_subset_right)) (le_axis.mpr ?_)
  rw [Finset.coe_inter]
  exact ((in_axis _).of_le inf_le_left).inter ((in_axis _).of_le inf_le_right)

theorem axis_union (K L : Finset Key) :
    (axis (K ∪ L) : Cut S) = axis K ⊔ axis L := by
  refine le_antisymm ?_ (sup_le (axis_mono Finset.subset_union_left)
    (axis_mono Finset.subset_union_right))
  intro x hx
  rw [mem_axis, Finset.coe_union] at hx
  let y : Pt S := fun k => if k ∈ K then x k else 0
  refine ⟨y, mem_axis.mpr (fun _ hk => ite_eq_right hk), x - y, mem_axis.mpr ?_, add_sub_cancel ..⟩
  intro k hk
  rw [Pt.sub_apply, sub_eq_zero]
  by_cases g : k ∈ K
  · exact (ite_eq_left g).symm
  · exact (hx k (fun h => h.elim g hk)).trans (ite_eq_right g).symm

theorem axis_insert (k : Key) (K : Finset Key) :
    (axis (insert k K) : Cut S) = axis {k} ⊔ axis K := by
  rw [← Finset.singleton_union, axis_union]

end

theorem sup_axis_singleton (K : Finset Key) :
    (K.sup (fun k => axis {k}) : Cut S) = axis K := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert _ _ _ ih => rw [Finset.sup_insert, axis_insert, ih]

end Cut

namespace Ivl

/-- Unit object. -/
protected abbrev unit : Ivl S := Cut.unit.ivl

@[simp] theorem unit_lo : (Ivl.unit : Ivl S).lo = ⊥ := rfl
@[simp] theorem unit_hi : (Ivl.unit : Ivl S).hi = Cut.unit := rfl
@[simp] theorem bare_unit : (Ivl.unit : Ivl S).Bare := Cut.bare_unit

theorem In.has (h : I.In A) (hx : I.Has X) : X.In A := Cut.In.of_le h hx.2

theorem Bare.has (h : I.Bare) (hx : I.Has X) : X.Bare := Cut.Bare.of_le h hx.2

end Ivl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
