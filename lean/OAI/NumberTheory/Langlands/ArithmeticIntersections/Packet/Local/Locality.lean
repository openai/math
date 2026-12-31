module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local

open Cardinal
open scoped Pointwise

variable {s t : Set Wire}

theorem mk_le (hs : Local s) : #s ≤ 𝔠 := hs

theorem subset (ht : Local t) (h : s ⊆ t) : Local s :=
  (mk_le_of_injective (Set.inclusion_injective h)).trans ht

theorem inter_left (hs : Local s) (t) : Local (s ∩ t) :=
  hs.subset Set.inter_subset_left

theorem inter_right (ht : Local t) (s) : Local (s ∩ t) :=
  ht.subset Set.inter_subset_right

theorem sdiff (hs : Local s) (t) : Local (s \ t) :=
  hs.subset Set.sdiff_subset

theorem union (hs : Local s) (ht : Local t) : Local (s ∪ t) :=
  (mk_union_le s t).trans ((add_le_add hs ht).trans (add_eq_self aleph0_le_continuum).le)

theorem of_countable (h : s.Countable) : Local s := by
  have := h.to_subtype
  exact mk_le_aleph0.trans aleph0_le_continuum

theorem of_finite (h : s.Finite) : Local s := of_countable h.countable

@[simp] theorem empty : Local ∅ := of_finite Set.finite_empty

@[simp] theorem singleton (w : Wire) : Local {w} := of_finite (Set.finite_singleton w)

theorem insert (hs : Local s) (w : Wire) : Local (insert w s) := by
  simpa using (singleton w).union hs

theorem image (hs : Local s) (f : Wire → Wire) : Local (f '' s) :=
  mk_image_le.trans hs

theorem smul (hs : Local s) (g : Sym) : Local (g • s) :=
  hs.image (g • ·)

variable {I : Type}

theorem range (hi : #I ≤ 𝔠) (f : I → Wire) : Local (Set.range f) :=
  mk_range_le.trans hi

theorem iUnion (hi : #I ≤ 𝔠) {s : I → Set Wire} (hs : ∀ i, Local (s i)) :
    Local (⋃ i, s i) :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans (mul_eq_self aleph0_le_continuum).le)

theorem iUnion_countable [Countable I] {s : I → Set Wire} (hs : ∀ i, Local (s i)) :
    Local (⋃ i, s i) :=
  iUnion (mk_le_aleph0.trans aleph0_le_continuum) hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local
