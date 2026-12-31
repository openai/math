module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Through
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Collapsing an auxiliary wire to the unit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


variable {Γ : Type} [CommRing Γ] [LinearOrder Γ] {S : RawSpace Γ}
  {I J K : Ivl S} {X Y a : Cut S}

abbrev Ivl.collapse (I J : Ivl S) (a : Cut S) : Cut S :=
  I.wk Ivl.unit a J

theorem Supported.apart_unitI {α : Type} [MulAction Sym α] {x : α}
    (h : Supported x) : Apart x (Ivl.unit : Ivl S) :=
  h.unitK.ivlI

namespace Cut.Hom

variable (ha : a.Hom I Ivl.unit)
include ha

theorem collapse (b : J.Bare) (i : Apart J I) (d : Apart J a) :
    (I.collapse J a).Hom (I ⊗ᵥ J) J := by
  simpa [Ivl.unit] using ha.wk b i i.supported_left.apart_unitI d

theorem collapse_rev_image (hy : J.Has Y) (b : J.Bare)
    (i : Apart (J,Y) I) (d : Apart (J,Y) a) :
    (I.collapse J a).rev.image Y = I.corect J a.ker Y := by
  have u := i.supported_left.apart_unitI (S := S)
  have t := ha.rev_image_corect Ivl.unit.has_lo hy b i u d u.loK
  rw [ha.rel.rev.image_lo, mulVal_rev, Ivl.corect_lo_left _ hy, Ivl.cyl_unit hy] at t
  exact t

theorem wk_collapse (b : J.Bare) (i : Apart J I) (d : Apart J a) (c : K.Bare)
    (i' : Apart K I) (d' : Apart K a) (e : Apart J K) :
    (I ⊗ᵥ J).wk J (I.collapse J a) K = I.collapse (J ⊗ᵥ K) a := by
  have l := ha.rel.wk_wk b c i i.supported_left.apart_unitI d i'
    i'.supported_left.apart_unitI d' e
  rw [Ivl.unit, Ivl.unit_tensor] at l
  exact l

theorem collapse_gap [IsOrderedAddMonoid Γ]
    (hx : (I ⊗ᵥ J).Has X) (hy : J.Has Y) (b : J.Bare)
    (i : Apart (J,Y) I) (d : Apart (J,Y) a) :
    ((I.collapse J a).image X).gap Y = X.gap (I.corect J a.ker Y) := by
  rw [(ha.collapse b i.symm.fst.symm d.symm.fst.symm).gap_adj hx hy,
    ha.collapse_rev_image hy b i d]

end Cut.Hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
