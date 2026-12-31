module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.ErrorProduct

/-!
# A passive passenger

During a mirror comparison we can carry along a disjoint passive
interval J in tensor product. Assume g fixes its support t.
Then each supported predicate on P ⊗ J has a defect (`bill`),
tracks comparison error as usual. The crucial observation:
the bill on a corectangle is exactly the active toll times the
passive codimension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open scoped Pointwise

variable {S : Space} {P : Palette S} {g : Sym} {s t : Set Wire} {J : Ivl S}

structure Passenger (g : Sym) (s t : Set Wire) (J : Ivl S) : Prop where
  loc : Local t
  supp : Supports t J
  bare : J.Bare
  fixed : ∀ w ∈ t, g • w = w
  disj : Disjoint (s ∪ g • s) t

structure Load (s t : Set Wire) (I J : Ivl S) (x : Cut S) : Prop where
  has : (I ⊗ᵥ J).Has x
  supp : Supports (s ∪ t) x

namespace Mirror

/-- Extend D passively. -/
def aboard (M : Mirror P g s) (J : Ivl S) := (hall P g).cyl J M.D

def convey (M : Mirror P g s) (J : Ivl S) := (P.base ⊗ᵥ J).cyl (g • M.B)

/-- Passenger defect. -/
def bill (M : Mirror P g s) (J : Ivl S) (x : Cut S) :=
  defect g (M.aboard J) (M.convey J x)

variable (M : Mirror P g s) (h : Passenger g s t J)

include M h

lemma sep : Sep s t := ⟨M.bound.loc,h.loc,h.disj.mono_left Set.subset_union_left⟩


lemma sep' : Sep (g • s) t :=
  ⟨M.bound.loc.smul g,h.loc,h.disj.mono_left Set.subset_union_right⟩

lemma across : Sep (s ∪ g • s) t :=
  ⟨(M.sep h).here.union (M.sep' h).here,h.loc,h.disj⟩

omit h in
lemma twins_sep : Sep s (g • s) :=
  ⟨M.bound.loc,M.bound.loc.smul _,M.twin.away⟩

lemma besides : Sep (g • s) (s ∪ t) :=
  ⟨(M.sep' h).here,M.bound.loc.union h.loc,
    Set.disjoint_union_right.mpr ⟨M.twin.away.symm,(M.sep' h).disj⟩⟩

lemma besides_apart {α : Type*} [SMul Sym α] {x : α}
    (hx : Supports (s ∪ t) x) : Apart (g • M.B) x :=
  (M.besides h).apart (M.supp.smul _) hx

lemma load_base : Supports (s ∪ t) (P.base ⊗ᵥ J) :=
  (M.bound.base.mono Set.subset_union_left).tensorI (h.supp.mono Set.subset_union_right)

lemma aboard_left :
    P.base ⊗ᵥ J ⊗ᵥ g • M.B = M.left .one ⊗ᵥ J := by
  have a := (M.sep h).apart M.bound.base h.supp
  have b := M.twins_sep.apart M.bound.base (M.supp.smul _)
  have c := (M.sep' h).apart (M.supp.smul _) h.supp
  rw [Ivl.tensor_assoc h.bare M.pass.bare a b c.symm, Ivl.tensor_comm J,
    ← Ivl.tensor_assoc M.pass.bare h.bare b a c]
  rfl

lemma shortfall_aboard :
    shortfall (P.base ⊗ᵥ J ⊗ᵥ g • M.B) (M.aboard J) = M.loss .one * J.rk := by
  have q := M.left_quotient
  have l := q.within.has_lo
  have lo : (M.left .one ⊗ᵥ J).lo = (hall P g).cyl J (M.left .one).lo := by
    rw [Ivl.cyl_eq l,Ivl.tensor_lo,q.hi_eq]
  rw [M.aboard_left h,shortfall,aboard,lo,(q.tensor (.refl J)).hi_eq,← Ivl.cyl_hi]
  have sep := M.across h
  rw [← Ivl.cyl_sup _ h.bare (sep.apart M.both h.supp).symm
      (sep.apart M.left_supp.loK h.supp).symm,
    Ivl.gap_cyl (hall P g).has_hi (M.has.sup l) h.bare
      (sep.apart M.hall_supp h.supp).symm
      (sep.apart M.hall_supp.hiK h.supp).symm
      (sep.apart (M.both.supK M.left_supp.loK) h.supp).symm,
    loss,shortfall,q.hi_eq]
  rfl


variable {x y : Cut S}

theorem bill_inf (hx : Load s t P.base J x) (hy : Load s t P.base J y) :
    M.bill J (x ⊓ y) ≤ M.bill J x + M.bill J y := by
  rw [bill,convey,Ivl.cyl_inf hx.has hy.has M.pass.bare
    (M.besides_apart h (M.load_base h)) (M.besides_apart h hx.supp) (M.besides_apart h hy.supp)]
  exact defect_inf ..

theorem bill_sup (hx : Load s t P.base J x) (hy : Load s t P.base J y) :
    M.bill J (x ⊔ y) ≤ M.loss .one * J.rk + (M.bill J x + M.bill J y) := by
  rw [bill,convey,Ivl.cyl_sup _ M.pass.bare
    (M.besides_apart h hx.supp) (M.besides_apart h hy.supp),
    ← M.shortfall_aboard h]
  exact defect_sup _ _ (hx.has.cyl _) (hy.has.cyl _)

theorem bill_lip (hx : Load s t P.base J x) (hy : Load s t P.base J y) :
    M.bill J x ≤ M.bill J y + dist x y * M.mass := by
  have a := M.besides_apart h (M.load_base h)
  have b := M.besides_apart h hx.supp
  have c := M.besides_apart h hy.supp
  have d : dist (M.convey J x) (M.convey J y) = dist x y * M.mass := by
    rw [dist_eq_gap,convey,Ivl.gap_cyl hx.has hy.has M.pass.bare a b c,
      Ivl.gap_cyl hy.has hx.has M.pass.bare a c b, Ivl.rk_smul,dist_eq_gap,mass,add_mul]
  rw [← d]
  exact defect_lip ..

variable (hx : P.base.Has x) (hy : J.Has y) (sx : Supports s x) (sy : Supports t y)
include hx hy sx sy

theorem convey_corect :
    M.convey J (P.base.corect J x y) =
    (hall P g).corect J (M.lift .one x) y := by
  have p := M.bound.base.prod sx
  have q := h.supp.prod sy
  have r := (M.bound.base.smul g).prod (M.supp.smul g).loK
  have a := (M.sep h).apart p q
  have b := M.twins_sep.apart p r
  have c := (M.sep' h).apart r q
  have hz := M.quotient'.within.has_lo
  rw [M.lift_one hx,← Ivl.smul_lo,hall, Ivl.corect_assoc hx hz hy
    (M.bound.bare.smul _) h.bare b a c, Ivl.tensor_comm _ J,
    Ivl.corect_comm (g • P.base) J, ← Ivl.corect_assoc hx hy hz h.bare
      (M.bound.bare.smul _) a b c.symm]
  rw [convey,Ivl.cyl_eq (hx.corect hy),M.quotient'.hi_eq]
  rfl

theorem bill_corect :
    M.bill J (P.base.corect J x y) = M.toll .one x * J.hi.gap y := by
  have sep := M.across h
  have a := M.has_lift (a := .one) hx
  have l := M.left_quotient.within.has a
  have r := M.right_quotient.within.has (a.smul g)
  obtain ⟨sl,sr⟩ := M.lift_support hx sx
  have q := h.supp.prod (h.supp.hiK.prod sy)

  rw [bill,defect,M.convey_corect h hx hy sx sy,Cut.smul_corect,
    M.hall_smul, h.supp g h.fixed, sy g h.fixed, aboard, ← Ivl.rect_hi_right,
    Ivl.rect_inf_corect M.has J.has_hi l hy h.bare
      (sep.apart (M.hall_supp.prod (M.both.prod sl)) q).symm]
  have le : (hall P g).rect J M.D (J.hi ⊓ y) ≤
      (hall P g).corect J (g • M.lift .one x) y := by
    rw [inf_of_le_right hy.2,Ivl.rect_eq M.has hy h.bare (sep.apart M.hall_supp h.supp).symm,
      Ivl.corect_eq r hy]
    exact inf_le_right.trans le_sup_right
  rw [Cut.gap_eq,sup_assoc,sup_of_le_right le, ← Cut.gap_eq,
    Ivl.gap_rect_corect (M.has.inf l) J.has_hi r hy h.bare
      (sep.apart (M.hall_supp.prod ((M.both.infK sl).prod sr)) q).symm]
  rfl

end Mirror
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
