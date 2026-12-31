module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.PaletteProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix

/-!
# Tensoring two mirror comparisons

The two gauge quotients tensor; similarly for the cuts D defining
the comparison. This file forms the product and identifies the
transport problem on a generator. On a cylinder in P ⊗ Q (e.g. a
generator from P lifted), or more generally on a corectangle, both
left and right target predicates are themselves corectangles in
terms of the two separate transport problems.

We also set up bookkeeping for supports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open scoped Pointwise

variable {S : Space} {P Q : Palette S} {g : Sym} {s t : Set Wire}

structure Sep (s t : Set Wire) : Prop where
  here : Local s
  there : Local t
  disj : Disjoint s t

theorem Sep.apart {α β : Type*} [SMul Sym α] [SMul Sym β] {x : α} {y : β}
    (h : Sep s t) (hx : Supports s x) (hy : Supports t y) : Apart x y :=
  ⟨_,_,h.here,h.there,hx,hy,h.disj⟩

structure Joint (g : Sym) (s t : Set Wire) : Prop extends Sep s t where
  twin : Twin g (s ∪ t)

namespace Joint

variable (j : Joint g s t)
include j

theorem ac : Sep s (g • s) :=
  ⟨j.here,j.here.smul g,(j.twin.subset Set.subset_union_left).away⟩

theorem bd : Sep t (g • t) :=
  ⟨j.there,j.there.smul g,(j.twin.subset Set.subset_union_right).away⟩


theorem ad : Sep s (g • t) :=
  ⟨j.here,j.there.smul g,
    j.twin.away.mono Set.subset_union_left (Set.image_mono Set.subset_union_right)⟩

theorem bc : Sep t (g • s) :=
  ⟨j.there,j.here.smul g,
    j.twin.away.mono Set.subset_union_right (Set.image_mono Set.subset_union_left)⟩

theorem cd : Sep (g • s) (g • t) :=
  ⟨j.here.smul g,j.there.smul g,
    Set.disjoint_image_of_injective (MulAction.injective g) j.disj⟩

theorem crosses : Sep (s ∪ g • s) (t ∪ g • t) :=
  ⟨j.here.union j.cd.here,j.there.union j.cd.there,
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨j.disj,j.ad.disj⟩,
        Set.disjoint_union_right.mpr ⟨j.bc.disj.symm,j.cd.disj⟩⟩⟩

end Joint

@[simp] theorem base_product (P Q : Palette S) :
    (P.product Q).base = P.base ⊗ᵥ Q.base := rfl

theorem hall_product (j : Joint g s t) (p : Bound P s) (q : Bound Q t) :
    hall (P.product Q) g = hall P g ⊗ᵥ hall Q g := by
  have a := p.base
  have b := q.base
  have c := a.smul g
  have d := b.smul g
  rw [hall,base_product,Ivl.smul_tensor]
  exact Ivl.tensor_exchange q.bare (p.bare.smul g) (q.bare.smul g)
    (j.apart a b) (j.ac.apart a c) (j.ad.apart a d)
    (j.bc.apart b c) (j.bd.apart b d) (j.cd.apart c d)

namespace Mirror

variable (M : Mirror P g s) (N : Mirror Q g t)
section
include M

theorem hall_supp : Supports (s ∪ g • s) (hall P g) :=
  (M.bound.base.mono Set.subset_union_left).tensorI
    ((M.bound.base.smul g).mono Set.subset_union_right)

theorem hall_bare : (hall P g).Bare :=
  M.bound.bare.tensor (M.bound.bare.smul g)

theorem hall_smul : g • hall P g = hall P g := by
  rw [hall,Ivl.smul_tensor,M.twin.square M.bound.base,Ivl.tensor_comm]

end
variable (j : Joint g s t)

def product (M : Mirror P g s) (N : Mirror Q g t) (j : Joint g s t) :
    Mirror (P.product Q) g (s ∪ t) where
  bound := M.bound.product N.bound
  twin := j.twin
  B := M.B ⊗ᵥ N.B
  quotient := M.quotient.tensor N.quotient
  supp :=
    (M.supp.mono Set.subset_union_left).tensorI
      (N.supp.mono Set.subset_union_right)
  D := (hall P g).rect (hall Q g) M.D N.D
  has := by
    rw [hall_product j M.bound N.bound]
    exact M.has.rect N.has
  both := by
    rw [Set.smul_set_union, Set.union_assoc, Set.union_left_comm t,
      ← Set.union_assoc s]
    exact (M.hall_supp.mono Set.subset_union_left).rectK
      (N.hall_supp.mono Set.subset_union_right)
      (M.both.mono Set.subset_union_left)
      (N.both.mono Set.subset_union_right)

theorem mass_product :
    (M.product N j).mass = M.mass * N.mass :=
  Ivl.rk_tensor N.bare (j.apart M.supp N.supp).symm

theorem foot_product :
    (M.product N j).B.lo = P.base.corect Q.base M.B.lo N.B.lo := by
  change (M.B ⊗ᵥ N.B).lo = _
  rw [Ivl.tensor_lo,M.quotient.hi_eq,N.quotient.hi_eq]
  rfl

theorem block_product :
    (M.product N j).block .one = (hall P g).rect (hall Q g) M.D N.D := rfl

theorem lift_product {X Y} (x : Gen P .one X) (y : Gen Q .one Y) :
    (M.product N j).lift .one (P.base.corect Q.base X Y) =
      (hall P g).corect (hall Q g) (M.lift .one X) (N.lift .one Y) := by
  have hx : P.base.Has X := x.has
  have hy : Q.base.Has Y := y.has
  rw [lift_one _ (hx.corect hy), lift_one _ hx, lift_one _ hy,
    foot_product, Cut.smul_corect,base_product,Ivl.smul_tensor]
  have a := M.bound.base.prod (M.bound.gen x)
  have b := N.bound.base.prod (N.bound.gen y)
  have c := (M.bound.base.smul g).prod (M.supp.loK.smul g)
  have d := (N.bound.base.smul g).prod (N.supp.loK.smul g)
  exact Ivl.corect_exchange hx hy
    (M.quotient.within.has_lo.smul g)
    (N.quotient.within.has_lo.smul g)
    N.bound.bare (M.bound.bare.smul g) (N.bound.bare.smul g)
    (j.apart a b) (j.ac.apart a c) (j.ad.apart a d)
    (j.bc.apart b c) (j.bd.apart b d) (j.cd.apart c d)

end Mirror
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
