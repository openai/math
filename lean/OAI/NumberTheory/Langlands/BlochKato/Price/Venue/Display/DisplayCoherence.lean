module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.GA.SGUnit

/-!
# Coherence from wires

Given a display for a draft, construct the coherence operations of
a site. These are determined by their action on wires, which is
given exactly by coherence isomorphisms of the original category.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display

open scoped Ac
variable {O : Type} [CommRing O]
variable {C : Venue O} {D : Draft O} (S : Display C D)
variable {X Y Z : C}

-- Glue each coherence over the cover by wires.

def left : Glue S.cover (D.t D.e) id where
  mulF x y := by rw [D.tt, D.idem D.obj_e]
  mulG _ _ := rfl
  m i := S.draw (S.join S.one i.2) i.2 (tLUnit _).hom
  n i := S.draw i.2 (S.join S.one i.2) (tLUnit _).inv
  nm i := by simp only [cover, mul, IsoA.hom_inv, ← S.unit, tensor, tMap_aid]
  mn i := by simp only [cover, mul, IsoA.inv_hom, id_eq]
  natural i j x l r := by
    obtain ⟨f, rfl⟩ := S.full j.2 i.2 x l r
    simp only [← S.unit, tensor, id_eq, mul, tLUnit_nat]

def right : Glue S.cover (fun x => D.t x D.e) id where
  mulF x y := by rw [D.tt, D.idem D.obj_e]
  mulG _ _ := rfl
  m i := S.draw (S.join i.2 S.one) i.2 (tRUnit _).hom
  n i := S.draw i.2 (S.join i.2 S.one) (tRUnit _).inv
  nm i := by simp only [cover, mul, IsoA.hom_inv, ← S.unit, tensor, tMap_aid]
  mn i := by simp only [cover, mul, IsoA.inv_hom, id_eq]
  natural i j x l r := by
    obtain ⟨f, rfl⟩ := S.full j.2 i.2 x l r
    simp only [← S.unit, tensor, id_eq, mul, tRUnit_nat]

def braid : Glue (S.cover.prod S.cover)
    (fun z => D.t z.1 z.2) (fun z => D.t z.2 z.1) where
  mulF _ _ := D.tt ..
  mulG _ _ := D.tt ..
  m i := S.draw (S.join i.1.2 i.2.2) (S.join i.2.2 i.1.2) (tBraid _ _).hom
  n i := S.draw (S.join i.2.2 i.1.2) (S.join i.1.2 i.2.2) (tBraid _ _).hom
  nm i := by simp only [cover, Cover.prod, mul, tensor, tMap_aid, tSymmetry]
  mn i := by simp only [cover, Cover.prod, mul, tensor, tMap_aid, tSymmetry]
  natural i j z l r := by
    obtain ⟨x, y⟩ := z
    obtain ⟨f, rfl⟩ := S.full j.1.2 i.1.2 x (congrArg Prod.fst l) (congrArg Prod.fst r)
    obtain ⟨g, rfl⟩ := S.full j.2.2 i.2.2 y (congrArg Prod.snd l) (congrArg Prod.snd r)
    simp only [tensor, mul, tBraid_nat]

def assoc : Glue (S.cover.prod (S.cover.prod S.cover))
    (fun z => D.t (D.t z.1 z.2.1) z.2.2)
    (fun z => D.t z.1 (D.t z.2.1 z.2.2)) where
  mulF x y := by rw [D.tt, D.tt]; rfl
  mulG x y := by rw [D.tt, D.tt]; rfl
  m i := S.draw (S.join (S.join i.1.2 i.2.1.2) i.2.2.2)
    (S.join i.1.2 (S.join i.2.1.2 i.2.2.2)) (tAssoc _ _ _).hom
  n i := S.draw (S.join i.1.2 (S.join i.2.1.2 i.2.2.2))
    (S.join (S.join i.1.2 i.2.1.2) i.2.2.2) (tAssoc _ _ _).inv
  nm i := by simp only [cover, Cover.prod, mul, tensor, tMap_aid, IsoA.hom_inv]
  mn i := by simp only [cover, Cover.prod, mul, tensor, tMap_aid, IsoA.inv_hom]
  natural i j w l r := by
    obtain ⟨x, y, z⟩ := w
    obtain ⟨f, rfl⟩ := S.full j.1.2 i.1.2 x (congrArg Prod.fst l) (congrArg Prod.fst r)
    obtain ⟨g, rfl⟩ := S.full j.2.1.2 i.2.1.2 y
      (congrArg (·.2.1) l) (congrArg (·.2.1) r)
    obtain ⟨h, rfl⟩ := S.full j.2.2.2 i.2.2.2 z
      (congrArg (·.2.2) l) (congrArg (·.2.2) r)
    simp only [tensor, mul, tAssoc_nat]

def L := S.left.diag₁ (D.t D.e).isLinear
def Linv := S.left.symm.diag₁ LinearMap.id.isLinear
def R := S.right.diag₁ (D.t.flip D.e).isLinear
def Rinv := S.right.symm.diag₁ LinearMap.id.isLinear
def B := S.braid.diag₂ (fun y => (D.t.flip y).isLinear) (fun x => (D.t x).isLinear)
def A := S.assoc.diag₃
  (fun y z => ((D.t.flip z).comp (D.t.flip y)).isLinear)
  (fun x z => ((D.t.flip z).comp (D.t x)).isLinear)
  (fun x y => (D.t (D.t x y)).isLinear)
def Ainv := S.assoc.symm.diag₃
  (fun y z => (D.t.flip (D.t y z)).isLinear)
  (fun x z => ((D.t x).comp (D.t.flip z)).isLinear)
  (fun x y => ((D.t x).comp (D.t y)).isLinear)

theorem swapDiag :
    S.braid.symm.diag = fun z => S.B z.2 z.1 := by
  funext z
  obtain ⟨i, h⟩ := (S.cover.prod S.cover).units z
  rw [S.braid.symm.left z i h.1]
  change _ = S.braid.diag (z.2, z.1)
  exact (S.braid.left (z.2, z.1) (i.2, i.1) (congrArg Prod.swap h.1)).symm

-- Coherences on wires.

theorem L_draw (i : S.Wire X) :
    S.L (S.draw i i (aid X)) = S.draw (S.join S.one i) i (tLUnit _).hom := by
  refine (S.left.left _ ⟨X, i⟩ (S.idem i)).trans ?_
  simp only [left, ← S.unit, tensor, tMap_aid, mul, Mor.aid_seq]

theorem R_draw (i : S.Wire X) :
    S.R (S.draw i i (aid X)) = S.draw (S.join i S.one) i (tRUnit _).hom := by
  refine (S.right.left _ ⟨X, i⟩ (S.idem i)).trans ?_
  simp only [right, ← S.unit, tensor, tMap_aid, mul, Mor.aid_seq]

theorem B_draw (i : S.Wire X) (j : S.Wire Y) :
    S.B (S.draw i i (aid X)) (S.draw j j (aid Y)) =
    S.draw (S.join i j) (S.join j i) (tBraid _ _).hom := by
  refine (S.braid.left (S.draw i i (aid X), S.draw j j (aid Y))
    (⟨X, i⟩, ⟨Y, j⟩) (Prod.ext (S.idem i) (S.idem j))).trans ?_
  simp only [braid, tensor, tMap_aid, mul, Mor.aid_seq]

theorem A_draw (i : S.Wire X) (j : S.Wire Y) (k : S.Wire Z) :
    S.A (S.draw i i (aid X)) (S.draw j j (aid Y)) (S.draw k k (aid Z)) =
    S.draw (S.join (S.join i j) k) (S.join i (S.join j k)) (tAssoc _ _ _).hom := by
  refine (S.assoc.left (S.draw i i (aid X), S.draw j j (aid Y), S.draw k k (aid Z))
    (⟨X, i⟩, ⟨Y, j⟩, ⟨Z, k⟩) (Prod.ext (S.idem i) (Prod.ext (S.idem j) (S.idem k)))).trans ?_
  simp only [assoc, tensor, tMap_aid, mul, Mor.aid_seq]

theorem triangle {x y} (hx : D.Obj x) (hy : D.Obj y) :
    D.t x (S.L y) * S.A x D.e y = D.t (S.R x) y := by
  obtain ⟨X, i, rfl⟩ := S.covers hx
  obtain ⟨Y, j, rfl⟩ := S.covers hy
  simp only [← S.unit, L_draw, R_draw, A_draw, tensor, mul, tTriangle]

theorem Le : S.L D.e = D.e :=
  (congrArg _ S.unit.symm).trans ((S.L_draw _).trans S.unitor)

theorem unit_eq : tLUnit (tUnit C) = tRUnit (tUnit C) :=
  GA.lUnit_one (G := C.ac.core)

theorem braid_eq :
    (tBraid (tUnit C) (tUnit C)).hom = aid _ := by
  let U := tUnit C
  have h : (tBraid U U).hom ≫ₐ (tLUnit U).hom = (tRUnit U).hom :=
    congrArg IsoA.hom (GA.braid_lUnit (G := C.ac.core) U)
  replace h := congrArg (· ≫ₐ (tLUnit U).inv) h
  rw [← unit_eq, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] at h
  exact h

theorem Re : S.R D.e = D.e := by
  refine (congrArg _ S.unit.symm).trans ((S.R_draw _).trans ?_)
  rw [← unit_eq, unitor]

theorem Be : S.B D.e D.e = D.e := by
  conv_lhs => rw [← S.unit, B_draw, braid_eq]
  simpa only [tensor, tMap_aid] using
    (show D.t (S.draw S.one S.one (aid _)) (S.draw S.one S.one (aid _)) = D.e by
      rw [unit, D.te])

theorem Ae : S.A D.e D.e D.e = D.e := by
  have a := S.assoc.fl (D.e, D.e, D.e) (D.e, D.e, D.e)
  change D.t D.e (D.t D.e D.e) * S.A D.e D.e D.e =
    S.A (D.e*D.e) (D.e*D.e) (D.e*D.e) at a
  rw [D.idem D.obj_e, D.te, D.te] at a
  simpa only [Le, Re, D.te, a] using S.triangle D.obj_e D.obj_e

def site : Site O where
  toDraft := D
  L := S.L
  Linv := S.Linv
  Rho := S.R
  Rinv := S.Rinv
  B := S.B
  A := S.A
  Ainv := S.Ainv
  left := S.left.between
  right := S.right.between
  assoc := S.assoc.between
  braid := by
    have h := S.braid.between
    rw [S.swapDiag] at h
    exact h
  triangle := S.triangle
  pentagon hx hy hz hw := by
    obtain ⟨x, i, rfl⟩ := S.covers hx
    obtain ⟨y, j, rfl⟩ := S.covers hy
    obtain ⟨z, k, rfl⟩ := S.covers hz
    obtain ⟨w, l, rfl⟩ := S.covers hw
    simp only [tensor, tMap_aid, A_draw, mul, tPentagon]
  hexagon hx hy hz := by
    obtain ⟨x, i, rfl⟩ := S.covers hx
    obtain ⟨y, j, rfl⟩ := S.covers hy
    obtain ⟨z, k, rfl⟩ := S.covers hz
    simp only [tensor, tMap_aid, A_draw, B_draw, mul, tHexagon]
  Le := S.Le
  Re := S.Re
  Be := S.Be
  Ae := S.Ae

end OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display
