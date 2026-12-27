module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalAssoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm

/-!
# Associativity and graded commutativity of diagram Betti products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {k l : ℤ}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

namespace Sing

lemma tCupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c)) :
    (tCupWith p).Assoc (tCupWith r) (tCupWith s) (tCupWith t) :=
  fun X => cupWith_assoc (X := X) p r s t h

lemma tCup_assoc (R : Type) [CommRing R] :
    (tCup R).Assoc (tCup R) (tCup R) (tCup R) :=
  tCupWith_assoc _ _ _ _ mul_assoc

def tCommKWith (p : M →+ N →+ L) :
    (tCupWith p).Homotopy (tCupWith p.flip).flip where
  k X := commKWith X p
  deg {X} _ _ _ _ := deg_commKWith (X := X) p
  homotopy X := commKWith_homotopy (X := X) p
  natural f := pull_commKWith f.hom.continuous p

def tCommK (R : Type) [CommRing R] :
    (tCup R).Homotopy (tCup R).flip where
  k X := commK X R
  deg {X} _ _ _ _ := deg_commK (X := X)
  homotopy X := commK_homotopy (X := X)
  natural f := pull_commK f.hom.continuous

end Sing

namespace Theory.Pair

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

open Dia

variable {T U V : Theory C} {p : T.Pair U V} {q : U.Pair T V}

lemma Homotopy.ev_braiding [ProdCat C]
    (h : p.Homotopy q.flip) (D E : Dia C) (x y) :
    (braiding E D).hom.ev V (p.ev D E x y) = (q.ev E D).flip x y := by
  rw [h.ev_eq]
  exact q.ev_flip E D x y

lemma Homotopy.ev_braiding_pre [ProdCat C']
    (h : p.Homotopy q.flip) (F : C' ⥤ C) (D E : Dia C') (x y) :
    (braiding E D).hom.ev (V.pre F) ((p.pre F).ev D E x y) =
      ((q.pre F).ev E D).flip x y :=
  Homotopy.ev_braiding (q := q.pre F) (h.pre F) ..

end Theory.Pair

namespace Dia

open Sing

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable [ProdCat C] [ProdCat C'] [ProdCat C'']

lemma cupWithAlong_assoc (D E K : Dia C) (F : C ⥤ TopCat.{0})
    (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c)) (x y z) :
    (D.tensor E).cupWithAlong K F r (D.cupWithAlong E F p x y) z =
      ((associator D E K).hom.map F).B L'
        (D.cupWithAlong (E.tensor K) F t x (E.cupWithAlong K F s y z)) :=
  ((tCupWith_assoc p r s t h).pre F).ev D E K x y z

lemma cupAlong_assoc (D E K : Dia C) (F : C ⥤ TopCat.{0})
    (R : Type) [CommRing R] (x y z) :
    (D.tensor E).cupAlong K F R (D.cupAlong E F R x y) z =
      ((associator D E K).hom.map F).B R
        (D.cupAlong (E.tensor K) F R x (E.cupAlong K F R y z)) :=
  cupWithAlong_assoc D E K F _ _ _ _ mul_assoc x y z

lemma cupWith_assoc (D E K : Dia TopCat.{0})
    (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c)) (x y z) :
    (D.tensor E).cupWith K r (D.cupWith E p x y) z =
      (associator D E K).hom.B L'
        (D.cupWith (E.tensor K) t x (E.cupWith K s y z)) :=
  (tCupWith_assoc p r s t h).ev D E K x y z

lemma cup_assoc (D E K : Dia TopCat.{0})
    (R : Type) [CommRing R] (x y z) :
    (D.tensor E).cup K R (D.cup E R x y) z =
      (associator D E K).hom.B R
        (D.cup (E.tensor K) R x (E.cup K R y z)) :=
  (tCup_assoc R).ev D E K x y z

lemma cupWithAlong_comm (D E : Dia C) (F : C ⥤ TopCat.{0})
    (p : M →+ N →+ L) (x y) :
    ((braiding E D).hom.map F).B L (D.cupWithAlong E F p x y) =
      (E.cupWithAlong D F p.flip).flip x y :=
  (tCommKWith p).ev_braiding_pre F D E x y

lemma cupWithAlong_comm_deg (D E : Dia C) (F : C ⥤ TopCat.{0})
    (p : M →+ N →+ L) {x y}
    (hx : ((D.map F).B M).Deg k x) (hy : ((E.map F).B N).Deg l y) :
    ((braiding E D).hom.map F).B L (D.cupWithAlong E F p x y) =
      tw (k*l) (E.cupWithAlong D F p.flip y x) := by
  rw [cupWithAlong_comm, DG.Pair.flip_deg _ hx hy]

lemma cupAlong_comm (D E : Dia C) (F : C ⥤ TopCat.{0})
    (R : Type) [CommRing R] (x y) :
    ((braiding E D).hom.map F).B R (D.cupAlong E F R x y) =
      (E.cupAlong D F R).flip x y :=
  (tCommK R).ev_braiding_pre F D E x y

lemma cupAlong_comm_deg (D E : Dia C) (F : C ⥤ TopCat.{0})
    (R : Type) [CommRing R] {x y}
    (hx : ((D.map F).B R).Deg k x) (hy : ((E.map F).B R).Deg l y) :
    ((braiding E D).hom.map F).B R (D.cupAlong E F R x y) =
      tw (k*l) (E.cupAlong D F R y x) := by
  rw [cupAlong_comm, DG.Pair.flip_deg _ hx hy]

lemma cupWith_comm (D E : Dia TopCat.{0})
    (p : M →+ N →+ L) (x y) :
    (braiding E D).hom.B L (D.cupWith E p x y) =
      (E.cupWith D p.flip).flip x y :=
  (tCommKWith p).ev_braiding D E x y

lemma cupWith_comm_deg (D E : Dia TopCat.{0})
    (p : M →+ N →+ L) {x y}
    (hx : (D.B M).Deg k x) (hy : (E.B N).Deg l y) :
    (braiding E D).hom.B L (D.cupWith E p x y) =
      tw (k*l) (E.cupWith D p.flip y x) := by
  rw [cupWith_comm, DG.Pair.flip_deg _ hx hy]

lemma cup_comm (D E : Dia TopCat.{0})
    (R : Type) [CommRing R] (x y) :
    (braiding E D).hom.B R (D.cup E R x y) =
      (E.cup D R).flip x y :=
  (tCommK R).ev_braiding D E x y

lemma cup_comm_deg (D E : Dia TopCat.{0})
    (R : Type) [CommRing R] {x y}
    (hx : (D.B R).Deg k x) (hy : (E.B R).Deg l y) :
    (braiding E D).hom.B R (D.cup E R x y) =
      tw (k*l) (E.cup D R y x) := by
  rw [cup_comm, DG.Pair.flip_deg _ hx hy]

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
