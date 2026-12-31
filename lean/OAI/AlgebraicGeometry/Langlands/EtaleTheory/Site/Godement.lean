module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Op
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Pi

/-! # The Godement operation -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory
open Coeff (Arrow)

namespace Site

variable (S : Site) {X Y Z : Spc}

namespace Godement

@[instance_reducible]
def obj (A : Coeff X) : Coeff X where
  val {U} u := Cx.pi (fun q : S.Pt U => (A.pull u).stalk S q.x)
  r u g := Cx.Pi.lift (fun q =>
    ((A.pull u).base S g rfl).comp (Cx.Pi.eval (q.map g)))
  laws.r_id u i x := funext fun q =>
    ((A.pull u).term i).base_id (x q)
  laws.r_r u f g i x := funext fun q =>
    ((A.pull u).term i).base_base f g rfl rfl (x ((q.map g).map f))

def unit (A : Coeff X) : A.Hom (obj S A) where
  app u := Cx.Pi.lift (fun q => (A.pull u).η S q.x)
  natural u g i x := funext fun _ =>
    ((A.pull u).term i).base_η g rfl x

variable {u : Y ⟶ X} {A : Coeff X} {B : Coeff Y}

def map (f : Arrow u A B) : Arrow u (obj S A) (obj S B) where
  app v := Cx.Pi.map (fun q => (f.hom.pull v).stalk S q.x)
  natural v g i x := funext fun q =>
    (f.hom.pull v).base_stalk g rfl i (x (q.map g))

lemma map_add (f g : Arrow u A B) : map S (f+g) = map S f + map S g := by
  apply Coeff.Hom.ext; funext V v
  apply Cx.Hom.ext; funext i
  apply AddMonoidHom.ext; intro x; funext q
  exact congrArg (fun k => (k.f i) (x q))
    ((S.stalk q.x).cxMap_add (f.hom.pull v) (g.hom.pull v))

lemma map_id (A : Coeff X) : map S (Arrow.id A) = Arrow.id (obj S A) := by
  apply Coeff.Hom.ext; funext V v
  apply Cx.Hom.ext; funext i
  apply AddMonoidHom.ext; intro x; funext q
  exact congrArg (fun k => (k.f i) (x q)) ((S.stalk q.x).cxMap_id (A.pull v))

lemma map_comp {v : Z ⟶ Y} {C : Coeff Z} (g : Arrow v B C) (f : Arrow u A B) :
    map S (g.comp f) = (map S g).comp (map S f) := by
  apply Coeff.Hom.ext; funext W w
  apply Cx.Hom.ext; funext i
  apply AddMonoidHom.ext; intro x; funext q
  exact congrArg (fun k => (k.f i) (x q))
    ((S.stalk q.x).cxMap_comp (g.hom.pull w) (f.hom.pull (w ≫ v)))

lemma cartesian {f : Arrow u A B} (h : f.Cartesian) : (map S f).Cartesian :=
  fun _ v i => Function.Bijective.piMap (fun q =>
    (f.hom.pull v).stalk_bijective S q.x i (fun M => h (M.u ≫ v) i))

lemma natural (f : Arrow u A B) :
    (map S f).comp (unit S A).arrow = (unit S B).arrow.comp f := by
  apply Coeff.Hom.ext; funext V v
  apply Cx.Hom.ext; funext i
  apply AddMonoidHom.ext; intro x; funext q
  exact (f.hom.pull v).stalk_germ (Nhd.self S q.x) i x

variable {A B C : Coeff X}

def pair (p : A.Pair B C) : (obj S A).Pair (obj S B) (obj S C) where
  app v := Cx.Pi.pair (fun q => (p.pull v).stalk S q.x)
  natural v g _ _ _ e x y := funext fun q =>
    (p.pull v).base_stalk g rfl e (x (q.map g)) (y (q.map g))

lemma compatible {A' B' C' : Coeff Y} {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : Arrow u A A'} {g : Arrow u B B'} {h : Arrow u C C'}
    (hc : p.Compatible p' f g h) :
    (pair S p).Compatible (pair S p') (map S f) (map S g) (map S h) :=
  fun _ v _ _ _ e x y => funext fun q =>
    (S.stalk q.x).cxPair_comm (Coeff.Pair.Comm.pull hc v) e (x q) (y q)

lemma unit_pair (p : A.Pair B C) :
    p.Comm (pair S p) (unit S A) (unit S B) (unit S C) :=
  fun _ v _ _ _ e x y => funext fun q =>
    (p.pull v).stalk_germ (Nhd.self S q.x) e x y

end Godement

/-- Godement operation: all discontinuous sections. -/
@[instance_reducible]
def G : Op where
  obj := Godement.obj S
  map := AddMonoidHom.mk' (Godement.map S) (Godement.map_add S)
  pair := Godement.pair S
  map_id := Godement.map_id S
  map_comp := Godement.map_comp S
  cartesian := Godement.cartesian S
  compatible := Godement.compatible S

def η : Op.identity.Hom S.G where
  app := Godement.unit S
  natural := Godement.natural S
  pair := Godement.unit_pair S

variable {A B C : Coeff X}

lemma G_qi {f : A.Hom B} (h : f.Local S) {u : Y ⟶ X} (hu : S.Chart u) :
    ((S.G.mapX f).app u).QI :=
  Cx.Pi.qi (fun q : S.Pt Y => (f.pull u).stalk S q.x) (h.pull hu)

lemma G_ses {f : A.Hom B} {g : B.Hom C} (h : Coeff.LocalSES S f g)
    {u : Y ⟶ X} (hu : S.Chart u) :
    Cx.SES ((S.G.mapX f).app u) ((S.G.mapX g).app u) :=
  Cx.Pi.ses (h.pull hu)

variable {S} {p : S.Probe} {x : S.space p ⟶ X}
variable (A) {u : Y ⟶ X} {v : Z ⟶ X}

/-- Coordinate projection on a chart. -/
def coord (hu : S.Chart u) (y : S.space p ⟶ Y) (e : y ≫ u = x) :
    ((S.G.obj A).val u).Hom (A.stalk S x) :=
  ((A.base S u e).inv (A.base_bijective S hu e)).comp (Cx.Pi.eval
    (A := fun q : S.Pt Y => (A.pull u).stalk S q.x) ⟨p,y⟩)

lemma base_coord (hu : S.Chart u) (y : S.space p ⟶ Y) (e : y ≫ u = x) (i) (s) :
    (A.base S u e).f i ((coord A hu y e).f i s) = s ⟨p,y⟩ :=
  (A.base S u e).f_inv (A.base_bijective S hu e) i (s ⟨p,y⟩)

lemma coord_res (hu : S.Chart u) (hv : S.Chart v) (g : Z ⟶ Y) (w : g ≫ u = v)
    (y : S.space p ⟶ Y) (e : y ≫ u = x)
    (z : S.space p ⟶ Z) (d : z ≫ v = x) (h : z ≫ g = y) (i) (s) :
    (coord A hv z d).f i (((S.G.obj A).res g w).f i s) = (coord A hu y e).f i s := by
  subst v y
  apply (A.base_bijective S hv d i).1
  rw [base_coord]
  have H (t) : ((A.pull u).base S g (y := z) rfl).f i ((A.base S u e).f i t) =
      (A.base S _ d).f i t := (A.term i).base_base u g e rfl t
  rw [← H, base_coord]
  rfl

variable {A} in
lemma coord_map (f : A.Hom B)
    (hu : S.Chart u) (y : S.space p ⟶ Y) (e : y ≫ u = x) (i) (s) :
    (coord B hu y e).f i (((S.G.mapX f).app u).f i s) =
      (f.stalk S x).f i ((coord A hu y e).f i s) := by
  apply (B.base_bijective S hu e i).1
  rw [base_coord, f.base_stalk, base_coord]
  rfl

lemma coord_η (M : S.Nhd x) (i) (s) :
    (coord A M.chart M.t M.w).f i (((S.η.app A).app M.u).f i s) =
      (A.germ M).f i s := by
  apply (A.base_bijective S M.chart M.w i).1
  rw [base_coord]
  have H := (A.term i).base_germ M.u M.w M (Nhd.self S M.t) (𝟙 M.U) rfl rfl s
  erw [Psh.res_id] at H
  exact H.symm

/-- On stalks, the Godement coaugmentation has a natural retraction. -/
def retract (x : S.space p ⟶ X) :
    ((S.G.obj A).stalk S x).Hom (A.stalk S x) :=
  ((S.G.obj A).colim S x).lift (fun M => coord A M.chart M.t M.w)
    (fun M N f => coord_res A M.chart N.chart f.map f.over M.t M.w N.t N.w f.under)

lemma retract_germ (M : S.Nhd x) (i) (s) :
    (retract A x).f i (((S.G.obj A).germ M).f i s) =
    (coord A M.chart M.t M.w).f i s := by
  rw [retract, CColim.lift_apply]

lemma retract_η (i) (s) :
    (retract A x).f i (((S.η.app A).stalk S x).f i s) = s := by
  obtain ⟨M,a,rfl⟩ := (A.colim S x i).rep s
  exact (congrArg ((retract A x).f i) ((S.η.app A).stalk_germ M i a)).trans
    ((retract_germ A M i _).trans (coord_η A M i a))

variable {A} in
lemma retract_map (f : A.Hom B) (i) (s) :
    (retract B x).f i (((S.G.mapX f).stalk S x).f i s) =
      (f.stalk S x).f i ((retract A x).f i s) := by
  obtain ⟨M,a,rfl⟩ := ((S.G.obj A).colim S x i).rep s
  rw [Coeff.Hom.stalk_germ, retract_germ, retract_germ, coord_map]

end Site
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
