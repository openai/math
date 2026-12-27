module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd

/-!
# External products and vectors

Products on controlled categories and virtual projectives are vectorial.
Span preservation here concerns raw, supported raw and virtual projectives.
In categories strict on matrices these products have strict pointwise entry
formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
section

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C D E : Control R}

namespace Proj.Relabel
variable {X Y Z : Proj C} (r : Relabel X Y)

def preMatrix {m} (a : MF R m Y.n) : MF R m X.n :=
  fun i => Matrix.of (fun z x => a i z (r.e i x))

theorem preMatrix_eq {m} (a : MF R m Y.n) : r.preMatrix a = a * r.perm := by
  ext i z x; exact (MF.mul_insert_apply (fun i => r.e i) ..).symm

def preRep (a : Rep Y Z) : Rep X Z where
  mat := r.preMatrix a.mat
  good := by rw [preMatrix_eq]; exact a.good.mul r.good_perm
  right := by
    rw [preMatrix_eq, MF.mul_assoc, ← mat_eq₂, mat_eq₁, ← MF.mul_assoc]
    exact a.right.mul_right r.good_perm
  left := by rw [preMatrix_eq, ← MF.mul_assoc]; exact a.left.mul_right r.good_perm

/-- Optimized precomposition along relabeling. -/
def pre : (Y ⟶ Z) → (X ⟶ Z) :=
  Hom.lift (fun a => (r.preRep a).arrow) (by
    intro a b h
    rw [Rep.arrow_eq_iff]
    change C.Rel (r.preMatrix _) (r.preMatrix _)
    rw [preMatrix_eq, preMatrix_eq]
    exact h.mul_right r.good_perm)

theorem pre_arrow (a : Rep Y Z) : r.pre a.arrow = (r.preRep a).arrow := Hom.lift_arrow ..

theorem pre_eq (f : Y ⟶ Z) : r.pre f = r.hom ≫ f := by
  induction f using Hom.induction with
  | _ a =>
    symm
    rw [pre_arrow, hom, Rep.arrow_comp_arrow, Rep.arrow_eq_iff]
    change C.Rel _ (r.preMatrix _)
    rw [preMatrix_eq]; exact r.pre_rep _

theorem mat_pre [C.Exact] (f : Y ⟶ Z) : (r.pre f).mat = r.preMatrix f.mat := by
  induction f using Hom.induction
  rw [pre_arrow, Rep.mat_arrow, Rep.mat_arrow]; rfl

end Proj.Relabel

namespace Kronecker
open Proj

variable (K : Kronecker C D E)

def unitRelabel : Relabel (one E) (K.obj (one C) (one D)) where
  e _ := (Equiv.prodPUnit _).symm
  natural i _ _ := show (1 : R i) * 1 = 1 from mul_one _

instance : Vec.Prod K.biAdd where
  iso := K.unitRelabel.iso
  op v w := Vec.mk (K.unitRelabel.pre (K.map v.hom w.hom))
  law _ _ := Relabel.pre_eq ..

variable {X : Proj C} {Y : Proj D}

theorem vec_prod [E.Exact] (v : Vec X) (w : Vec Y) (i x y) :
    (Vec.prod K.biAdd v w).hom.mat i (x,y) () =
      v.hom.mat i x () * w.hom.mat i y () := by
  change (K.unitRelabel.pre (K.map v.hom w.hom)).mat _ _ _ = _
  rw [Relabel.mat_pre, mat_map]; rfl


theorem prod_hom (v : Vec X) (w : Vec Y) :
    (Vec.prod K.biAdd v w).hom = K.unitRelabel.hom ≫ K.map v.hom w.hom :=
  Relabel.pre_eq ..

set_option backward.isDefEq.respectTransparency false in
theorem vec_braid (L : Kronecker D C E) (v : Vec X) (w : Vec Y) :
    (Vec.prod K.biAdd v w).ap (K.braid L _ _).hom = Vec.prod L.biAdd w v := by
  apply Vec.ext
  erw [Vec.hom_ap, prod_hom, prod_hom, Category.assoc, braid_natural,
    ← Category.assoc, Relabel.hom_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem vec_runit (t : Reindex C (fun i => i) E) (v : Vec X) :
    (Vec.prod K.biAdd v Vec.one).ap (K.runit t _).hom = Vec.push t.functor v := by
  apply Vec.ext
  erw [Vec.hom_ap, prod_hom, Vec.hom_one, Category.assoc, K.runit_natural t v.hom,
    ← Category.assoc, Relabel.hom_comp]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
theorem vec_lunit (t : Reindex D (fun i => i) E) (w : Vec Y) :
    (Vec.prod K.biAdd Vec.one w).ap (K.lunit t _).hom = Vec.push t.functor w := by
  apply Vec.ext
  erw [Vec.hom_ap, prod_hom, Vec.hom_one, Category.assoc, K.lunit_natural t w.hom,
    ← Category.assoc, Relabel.hom_comp]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
theorem vec_assoc {F G T : Control R} {Z : Proj F}
    (L : Kronecker E F T) (M : Kronecker D F G) (N : Kronecker C G T)
    (u : Vec X) (v : Vec Y) (w : Vec Z) :
    (Vec.prod L.biAdd (Vec.prod K.biAdd u v) w).ap (K.assoc L M N _ _ _).hom =
      Vec.prod N.biAdd u (Vec.prod M.biAdd v w) := by
  apply Vec.ext
  have left := L.map_comp K.unitRelabel.hom (K.map u.hom v.hom)
    (Relabel.refl _).hom w.hom
  have right := N.map_comp (Relabel.refl _).hom u.hom M.unitRelabel.hom (M.map v.hom w.hom)
  rw [Relabel.kron_hom, Relabel.refl_hom, Category.id_comp] at left right
  erw [Vec.hom_ap, prod_hom, prod_hom, prod_hom, prod_hom, left, right,
    Category.assoc, Category.assoc, K.assoc_natural L M N]
  simp only [← Category.assoc, Relabel.hom_comp]
  rfl

end Kronecker
end

open SharedCat
variable {R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']

instance (μ : BiAdd (Raw R) (Raw R') (Raw R'')) [Vec.Prod μ] :
    Vec.SpanProd μ where
  map h k := Vec.FiniteSpan.prod h k μ

instance {S : Subring R} {T : Subring R'} {U : Subring R''}
    (μ : BiAdd (RawOver S) (RawOver T) (RawOver U)) [Vec.Prod μ] :
    Vec.SpanProd μ where
  map h k := Vec.FiniteSpan.prod h k μ

namespace VP

variable {I : Type} {L : Plot R} {b : Budget I} {S T U : I → Subring R}
  (h : ∀ i, Cross (S i) (T i) (U i))

def tensorVectorIso :
    vunit (VP L b U) ≅ (tensor h).obj (vunit _) (vunit _) where
  hom := {
    raw := fun i => (Vec.prodIso (h i).kron.biAdd).hom.raw
    over := fun i => (Vec.prodIso (h i).kron.biAdd).hom.raw_over
    good := (good_iff_concrete unit_isConcrete (unit_isConcrete.tensor h unit_isConcrete) _).mpr (by
      apply Plot.Good.bit ((Budget.Fits.one _).mul (.one _)) (.one _)
      intro i x y
      exact .inr (show (1 : R) * 1 = 1 from mul_one _))
  }
  inv := {
    raw := fun i => (Vec.prodIso (h i).kron.biAdd).inv.raw
    over := fun i => (Vec.prodIso (h i).kron.biAdd).inv.raw_over
    good := (good_iff_concrete (unit_isConcrete.tensor h unit_isConcrete) unit_isConcrete _).mpr (by
      apply Plot.Good.bit (.one _) ((Budget.Fits.one _).mul (.one _))
      intro i x y
      exact .inr rfl)
  }
  hom_inv_id := Hom.ext fun i => congrArg Proj.Hom.raw (Vec.prodIso (h i).kron.biAdd).hom_inv_id
  inv_hom_id := Hom.ext fun i => congrArg Proj.Hom.raw (Vec.prodIso (h i).kron.biAdd).inv_hom_id

variable {X : VP L b S} {Y : VP L b T}

def tensorVectorAt (v : Vec X) (w : Vec Y) (i : I) :
    Vec (((tensor h).obj X Y).overObj i) :=
  Vec.prod (h i).kron.biAdd (Vec.push (evalOver i) v) (Vec.push (evalOver i) w)

theorem tensorVectorAt_raw (v : Vec X) (w : Vec Y) (i : I) :
    (tensorVectorAt h v w i).hom.raw = ((tensorVectorIso h).hom ≫ (tensor h).map v.hom w.hom).raw i :=
  congrArg Proj.Hom.raw (Vec.hom_prod _ (Vec.push (evalOver i) v) (Vec.push (evalOver i) w))

instance : Vec.Prod (tensor (L := L) (b := b) h) where
  iso := tensorVectorIso h
  op v w := Vec.mk {
    raw := fun i => (tensorVectorAt h v w i).hom.raw
    over := fun i => (tensorVectorAt h v w i).hom.raw_over
    good := by rw [funext (tensorVectorAt_raw h v w)]; exact Hom.good _
  }
  law v w := Hom.ext (tensorVectorAt_raw h v w)

theorem vec_prod (v : Vec X) (w : Vec Y) (i x y) :
    ((Vec.prod (tensor h) v w).hom.raw i).matrix (x,y) () =
      (v.hom.raw i).matrix x () * (w.hom.raw i).matrix y () := rfl

theorem evalOver_prod (v : Vec X) (w : Vec Y) (i) :
    Vec.push (evalOver i) (Vec.prod (tensor h) v w) =
      Vec.prod (h i).kron.biAdd (Vec.push (evalOver i) v) (Vec.push (evalOver i) w) := rfl

theorem Hits.prod {X' : VP L b S} {Y' : VP L b T} {p : X' ⟶ X} {q : Y' ⟶ Y} {s t}
    (hp : Hits p s) (hq : Hits q t) :
    Hits ((tensor h).map p q) (Set.image2 (Vec.prod (tensor h)) s t) := by
  intro i x
  obtain ⟨v,hv,σ,e⟩ := hp i (fun n => (x n).1)
  obtain ⟨w,hw,τ,d⟩ := hq (fun n => i (σ n)) (fun n => (x (σ n)).2)
  refine ⟨_,⟨_,hv,_,hw,rfl⟩,τ.trans σ,fun n => ?_⟩
  apply Vec.ext
  apply Proj.Hom.ext_matrix
  ext ⟨a,b⟩ _
  exact congrArg₂ (· * ·)
    (congrArg (fun u => u.hom.matrix a ()) (e (τ n)))
    (congrArg (fun u => u.hom.matrix b ()) (d n))

instance : Vec.SpanProd (tensor (L := L) (b := b) h) where
  map := by
    rintro X Y s t ⟨W,p,q,k,e,hp⟩ ⟨W',p',q',k',e',hp'⟩
    exact ⟨_,(tensor h).map p p',(tensor h).map q q',k.tensor h k',
      by rw [← BiAdd.map_comp, e, e', BiAdd.map_id], hp.prod h hp'⟩

end VP
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
