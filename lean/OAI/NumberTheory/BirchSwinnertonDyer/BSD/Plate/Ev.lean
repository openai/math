module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Cohomology of diagrams

Shorthand `D.ev T` and wrapper API `f.ev T`, `α.ev D` for the cohomology
of evaluated morphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]

namespace Dia

abbrev ev (D : Dia C) (T : Theory C) : DG := (D.eval T).H

@[instance_reducible] def Hom.ev (f : D.Hom E k) (T : Theory C) :
    (E.ev T).Hom (D.ev T) k :=
  (f.eval T).H

namespace Hom

@[simp] lemma ev_cl (f : D.Hom E k) (T : Theory C) (x) (h : (E.eval T).Cycle x) :
    f.ev T ((E.eval T).cl x h) =
      (D.eval T).cl (f.eval T x) ((f.eval T).cycle h) :=
  DG.Hom.H_cl ..

lemma ev_linear (f : D.Hom E k) (T : Theory C) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] [T.Linear R] :
    (f.ev T).Linear R :=
  (f.eval_linear T R).H

@[simp] lemma ev_smul (f : D.Hom E k) [∀ X, Module R (T.obj X)] [T.Linear R] (r : R) (x) :
    f.ev T (r • x) = r • f.ev T x :=
  f.ev_linear T R r x

@[simp] lemma ev_id (D : Dia C) (T : Theory C) :
    D.id.ev T = (D.ev T).id := by simp [ev]

@[simp] lemma ev_seq (f : D.Hom E k) (g : E.Hom K l) (T : Theory C) :
    (f.seq g).ev T = ((f.ev T).compose (g.ev T)).cast (add_comm ..) := by simp [ev]

@[simp] lemma ev_rez (f : D.Hom E k) (l) (h : k = l) (T : Theory C) :
    (f.rez l h).ev T = (f.ev T).cast h := rfl

@[simp] lemma ev_post (f : D.Hom E k) (g : E ⟶ᵈ K) (T : Theory C) :
    (f ≫ᵈ g).ev T = (f.ev T).composeRight (g.ev T) := by simp [ev]

@[simp] lemma ev_pre (g : E.Hom K k) (f : D ⟶ᵈ E) (T : Theory C) :
    (g.pre f).ev T = (f.ev T).composeLeft (g.ev T) := by simp [ev]

lemma ev_map (f : D.Hom E k) (F : C ⥤ C') (T : Theory C') :
    (f.map F).ev T = f.ev (T.pre F) := rfl

@[simp] lemma ev_zero (T : Theory C) :
    (0 : D.Hom E k).ev T = 0 := by simp [ev]

@[simp] lemma ev_add (x y : D.Hom E k) (T : Theory C) :
    (x + y).ev T = x.ev T + y.ev T := by simp [ev]

@[simp] lemma ev_neg (x : D.Hom E k) (T : Theory C) :
    (-x).ev T = -x.ev T := by simp [ev]

@[simp] lemma ev_sub (x y : D.Hom E k) (T : Theory C) :
    (x - y).ev T = x.ev T - y.ev T := by simp [ev]

@[simp] lemma ev_nsmul (n : ℕ) (x : D.Hom E k) (T : Theory C) :
    (n • x).ev T = n • x.ev T := by
  simp [ev]
  exact _root_.map_nsmul DG.Hom.toH n (x.eval T)

@[simp] lemma ev_zsmul (n : ℤ) (x : D.Hom E k) (T : Theory C) :
    (n • x).ev T = n • x.ev T := by simp [ev]

lemma ev_sum {I : Type*} (s : Finset I) (f : I → D.Hom E k) (T : Theory C) :
    (∑ i ∈ s, f i).ev T = ∑ i ∈ s, (f i).ev T :=
  map_sum (AddMonoidHom.mk' (fun f : D.Hom E k => f.ev T) (fun _ _ => ev_add ..)) f s

end Hom

lemma ev_ofHom {X Y : C} (u : X ⟶ Y) (T : Theory C) :
    (ofHom u).ev T = (T.pull u).H := rfl

namespace Iso

variable (e : D.Iso E) (T : Theory C)

@[simp] lemma ev_hom_inv (x) :
    e.hom.ev T (e.inv.ev T x) = x := by
  rw [← DG.Hom.composeRight_apply, ← Hom.ev_post, e.hom_inv]
  simp

@[simp] lemma ev_inv_hom (x) :
    e.inv.ev T (e.hom.ev T x) = x :=
  e.symm.ev_hom_inv T x

lemma ev_bijective : Function.Bijective (e.hom.ev T) :=
  ⟨Function.LeftInverse.injective (e.ev_inv_hom T),
    Function.RightInverse.surjective (e.ev_hom_inv T)⟩

end Iso
end Dia

open Dia

namespace Theory.Hom

@[instance_reducible] def ev (α : T.Hom U k) (D : Dia C) : (D.ev T).Hom (D.ev U) k :=
  (α.eval D).H

variable (α : T.Hom U k)

@[simp] lemma ev_cl (D : Dia C) (x) (h : (D.eval T).Cycle x) :
    α.ev D ((D.eval T).cl x h) = (D.eval U).cl (α.eval D x) ((α.eval D).cycle h) :=
  DG.Hom.H_cl ..

lemma ev_of (X : C) : α.ev (of X) = (α.app X).H := rfl

lemma ev_pre (F : C' ⥤ C) (D : Dia C') :
    (α.pre F).ev D = α.ev (D.map F) := rfl

lemma ev_natural_tw (f : D.Hom E l) (x) :
    α.ev D (f.ev T x) = tw (k*l) (f.ev U (α.ev E x)) := by
  induction x using DG.H_induction
  simp [eval_natural_tw]
  rw [← DG.cl_tw]

lemma ev_natural (α : T.Hom U) (f : D.Hom E l) (x) :
    α.ev D (f.ev T x) = f.ev U (α.ev E x) := by
  simp [ev_natural_tw]

lemma ev_congr (β : T.Hom U k) (D : Dia C)
    (h : ∀ i x, α.app (D.X i) x = β.app (D.X i) x) :
    α.ev D = β.ev D :=
  congrArg DG.Hom.H (α.eval_congr β D h)

@[simp] lemma ev_id (T : Theory C) (D : Dia C) : T.id.ev D = (D.ev T).id := by simp [ev]

@[simp] lemma ev_cast (e : k = l) (D : Dia C) :
    (α.cast e).ev D = (α.ev D).cast e := by simp [ev]

@[simp] lemma ev_compose (β : U.Hom V l) (α : T.Hom U k) (D : Dia C) :
    (β.compose α).ev D = (β.ev D).compose (α.ev D) := by simp [ev]

@[simp] lemma ev_composeLeft (β : U.Hom V) (α : T.Hom U k) (D : Dia C) :
    (β.composeLeft α).ev D = (β.ev D).composeLeft (α.ev D) := by simp [ev]

@[simp] lemma ev_composeRight (β : U.Hom V k) (α : T.Hom U) (D : Dia C) :
    (β.composeRight α).ev D = (β.ev D).composeRight (α.ev D) := by simp [ev]

@[simp] lemma ev_comp (β : U.Hom V) (α : T.Hom U) (D : Dia C) :
    (β.comp α).ev D = (β.ev D).comp (α.ev D) := by simp [ev]


lemma Semilinear.ev [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)]
    [T.Linear R] [U.Linear S]
    {α : T.Hom U k} {σ : R →+* S} (h : α.Semilinear σ) (D : Dia C) :
    (α.ev D).Semilinear σ :=
  (h.eval D).H

lemma Linear.ev [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]
    [T.Linear R] [U.Linear R]
    {α : T.Hom U k} (h : α.Linear R) (D : Dia C) :
    (α.ev D).Linear R :=
  Semilinear.ev h D

end Theory.Hom

lemma Dia.ev_nat (D : Dia C) {F G : C ⥤ C'} (η : F ⟶ G) (T : Theory C') :
    (D.nat η).ev T = (T.nat η).ev D := rfl

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
