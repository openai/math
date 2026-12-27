module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Wire.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Quizzes.Quiz
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic

/-!
# Hom matrices

Evaluate the Hom complex from a test to a net (in an abelian category):
terms are finite products (one factor per slot);
matrices use arrows, scalars, differential.
This construction gives ordinary Hom complexes upon viewing on modules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

namespace Wire

variable {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]
  {A B : Test J R}
  {X Y : Net J R D} {a b : J} {i j n m : ℤ}
  {S : Type*} [Ring S] {F : D ⥤ ModuleCat.{v} S} [F.Additive] {Z : Big.{u,v} J R}

open Quizzes BSD.SharedCat

section
variable (A X)

abbrev factors (n : ℤ) (s : A.cells.Slots) := obj X (s.i+n) s.a

/-- The term of the net Hom complex. -/
def term (n : ℤ) : D := sumObj (factors A X n)

def coords (n : ℤ) : Parts (factors A X n) (term A X n) := parts _

abbrev proj (n : ℤ) (s : A.cells.Slots) := (coords A X n).π s

/-- Evaluation at an element of the test: linear combination of values at slots. -/
def atEl (h : i+n=j) (x : T A.obj i a) : term A X n ⟶ obj X j a := by
  subst j
  exact ((A.cells.basis i a).repr x).sum fun p r =>
    proj A X n p.slot ≫ edge X _ p.e ≫ times X _ _ r

def dRow (h : n+1=m) (s : A.cells.Slots) : term A X n ⟶ obj X (s.i+m) s.a :=
  (proj A X n s ≫ diff X _ _ _) -
    sign n • atEl A X (by omega) (δ A.obj _ (s.i+1) (A.cells.gen s))

def dTerm (n m : ℤ) : term A X n ⟶ term A X m :=
  if h : n+1=m then (coords A X m).lift (dRow A X h) else 0
end

def preTerm (u : B.obj ⟶ A.obj) (X : Net J R D) (n : ℤ) : term A X n ⟶ term B X n :=
  (coords _ _ _).lift fun s => atEl A X rfl (ap u _ (B.cells.gen s))

def postTerm (A : Test J R) (f : Arrow X Y) (n : ℤ) : term A X n ⟶ term A Y n :=
  (coords _ _ _).lift fun s => proj A X n s ≫ f.atTerm _ _

@[reassoc] lemma postTerm_proj (f : Arrow X Y) (n : ℤ) (s : A.cells.Slots) :
    postTerm A f n ≫ proj A Y n s = proj A X n s ≫ f.atTerm _ _ := by
  rw [postTerm, proj, Parts.lift_π]

namespace View
variable (v : View F X Z)

def see (x : F.obj (term A X n)) : C A.obj Z n :=
  A.cells.assign fun s => v.el _ _ (F.map (proj A X n s) x)

omit [F.Additive] in
lemma ev (x : F.obj (term A X n)) (s : A.cells.Slots) :
    A.cells.ev s (v.see x) = v.el _ _ (F.map (proj A X n s) x) :=
  Cells.ev_assign ..

lemma bijective_see : Bijective (v.see (A:=A) (n:=n)) := by
  have b := coords_bijective ((coords A X n).map F)
  constructor
  · intro x y h
    apply b.1
    funext s
    exact (v.el _ _).injective ((v.ev x s).symm.trans (by rw [h,v.ev]; rfl))
  · intro z
    obtain ⟨x,hx⟩ := b.2 fun s => (v.el _ _).symm (A.cells.ev s z)
    exact ⟨x,A.cells.ext fun s => (v.ev x s).trans
      ((v.el _ _).eq_symm_apply.mp (congrFun hx s))⟩

def equiv (A : Test J R) (n : ℤ) : F.obj (term A X n) ≃+ C A.obj Z n where
  __ := Equiv.ofBijective _ v.bijective_see
  map_add' x y := by
    change v.see (x+y) = v.see x + v.see y
    exact A.cells.ext fun s => by rw [map_add,ev,ev,ev,map_add,map_add]

def point (x : F.obj (term A X n)) : (term A X n ⟶ obj X i a) →+ T Z i a where
  toFun f := v.el _ _ (F.map f x)
  map_zero' := by rw [F.map_zero]; exact map_zero (v.el i a)
  map_add' f g := by rw [F.map_add]; exact map_add (v.el i a) (F.map f x) (F.map g x)

lemma point_apply (x : F.obj (term A X n)) (f : term A X n ⟶ obj X i a) :
    v.point x f = v.el _ _ (F.map f x) := rfl

lemma eval_atEl (x : F.obj (term A X n)) (h : i+n=j) (y : T A.obj i a) :
    v.point x (atEl A X h y) = (v.see x).v i j h y := by
  subst j
  refine Eq.trans ?_ (congrArg _ ((A.cells.basis i a).linearCombination_repr y))
  simp only [atEl]
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [point_apply,F.map_comp,F.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,
    v.times_el,v.edge_el,← v.ev x p.slot,map_smul,A.cells.basis_eq,(v.see x).nat]
  rfl

lemma see_zero : v.see (0 : F.obj (term A X n)) = 0 := map_zero (v.equiv A n)

lemma see_d (m : ℤ) (x : F.obj (term A X n)) :
    v.see (F.map (dTerm A X n m) x) = C.d m (v.see x) := by
  by_cases h : n+1=m
  swap; · rw [dTerm,_root_.dite_eq_right h,F.map_zero,C.d_shape h]; exact v.see_zero
  refine A.cells.ext fun s => ?_
  rw [ev, ← ModuleCat.comp_apply, ← F.map_comp,dTerm,_root_.dite_eq_left h,proj,Parts.lift_π]
  change v.point x _ = (C.d m _).v s.i _ rfl (A.cells.gen s)
  rw [dRow,map_sub,map_zsmul,v.eval_atEl,C.d_v h,point_apply,F.map_comp,
    ModuleCat.comp_apply,v.diff_el,← v.ev]
  rfl

lemma see_pre (u : B.obj ⟶ A.obj) (x : F.obj (term A X n)) :
    v.see (F.map (preTerm u X n) x) = C.pre u (v.see x) := by
  refine B.cells.ext fun s => ?_
  rw [ev, ← ModuleCat.comp_apply, ← F.map_comp,preTerm,proj,Parts.lift_π]
  exact v.eval_atEl ..

omit [F.Additive] in
lemma see_post_of {Z' : Big.{u,v} J R}
    (w : View F Y Z') (f : Arrow X Y) (g : Z ⟶ Z')
    (h : ∀ i a x, w.el i a (F.map (f.atTerm i a) x) = ap g i (v.el i a x))
    (x : F.obj (term A X n)) :
    w.see (F.map (postTerm A f n) x) = C.post g (v.see x) := by
  refine A.cells.ext fun s => ?_
  rw [ev, ← ModuleCat.comp_apply, ← F.map_comp, postTerm_proj, Cells.ev_post, ev,
    F.map_comp, ModuleCat.comp_apply, h]

variable (F) in
lemma see_post (f : Arrow X Y) (x : F.obj (term A X n)) :
    (glass F Y).see (F.map (postTerm A f n) x) =
      C.post (arrow F f) ((glass F X).see x) :=
  see_post_of _ _ _ _ (fun _ _ _ => rfl) _

end View

lemma check (F : D ⥤ ModuleCat.{v} S) [F.Additive] [F.Faithful]
    {M : D} {f g : M ⟶ term A X n}
    (h : ∀ x, (glass F X).see (F.map f x) = (glass F X).see (F.map g x)) : f = g := by
  apply F.map_injective
  ext x
  exact (glass F X).bijective_see.1 (h x)

lemma d_d (A : Test J R) (X : Net J R D) (n m l : ℤ) :
    dTerm A X n m ≫ dTerm A X m l = 0 := by
  refine check (FM.embedding D) fun x => ?_
  rw [Functor.map_comp,ModuleCat.comp_apply, View.see_d,View.see_d,C.dd,Functor.map_zero]
  exact View.see_zero _ |>.symm

lemma pre_d (u : B.obj ⟶ A.obj) (X : Net J R D) (n m : ℤ) :
    preTerm u X n ≫ dTerm B X n m = dTerm A X n m ≫ preTerm u X m := by
  refine check (FM.embedding D) fun x => ?_
  simp only [Functor.map_comp,ModuleCat.comp_apply,View.see_d,View.see_pre,C.d_pre]

lemma post_d (A : Test J R) (f : Arrow X Y) (n m : ℤ) :
    postTerm A f n ≫ dTerm A Y n m = dTerm A X n m ≫ postTerm A f m := by
  refine check (FM.embedding D) fun x => ?_
  simp only [Functor.map_comp,ModuleCat.comp_apply,View.see_d,View.see_post,C.d_post]

lemma square (u : B.obj ⟶ A.obj) (f : Arrow X Y) (n : ℤ) :
    preTerm u X n ≫ postTerm B f n = postTerm A f n ≫ preTerm u Y n := by
  refine check (FM.embedding D) fun x => ?_
  simp only [Functor.map_comp,ModuleCat.comp_apply,View.see_post,View.see_pre]
  ext; rfl

/-- Matrix Hom complex in the wire category. -/
def bundle (A : Test J R) (X : Net J R D) : CochainComplex D ℤ where
  X := term A X
  d := dTerm A X
  shape _ _ h := _root_.dite_eq_right h
  d_comp_d' _ _ _ _ _ := d_d ..

def before (u : B.obj ⟶ A.obj) (X : Net J R D) : bundle A X ⟶ bundle B X where
  f := preTerm u X
  comm' _ _ _ := pre_d ..

def after (A : Test J R) (f : Arrow X Y) : bundle A X ⟶ bundle A Y where
  f := postTerm A f
  comm' _ _ _ := post_d ..

@[reassoc] lemma commute (u : B.obj ⟶ A.obj) (f : Arrow X Y) :
    before u X ≫ after B f = after A f ≫ before u Y := by
  ext
  exact square ..

def View.cross (v : View F X Z) (A : Test J R) :
    Cross ((extend F).obj (bundle A X)) (maps A.obj Z) where
  atTerm := v.equiv A
  comm _ _ _ := v.see_d ..

lemma quasi (A : Test J R) (f : Arrow X Y) (h : QE f.map) : QuasiIso (after A f) := by
  let E := FM.embedding D
  apply (quasiIso_map_iff_of_preservesHomology _ E).mp
  apply (((glass E X).cross A).quasi ((glass E Y).cross A)
    ((extend E).map (after A f)) (mapsPost A.obj (arrow E f))
    (fun _ _ => View.see_post ..)).mpr
  exact A.cells.kproj A.cells.semifree (arrow_QE _ _ h)

/-! Compatibility with additive functors. -/

variable (W : D ⥤ E) [W.Additive]

def push (X : Net J R D) : Net J R E :=
  ⟨X.diag ⋙ extend W, (pushEnd ((Functor.whiskeringRight J _ _).obj (extend W)) _).comp X.act⟩

def link (A : Test J R) (X : Net J R D) (n : ℤ) :
    W.obj (term A X n) ≅ term A (push W X) n :=
  ((coords A X n).map W).diagIso (coords _ _ _) (fun _ => Iso.refl _)

@[reassoc] lemma link_proj (s : A.cells.Slots) :
    (link W A X n).hom ≫ proj A (push W X) n s = W.map (proj A X n s) := by
  have h := ((coords A X n).map W).diag_π (coords A (push W X) n) (fun _ => 𝟙 _) s
  exact h.trans (Category.comp_id _)

variable {G : E ⥤ ModuleCat.{v} S}

def View.back (v : View G (push W X) Z) : View (W ⋙ G) X Z where
  el := v.el
  edge_el := v.edge_el
  diff_el := v.diff_el
  times_el := v.times_el

lemma see_link (v : View G (push W X) Z) (x : G.obj (W.obj (term A X n))) :
    v.see (G.map (link W A X n).hom x) = (View.back W v).see x := by
  refine A.cells.ext fun s => ?_
  rw [View.ev,View.ev, ← ModuleCat.comp_apply, ← G.map_comp, link_proj]
  rfl

lemma link_d (A : Test J R) (X : Net J R D) (n m : ℤ) :
    (link W A X n).hom ≫ dTerm A (push W X) n m =
      W.map (dTerm A X n m) ≫ (link W A X m).hom := by
  refine check (FM.embedding E) fun x => ?_
  rw [Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,
    View.see_d,see_link,see_link]
  exact (View.see_d ..).symm

lemma link_pre (u : B.obj ⟶ A.obj) (X : Net J R D) (n : ℤ) :
    (link W A X n).hom ≫ preTerm u (push W X) n =
      W.map (preTerm u X n) ≫ (link W B X n).hom := by
  refine check (FM.embedding E) fun x => ?_
  rw [Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,
    View.see_pre,see_link,see_link]
  exact (View.see_pre ..).symm

def linkIso (A : Test J R) (X : Net J R D) :
    (extend W).obj (bundle A X) ≅ bundle A (push W X) :=
  Hom.isoOfComponents (link W A X) (fun _ _ _ => link_d ..)

@[reassoc] lemma link_comm (u : B.obj ⟶ A.obj) (X : Net J R D) :
    (extend W).map (before u X) ≫ (linkIso W B X).hom =
      (linkIso W A X).hom ≫ before u (push W X) := by
  ext
  exact (link_pre ..).symm

lemma proj_ext {D' : D} {f g : D' ⟶ term A X n}
    (h : ∀ s, f ≫ proj A X n s = g ≫ proj A X n s) : f = g :=
  (coords A X n).π_ext h

lemma link_after (A : Test J R) (f : Arrow X Y)
    (g : Arrow (push W X) (push W Y))
    (h : ∀ i a, W.map (f.atTerm i a) = g.atTerm i a) :
    (extend W).map (after A f) ≫ (linkIso W A Y).hom =
      (linkIso W A X).hom ≫ after A g := by
  ext n
  change W.map (postTerm A f n) ≫ (link W A Y n).hom =
    (link W A X n).hom ≫ postTerm A g n
  refine proj_ext (fun s => ?_)
  rw [Category.assoc, Category.assoc, link_proj, postTerm_proj, link_proj_assoc]
  erw [← W.map_comp, postTerm_proj, W.map_comp, h]

lemma after_square {X' Y' : Net J R D} (A : Test J R)
    (f : Arrow X Y) (g : Arrow Y Y') (p : Arrow X X') (q : Arrow X' Y')
    (h : f.map ≫ g.map = p.map ≫ q.map) :
    after A f ≫ after A g = after A p ≫ after A q := by
  ext n
  change postTerm A f n ≫ postTerm A g n = postTerm A p n ≫ postTerm A q n
  refine proj_ext (fun s => ?_)
  rw [Category.assoc, Category.assoc, postTerm_proj, postTerm_proj,
    postTerm_proj_assoc, postTerm_proj_assoc]
  exact congrArg (_ ≫ ·) (congr_hom (NatTrans.congr_app h _) _)

end Wire
end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
