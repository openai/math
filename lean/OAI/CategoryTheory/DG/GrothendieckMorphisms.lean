import OAI.CategoryTheory.DG.DGCat.Limits

/-!
We define the morphism complexes of the DG Grothendieck construction by summing over arrows of the
base.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace Descent

variable {A B C : DG.DGCat}

abbrev homComplex (A : DG.DGCat) (x y : A.Obj) := A.homComplex x y

abbrev compose {x y z : A.Obj} (f : homComplex A x y) (g : homComplex A y z) : homComplex A x z :=
  (A.comp x y z).e g f

scoped infixr:80 " ≫ₑ " => compose

theorem compose_assoc {w x y z : A.Obj}
    (f : homComplex A w x) (g : homComplex A x y) (h : homComplex A y z) :
    (f ≫ₑ g) ≫ₑ h = f ≫ₑ g ≫ₑ h := A.assoc' h g f

theorem compose_unit {x y : A.Obj} (f : homComplex A x y) :
    f ≫ₑ A.unit y = f := A.comp_id _

theorem unit_compose {x y : A.Obj} (f : homComplex A x y) :
    A.unit x ≫ₑ f = f := A.id_comp _

abbrev ObjEq (F : A ⟶ B) (x : A.Obj) (y : B.Obj) : Prop :=
  F.obj x = y

variable {x x' x'' : A.Obj} {y y' y'' : B.Obj} {z z' : C.Obj}
variable {F : A ⟶ B} {G : B ⟶ C}

theorem ObjEq.then {H : A ⟶ C} (e : F ≫ G = H)
    (h : ObjEq F x y) (k : ObjEq G y z) : ObjEq H x z := by
  cases e; cases h; cases k; rfl

theorem ObjEq.comp (h : ObjEq F x y) (k : ObjEq G y z) :
    ObjEq (F ≫ G) x z := h.then rfl k

theorem refl (F : A ⟶ B) (x : A.Obj) : ObjEq F x (F.obj x) := rfl

def mapHom (h : ObjEq F x y) (h' : ObjEq F x' y') :
    Hom (homComplex A x x') (homComplex B y y') :=
  h ▸ h' ▸ F.map x x'

theorem refl_mapHom (F : A ⟶ B) (x x' : A.Obj) :
    mapHom (refl F x) (refl F x') = F.map x x' := rfl

theorem mapHom_unit (h : ObjEq F x y) :
    mapHom h h (A.unit x) = B.unit y := by
  cases h; exact F.map_unit _

theorem mapHom_compose (h : ObjEq F x y) (h' : ObjEq F x' y') (h'' : ObjEq F x'' y'')
    (f : homComplex A x x') (g : homComplex A x' x'') :
    mapHom h h'' (f ≫ₑ g) = mapHom h h' f ≫ₑ mapHom h' h'' g := by
  cases h; cases h'; cases h''; exact F.map_comp _ _

theorem mapHom_then {H : A ⟶ C} (e : F ≫ G = H)
    (h : ObjEq F x y) (h' : ObjEq F x' y')
    (k : ObjEq G y z) (k' : ObjEq G y' z')
    (f : homComplex A x x') :
    mapHom k k' (mapHom h h' f) = mapHom (h.then e k) (h'.then e k') f := by
  cases e; cases h; cases h'; cases k; cases k'; rfl

theorem mapHom_comp
    (h : ObjEq F x y) (h' : ObjEq F x' y')
    (k : ObjEq G y z) (k' : ObjEq G y' z')
    (f : homComplex A x x') :
    mapHom k k' (mapHom h h' f) = mapHom (h.comp k) (h'.comp k') f :=
  mapHom_then rfl h h' k k' f

theorem mapHom_id {F : A ⟶ A} (e : F = 𝟙 A)
    (h : ObjEq F x x) (k : ObjEq F x' x') (f : homComplex A x x') :
    mapHom h k f = f := by cases e; rfl

theorem mapHom_ext {F' : A ⟶ B}
    (h : ∀ x, ObjEq F' x (F.obj x))
    (k : ∀ {x x'} (f : homComplex A x x'), F.map x x' f = mapHom (h x) (h x') f) : F = F' := by
  apply DGCat.DGFunctor.ext' (funext (fun x => (h x).symm))
  intro x x'
  have : HEq (mapHom (h x) (h x')) (F'.map x x') := by
    suffices ∀ y y' (e : ObjEq F' x y) (e' : ObjEq F' x' y'),
        HEq (mapHom e e') (F'.map x x') from this _ _ (h x) (h x')
    rintro _ _ rfl rfl
    rfl
  rw [CochainMap.eq_of_apply_eq (fun f => k f)]
  exact this

open Limits MonoidalCategory

/-- Degree-zero cycle. -/
abbrev Closed {A : DG.DGCat} {x y : A.Obj} (f : homComplex A x y) :=
  f ∈ (homComplex A x y).cx.cycles 0

theorem unit_closed (A : DG.DGCat) (x : A.Obj) : Closed (A.unit x) :=
  ⟨A.unit_deg, A.unit_closed _⟩

variable {I : Type} {W : I → Cochain} {X Y : Cochain}

theorem Sigma_desc (f : ∀ i, W i ⟶ X) (i : I) (x : W i) :
    Sigma.desc f (Sigma.ι W i x) = f i x :=
  congrArg (fun t : W i ⟶ X => t x) (Sigma.ι_comp_desc f i)

def pairDesc₁ (f : ∀ i, Pairing (W i) X Y) : Pairing (∐ W) X Y :=
  (product _ _).post (Cofan.IsColimit.desc
    (isColimitOfHasCoproductOfPreservesColimit (tensorRight X) W)
    (fun i => Tensor.lift (f i)))

def pairDesc₂ (f : ∀ i, Pairing X (W i) Y) : Pairing X (∐ W) Y :=
  (product _ _).post (Cofan.IsColimit.desc
    (isColimitOfHasCoproductOfPreservesColimit (tensorLeft X) W)
    (fun i => Tensor.lift (f i)))

theorem pairDesc₁_e (f : ∀ i, Pairing (W i) X Y) (i : I) (w : W i) (x : X) :
    (pairDesc₁ f).e (Sigma.ι W i w) x = (f i).e w x :=
  congrArg (fun t : W i ⊗ X ⟶ Y => t ((product _ _).e w x))
    (Cofan.IsColimit.fac
      (isColimitOfHasCoproductOfPreservesColimit (tensorRight X) W)
      (fun j => Tensor.lift (f j)) i)

theorem pairDesc₂_e (f : ∀ i, Pairing X (W i) Y) (i : I) (w : W i) (x : X) :
    (pairDesc₂ f).e x (Sigma.ι W i w) = (f i).e x w :=
  congrArg (fun t : X ⊗ W i ⟶ Y => t ((product _ _).e x w))
    (Cofan.IsColimit.fac
      (isColimitOfHasCoproductOfPreservesColimit (tensorLeft X) W)
      (fun j => Tensor.lift (f j)) i)

@[elab_as_elim] theorem sum_induction {p : (∐ W).V → Prop}
    (x : (∐ W).V) (zero : p 0) (atom : ∀ i (x : W i), p (Sigma.ι W i x))
    (add : ∀ x y, p x → p y → p (x+y)) : p x := by
  let S : Submodule ℂ (∐ W).V :=
    { carrier := {x | ∀ c : ℂ, p (c • x)}
      zero_mem' := fun c => by rwa [smul_zero]
      add_mem' := fun h k c => by rw [smul_add]; exact add _ _ (h c) (k c)
      smul_mem' := fun _ _ h c => by rw [smul_smul]; apply h }
  suffices x ∈ S by simpa using (show p ((1:ℂ) • x) from this 1)
  let q : Chains.vectors.obj (∐ W) ⟶ ModuleCat.of ℂ ((∐ W).V ⧸ S) := ModuleCat.ofHom S.mkQ
  have h : q = 0 := by
    apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit Chains.vectors W)
    intro i
    rw [comp_zero]
    ext y
    change S.mkQ (Sigma.ι W i y) = 0
    refine (Submodule.Quotient.mk_eq_zero S).mpr ?_
    intro c
    rw [← CochainMap.map_smul]
    apply atom
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact congrArg (fun (u : Chains.vectors.obj (∐ W) ⟶ ModuleCat.of ℂ ((∐ W).V ⧸ S)) => u.hom x) h

end Descent

open Limits Descent

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] (X : I ⥤ DG.DGCat)

abbrev TotalObj := Σ i, (X.obj i).Obj

abbrev homSummand (x y : TotalObj X) (a : x.1 ⟶ y.1) : Cochain :=
  homComplex (X.obj y.1) ((X.map a).obj x.2) y.2

def homSum (x y : TotalObj X) : Cochain := ∐ homSummand X x y

/-- Inject along a step. -/
def incl {i j : I} {a : i ⟶ j} {x : (X.obj i).Obj} {s : (X.obj j).Obj}
    (h : ObjEq (X.map a) x s) (y : (X.obj j).Obj) :
    Hom (homComplex (X.obj j) s y) (homSum X ⟨i, x⟩ ⟨j, y⟩) :=
  h ▸ (show homSummand X ⟨i, x⟩ ⟨j, y⟩ a ⟶ homSum X ⟨i, x⟩ ⟨j, y⟩ from Sigma.ι _ a)

variable {i j k : I} {a : i ⟶ j} {b : j ⟶ k} {x : (X.obj i).Obj}
  {s y : (X.obj j).Obj} {t u z : (X.obj k).Obj}

theorem comp_objEq (h : ObjEq (X.map a) x s) (k' : ObjEq (X.map b) s t) :
    ObjEq (X.map (a ≫ b)) x t :=
  h.then (X.map_comp a b).symm k'

theorem id_objEq (x : (X.obj i).Obj) : ObjEq (X.map (𝟙 i)) x x := by
  rw [X.map_id]; rfl

theorem incl_congr {a' : i ⟶ j} (ae : a = a') (h : ObjEq (X.map a) x s)
    (h' : ObjEq (X.map a') x s) (y : (X.obj j).Obj) :
    incl X h y = incl X h' y := by cases ae; rfl

def composeSummands
    (h : ObjEq (X.map a) x s) (hb : ObjEq (X.map b) y u)
    (hb' : ObjEq (X.map b) s t) (z : (X.obj k).Obj) :
    Pairing (homComplex (X.obj k) u z) (homComplex (X.obj j) s y)
      (homSum X ⟨i, x⟩ ⟨k, z⟩) :=
  (((X.obj k).comp _ _ _).arg₂ (mapHom hb' hb)).post
    (incl X (comp_objEq X h hb') z)

def compose (x y z : TotalObj X) : Pairing (homSum X y z) (homSum X x y) (homSum X x z) :=
  pairDesc₁ (W := homSummand X y z) fun b =>
    pairDesc₂ (W := homSummand X x y) fun _ =>
      composeSummands X (refl _ _) (refl _ _) (refl (X.map b) _) z.2

theorem compose_incl
    (h : ObjEq (X.map a) x s) (hb : ObjEq (X.map b) y u)
    (hb' : ObjEq (X.map b) s t)
    (f : homComplex (X.obj j) s y) (g : homComplex (X.obj k) u z) :
    (DGGrothendieck.compose X _ _ _).e (incl X hb z g) (incl X h y f)
      = incl X (comp_objEq X h hb') z (mapHom hb' hb f ≫ₑ g) := by
  cases h; cases hb; cases hb'
  unfold DGGrothendieck.compose
  unfold incl
  dsimp only
  erw [pairDesc₁_e, pairDesc₂_e]
  rfl

@[elab_as_elim] theorem ind_homSum (x y : TotalObj X)
    {motive : homSum X x y → Prop}
    (f : homSum X x y)
    (atom : ∀ (a : x.1 ⟶ y.1) (r : homSummand X x y a),
      motive (incl X (refl (X.map a) x.2) y.2 r))
    (zero : motive 0)
    (add : ∀ f g, motive f → motive g → motive (f+g)) :
    motive f :=
  sum_induction f zero atom add

def identity (x : TotalObj X) : homSum X x x :=
  incl X (id_objEq X x.2) x.2 ((X.obj x.1).unit x.2)

theorem identity_after (x y : TotalObj X) (f : homSum X x y) :
    (DGGrothendieck.compose X _ _ _).e (identity X y) f = f := by
  induction f using ind_homSum with
  | zero => rw [map_zero]
  | add _ _ hf hg => rw [map_add,hf,hg]
  | atom a f =>
    unfold identity
    rw [compose_incl X _ _ (id_objEq X _), mapHom_id (X.map_id _), compose_unit]
    rw [incl_congr X (Category.comp_id _) _ (refl _ _)]

theorem identity_before (x y : TotalObj X) (f : homSum X x y) :
    (DGGrothendieck.compose X _ _ _).e f (identity X x) = f := by
  induction f using ind_homSum with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add _ _ hf hg => rw [map_add, LinearMap.add_apply,hf,hg]
  | atom a f =>
    unfold identity
    rw [compose_incl X _ _ (refl _ _), mapHom_unit, unit_compose]
    rw [incl_congr X (Category.id_comp _) _ (refl _ _)]

theorem compose_assoc (x y z w : TotalObj X)
    (f : homSum X x y) (g : homSum X y z) (r : homSum X z w) :
    (DGGrothendieck.compose X _ _ _).e r ((DGGrothendieck.compose X _ _ _).e g f) =
      (DGGrothendieck.compose X _ _ _).e ((DGGrothendieck.compose X _ _ _).e r g) f := by
  induction f using ind_homSum with
  | zero => simp only [map_zero]
  | add _ _ hf hf' => simp only [map_add,hf,hf']
  | atom a f =>
  induction g using ind_homSum with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add _ _ hg hg' => simp only [map_add,LinearMap.add_apply,hg,hg']
  | atom b g =>
  induction r using ind_homSum with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add _ _ hr hr' => simp only [map_add,LinearMap.add_apply,hr,hr']
  | atom c r =>
  rw [compose_incl X _ _ (refl _ _), compose_incl X _ _ (refl _ _),
      compose_incl X _ _ (refl _ _),
      compose_incl X _ _ (comp_objEq X (refl (X.map b) _) (refl (X.map c) _))]
  rw [mapHom_compose _ (refl _ _), Descent.compose_assoc, mapHom_then (X.map_comp b c).symm]

  congr 1
  rw [incl_congr X (Category.assoc _ _ _) _
    (comp_objEq X (refl _ _) (comp_objEq X (refl _ _) (refl _ _)))]

end DGGrothendieck

/-- Grothendieck dg category on a diagram. -/
@[reducible] def DGGrothendieck {I : Type} [SmallCategory I] (X : I ⥤ DG.DGCat) : DG.DGCat where
  Obj := DGGrothendieck.TotalObj X
  homComplex := DGGrothendieck.homSum X
  comp := DGGrothendieck.compose X
  assoc' := fun _ _ _ => DGGrothendieck.compose_assoc X _ _ _ _ _ _ _
  units := {
    u := DGGrothendieck.identity X
    deg := fun x => (DGGrothendieck.incl X (DGGrothendieck.id_objEq X _) _).preservesDegree (X.obj x.1).unit_deg
    d := fun x =>
      ((DGGrothendieck.incl X (DGGrothendieck.id_objEq X _) _).maps_cycles
        (show (X.obj x.1).unit x.2 ∈ ((X.obj x.1).homComplex x.2 x.2).cx.cycles 0
          from ⟨(X.obj x.1).unit_deg, (X.obj x.1).unit_closed _⟩)).2
    after := DGGrothendieck.identity_after X
    before := DGGrothendieck.identity_before X }

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] (X : I ⥤ DG.DGCat)

/-- Fiber inclusion. -/
@[reducible] def fiberIncl (i : I) : X.obj i ⟶ DGGrothendieck X where
  obj x := ⟨i, x⟩
  map x y := incl X (id_objEq X x) y
  map_unit _ := rfl
  map_comp := by
    intro x y z g f
    change _ = (DGGrothendieck.compose X ⟨i, x⟩ ⟨i, y⟩ ⟨i, z⟩).e _ _
    erw [compose_incl X _ _ (id_objEq X _), mapHom_id (X.map_id _)]
    erw [incl_congr X (Category.comp_id _) _ (id_objEq X x)]

variable {i j k : I} {a : i ⟶ j} {b : j ⟶ k}
  {x x' : (X.obj i).Obj} {y y' : (X.obj j).Obj} {z : (X.obj k).Obj}

/-- Canonical lift over a base arrow, to named target. -/
def transition (h : ObjEq (X.map a) x y) :
    homComplex (DGGrothendieck X) ⟨i, x⟩ ⟨j, y⟩ :=
  incl X h y ((X.obj j).unit y)

theorem transition_closed (h : ObjEq (X.map a) x y) :
    Closed (transition X h) :=
  (incl X h y).maps_cycles (unit_closed _ _)

theorem transition_idObjEq (x : (X.obj i).Obj) :
    transition X (id_objEq X x) = (DGGrothendieck X).unit ⟨i, x⟩ := rfl

theorem transition_comp (h : ObjEq (X.map a) x y) (k' : ObjEq (X.map b) y z) :
    transition X h ≫ₑ transition X k' = transition X (comp_objEq X h k') := by
  change (DGGrothendieck.compose X _ _ _).e (transition X k') (transition X h) = _
  unfold transition
  rw [compose_incl X _ _ k', mapHom_unit, compose_unit]

theorem transition_fiberIncl (h : ObjEq (X.map a) x y) (g : homComplex (X.obj j) y y') :
    transition X h ≫ₑ (fiberIncl X j).map y y' g = incl X h y' g := by
  change (DGGrothendieck.compose X _ _ _).e (incl X (id_objEq X y) y' g) (transition X h) = _
  unfold transition
  rw [compose_incl X _ _ (id_objEq X y), mapHom_unit, unit_compose]
  rw [incl_congr X (Category.comp_id _) _ h]

theorem transition_natural (h : ObjEq (X.map a) x y) (h' : ObjEq (X.map a) x' y')
    (f : homComplex (X.obj i) x x') :
    (fiberIncl X i).map x x' f ≫ₑ transition X h' =
      transition X h ≫ₑ (fiberIncl X j).map y y' (mapHom h h' f) := by
  rw [transition_fiberIncl]
  change (DGGrothendieck.compose X _ _ _).e (transition X h') (incl X (id_objEq X x) x' f) = _
  unfold transition
  rw [compose_incl X _ _ h, compose_unit]
  rw [incl_congr X (Category.id_comp _) _ h]

end DGGrothendieck

end

end OAI.CategoryTheory.DG
