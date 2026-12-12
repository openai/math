import OAI.CategoryTheory.DG.GrothendieckMorphisms

/-!
Lax cocones of DG functors define functors out of the DG Grothendieck construction.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! ## Grothendieck construction and cones -/

open Limits

namespace Descent

variable {A B C : DG.DGCat}
variable {x x' x'' : A.Obj}

/-- Identity arrow. -/
inductive IsEqUnit : {x x' : A.Obj} → homComplex A x x' → Prop
 | refl (x : A.Obj) : IsEqUnit (A.unit x)

/-- Identity arrow to transported target. -/
def eqUnit (e : x = x') : homComplex A x x' :=
  e.rec (motive := fun y _ => homComplex A x y) (A.unit x)

theorem eqUnit_ok (e : x = x') : IsEqUnit (eqUnit e) := by cases e; exact .refl x

variable {F : A ⟶ B} {y y' : B.Obj}
variable {f : homComplex A x x'}

theorem IsEqUnit.closed (h : IsEqUnit f) : Closed f := by cases h; exact unit_closed _ _

theorem IsEqUnit.eq (h : IsEqUnit f) : x = x' := by cases h; rfl

theorem IsEqUnit.out (h : IsEqUnit f) : f = eqUnit h.eq := by cases h; rfl

theorem IsEqUnit.uniq {f' : homComplex A x x'} (h : IsEqUnit f) (h' : IsEqUnit f') : f = f' :=
  h.out.trans h'.out.symm

theorem IsEqUnit.compose {g : homComplex A x' x''} (h : IsEqUnit f) (k : IsEqUnit g) :
    IsEqUnit (f ≫ₑ g) := by cases h; rwa [unit_compose]

theorem IsEqUnit.mapHom (h : IsEqUnit f) (e : ObjEq F x y) (e' : ObjEq F x' y') :
    IsEqUnit (mapHom e e' f) := by
  cases e; cases e'; cases h
  rw [mapHom_unit]; exact .refl _

theorem IsEqUnit.map (h : IsEqUnit f) (F : A ⟶ B) : IsEqUnit (F.map _ _ f) :=
  h.mapHom (Descent.refl F _) (Descent.refl F _)

theorem eqUnit_slide {g : homComplex B y y'} {l : homComplex B (F.obj x) y}
    {r : homComplex B (F.obj x') y'}
    (hl : IsEqUnit l) (hr : IsEqUnit r) :
    F.map _ _ f ≫ₑ r = l ≫ₑ g ↔
    mapHom (F := F) hl.eq hr.eq f = g := by
  cases hl; cases hr
  rw [compose_unit, unit_compose]
  rfl

-- Precompose chain map.
def pre {f : homComplex A x x'} (hf : Closed f) (x'' : A.Obj) :
    Hom (homComplex A x' x'') (homComplex A x x'') where
  map := (A.comp x x' x'').e.flip f
  preservesDegree := @fun i g hg => add_zero i ▸ (A.comp x x' x'').deg hg hf.1
  comm g := by
    change (A.comp _ _ _).e _ _ = (homComplex A x x'').d ((A.comp _ _ _).e g f)
    rw [Pairing.deriv, show (homComplex A x x').d f = 0 from hf.2, map_zero, add_zero]

end Descent

open Descent

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] (X : I ⥤ DG.DGCat)
variable {i j k : I}

structure Lax (B : DG.DGCat) where
  leg (i : I) : X.obj i ⟶ B
  component {i j : I} {a : i ⟶ j} {x : (X.obj i).Obj} {y : (X.obj j).Obj}
    (h : ObjEq (X.map a) x y) :
    homComplex B ((leg i).obj x) ((leg j).obj y)
  closed {i j : I} {a : i ⟶ j} {x y} (h : ObjEq (X.map a) x y) : Closed (component h)
  id_objEq {i : I} (x : (X.obj i).Obj) : component (DGGrothendieck.id_objEq X x) = B.unit _
  comp_objEq {i j k : I} {a : i ⟶ j} {b : j ⟶ k} {x y z}
    (h : ObjEq (X.map a) x y) (k' : ObjEq (X.map b) y z) :
    component h ≫ₑ component k' = component (DGGrothendieck.comp_objEq X h k')
  nat {i j : I} {a : i ⟶ j} {x x' y y'}
    (h : ObjEq (X.map a) x y) (h' : ObjEq (X.map a) x' y')
    (f : homComplex (X.obj i) x x') :
    (leg i).map _ _ f ≫ₑ component h' = component h ≫ₑ (leg j).map _ _ (mapHom h h' f)

variable {X} {B C : DG.DGCat}

namespace Lax

variable (L : Lax X B)

def action (x y : TotalObj X) :
    homSum X x y ⟶ homComplex B ((L.leg _).obj x.2) ((L.leg _).obj y.2) :=
  Sigma.desc (f := homSummand X x y) (fun a =>
    (pre (L.closed (refl (X.map a) x.2)) _).comp ((L.leg _).map _ y.2))

theorem action_incl {a : i ⟶ j} {x s y}
    (h : ObjEq (X.map a) x s) (g : homComplex (X.obj j) s y) :
    L.action _ _ (incl X h y g) = L.component h ≫ₑ (L.leg j).map _ _ g := by
  cases h
  unfold action incl
  dsimp only
  erw [Sigma_desc]
  rfl

@[reducible] def lift : DGGrothendieck X ⟶ B where
  obj x := (L.leg _).obj x.2
  map := L.action
  map_unit x := by
    change L.action _ _ (incl X (DGGrothendieck.id_objEq X x.2) _ _) = _
    rw [action_incl, L.id_objEq, unit_compose, (L.leg _).map_unit]
  map_comp := by
    intro x y z g f
    change L.action _ _ ((DGGrothendieck.compose X _ _ _).e g f) = _
    induction g using ind_homSum with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | atom b g =>
    induction f using ind_homSum with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | atom a f =>
    rw [compose_incl X _ _ (refl _ _), action_incl, action_incl, action_incl]
    change _ = _ ≫ₑ _
    rw [Descent.compose_assoc, ← Descent.compose_assoc (((L.leg _).map _ _) f),
        L.nat (refl (X.map b) _)]
    rw [← Descent.compose_assoc, ← Descent.compose_assoc, L.comp_objEq]
    rw [Descent.compose_assoc]
    congr 1
    exact (L.leg _).map_comp _ _

theorem lift_leg (i : I) : fiberIncl X i ≫ L.lift = L.leg i := by
  refine mapHom_ext (fun _ => rfl) ?_
  intro x y f
  change L.action _ _ (incl X (DGGrothendieck.id_objEq X x) y f) = (L.leg i).map x y f
  rw [action_incl, L.id_objEq, unit_compose]

theorem lift_transition {a : i ⟶ j} {x y} (h : ObjEq (X.map a) x y) :
    L.lift.map _ _ (transition X h) = L.component h := by
  change L.action _ _ (incl X h y ((X.obj j).unit y)) = _
  rw [action_incl, (L.leg _).map_unit, compose_unit]

end Lax

theorem ext {F G : DGGrothendieck X ⟶ B}
    (leg : ∀ i, fiberIncl X i ≫ F = fiberIncl X i ≫ G)
    (step_eq : ∀ {i j : I} {a : i ⟶ j} {x y}
      (h : ObjEq (X.map a) x y)
      (p : ObjEq G ⟨i, x⟩ (F.obj ⟨i, x⟩)) (q : ObjEq G ⟨j, y⟩ (F.obj ⟨j, y⟩)),
      F.map _ _ (transition X h) = mapHom p q (transition X h)) :
    F = G := by
  have e (x : TotalObj X) : ObjEq G x (F.obj x) :=
    congrArg (fun K : X.obj x.1 ⟶ B => K.obj x.2) (leg x.1).symm
  apply mapHom_ext e
  rintro ⟨i, x⟩ ⟨j, y⟩ f
  induction f using ind_homSum with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | atom a g =>
    rw [← transition_fiberIncl]
    rw [← refl_mapHom]
    rw [mapHom_compose _ (refl F _), mapHom_compose (e _) (e _)]
    rw [refl_mapHom, step_eq _ (e _) (e _)]
    congr 1

    exact ((mapHom_then (leg j).symm (refl _ _) (refl _ _) (e _) (e _) g)).symm

/-- The functor kills the base arrows. -/
def InvertsTransitions (F : DGGrothendieck X ⟶ B) : Prop :=
  ∀ ⦃i j : I⦄ ⦃a : i ⟶ j⦄ ⦃x y⦄ (h : ObjEq (X.map a) x y), IsEqUnit (F.map _ _ (transition X h))

variable {F G : DGGrothendieck X ⟶ B}

theorem InvertsTransitions.post (hf : InvertsTransitions F) (H : B ⟶ C) :
    InvertsTransitions (F ≫ H) :=
  fun {_ _ _ _ _} h => (hf h).map H

theorem InvertsTransitions.mapHom (hf : InvertsTransitions F)
    {a : i ⟶ j} {x y s t} (h : ObjEq (X.map a) x y)
    (p : ObjEq F ⟨i, x⟩ s) (q : ObjEq F ⟨j, y⟩ t) :
    IsEqUnit (mapHom p q (transition X h)) := by cases p; cases q; exact hf h

theorem InvertsTransitions.ext (hf : InvertsTransitions F) (hg : InvertsTransitions G)
    (leg : ∀ i, fiberIncl X i ≫ F = fiberIncl X i ≫ G) : F = G :=
  DGGrothendieck.ext leg fun h p q => (hf h).uniq (hg.mapHom h p q)

def InvertsTransitions.cocone (hf : InvertsTransitions F) : Cocone X :=
  Cocone.mk B {
    app i := fiberIncl X i ≫ F
    naturality := by
      intro i j a
      change X.map a ≫ fiberIncl X j ≫ F = (fiberIncl X i ≫ F) ≫ 𝟙 B
      rw [Category.comp_id]
      refine mapHom_ext (fun x => (hf (refl (X.map a) x)).eq) ?_
      intro x x' f
      symm
      apply (eqUnit_slide (F := fiberIncl X i ≫ F)
        (hf (refl (X.map a) x)) (hf (refl (X.map a) x'))).mp
      change F.map _ _ ((fiberIncl X i).map x x' f) ≫ₑ _ =
        _ ≫ₑ F.map _ _ ((fiberIncl X j).map _ _ (Descent.mapHom (refl (X.map a) _) (refl _ _) f))
      have map_join {x y z : TotalObj X} (f : homComplex (DGGrothendieck X) x y)
          (g : homComplex (DGGrothendieck X) y z) :
          F.map _ _ f ≫ₑ F.map _ _ g = F.map _ _ (f ≫ₑ g) := (F.map_comp _ _).symm
      rw [map_join, map_join, transition_natural X (refl (X.map a) x)] }

theorem reaches {a : i ⟶ j} {x y} (c : Cocone X) (h : ObjEq (X.map a) x y) :
    ObjEq (c.ι.app i) x ((c.ι.app j).obj y) :=
  h.then (c.w a) (refl _ _)

def strict (c : Cocone X) : Lax X c.pt where
  leg := c.ι.app
  component h := eqUnit (reaches c h)
  closed _ := (eqUnit_ok _).closed
  id_objEq _ := rfl
  comp_objEq _ _ := ((eqUnit_ok _).compose (eqUnit_ok _)).out
  nat h h' f :=
    (eqUnit_slide (eqUnit_ok _) (eqUnit_ok _)).mpr
      (mapHom_then (c.w _) h h' (refl _ _) (refl _ _) f).symm

/-- Canonical functor from `DGGrothendieck` to the cone vertex. -/
def desc (c : Cocone X) : DGGrothendieck X ⟶ c.pt :=
  (strict c).lift

theorem desc_fiberIncl (c : Cocone X) (i : I) :
    fiberIncl X i ≫ desc c = c.ι.app i :=
  (strict c).lift_leg _

theorem desc_invertsTransitions (c : Cocone X) : InvertsTransitions (desc c) := by
  intro i j a x y h
  rw [desc, Lax.lift_transition]
  exact eqUnit_ok _

theorem InvertsTransitions.factor (hf : InvertsTransitions F) {c : Cocone X} (hc : IsColimit c) :
    ∃ r : c.pt ⟶ B, desc c ≫ r = F := by
  use hc.desc hf.cocone
  apply ((desc_invertsTransitions c).post _).ext hf
  intro i
  rw [← Category.assoc, desc_fiberIncl, hc.fac]
  rfl

theorem desc_epi {c : Cocone X} (hc : IsColimit c) : Epi (desc c) where
  left_cancellation _ _ h := hc.hom_ext (fun i => by rw [← desc_fiberIncl,Category.assoc,
    h, ← Category.assoc])

variable {Y : I ⥤ DG.DGCat}

theorem over (p : X ⟶ Y) {a : i ⟶ j} {x y} (h : ObjEq (X.map a) x y) :
    ObjEq (Y.map a) ((p.app i).obj x) ((p.app j).obj y) :=
  show ObjEq (p.app i ≫ Y.map a) x ((p.app j).obj y) from h.then (p.naturality a) (refl _ _)

theorem over_nat (p : X ⟶ Y) {a : i ⟶ j} {x x' y y'}
    (h : ObjEq (X.map a) x y) (h' : ObjEq (X.map a) x' y')
    (f : homComplex (X.obj i) x x') :
    (p.app j).map _ _ (mapHom h h' f) =
      mapHom (over p h) (over p h') ((p.app i).map _ _ f) :=
  (mapHom_then (p.naturality a) h h' (refl _ _) (refl _ _) f).trans
    (mapHom_comp (refl _ _) (refl _ _) (over p h) (over p h') f).symm

def mapLax (p : X ⟶ Y) : Lax X (DGGrothendieck Y) where
  leg i := p.app i ≫ fiberIncl Y i
  component h := transition Y (over p h)
  closed _ := transition_closed _ _
  id_objEq _ := transition_idObjEq _ _
  comp_objEq _ _ := transition_comp _ _ _
  nat := by
    intro i j a x x' y y' h h' f
    change (fiberIncl Y i).map _ _ ((p.app i).map _ _ f) ≫ₑ _ =
      _ ≫ₑ (fiberIncl Y j).map _ _ ((p.app j).map _ _ (mapHom h h' f))
    rw [over_nat, transition_natural _ (over p h)]

def map (p : X ⟶ Y) : DGGrothendieck X ⟶ DGGrothendieck Y :=
  (mapLax p).lift

theorem map_fiberIncl (p : X ⟶ Y) (i : I) :
    fiberIncl X i ≫ map p = p.app i ≫ fiberIncl Y i :=
  (mapLax p).lift_leg i

theorem map_transition (p : X ⟶ Y) {a : i ⟶ j} {x y} (h : ObjEq (X.map a) x y) :
    (map p).map _ _ (transition X h) = transition Y (over p h) :=
  (mapLax p).lift_transition h

theorem map_incl (p : X ⟶ Y) {a : i ⟶ j} {x s y}
    (h : ObjEq (X.map a) x s) (g : homComplex (X.obj j) s y) :
    (map p).map _ _ (incl X h y g) = incl Y (over p h) _ ((p.app j).map _ _ g) :=
  ((mapLax p).action_incl h g).trans (transition_fiberIncl _ _ _)

theorem InvertsTransitions.pre (p : X ⟶ Y) {F : DGGrothendieck Y ⟶ B} (hf : InvertsTransitions F) :
    InvertsTransitions (map p ≫ F) := by
  intro i j a x y h
  change IsEqUnit (F.map _ _ ((map p).map _ _ _))
  rw [map_transition]
  exact hf _

theorem desc_map (p : X ⟶ Y) {c : Cocone X} {d : Cocone Y} (g : c.pt ⟶ d.pt)
    (h : ∀ i, p.app i ≫ d.ι.app i = c.ι.app i ≫ g) :
    map p ≫ desc d = desc c ≫ g := by
  apply ((desc_invertsTransitions d).pre p).ext ((desc_invertsTransitions c).post g)
  intro i
  rw [← Category.assoc, ← Category.assoc, map_fiberIncl, desc_fiberIncl,
      Category.assoc, desc_fiberIncl, h]

end DGGrothendieck

end

end OAI.CategoryTheory.DG
