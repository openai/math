module
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow

/-!
# Godement cochains and fibers of integral morphisms

If `f` is finite and `B` an abelian family of stalks, then
`G (fiber f B) ⟶ fiber f (G B)` is bijective.
For an integral radicial morphism the projection
`G (fiber f B) (x.push f) ⟶ G B x` is also bijective.

Both follow by identifying sky of the fiber product-family with
pushforward of sky, then using the seed étale integral comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.EtSite

open Site (G)
open OverPoint

variable {X Y : Scheme.{0}}

abbrev fiber (f : X ⟶ Y) (B : X.GeomPt → Type*) (y : Y.GeomPt) :=
  ∀ t : y.Lift f, B t.up

def fiberEquiv (f : X ⟶ Y) (B : X.GeomPt → Type*) :
    (∀ y, fiber f B y) ≃ (∀ x, B x) where
  toFun s x := s _ (x.taut f)
  invFun s _ t := s t.up
  left_inv s := funext fun y => funext fun t => by
    induction y, t using Lift.induction with | taut x => rfl
  right_inv s := rfl

def fiberLift (f : X ⟶ Y) {B : X.GeomPt → Type*} {A : Y.GeomPt → Type*}
    (k : ∀ x, A (map f x) → B x) (y : Y.GeomPt) (v : A y) : fiber f B y :=
  fun t => k t.up ((congrArg A t.push_up.symm).mp v)

lemma fiberLift_taut (f : X ⟶ Y) {B : X.GeomPt → Type*} {A : Y.GeomPt → Type*}
    (k : ∀ x, A (map f x) → B x) (x : X.GeomPt) (v) :
    fiberLift f k _ v (x.taut f) = k x v := rfl

def gFiber (f : X ⟶ Y) (B : X.GeomPt → Type*) (x : X.GeomPt) :
    G (S := EtSite Y) (fiber f B) (x.push f) → G (S := EtSite X) B x :=
  (map f).gOver fun x v => v (x.taut f)

section

variable (f : X ⟶ Y) (B : X.GeomPt → Type*)

lemma gFiber_extract (x : X.GeomPt) (v) :
    (gFiber f B x v).extract = v.extract (x.taut f) := by
  unfold gFiber; rw [Geom.extract_gOver]

def gFiberMap :
    ((map f).pullSheets (G.sheets (fiber f B))).Hom (G.sheets B) :=
  ⟨gFiber f B, (map f).sheets_gOver (A := fiber f B) (X := B) (fun x v => v (x.taut f))⟩

def skyFiber :
    (G.sheets (fiber f B)).Hom ((map f).pushSheets (G.sheets B)) :=
  (map f).transpose (gFiberMap f B)

lemma eval_skyFiber (x : X.GeomPt) (v) :
    ((map f).counit (G.sheets B)).app x ((skyFiber f B).app _ v) =
    gFiber f B x v :=
  (map f).counit_transpose (gFiberMap f B) x v

lemma skyFiber_bijective (y : Y.GeomPt) : Bijective ((skyFiber f B).app y) := by
  let C := (map f).counit (G.sheets B)
  let T := (G.skyEquiv ((map f).pushSheets (G.sheets B)) (fiber f B)).symm
    (fiberLift f fun x v => (C.app x v).extract)
  have et (x) (v) : (T.app _ v).extract (x.taut f) = (C.app x v).extract := by
    unfold T; rw [G.extract_skyEquiv_symm]; rfl
  have e₁ : T.comp (skyFiber f B) = Sheets.id _ := by
    apply (G.skyEquiv _ _).injective
    funext y u t
    induction y, t using Lift.induction with
    | taut x =>
      exact (et x _).trans ((congrArg G.extract (eval_skyFiber f B x u)).trans
        (gFiber_extract f B x u))
  have e₂ : (gFiberMap f B).comp ((map f).pullHom T) = C := by
    apply (G.skyEquiv _ _).injective
    funext x u
    exact (gFiber_extract f B x _).trans (et x u)
  have e₃ : (skyFiber f B).comp T = Sheets.id _ := by
    apply (map f).push_ext
    intro x u
    exact (eval_skyFiber f B x _).trans (congrArg (fun d => d.app x u) e₂)
  exact ⟨LeftInverse.injective (g := T.app y) (fun u => congrArg (fun d => d.app y u) e₁),
    RightInverse.surjective (g := T.app y) (fun u => congrArg (fun d => d.app y u) e₃)⟩
end

variable (f : X ⟶ Y)

universe u

private def repCx (A : AbSh.{_,u} (EtSite X)) : CxSh (EtSite X) where
  stalk p := ⟨fun _ => A.stalk p, fun _ => 0, fun _ _ _ => rfl⟩
  sheets _ := A.sheets
  additive _ := A.additive
  d_map _ _ _ _ := A.additive.zero _

private lemma localBij {α β : Sort*} {f g : α → β}
    (h : Bijective f) (e : ∀ v, f v = g v) : Bijective g := funext e ▸ h

lemma bijective_fiber_counit [EtIntegralBC.{u}] [IsFinite f]
    (A : AbSh.{_,u} (EtSite X)) (y : Y.GeomPt) :
    Bijective (fiberLift f ((map f).counit A.sheets).app y) := by
  refine localBij (EtIntegralBC.finite f (repCx A) y 0) ?_
  intro v
  funext t
  induction y, t using Lift.induction with | taut x => rfl

lemma bijective_counit [EtIntegralBC.{u}] [IsIntegralHom f] [UniversallyInjective f]
    (A : AbSh.{_,u} (EtSite X)) (x : X.GeomPt) :
    Bijective (((map f).counit A.sheets).app x) :=
  EtIntegralBC.counit f (repCx A) x 0

variable (B : X.GeomPt → Type u) [∀ x, AddCommGroup (B x)]

def skyAb : AbSh (EtSite X) where
  stalk x := .of (G (S := EtSite X) B x)
  sheets := G.sheets _
  additive := by infer_instance

lemma bijective_fiber_gFiber [EtIntegralBC.{max u 1}] [IsFinite f]
    (y : Y.GeomPt) :
    Bijective (fiberLift f (gFiber f B) y) := by
  refine localBij ((bijective_fiber_counit f (skyAb B) y).comp
    (skyFiber_bijective f B y)) ?_
  intro v
  funext t
  induction y, t using Lift.induction with | taut x => exact eval_skyFiber f B x v

lemma bijective_gFiber [EtIntegralBC.{max u 1}] [IsIntegralHom f] [UniversallyInjective f]
    (x : X.GeomPt) :
    Bijective (gFiber f B x) :=
  localBij ((bijective_counit f (skyAb B) x).comp (skyFiber_bijective f B _))
    (eval_skyFiber f B x)

omit [∀ x, AddCommGroup (B x)] in
lemma gOver_eq_gFiber {A : (EtSite Y).pt → Type*}
    (k : ∀ x, A (map f x) → B x) (x : X.GeomPt) (v : G A (map f x)) :
    (map f).gOver k v =
      gFiber f B x (G.map (fiberLift f k) v) := by
  unfold gFiber; rw [Geom.gOver_map]; rfl

lemma bijective_fiber_gOver [EtIntegralBC.{max u 1}] [IsFinite f]
    {A : (EtSite Y).pt → Type*} (k : ∀ x, A (map f x) → B x)
    (h : ∀ y, Bijective (fiberLift f k y)) (y : Y.GeomPt) :
    Bijective (fiberLift f (fun _ => (map f).gOver k) y) := by
  refine localBij ((bijective_fiber_gFiber f B y).comp (f := G.map (fiberLift f k))
    ⟨G.map_injective (fun y => (h y).1), G.map_surjective (fun y => (h y).2)⟩) ?_
  intro v
  funext t
  induction y, t using Lift.induction with
  | taut x => exact (gOver_eq_gFiber f B k x v).symm

section

variable {C : X.GeomPt → Type*} [∀ x, Ring (C x)]
  {A : (EtSite Y).pt → Type*} [∀ y, Ring (A y)]

def fiberLiftRingHom (k : ∀ x, A (map f x) →+* C x) (y : Y.GeomPt) :
    A y →+* fiber f C y where
  toFun := fiberLift f (fun x => k x) y
  map_one' := funext fun t => by
    induction y, t using Lift.induction with | taut x => exact map_one (k x)
  map_zero' := funext fun t => by
    induction y, t using Lift.induction with | taut x => exact map_zero (k x)
  map_add' a b := funext fun t => by
    induction y, t using Lift.induction with | taut x => exact map_add (k x) a b
  map_mul' a b := funext fun t => by
    induction y, t using Lift.induction with | taut x => exact map_mul (k x) a b

def gFiberRingHom (C : X.GeomPt → Type*) [∀ x, Ring (C x)] (x : X.GeomPt) :
    G (S := EtSite Y) (fiber f C) (map f x) →+* G (S := EtSite X) C x :=
  (map f).gOverRingHom fun x => Pi.evalRingHom _ (x.taut f)

lemma gOverRingHom_eq (k : ∀ x, A (map f x) →+* C x) (x : X.GeomPt) :
    (map f).gOverRingHom (p := x) k =
      (gFiberRingHom f C x).comp (G.mapRingHom (fiberLiftRingHom f k)) :=
  RingHom.ext (gOver_eq_gFiber f C (fun x => k x) x)

end
end OAI.NumberTheory.Transcendence.EtSite
