module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Gerb
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coeff

/-!
# Raw unit cochains

Convert the additive Godement model of unit-coefficient cochains to the
multiplicative cochains in the twisted bundle API.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Function

open Site (G)

namespace Aux

variable {A R : Type*} [AddCommGroup A] [CommRing R]

private structure Model (f : A → R) : Prop where
  zero : f 0 = 1
  add (x y) : f (x+y) = f x * f y
  inj : Injective f
  lifts (x y : R) : x * y = 1 → ∃ a, f a = x

namespace Model

variable {f : A → R} (h : Model f)

private def unit (h : Model f) (a : A) : Rˣ :=
  ⟨f a,f (-a),by rw [← h.add,add_neg_cancel,h.zero],by rw [← h.add,neg_add_cancel,h.zero]⟩

private def equiv (h : Model f) : A ≃+ Additive Rˣ :=
  AddEquiv.ofBijective
    (show A →+ Additive Rˣ from {
      toFun a := Additive.ofMul (h.unit a)
      map_zero' := Additive.toMul.injective (Units.ext h.zero)
      map_add' x y := Additive.toMul.injective (Units.ext (h.add ..)) }) (by
        constructor
        · exact fun _ _ e => h.inj (congrArg (fun u => u.toMul.val) e)
        · intro u
          obtain ⟨a,e⟩ := h.lifts _ _ u.toMul.val_inv
          exact ⟨a,Additive.toMul.injective (Units.ext e)⟩)

end Model

variable {S : Site} {B O : S.pt → Type*} [∀ p, AddCommGroup (B p)] [∀ p, CommRing (O p)]
variable {f : ∀ p, B p → O p}

private lemma step (h : ∀ p, Model (f p)) (p : S.pt) :
    Model (G.map (p := p) f) where
  zero := by
    rw [← G.global_zero,G.map_global,funext (fun q => (h q).zero), G.global_one]
  add a b := by
    induction a, b using G.inductionOn₂ with | _ U s t x =>
    rw [← G.germ_add,G.map_germ,G.map_germ,G.map_germ,← G.germ_mul]
    exact G.germ_congr (fun q _ => (h q).add ..)
  inj := G.map_injective (fun q => (h q).inj)
  lifts a b := by
    induction a,b using G.inductionOn₂ with | _ U s t x =>
    rw [← G.germ_mul, ← G.germ_one x, G.germ_eq]
    rintro ⟨V,y,i,rfl,e⟩
    choose a ha using fun q z => (h q).lifts _ _ (e q z)
    refine ⟨G.germ a y,?_⟩
    rw [← G.germ_res, G.map_germ]
    exact G.germ_congr ha

private lemma prod (h : ∀ p, Model (f p)) (e : R ≃+* (∀ p, O p)) :
    Model (fun a : ∀ p, B p => e.symm (fun p => f p (a p))) where
  zero := by rw [← map_one e.symm]; exact congrArg e.symm (funext (fun q => (h q).zero))
  add _ _ := by rw [← map_mul]; exact congrArg e.symm (funext (fun p => (h p).add ..))
  inj := fun _ _ w => funext (fun p => (h p).inj (congrFun (e.symm.injective w) p))
  lifts x y w := by
    have w' : e x * e y = 1 := by rw [← map_mul,w,map_one]
    choose a ha using fun p => (h p).lifts _ _ (congrFun w' p)
    exact ⟨a, by rw [funext ha]; exact e.symm_apply_apply _⟩

end Aux

variable {X Y : Scheme.{0}}

@[expose] public def value (X : Scheme.{0}) (p : (EtSite X).pt)
    (a : (units X).stalk p) : (EtO X) p :=
  (Additive.toMul a).val

private lemma model (X : Scheme.{0}) (p) : Aux.Model (value X p) where
  zero := rfl
  add _ _ := rfl
  inj := fun _ _ e => Additive.toMul.injective (Units.ext e)
  lifts x y w := ⟨Additive.ofMul ⟨x,y,w,(mul_comm ..).trans w⟩,rfl⟩

public def d0 (X : Scheme.{0}) : (units X).D0 ≃+ Additive X.R0ˣ :=
  (Aux.prod (model X) X.prodR0).equiv

public def d1 (X : Scheme.{0}) : (units X).D1 ≃+ Additive X.R1ˣ :=
  (Aux.prod (Aux.step (model X)) X.prodR1).equiv

public def d2 (X : Scheme.{0}) : (units X).D2 ≃+ Additive X.R2ˣ :=
  (Aux.prod (Aux.step (Aux.step (model X))) X.prodR2).equiv

public lemma eval_d0 (p : X.GeomPt) (x) :
    p.r0 (d0 X x).toMul.val = value X p (x p) :=
  congrFun (X.prodR0.apply_symm_apply _) _

public lemma eval_d1 (p : X.GeomPt) (x) :
    p.r1 (d1 X x).toMul.val = G.map (value X) (x p) :=
  congrFun (X.prodR1.apply_symm_apply _) _

public lemma eval_d2 (p : X.GeomPt) (x) :
    p.r2 (d2 X x).toMul.val = G.map (fun _ => G.map (value X)) (x p) :=
  congrFun (X.prodR2.apply_symm_apply _) _

private lemma coact (p : X.GeomPt) (a) :
    (EtO X).coact p (value X p a) = G.map (value X) ((units X).sheets.coact p a) := by
  have h : (units X).sheets.Map (EtO X).sheets (value X) := fun _ _ hs => hs
  exact h.coact ..

public lemma δ0 (x : (units X).D0) :
    X.prTL (d0 X x).toMul = (d1 X ((units X).δ0 x)).toMul := by
  apply TL.reg_unit.mp
  refine R1.ext fun p => ?_
  change p.r1 (X.v1 _) = p.r1 ((d1 X _).toMul.val * X.v0 _)
  rw [map_mul,eval_v1,funext (fun q => eval_d0 q _), ← G.map_global,eval_d1,
    eval_v0, eval_d0, coact, ← (Aux.step (model X) p).add, AbSh.δ0_apply, sub_add_cancel]

public lemma δ1 (x : (units X).D1) :
    X.curb (d1 X x).toMul = (d2 X (-((units X).δ1 x))).toMul := by
  apply (curb_eq_iff (TL.ofUnit (d1 X x).toMul) _).mpr
  change X.e02 (d1 X x).toMul.val = _ * (X.e12 (d1 X x).toMul.val * X.e01 (d1 X x).toMul.val)
  refine R2.ext fun p => ?_
  rw [map_mul,map_mul,eval_e02,eval_d1,eval_d2,eval_e12,
    funext (fun q => eval_d1 q _),← G.map_global,eval_e01,eval_d1]
  have h : G.map (fun p => ⇑((EtO X).coact p)) (G.map (value X) (x p)) =
      G.map (fun _ => G.map (value X)) (G.map (units X).sheets.coact (x p)) := by
    rw [G.map_map,G.map_map]
    congr 1
    exact funext (fun _ => funext (fun _ => coact ..))
  have m := (Aux.step (Aux.step (model X)) p)
  rw [G.mapRingHom_apply,h,← m.add,← m.add, G.dup_map, Pi.neg_apply, AbSh.δ1_apply]
  congr 1
  abel

variable (f : X ⟶ Y)

public lemma d0_pull (x) :
    (d0 X ((unitsMap f).d0 x)).toMul =
    Units.map f.r0.toMonoidHom (d0 Y x).toMul := by
  refine Units.ext (R0.ext fun p => ?_)
  change _ = p.r0 (f.r0 _)
  rw [eval_d0,eval_r0,eval_d0]
  rfl

private lemma commute (p : X.GeomPt) (x : G (fun q => (units Y).stalk q) (p.push f)) :
    G.map (value X) ((unitsMap f).base.gOver (p := p) (fun p => (unitsMap f).app p) x) =
      p.mapG f (G.map (value Y) x) := by
  exact ((unitsMap f).base.map_gOver (fun q => (unitsMap f).app q) (value X) x).trans
    ((EtSite.map f).gOver_map (fun q => (EtO.map f) q) (value Y) x).symm

public lemma d1_pull (x) :
    (d1 X ((unitsMap f).d1 x)).toMul =
    Units.map f.r1.toMonoidHom (d1 Y x).toMul := by
  refine Units.ext (R1.ext fun p => ?_)
  change _ = p.r1 (f.r1 _)
  rw [eval_d1,eval_r1,eval_d1]
  exact commute ..

public lemma d2_pull (x) :
    (d2 X ((unitsMap f).d2 x)).toMul =
    Units.map f.r2.toMonoidHom (d2 Y x).toMul := by
  refine Units.ext (R2.ext fun p => ?_)
  change _ = p.r2 (f.r2 _)
  rw [eval_d2,eval_r2,eval_d2,AbSh.Arrow.d2_apply,Geom.map_gOver]
  change _ = (EtSite.map f).gOver (fun p => p.mapG f) (G.map _ _)
  rw [Geom.gOver_map]
  exact congrArg (fun k => (EtSite.map f).gOver k _) (funext (fun _ => funext (commute f _)))

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge
