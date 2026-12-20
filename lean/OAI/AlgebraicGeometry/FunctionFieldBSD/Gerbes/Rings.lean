module
public import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import Mathlib.Algebra.Group.Pi.Units
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow
public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Coact

/-!
# Raw strict henselian functions in degrees 0 through 2

`X.R0` is the product of the strict henselian stalks, indexed by all
geometric points. `X.R1`, `X.R2` continue the Godement resolution.
They are large rings, strictly functorial.

Faces: vertices `X.v0`, `X.v1` into R1; edges `X.e01`, `X.e02`, `X.e12`
into R2. The equalizer of v0,v1 is Γ(X,⊤), embedded by `X.gammaR0`.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

open Site (G)
open Function


def _root_.OAI.NumberTheory.Transcendence.Site.G.globalRingHom {S : Site} (A : S.pt → Type*) [∀ p, Semiring (A p)] :
    (∀ p, A p) →+* ∀ p, G A p where
  toFun := G.global
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := funext (G.global_add a b)
  map_mul' a b := funext (G.global_mul a b)

section

variable {X Y Z : Scheme.{0}}

abbrev Hom.tbArrow (f : X ⟶ Y) : (EtO Y).toAbSh.Arrow (EtO X).toAbSh where
  base := EtSite.map f
  app p := ((EtO.map f) p).toAddMonoidHom
  map := (EtO.map f).good

lemma tbArrow_id : (Hom.tbArrow (𝟙 X)) = .id _ :=
  AbSh.Arrow.ext EtSite.map_id (fun p ↦ heq_of_eq <| AddMonoidHom.ext
    (fun a ↦ DFunLike.congr_fun p.mapO_id a))

lemma tbArrow_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).tbArrow = f.tbArrow.comp g.tbArrow :=
  AbSh.Arrow.ext (EtSite.map_comp f g) (fun p ↦ heq_of_eq <| AddMonoidHom.ext
    (fun a ↦ DFunLike.congr_fun (p.mapO_comp f g) a))

def _root_.OAI.NumberTheory.Transcendence.OverPoint.mapG (p : X.GeomPt) (f : X ⟶ Y) :
    G (EtO Y) (p.push f) →+* G (EtO X) p :=
  (EtSite.map f).gOverRingHom (EtO.map f)

def _root_.OAI.NumberTheory.Transcendence.OverPoint.mapG2 (p : X.GeomPt) (f : X ⟶ Y) :
    G (G (EtO Y)) (p.push f) →+* G (G (EtO X)) p :=
  (EtSite.map f).gOverRingHom (fun p ↦ p.mapG f)

end

/-- A ring exhibited as a product. -/
structure TBProduct {ι : Type 1} (A : ι → Type*) [∀ p, CommRing (A p)] where
  carrier : Type 1
  [ring : CommRing carrier]
  ev (p : ι) : carrier →+* A p
  iso : Bijective fun a p ↦ ev p a

attribute [instance] TBProduct.ring

/-- Present raw rings by a property, for performance. -/
structure TBRings where
  R0 (X : Scheme.{0}) : TBProduct (EtO X)
  R1 (X : Scheme.{0}) : TBProduct (G (EtO X))
  R2 (X : Scheme.{0}) : TBProduct (G (G (EtO X)))
  v0 (X) : (R0 X).carrier →+* (R1 X).carrier
  ev_v0 {X : Scheme.{0}} (p : X.GeomPt) (s) :
    (R1 X).ev p (v0 X s) = (EtO X).coact p ((R0 X).ev p s)
  v1 (X) : (R0 X).carrier →+* (R1 X).carrier
  ev_v1 {X : Scheme.{0}} (p : X.GeomPt) (s) :
    (R1 X).ev p (v1 X s) = G.global (S := EtSite X) (A := EtO X) (fun q ↦ (R0 X).ev q s) p
  e01 (X) : (R1 X).carrier →+* (R2 X).carrier
  ev_e01 {X : Scheme.{0}} (p : X.GeomPt) (s) :
    (R2 X).ev p (e01 X s) = G.mapRingHom (EtO X).coact ((R1 X).ev p s)
  e02 (X) : (R1 X).carrier →+* (R2 X).carrier
  ev_e02 {X : Scheme.{0}} (p : X.GeomPt) (s) :
    (R2 X).ev p (e02 X s) = G.dup ((R1 X).ev p s)
  e12 (X) : (R1 X).carrier →+* (R2 X).carrier
  ev_e12 {X : Scheme.{0}} (p : X.GeomPt) (s) :
    (R2 X).ev p (e12 X s) = G.global (S := EtSite X) (A := G (EtO X)) (fun q ↦ (R1 X).ev q s) p
  pull0 {X Y} (f : X ⟶ Y) : (R0 Y).carrier →+* (R0 X).carrier
  ev_pull0 {X Y : Scheme.{0}} (f : X ⟶ Y) (p : X.GeomPt) (s) :
    (R0 X).ev p (pull0 f s) =
      p.mapO f ((R0 Y).ev (p.push f) s)
  pull1 {X Y} (f : X ⟶ Y) : (R1 Y).carrier →+* (R1 X).carrier
  ev_pull1 {X Y : Scheme.{0}} (f : X ⟶ Y) (p : X.GeomPt) (s) :
    (R1 X).ev p (pull1 f s) =
      p.mapG f ((R1 Y).ev (p.push f) s)
  pull2 {X Y} (f : X ⟶ Y) : (R2 Y).carrier →+* (R2 X).carrier
  ev_pull2 {X Y : Scheme.{0}} (f : X ⟶ Y) (p : X.GeomPt) (s) :
    (R2 X).ev p (pull2 f s) =
      p.mapG2 f ((R2 Y).ev (p.push f) s)
  gamma (X : Scheme.{0}) : Γ(X, ⊤) →+* (R0 X).carrier
  ev_gamma {X : Scheme.{0}} (p : X.GeomPt) (s) : (R0 X).ev p (gamma X s) = p.germ s
  raw (X : Scheme.{0}) : X.Raw →+* (R0 X).carrier
  ev_raw {X : Scheme.{0}} (p : X.GeomPt) (s) :
    (R0 X).ev p (raw X s) = p.ofOs (s p.center)

lemma TBRings.nonempty : Nonempty TBRings :=
  ⟨{
    R0 X := {
      carrier := ∀ p : X.GeomPt, p.O
      ev := Pi.evalRingHom (EtO X)
      iso := bijective_id
    }
    R1 X := {
      carrier := ∀ p : X.GeomPt, G (EtO X) p
      ev := Pi.evalRingHom (G (EtO X))
      iso := bijective_id
    }
    R2 X := {
      carrier := ∀ p : X.GeomPt, G (G (EtO X)) p
      ev := Pi.evalRingHom (G (G (EtO X)))
      iso := bijective_id
    }
    v0 X := (RingHom.pi fun p ↦ ((EtO X).coact p).comp (Pi.evalRingHom (EtO X) p))
    ev_v0 _ _ := rfl
    v1 X := G.globalRingHom (EtO X)
    ev_v1 _ _ := rfl
    e01 X := (RingHom.pi fun p ↦ (G.mapRingHom (EtO X).coact).comp (Pi.evalRingHom _ p))
    ev_e01 _ _ := rfl
    e02 _ := (RingHom.pi fun p ↦ G.dupRingHom.comp (Pi.evalRingHom _ p))
    ev_e02 _ _ := rfl
    e12 X := G.globalRingHom (G (EtO X))
    ev_e12 _ _ := rfl
    pull0 f := (EtO.map f).rawMap
    pull1 f := RingHom.pi (fun p ↦ (p.mapG f).comp (Pi.evalRingHom _ (p.push f)))
    pull2 f := RingHom.pi (fun p ↦ (p.mapG2 f).comp (Pi.evalRingHom _ (p.push f)))
    ev_pull0 _ _ _ := rfl
    ev_pull1 _ _ _ := rfl
    ev_pull2 _ _ _ := rfl
    gamma _ := RingHom.pi fun p ↦ p.germ
    ev_gamma _ _ := rfl
    raw X := (EtO.zar X).rawMap
    ev_raw _ _ := rfl
  }⟩

def tbRings := Classical.choice TBRings.nonempty

variable {X Y Z : Scheme.{0}}

def R0 (X : Scheme.{0}) := (tbRings.R0 X).carrier

instance : CommRing X.R0 := (tbRings.R0 X).ring

def _root_.OAI.NumberTheory.Transcendence.OverPoint.r0 (p : X.GeomPt) :
    X.R0 →+* p.O := (tbRings.R0 X).ev p

def prodR0 (X : Scheme.{0}) : X.R0 ≃+* (∀ p : X.GeomPt, p.O) :=
  RingEquiv.ofBijective (RingHom.pi fun p : X.GeomPt ↦ p.r0) (tbRings.R0 X).iso

lemma R0.ext {a b : X.R0} (h : ∀ p : X.GeomPt, p.r0 a = p.r0 b) :
    a = b := X.prodR0.injective (funext h)

def R1 (X : Scheme.{0}) := (tbRings.R1 X).carrier

instance : CommRing X.R1 := (tbRings.R1 X).ring

def _root_.OAI.NumberTheory.Transcendence.OverPoint.r1 (p : X.GeomPt) :
    X.R1 →+* G (EtO X) p := (tbRings.R1 X).ev p

def prodR1 (X : Scheme.{0}) : X.R1 ≃+* (∀ p : X.GeomPt, G (EtO X) p) :=
  RingEquiv.ofBijective (RingHom.pi fun p : X.GeomPt ↦ p.r1) (tbRings.R1 X).iso

lemma R1.ext {a b : X.R1} (h : ∀ p : X.GeomPt, p.r1 a = p.r1 b) :
    a = b := X.prodR1.injective (funext h)

def R2 (X : Scheme.{0}) := (tbRings.R2 X).carrier

instance : CommRing X.R2 := (tbRings.R2 X).ring

def _root_.OAI.NumberTheory.Transcendence.OverPoint.r2 (p : X.GeomPt) :
    X.R2 →+* G (G (EtO X)) p := (tbRings.R2 X).ev p

def prodR2 (X : Scheme.{0}) : X.R2 ≃+* (∀ p : X.GeomPt, G (G (EtO X)) p) :=
  RingEquiv.ofBijective (RingHom.pi fun p : X.GeomPt ↦ p.r2) (tbRings.R2 X).iso

lemma R2.ext {a b : X.R2} (h : ∀ p : X.GeomPt, p.r2 a = p.r2 b) :
    a = b := X.prodR2.injective (funext h)

def R0.mk (s : ∀ p : X.GeomPt, p.O) : X.R0 := X.prodR0.symm s
@[simp] lemma r0_mk (p : X.GeomPt) (s) : p.r0 (.mk s) = s p :=
  congrFun (X.prodR0.apply_symm_apply s) p

lemma R0.isUnit_iff {x : X.R0} : IsUnit x ↔ ∀ p : X.GeomPt, IsUnit (p.r0 x) :=
  ((isUnit_map_iff X.prodR0 x).symm.trans Pi.isUnit_iff)

def R1.mk (s : ∀ p : X.GeomPt, G (EtO X) p) : X.R1 := X.prodR1.symm s
@[simp] lemma r1_mk (p : X.GeomPt) (s) : p.r1 (.mk s) = s p :=
  congrFun (X.prodR1.apply_symm_apply s) p

lemma R1.isUnit_iff {x : X.R1} : IsUnit x ↔ ∀ p : X.GeomPt, IsUnit (p.r1 x) :=
  ((isUnit_map_iff X.prodR1 x).symm.trans Pi.isUnit_iff)

def R2.mk (s : ∀ p : X.GeomPt, G (G (EtO X)) p) : X.R2 := X.prodR2.symm s
@[simp] lemma r2_mk (p : X.GeomPt) (s) : p.r2 (.mk s) = s p :=
  congrFun (X.prodR2.apply_symm_apply s) p

lemma R2.isUnit_iff {x : X.R2} : IsUnit x ↔ ∀ p : X.GeomPt, IsUnit (p.r2 x) :=
  ((isUnit_map_iff X.prodR2 x).symm.trans Pi.isUnit_iff)

def v0 (X : Scheme.{0}) : X.R0 →+* X.R1 := tbRings.v0 X
lemma eval_v0 (p : X.GeomPt) (s) :
    p.r1 (X.v0 s) = (EtO X).coact p (p.r0 s) :=
  tbRings.ev_v0 p s

def v1 (X : Scheme.{0}) : X.R0 →+* X.R1 := tbRings.v1 X
lemma eval_v1 (p : X.GeomPt) (s) :
    p.r1 (X.v1 s) = G.global (S := EtSite X) (A := EtO X) (fun q ↦ q.r0 s) p :=
  tbRings.ev_v1 p s

def e01 (X : Scheme.{0}) : X.R1 →+* X.R2 := tbRings.e01 X
lemma eval_e01 (p : X.GeomPt) (s) :
    p.r2 (X.e01 s) = G.mapRingHom (EtO X).coact (p.r1 s) :=
  tbRings.ev_e01 p s

def e02 (X : Scheme.{0}) : X.R1 →+* X.R2 := tbRings.e02 X
lemma eval_e02 (p : X.GeomPt) (s) :
    p.r2 (X.e02 s) = G.dup (p.r1 s) :=
  tbRings.ev_e02 p s

def e12 (X : Scheme.{0}) : X.R1 →+* X.R2 := tbRings.e12 X
lemma eval_e12 (p : X.GeomPt) (s) :
    p.r2 (X.e12 s) = G.global (S := EtSite X) (A := G (EtO X)) (fun q ↦ q.r1 s) p :=
  tbRings.ev_e12 p s

section
variable (X)

lemma e02_v0 (a) : X.e02 (X.v0 a) = X.e01 (X.v0 a) :=
  R2.ext fun p ↦ by
    rw [eval_e02,eval_e01,eval_v0]
    exact (EtO X).dup_coact p (p.r0 a)

lemma e12_v0 (a) : X.e12 (X.v0 a) = X.e01 (X.v1 a) :=
  R2.ext fun p ↦ by rw [eval_e12,eval_e01,eval_v1, funext (fun q ↦ eval_v0 q a)]; rfl

lemma e02_v1 (a) : X.e02 (X.v1 a) = X.e12 (X.v1 a) :=
  R2.ext fun p ↦ by
    rw [eval_e02,eval_v1,eval_e12, funext (fun q ↦ eval_v1 q a)]
    exact G.dup_global ..

def gammaR0 : Γ(X, ⊤) →+* X.R0 := tbRings.gamma X

lemma r0_gammaR0 (p : X.GeomPt) (a) : p.r0 (X.gammaR0 a) = p.germ a :=
  tbRings.ev_gamma p a

lemma gammaR0_injective : Injective X.gammaR0 :=
  fun _ _ h ↦ OverPoint.ext_germ (fun p ↦ by rw [← r0_gammaR0, ← r0_gammaR0,h])

lemma v_eq_iff {a} : X.v1 a = X.v0 a ↔ ∃ s, X.gammaR0 s = a := by
  have h := (Sheets.global_iff_coact (EtO X).sheets (fun p ↦ p.r0 a)).symm.trans
    (EtO.global_iff (fun p ↦ p.r0 a))
  refine ((Iff.trans ?_ h).trans (exists_congr fun s ↦ ?_))
  · constructor
    · intro e p
      exact ((eval_v0 p _).symm.trans (congrArg p.r1 e.symm)).trans (eval_v1 p _)
    · exact fun k ↦ R1.ext fun p ↦ by rw [eval_v0,eval_v1]; exact (k p).symm
  · constructor
    · exact fun k ↦ R0.ext fun p ↦ by rw [r0_gammaR0]; exact (k p).symm
    · intro e p; simp only [← e,r0_gammaR0]
lemma v_gammaR0 (s) : X.v1 (X.gammaR0 s) = X.v0 (X.gammaR0 s) := X.v_eq_iff.mpr ⟨s, rfl⟩

end


def Hom.r0 (f : X ⟶ Y) : Y.R0 →+* X.R0 := tbRings.pull0 f
lemma eval_r0 (p : X.GeomPt) (f : X ⟶ Y) (y) :
    p.r0 (f.r0 y) = p.mapO f ((p.push f).r0 y) :=
  tbRings.ev_pull0 f p y

lemma Hom.prod_r0 (f : X ⟶ Y) (y) :
    X.prodR0 (f.r0 y) = f.tbArrow.d0 (Y.prodR0 y) :=
  funext (fun p ↦ eval_r0 p f y)

@[simp] lemma r0_id : (Hom.r0 (𝟙 X)) = RingHom.id _ := by
  apply RingHom.ext
  intro a
  apply X.prodR0.injective
  rw [Hom.prod_r0, RingHom.id_apply, tbArrow_id, AbSh.Arrow.id_d0]

lemma Hom.r0_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).r0 = f.r0.comp g.r0 := by
  apply RingHom.ext
  intro a
  apply X.prodR0.injective
  rw [RingHom.comp_apply, prod_r0, prod_r0, prod_r0,
    tbArrow_comp, AbSh.Arrow.comp_d0]

def Hom.r1 (f : X ⟶ Y) : Y.R1 →+* X.R1 := tbRings.pull1 f
lemma eval_r1 (p : X.GeomPt) (f : X ⟶ Y) (y) :
    p.r1 (f.r1 y) = p.mapG f ((p.push f).r1 y) :=
  tbRings.ev_pull1 f p y

lemma Hom.prod_r1 (f : X ⟶ Y) (y) :
    X.prodR1 (f.r1 y) = f.tbArrow.d1 (Y.prodR1 y) :=
  funext (fun p ↦ eval_r1 p f y)

@[simp] lemma r1_id : (Hom.r1 (𝟙 X)) = RingHom.id _ := by
  apply RingHom.ext
  intro a
  apply X.prodR1.injective
  rw [Hom.prod_r1, RingHom.id_apply, tbArrow_id, AbSh.Arrow.id_d1]

lemma Hom.r1_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).r1 = f.r1.comp g.r1 := by
  apply RingHom.ext
  intro a
  apply X.prodR1.injective
  rw [RingHom.comp_apply, prod_r1, prod_r1, prod_r1,
    tbArrow_comp, AbSh.Arrow.comp_d1]

def Hom.r2 (f : X ⟶ Y) : Y.R2 →+* X.R2 := tbRings.pull2 f
lemma eval_r2 (p : X.GeomPt) (f : X ⟶ Y) (y) :
    p.r2 (f.r2 y) = p.mapG2 f ((p.push f).r2 y) :=
  tbRings.ev_pull2 f p y

lemma Hom.prod_r2 (f : X ⟶ Y) (y) :
    X.prodR2 (f.r2 y) = f.tbArrow.d2 (Y.prodR2 y) :=
  funext (fun p ↦ eval_r2 p f y)

@[simp] lemma r2_id : (Hom.r2 (𝟙 X)) = RingHom.id _ := by
  apply RingHom.ext
  intro a
  apply X.prodR2.injective
  rw [Hom.prod_r2, RingHom.id_apply, tbArrow_id, AbSh.Arrow.id_d2]

lemma Hom.r2_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).r2 = f.r2.comp g.r2 := by
  apply RingHom.ext
  intro a
  apply X.prodR2.injective
  rw [RingHom.comp_apply, prod_r2, prod_r2, prod_r2,
    tbArrow_comp, AbSh.Arrow.comp_d2]

namespace Hom

variable (f : X ⟶ Y)

@[simp]
lemma r0_gammaR0 (s) : f.r0 (Y.gammaR0 s) = X.gammaR0 (f.appTop s) :=
  R0.ext fun p ↦ by
    rw [eval_r0, Scheme.r0_gammaR0, Scheme.r0_gammaR0]
    exact p.germ_naturality f s

lemma r1_v0 (s) : f.r1 (Y.v0 s) = X.v0 (f.r0 s) :=
  R1.ext fun p ↦ by
    rw [eval_r1, eval_v0, eval_v0, eval_r0]
    exact ((EtO.map f).coact p _).symm


lemma r1_v1 (s) : f.r1 (Y.v1 s) = X.v1 (f.r0 s) :=
  R1.ext fun p ↦ by
    rw [eval_r1, eval_v1, eval_v1,
      funext (fun q ↦ eval_r0 q f s)]
    exact (EtSite.map f).gOver_global (X := EtO X) (A := EtO Y)
      (p := p) (fun q ↦ EtO.map f q) (Y.prodR0 s)
lemma r2_e01 (s) : f.r2 (Y.e01 s) = X.e01 (f.r1 s) := R2.ext fun p ↦ by
  rw [eval_r2, eval_e01, eval_e01,eval_r1]
  let m : ∀ p, (EtO Y) ((EtSite.map f) p) → (EtO X) p := fun p ↦ EtO.map f p
  change (EtSite.map f).gOver (p := p) (fun _ ↦ (EtSite.map f).gOver m)
    (G.map (fun q ↦ (EtO Y).coact q) _) =
    G.map (fun q ↦ (EtO X).coact q) ((EtSite.map f).gOver m _)
  rw [Geom.gOver_map, Geom.map_gOver]
  exact congrArg (fun k ↦ (EtSite.map f).gOver (p := p) k _)
    (funext fun q ↦ funext fun a ↦ ((EtO.map f).coact q a).symm)

lemma r2_e02 (s) : f.r2 (Y.e02 s) = X.e02 (f.r1 s) :=
  R2.ext fun p ↦ by
    rw [eval_r2, eval_e02, eval_e02,eval_r1]
    exact ((EtSite.map f).dup_gOver (A := EtO Y) (X := EtO X)
      (p := p) (fun q ↦ EtO.map f q) _).symm


lemma r2_e12 (s) : f.r2 (Y.e12 s) = X.e12 (f.r1 s) :=
  R2.ext fun p ↦ by
    rw [eval_r2, eval_e12, eval_e12, funext (fun q ↦ eval_r1 q f s)]
    exact (EtSite.map f).gOver_global (A := G (EtO Y)) (X := G (EtO X))
      (p := p) (fun q ↦ q.mapG f) (Y.prodR1 s)
end Hom

/-! ## Interface to Zariski stalks -/

def rawR0 (X : Scheme.{0}) : X.Raw →+* X.R0 := tbRings.raw X

lemma eval_rawR0 (p : X.GeomPt) (s : X.Raw) :
    p.r0 (X.rawR0 s) = p.ofOs (s p.center) := tbRings.ev_raw p s

lemma eval_rawR0_locPoint (p : X.GeomPt) (s : X.Raw) :
    p.r0 (X.rawR0 s) = p.locPoint.eval s := by rw [eval_rawR0]; exact EtO.zar_rawMap_apply s p

lemma rawR0_injective (X : Scheme.{0}) : Injective X.rawR0 := by
  intro a b h
  funext x
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  apply p.ofOs_injective; rw [← eval_rawR0, ← eval_rawR0, h]

instance : IsLocalHom X.rawR0 where
  map_nonunit a h := by
    rw [Pi.isUnit_iff]
    intro x
    obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
    exact IsUnit.of_map p.ofOs _ (by rw [← eval_rawR0]; exact h.map p.r0)

lemma rawR0_rawOf (s : Γ(X,⊤)) : X.rawR0 (X.rawOf ⊤ s) = X.gammaR0 s :=
  R0.ext fun p ↦ by rw [eval_rawR0, X.rawOf_apply s trivial, p.ofOs_germOs_top, Scheme.r0_gammaR0]

@[simp] lemma Hom.r0_rawR0 (f : X ⟶ Y) (s) :
    f.r0 (Y.rawR0 s) = X.rawR0 (f.rawMap s) := R0.ext (fun p ↦ by
      rw [eval_r0, eval_rawR0, eval_rawR0]
      exact congrFun (EtO.zar_naturality f s) p)

lemma v_eq_raw_iff {a : X.R0} :
    X.v1 a = X.v0 a ↔ ∃ s, X.RegOn Set.univ s ∧ X.rawR0 s = a := by
  rw [X.v_eq_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, X.regOn_rawOf ⊤ s, rawR0_rawOf s⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨t,ht⟩ := RegOn.exists_section (U := ⊤) hs
    refine ⟨t, ?_⟩
    rw [← rawR0_rawOf]
    congr 1; exact funext fun x ↦ (X.rawOf_apply t trivial).trans (ht x trivial)

lemma v_rawR0 {s : X.Raw} :
    X.v1 (X.rawR0 s) = X.v0 (X.rawR0 s) ↔ X.RegOn Set.univ s := by
  simp [v_eq_raw_iff, X.rawR0_injective.eq_iff]

namespace Hom

variable {A B : Type} [CommRing A] [CommRing B]

/-- Act on R0 via `letI := f.algR0`. -/
def spR0 (f : X ⟶ Sp A) : A →+* X.R0 := X.rawR0.comp f.spCoord

lemma spR0_apply (f : X ⟶ Sp A) (a) : f.spR0 a = X.rawR0 (f.spCoord a) := rfl

lemma v_spR0 (f : X ⟶ Sp A) (a) :
    X.v1 (f.spR0 a) = X.v0 (f.spR0 a) :=
  v_rawR0.mpr fun x _ ↦ f.regAt_spCoord a x

lemma comp_spR0 (f : X ⟶ Y) (g : Y ⟶ Sp A) (a) :
    (f ≫ g).spR0 a = f.r0 (g.spR0 a) := by
  rw [spR0_apply, spR0_apply, comp_spCoord, r0_rawR0]

lemma spR0_comp_map (f : X ⟶ Sp A) (g : B →+* A) (b) :
    (f ≫ Sp.map g).spR0 b = f.spR0 (g b) := by
  rw [spR0_apply, spR0_apply, spCoord_comp_map]

lemma spR0_toSpecΓ : X.toSpecΓ.spR0 = X.gammaR0 :=
  RingHom.ext fun s ↦ R0.ext fun p ↦ by
    rw [spR0_apply, eval_rawR0, spCoord_toSpecΓ, p.ofOs_germOs_top, Scheme.r0_gammaR0]

abbrev algR0 (f : X ⟶ Sp A) : Algebra A X.R0 := f.spR0.toAlgebra

lemma algR0_smul (f : X ⟶ Sp A) (a : A) (v : X.R0) :
    letI := f.algR0; a • v = f.spR0 a * v := rfl

lemma r0_smul (f : X ⟶ Y) {g : Y ⟶ Sp A} {g' : X ⟶ Sp A} (h : f ≫ g = g') (a : A) (v) :
    letI := g.algR0; letI := g'.algR0; f.r0 (a • v) = a • f.r0 v := by
  subst g'
  rw [algR0_smul, algR0_smul, map_mul, comp_spR0]

end Hom
end AlgebraicGeometry.Scheme
