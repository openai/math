module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff.AffRaw

/-! # Affine coefficients: morphisms and pairings -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff

open CategoryTheory

variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
variable (D E F : AffCoeff R)

/-- Natural transformation after pulling back to a common affine base. -/
@[ext] structure Along (D : AffCoeff R) (E : AffCoeff S) (φ : R →+* T) (ψ : S →+* T) where
  app {A : Type} [CommRing A] (x : T →+* A) :
    (D.val (x.comp φ)).Hom (E.val (x.comp ψ))
  natural {A B : Type} [CommRing A] [CommRing B] (x : T →+* A) (f : A →+* B) (i) (a) :
    (E.r _ f).f i ((app x).f i a) = (app (f.comp x)).f i ((D.r _ f).f i a)

abbrev Hom := D.Along E (.id R) (.id R)

@[ext] structure Pair where
  app {A : Type} [CommRing A] (x : R →+* A) : (D.val x).Pair (E.val x) (F.val x)
  natural {A B : Type} [CommRing A] [CommRing B] (x : R →+* A) (f : A →+* B) :
    (app x).Comm (app _) (D.r x f) (E.r x f) (F.r x f)

variable {D E F} {U : Spc}

lemma at_r_apply (D : AffCoeff R)
    (u : U ⟶ spec R) {V} (f : V ⟶ U) (x : spec A ⟶ V) (i) (a) :
    (D.atPt (f ≫ u) x).f i ((D.extend.r u f).f i a) =
      (D.atPt u (x ≫ f)).f i a :=
  congrArg (fun g => Cx.Hom.f g i a) (D.at_r u f x)

namespace Along

variable {φ : R →+* T} {ψ : S →+* T} {E : AffCoeff S}
variable (h : D.Along E φ ψ)

lemma res {x : T →+* A} {y : T →+* B} (f : A →+* B) (e : f.comp x = y) (i) (a) :
    (E.res f (show f.comp (x.comp ψ) = y.comp ψ by rw [← RingHom.comp_assoc, e])).f i
        ((h.app x).f i a) =
      (h.app y).f i
        ((D.res (x := x.comp φ) f (by rw [← RingHom.comp_assoc, e])).f i a) := by
  subst y; exact h.natural ..

private def act (u : U ⟶ spec T) (i) (a : (D.extend.val (u ≫ sp φ)).X i) :
    (E.extend.val (u ≫ sp ψ)).X i :=
  E.build _ i (fun x => (h.app (ring (x ≫ u))).f i ((D.atPt _ x).f i a)) (by
    intro A B _ _ x g
    exact (h.res _ (ring_comp g (x ≫ u)).symm i _).trans
      (congrArg _ (D.res_at _ x g i a)))

private lemma at_act (u : U ⟶ spec T) (x : spec A ⟶ U) (i) (a) :
    (E.atPt (u ≫ sp ψ) x).f i (h.act u i a) =
      (h.app (ring (x ≫ u))).f i ((D.atPt (u ≫ sp φ) x).f i a) := by
  erw [act, at_build]

private def actHom (u : U ⟶ spec T) :
    (D.extend.val (u ≫ sp φ)).Hom (E.extend.val (u ≫ sp ψ)) where
  f i := {
    toFun := h.act u i
    map_zero' := E.ext_pt _ _ fun x => by
      rw [at_act, map_zero, map_zero]; exact map_zero ((h.app (ring (x ≫ u))).f i)
    map_add' _ _ := E.ext_pt _ _ fun x => by
      rw [map_add, at_act, at_act, at_act, map_add]
      exact map_add ((h.app (ring (x ≫ u))).f i) ..
  }
  comm i a := by
    change (E.extend.val _).d i (h.act _ _ _) = h.act _ _ _
    exact E.ext_pt _ _ fun _ => by
      rw [← Cx.Hom.comm, at_act, at_act, ← Cx.Hom.comm (D.atPt ..)]
      exact (h.app _).comm ..

def extend :
    (D.extend.pull (sp φ)).Hom (E.extend.pull (sp ψ)) where
  app u := h.actHom u
  natural u f i a := by
    change (E.extend.r (u ≫ sp ψ) f).f i (h.act _ _ _) =
      h.act (f ≫ u) _ ((D.extend.r (u ≫ sp φ) f).f i a)
    exact E.ext_pt _ _ fun _ => by
      rw [at_r_apply, at_act]
      erw [h.at_act (f ≫ u), D.at_r_apply (u ≫ sp φ) f]
      rfl

lemma at_app (u : U ⟶ spec T) (x : spec A ⟶ U) (i) (a) :
    (E.atPt (u ≫ sp ψ) x).f i ((h.extend.app u).f i a) =
    (h.app (ring (x ≫ u))).f i ((D.atPt (u ≫ sp φ) x).f i a) :=
  h.at_act ..

lemma ev (x : T →+* A) :
    (E.ev (x.comp ψ)).comp (h.extend.app (sp x)) =
      (h.app x).comp (D.ev (x.comp φ)) := by
  ext i a; exact h.at_app (sp x) (𝟙 _) i a

lemma qi (x : T →+* A) (hq : (h.app x).QI) : (h.extend.app (sp x)).QI :=
  (E.ev_qi (x.comp ψ)).of_comp (by rw [ev]; exact hq.comp (D.ev_qi _))

end Along

namespace Pair

variable (p : Pair D E F)

lemma res {x : R →+* A} {y : R →+* B} (f : A →+* B) (e : f.comp x = y) :
    (p.app x).Comm (p.app y) (D.res f e) (E.res f e) (F.res f e) := by
  subst y; exact p.natural ..

private def act (u : U ⟶ spec R) {i j k} (e : i+j=k)
    (a : (D.extend.val u).X i) (b : (E.extend.val u).X j) :
    (F.extend.val u).X k :=
  F.build _ _ (fun x => (p.app _).cup e ((D.atPt _ x).f i a) ((E.atPt _ x).f j b)) (by
    intro A B _ _ x g
    rw [p.res _ _ e, D.res_at, E.res_at]
    rfl)

private lemma at_act (u : U ⟶ spec R) (x : spec A ⟶ U) {i j k} (e : i+j=k) (a b) :
    (F.atPt _ x).f k (p.act u e a b) =
      (p.app _).cup e ((D.atPt _ x).f i a) ((E.atPt _ x).f j b) := by
  rw [act, at_build]

private def bi (u : U ⟶ spec R) {i j k} (e : i+j=k) :
    (D.extend.val u).X i →+ (E.extend.val u).X j →+ (F.extend.val u).X k where
  toFun a := {
    toFun := p.act u e a
    map_zero' := F.ext_pt _ _ fun _ => by rw [map_zero, at_act, map_zero, map_zero]
    map_add' _ _ := F.ext_pt _ _ fun _ => by rw [map_add, at_act, at_act, at_act, map_add, map_add]
  }
  map_zero' := AddMonoidHom.ext fun b => by
    change p.act u e 0 b = 0
    exact F.ext_pt _ _ fun _ => by rw [map_zero, at_act, map_zero, map_zero]; rfl
  map_add' a c := AddMonoidHom.ext fun b => by
    change p.act u e (a+c) b = p.act u e a b + p.act u e c b
    exact F.ext_pt _ _ fun _ => by rw [map_add, at_act, at_act, at_act, map_add, map_add]; rfl

private lemma at_bi (u : U ⟶ spec R) (x : spec A ⟶ U) {i j k} (e : i+j=k) (a b) :
    (F.atPt _ x).f k (p.bi u e a b) =
      (p.app _).cup e ((D.atPt _ x).f i a) ((E.atPt _ x).f j b) :=
  p.at_act ..

def extend : Coeff.Pair D.extend E.extend F.extend where
  app u := {
    cup := p.bi u
    d_cup e a b := F.ext_pt _ _ fun _ => by
      rw [← Cx.Hom.comm, map_add, map_zsmul, at_bi, at_bi, at_bi, Cx.Pair.d_cup,
        Cx.Hom.comm, Cx.Hom.comm]
  }
  natural u f _ _ _ e a b := by
    change (F.extend.r _ f).f _ (p.bi u e a b) = p.bi (f ≫ u) e _ _
    exact F.ext_pt _ _ fun _ => by
      rw [at_r_apply, at_bi, at_bi, at_r_apply, at_r_apply]
      rfl

lemma at_cup (u : U ⟶ spec R) (x : spec A ⟶ U) :
    (p.extend.app u).Comm (p.app (ring (x ≫ u)))
      (D.atPt u x) (E.atPt u x) (F.atPt u x) :=
  fun _ _ _ => p.at_bi u x

lemma ev (x : R →+* A) :
    (p.extend.app (sp x)).Comm (p.app x) (D.ev x) (E.ev x) (F.ev x) :=
  p.at_cup (sp x) (𝟙 _)

lemma commute {D' E' F' : AffCoeff S} {φ : R →+* T} {ψ : S →+* T}
    (q : Pair D' E' F')
    (a : D.Along D' φ ψ) (b : E.Along E' φ ψ) (c : F.Along F' φ ψ)
    (h : ∀ {A} [CommRing A] (x : T →+* A),
      (p.app (x.comp φ)).Comm (q.app (x.comp ψ)) (a.app x) (b.app x) (c.app x)) :
    (p.extend.pull (sp φ)).Comm (q.extend.pull (sp ψ)) a.extend b.extend c.extend := by
  intro U u i j k e v w
  apply F'.ext_pt (u ≫ sp ψ)
  intro A _ t
  rw [Coeff.Pair.pull_app, Coeff.Pair.pull_app, Along.at_app, p.at_cup _ _ e,
    q.at_cup _ _ e, Along.at_app, Along.at_app]
  exact h (ring (t ≫ u)) e _ _

end Pair

/-- Test equality of maps into an affine extension on affines. -/
lemma hom_ext (D : AffCoeff R) (φ : R →+* T) {C : Coeff (spec T)}
    (f g : C.Hom (D.extend.pull (sp φ)))
    (h : ∀ {A} [CommRing A] (x : T →+* A) (i) (a),
      (D.ev (x.comp φ)).f i ((f.app (sp x)).f i a) =
      (D.ev (x.comp φ)).f i ((g.app (sp x)).f i a)) :
    f = g := by
  have hh {A} [CommRing A] (x : spec A ⟶ spec T) : f.app x = g.app x := by
    rw [← sp_ring x]
    ext i a
    exact (D.ev_bijective ((ring x).comp φ) i).1 (h (ring x) i a)
  ext U u i a
  apply D.ext_pt (u ≫ sp φ)
  intro A _ x
  have he : ((D.extend.pull (sp φ)).r u x).f i ((f.app u).f i a) =
      ((D.extend.pull (sp φ)).r u x).f i ((g.app u).f i a) := by
    rw [f.natural, g.natural, hh]
  have H := congrArg ((D.atPt (x ≫ u ≫ sp φ) (𝟙 _)).f i) he
  erw [at_r_apply, at_r_apply] at H
  exact H

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff
