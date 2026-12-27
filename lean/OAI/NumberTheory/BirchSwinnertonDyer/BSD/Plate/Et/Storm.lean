module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Promenade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Navigation

/-!
# From weather systems to the fleet

Data required per finite coefficient ring and per embedding τ:
a weather system such that

* singular theory at τ (even other finite coefficients) is local;
* singular theory at any σ is dense;
* right pairing compatibility.

Here we assemble comparison, including continuity by Promenade.

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.Plate.Et

open Theory Cloud

variable {k : Type} [Field k]

@[instance_reducible] def snow (A : Type) [AddCommGroup A] (σ : k →+* ℂ) : Cloud k A where
  T := (Sing A).pre (QP.ptFunctor σ)
  ge _ := Sing.Co_GE _ _
  s := {
    app _ := DG.ofSingle _ 0 (Sing.cnst _ A) (Sing.deg_cnst _) (Sing.cycle_cnst _)
    natural f := Sing.pull_cnst (f.pt σ).hom.continuous }

section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma snow_H (σ : k →+* ℂ) (X : QP k) (a : A) :
    ((snow A σ).s.app X).H ((DG.single A).cl a rfl) =
    label (QP.ptFunctor σ) X A a := by
  rw [DG.Hom.H_cl]
  exact Sing.cl_cnst _ _

@[instance_reducible] def sleet (f : A →+ B) (σ : k →+* ℂ) :
    Arrow (snow A σ) ((snow B σ).restrict f) where
  hom := (Sing.tCoeff f).pre (QP.ptFunctor σ)
  respects _ _ := Sing.coeff_cnst _ _ _

@[instance_reducible] def slide (A : Type) [AddCommGroup A] {σ τ : k →+* ℂ}
    (u : QP.ptFunctor τ ⟶ QP.ptFunctor σ) : Arrow (snow A σ) (snow A τ) where
  hom := (Sing A).nat u
  respects X := Sing.pull_cnst (u.app X).hom.continuous


abbrev Cloud.Mul (X : Cloud k A) := X.T.Pair X.T X.T

abbrev ice (A : Type) [CommRing A] (σ : k →+* ℂ) : (snow A σ).Mul :=
  (Sing.tCup A).pre (QP.ptFunctor σ)

abbrev across {X Y : Cloud k A} (f : Arrow X Y) (a : X.Mul) (b : Y.Mul) :=
  a.CommSq b f.hom f.hom f.hom

structure Tamp (A : Type) [CommRing A] (τ : k →+* ℂ) where
  w : Weather k A
  here : w.Local (snow A τ)
  localChange {B : Type} [CommRing B] [Finite B] (f : A →+ B) :
    w.Local ((snow B τ).restrict f)
  dense (σ : k →+* ℂ) : w.Dense (snow A σ)
  solid :
    ∃ a : w.Hub.Mul, ∀ σ : k →+* ℂ, ∃ b : (w.R (snow A σ)).Mul,
      across (w.η _) (ice A σ) b ∧ across (w.β _) a b

structure Storm (k : Type) [Field k] where
  test : Test k
  fin (D : Dia (QP k)) (σ : k →+* ℂ) (A : Type) [CommRing A] [Finite A] :
    Finite ((D.pt σ).B A)
  tamp (A : Type) [CommRing A] [Finite A] (τ : k →+* ℂ) : Tamp A τ

end

namespace Storm

variable (s : Storm k) (A : Type) [CommRing A] [Finite A]

@[instance_reducible] def climate : Climate k A (k →+* ℂ) where
  X := snow A
  w τ := (s.tamp A τ).w
  here τ := (s.tamp A τ).here
  dense σ τ := (s.tamp A τ).dense σ


abbrev step (σ τ : k →+* ℂ) (D : Dia (QP k)) :
    ((D.pt σ).B A).Hom ((D.pt τ).B A) :=
  (s.climate A).gal σ τ D

lemma rule {D E L : Dia (QP k)} (r : Theory.Rule D E L) (σ τ : k →+* ℂ) (x y) :
    s.step A σ τ L (r.atPt σ A x y) =
      r.atPt τ A (s.step A σ τ D x) (s.step A σ τ E y) := by
  let t := s.tamp A τ
  obtain ⟨a,h⟩ := t.solid
  obtain ⟨b,b₁,b₂⟩ := h σ
  obtain ⟨c,c₁,c₂⟩ := h τ
  exact t.w.pair (t.dense σ) t.here (r.op _ (ice A σ)) (r.op _ (ice A τ))
    (r.op _ a) (r.op _ b) (r.op _ c)
    (r.comm _ _ _ _ _ b₁) (r.comm _ _ _ _ _ b₂)
    (r.comm _ _ _ _ _ c₂) (r.comm _ _ _ _ _ c₁) x y

lemma step_slide (σ τ : k →+* ℂ) (u : QP.ptFunctor τ ⟶ QP.ptFunctor σ)
    (D : Dia (QP k)) :
    s.step A σ τ D = (D.nat u).B A :=
  congrFun ((s.climate A).forced _ _ (.fwd (slide A u))).symm D


lemma mark (σ τ : k →+* ℂ) (X : QP k) (a : A) :
    s.step A σ τ (.of X) (label (QP.ptFunctor σ) X A a) =
      label (QP.ptFunctor τ) X A a := by
  rw [← snow_H, ← snow_H]
  exact ((s.climate A).flight σ τ).stamp X ((DG.single A).cl a rfl)

@[instance_reducible] def race : Race (QP.ptFunctor (R := k)) where
  glide A _ _ := s.step A
  connect A _ _ := (s.climate A).connect
  trans A _ _ i j l D x :=
    DFunLike.congr_fun (congrFun ((s.climate A).trans i j l) D) x
  coeff {A B} _ _ _ _ f i j :=
    (s.climate A).coeff (s.climate B) i j f ((s.tamp A j).localChange f)
      (sleet f i) (sleet f j)
  cnst X A _ _ i j := s.mark A i j X
  rule r A _ _ := s.rule A r


end Storm

namespace Vapor

variable {σ τ : k →+* ℂ} {X Y : QP k}

/-- Point transport. -/
@[instance_reducible] def pane (h : X.Close τ σ) :
    X.pt τ ≅ X.pt σ :=
  (QP.ptFunctor (.id ℂ)).mapIso h.iso

lemma pane_natural (f : X ⟶ Y) (h : X.Close τ σ) (g : Y.Close τ σ)
    (u : f.bc τ ≫ g.hom = h.hom ≫ f.bc σ) :
    f.pt τ ≫ (pane g).hom = (pane h).hom ≫ f.pt σ := by
  have t := congrArg (QP.ptFunctor (.id ℂ)).map u
  rw [Functor.map_comp,Functor.map_comp] at t
  exact t

variable (A : Type) [AddCommGroup A]

@[instance_reducible] def glass (h : X.Close τ σ) :
    ((snow A σ).T.obj X).Hom ((snow A τ).T.obj X) :=
  (Sing A).pull (pane h).hom

lemma glass_natural (f : X ⟶ Y) (h : X.Close τ σ) (g : Y.Close τ σ)
    (u : f.bc τ ≫ g.hom = h.hom ≫ f.bc σ) (x) :
    glass A h ((snow A σ).T.pull f x) =
      (snow A τ).T.pull f (glass A g x) := by
  change (Sing A).pull _ ((Sing A).pull (f.pt σ) x) =
    (Sing A).pull (f.pt τ) ((Sing A).pull _ x)
  rw [← Theory.pull_comp, ← Theory.pull_comp,pane_natural f h g u]


lemma glass_qi (h : X.Close τ σ) : (glass A h).QI :=
  (Dia.ofIso (pane h)).ev_bijective (Sing A)

open Classical in
def fog (σ τ : k →+* ℂ) (X : QP k) :
    ((snow A σ).T.obj X).Hom ((snow A τ).T.obj X) :=
  if h : X.Close τ σ then glass A h else 0

lemma fog_eq (h : X.Close τ σ) : fog A σ τ X = glass A h :=
  _root_.dite_eq_left h

variable (σ)
variable {F : Ultrafilter (k →+* ℂ)}

lemma close (hg : ∀ x, ∀ᶠ τ : k →+* ℂ in F, τ x = σ x) (X : QP k) :
    ∀ᶠ τ : k →+* ℂ in F, X.Close τ σ :=
  X.eventually_close (a := id) (b := fun _ => σ) hg

@[instance_reducible] def bridge (hg : ∀ x, ∀ᶠ τ : k →+* ℂ in F, τ x = σ x) :
    Bridge F (snow A σ) (snow A) where
  app := fog A σ
  natural {X Y} f := by
    filter_upwards [close σ hg X,close σ hg Y,
      QP.eventually_close_naturality (a := id) (b := fun _ => σ) f hg] with τ h g u
    rw [fog_eq A h,fog_eq A g]
    exact glass_natural A f h g (u h g)
  respects X := by
    filter_upwards [close σ hg X] with τ h
    rw [fog_eq A h]
    exact Sing.pull_cnst (pane h).hom.hom.continuous


lemma get (D : Dia (QP k)) (h : D.Close τ σ)
    (x : D.eval (snow A σ).T) (i : D.shape.I) :
    fog A σ τ _ (D.get _ x i) =
      D.get (snow A τ).T (h.atId.eval (Sing A) x) i := by
  rw [fog_eq A (h.obj i)]
  exact (h.atId.get_eval (Sing A) x i).symm

end Vapor

namespace Storm

variable (s : Storm k) (σ : k →+* ℂ) (D : Dia (QP k))
variable (A : Type) [CommRing A] [Finite A]

lemma ultra (F : Ultrafilter (k →+* ℂ))
    (hg : ∀ x, ∀ᶠ τ : k →+* ℂ in F, τ x = σ x) (a) :
    ∀ᶠ τ in F, ∀ (h : D.Close τ σ), s.step A σ τ D a = h.atId.B A a := by
  let b := Vapor.bridge σ A hg
  have qi (X : QP k) : ∀ᶠ τ in F, (b.app τ X).QI := by
    filter_upwards [Vapor.close σ hg X] with τ h
    change (Vapor.fog A σ τ X).QI
    rw [Vapor.fog_eq A h]
    exact Vapor.glass_qi A h
  have v := (s.climate A).agree F σ id b s.test (fun X => s.fin (.of X) σ A) qi D a
  filter_upwards [v] with τ hv
  intro h
  exact hv (h.atId.eval (Sing A)) (Vapor.get σ A D h)


@[instance_reducible] def nav : Navigation k where
  race := s.race
  ptMap D A _ _ σ τ i h hi := DFunLike.congr_fun (s.step_slide A σ τ (QP.ptMap i h hi) D)
  close D A _ _ σ f hf := by
    have v (a) : ∀ᶠ τ in f, ∀ (h : D.Close τ σ), s.step A σ τ D a = h.atId.B A a :=
      mem_iff_ultrafilter.mpr fun F le => s.ultra σ D A F (fun x => le (hf x)) a
    have := s.fin D σ A
    filter_upwards [eventually_all.mpr v] with τ hv
    exact fun h a => hv a h

variable {K : Type} [Field K] (t : Storm K) (i : k →+* K)

lemma bc :
    t.nav.over i = s.nav.race.restrict (fun σ : K →+* ℂ => σ.comp i) := by
  apply Race.ext
  intro A _ _ σ τ D
  have e := ((t.climate A).flight σ τ).pre (QP.baseChange i)
  exact congrFun ((s.climate A).forced (σ.comp i) (τ.comp i) e) D


end Storm

def runFleet (s : ∀ (k : Type) [Field k] [IsAlgClosed k], Storm k) : Fleet where
  nav k _ _ := (s k).nav
  bc i := (s _).bc (s _) i

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
