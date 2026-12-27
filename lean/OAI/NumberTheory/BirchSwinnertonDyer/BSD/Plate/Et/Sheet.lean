module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Const

/-!
# Associated analytic sheaf

Take a ring R and σ:R→ℂ. On QP R consider:

* nonnegative theories (presheaves of complexes),
* nonnegative systems of analytic sheaves compatible with
  étale pullback.

Taking global sections objectwise gives a functor from the second
to first. Conversely, the associated analytic sheaf with stalks
given by étale germs is left adjoint. We do not need to formalize
the adjunction.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory Filter Topology
open scoped BSD.Common.Analytic

namespace BSD.Plate.Et

variable {R : Type} [CommRing R] {X Y Z : QP R}

def NN (T : Theory (QP R)) : Prop := ∀ X, (T.obj X).GE 0

abbrev an (σ : R →+* ℂ) (f : X ⟶ Y) : CMap (X.space.pt σ) (Y.space.pt σ) :=
  ⟨f.hom.app σ, f.hom.continuous_app σ⟩

/-- A system of sheaves on analytic realizations, cartesian
along étale maps. -/
structure Sheet (σ : R →+* ℂ) where
  obj (X : QP R) : Sheaf (X.space.pt σ)
  pull {X Y : QP R} (f : X ⟶ Y) : (obj Y).Map (an σ f) (obj X)
  id (X : QP R) : pull (𝟙 X) = Sheaf.id (obj X)
  comp {X Y Z : QP R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull (f ≫ g) = (pull f).comp (pull g)
  et {X Y : QP R} (f : X ⟶ Y) : NB.ET f → (pull f).Bijective
  ge (X : QP R) : (obj X).GE 0


variable {σ : R →+* ℂ}

namespace Sheet

structure Hom (A B : Sheet σ) where
  app (X : QP R) : (A.obj X).Hom (B.obj X)
  natural {X Y : QP R} (f : X ⟶ Y) :
    (app X).comp (A.pull f) = (B.pull f).comp (app Y)

structure Pair (A B C : Sheet σ) where
  app (X : QP R) : (A.obj X).Pair (B.obj X) (C.obj X)
  natural {X Y : QP R} (f : X ⟶ Y) (x : X.space.pt σ) (a : _) (b : _) :
    C.pull f x (app Y _ a b) = app X x (A.pull f x a) (B.pull f x b)

@[instance_reducible] def Γ (A : Sheet σ) : Theory (QP R) where
  obj X := (A.obj X).Γ
  pull f := (A.pull f).Γ
  pull_id _ _ := by rw [A.id]; rfl
  pull_comp _ _ _ := by rw [A.comp]; rfl

lemma nn (A : Sheet σ) : NN A.Γ := fun X => (A.ge X).Γ

variable {A B C : Sheet σ}

@[instance_reducible] def Hom.Γ (u : A.Hom B) : A.Γ.Hom B.Γ where
  app X := (u.app X).Γ
  natural f x := congrArg (fun g => Sheaf.Map.Γ g x) (u.natural f)

@[instance_reducible] def Pair.Γ (p : A.Pair B C) : A.Γ.Pair B.Γ C.Γ where
  app X := (p.app X).Γ
  natural f _ _ := Sheaf.Γ.ext (fun x => p.natural f x _ _)

end Sheet

variable (σ) {T U V : Theory (QP R)} (ht : NN T) (hu : NN U) (hv : NN V)

/-- Associated analytic sheaf. -/
@[instance_reducible] def free : Sheet σ where
  obj X := {
    stalk := stalk T
    Good := Good
    good_congr := Good.congr
    good_eventually := Good.eventually
    good_zero := good_zero T
    good_add := fun {x s t} hs ht => by
      rw [← sub_neg_eq_add, ← zero_sub t]
      exact hs.sub ((good_zero T x).sub ht)
    good_neg := fun {x s} hs => by rw [← zero_sub]; exact (good_zero T x).sub hs
    good_part := Good.part
    good_d := Good.d
    separated := Good.zero
    realize := exists_good
    bdd := ⟨0, fun x => (sink T x).ge (fun _ => ht _)⟩ }
  pull f := {
    at_ _ := stalkPull T f rfl
    good' h := Good.pull h f rfl }
  id _ := Sheaf.Map.ext (fun _ => DG.Hom.ext (pull_id T))
  comp f g := Sheaf.Map.ext (fun _ => DG.Hom.ext (pull_comp T f g rfl rfl rfl))
  et f e _ := pull_bijective T f rfl e
  ge _ x := (sink T x).ge (fun _ => ht _)

@[instance_reducible] def freeMap (u : T.Hom U) : (free σ ht).Hom (free σ hu) where
  app _ := { at_ := stalkMap u, good' h := Good.map h u }
  natural f := Sheaf.Map.ext (fun _ => DG.Hom.ext (map_pull u f rfl))

lemma qi_freeMap (u : T.Hom U) (h : ∀ X, (u.app X).QI)
    (X) (x : X.space.pt σ) :
    ((freeMap σ ht hu u).app X x).QI :=
  (sink T x).qi_map (sink U x) (u.pre _) (fun _ => h _)

@[instance_reducible] def freePair (p : T.Pair U V) :
    (free σ ht).Pair (free σ hu) (free σ hv) where
  app _ := { at_ := stalkPair p, good' h k := Good.pair h k p }
  natural f _ _ _ := (pair_pull p f rfl _ _).symm

@[instance_reducible] def ofFree : T.Hom (free σ ht).Γ where
  app _ := Sheaf.Γ.lift (res T) (fun _ _ => good_res _ _)
  natural f a := Sheaf.Γ.ext (fun _ => (pull_res T f rfl a).symm)

lemma freeMap_ofFree (u : T.Hom U) (X) (a : T.obj X) :
    (freeMap σ ht hu u).Γ.app X ((ofFree σ ht).app X a) =
    (ofFree σ hu).app X (u.app X a) :=
  Sheaf.Γ.ext (fun x => map_res u x a)

lemma freePair_ofFree (p : T.Pair U V) (X) (a : T.obj X) (b : U.obj X) :
    (freePair σ ht hu hv p).Γ.app X ((ofFree σ ht).app X a) ((ofFree σ hu).app X b) =
    (ofFree σ hv).app X (p.app X a b) :=
  Sheaf.Γ.ext (fun x => pair_res p x a b)


variable {σ}

namespace Sheet

variable (A : Sheet σ)
variable {x : X.space.pt σ} {y : Y.space.pt σ} {z : Z.space.pt σ}

@[instance_reducible] def atPull (f : X ⟶ Y) (h : f.hom.app σ x = y) :
    ((A.obj Y).stalk y).Hom ((A.obj X).stalk x) :=
  (A.pull f x).comp ((A.obj Y).move h.symm)

lemma atPull_id (a : (A.obj X).stalk x) :
    A.atPull (𝟙 X) rfl a = a := by
  unfold atPull
  rw [A.id]
  rfl

lemma atPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (w : X ⟶ Z) (e : f ≫ g = w)
    (hf : f.hom.app σ x = y) (hg : g.hom.app σ y = z)
    (hw : w.hom.app σ x = z) (a) :
    A.atPull f hf (A.atPull g hg a) = A.atPull w hw a := by
  subst w y z
  unfold atPull
  rw [A.comp]
  rfl

lemma atPull_section (f : X ⟶ Y) (h : f.hom.app σ x = y)
    (a : (A.obj Y).Γ) :
    A.atPull f h (a y) = (A.pull f).Γ a x := by subst y; rfl

lemma atPull_bijective (f : X ⟶ Y) (h : f.hom.app σ x = y) (et : NB.ET f) :
    Function.Bijective (A.atPull f h) := by
  subst y
  exact A.et f et x


lemma square (f : X ⟶ Y) (hf : f.hom.app σ x = y)
    (i : NB x) (j : NB y) (u : i.dom ⟶ j.dom)
    (hu : u.hom.app σ i.pt = j.pt) (e : u ≫ j.π = i.π ≫ f) (a) :
    A.atPull u hu (A.atPull j.π j.maps a) =
    A.atPull i.π i.maps (A.atPull f hf a) := by
  have hw : (i.π ≫ f).hom.app σ i.pt = y :=
    (congrArg (f.hom.app σ) i.maps).trans hf
  rw [A.atPull_comp _ _ _ e hu j.maps hw,
    A.atPull_comp _ _ _ rfl i.maps hf hw]

private lemma desc (x : X.space.pt σ) :
    ∃ p : (stalk A.Γ x).Hom ((A.obj X).stalk x),
      ∀ (i : NB x) (a : (A.obj i.dom).Γ),
        A.atPull i.π i.maps (p (germ A.Γ i a)) = a i.pt := by
  let q (i : NB x) : (A.Γ.obj i.dom).Hom ((A.obj X).stalk x) :=
    ((A.atPull i.π i.maps).inverse₀ (A.atPull_bijective _ _ i.et)).comp
      ((A.obj i.dom).eval i.pt)
  have hq (i : NB x) (a : (A.obj i.dom).Γ) : A.atPull i.π i.maps (q i a) = a i.pt :=
    DG.Hom.apply_inverse₀ _ _ _
  have h {i j : NB x} (u : i ⟶ j) (a) : q i (A.Γ.pull u.arrow a) = q j a := by
    apply (A.atPull_bijective _ i.maps i.et).injective
    rw [hq, ← A.atPull_comp _ _ _ u.comm u.maps j.maps i.maps, hq, A.atPull_section]
    rfl
  refine ⟨(sink A.Γ x).desc q h, fun i a => ?_⟩
  have e := (sink A.Γ x).desc_apply q h i a
  exact (congrArg _ e).trans (hq i a)

@[no_expose] def reify (x : X.space.pt σ) : (stalk A.Γ x).Hom ((A.obj X).stalk x) :=
  (A.desc x).choose

lemma reify_germ (i : NB x) (a : (A.obj i.dom).Γ) :
    A.atPull i.π i.maps (A.reify x (germ A.Γ i a)) = a i.pt :=
  (A.desc x).choose_spec i a

lemma reify_res (a : (A.obj X).Γ) :
    A.reify x (res A.Γ x a) = a x :=
  (A.atPull_id _).symm.trans (A.reify_germ (NB.top x) a)

lemma reify_pull (f : X ⟶ Y) (h : f.hom.app σ x = y) (b) :
    A.reify x (stalkPull A.Γ f h b) = A.atPull f h (A.reify y b) := by
  obtain ⟨j,a,rfl⟩ := germ_surj A.Γ b
  obtain ⟨i,u,e,hu⟩ := NB.exists_lift f h j
  apply (A.atPull_bijective _ i.maps i.et).injective
  rw [pull_germ A.Γ _ _ _ _ _ e hu, A.reify_germ, ← A.square f h i j u hu e,
    A.reify_germ, A.atPull_section]
  rfl

lemma good_of_et (i : NB x) (s : ∀ y, (A.obj X).stalk y)
    (hs : (A.obj i.dom).Good i.pt (fun z => A.pull i.π z (s _))) :
    (A.obj X).Good x s := by
  obtain ⟨t,ht,e⟩ := (A.obj X).realize (s x)
  have m : an σ i.π i.pt = x := i.maps
  rw [← m] at ht e
  have r := ((A.pull i.π).good ht).eq hs (congrArg _ e)
  rw [m] at ht
  apply ht.congr
  rw [← map_nhds i, eventually_map]
  exact r.mono (fun z hz => (A.et _ i.et z).injective hz)

lemma reify_good {s : Raw A.Γ X σ} (hs : Good x s) :
    (A.obj X).Good x (fun z => A.reify z (s z)) := by
  obtain ⟨i,a,ha⟩ := hs
  change (A.obj i.dom).Γ at a
  apply A.good_of_et i
  apply (a.good _).congr
  filter_upwards [ha] with z hz
  rw [← A.reify_res, ← hz, Et.pull, A.reify_pull]
  rfl

@[instance_reducible] def counit : (free σ A.nn).Hom A where
  app _ := { at_ := A.reify, good' := A.reify_good }
  natural f := Sheaf.Map.ext (fun _ => DG.Hom.ext (A.reify_pull f rfl))

lemma counit_ofFree (a : (A.obj X).Γ) :
    A.counit.Γ.app X ((ofFree σ A.nn).app X a) = a :=
  Sheaf.Γ.ext (fun _ => A.reify_res _)

end Sheet

/-- Distinguished constants in a theory. -/
structure Stamp (A : Type) [AddCommGroup A] (T : Theory (QP R)) where
  app (X : QP R) : (DG.single A).Hom (T.obj X)
  natural {X Y : QP R} (f : X ⟶ Y) (a : A) :
    T.pull f (app Y a) = app X a

variable (σ)

/-- Constant coefficient system. -/
@[instance_reducible] def plain (A : Type) [AddCommGroup A] : Sheet σ where
  obj _ := Sheaf.constant _ A
  pull _ := Sheaf.constantMove A _
  id _ := rfl
  comp _ _ := rfl
  et _ _ _ := Function.bijective_id
  ge _ _ := (DG.single_single _ _).ge

@[instance_reducible] def plainStamp (A : Type) [AddCommGroup A] :
    Stamp A (plain σ A).Γ where
  app _ := Sheaf.constantSection _ A
  natural _ _ := rfl

@[instance_reducible] def plainPair (A : Type) [CommRing A] :
    (plain σ A).Pair (plain σ A) (plain σ A) where
  app _ := Sheaf.mulPair _ A
  natural _ _ _ _ := rfl

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

@[instance_reducible] def plainMap (f : A →+ B) :
    (plain σ A).Hom (plain σ B) where
  app _ := Sheaf.constantMap _ f
  natural _ := rfl

@[instance_reducible] def Stamp.map (s : Stamp A T) (u : T.Hom U) : Stamp A U where
  app X := (u.app X).comp (s.app X)
  natural f _ := by rw [DG.Hom.comp_apply, ← u.natural, s.natural]; rfl

def Respects (s : Stamp A T) (t : Stamp A U) (u : T.Hom U) : Prop :=
  ∀ X a, u.app X (s.app X a) = t.app X a

/-- Constant sheaf to associated analytic sheaf. -/
@[instance_reducible] def graft (s : Stamp A T) :
    (plain σ A).Hom (free σ ht) where
  app X := Sheaf.ofConst ⟨_,(DG.single_single _ _).ge⟩ _ ((s.map (ofFree σ ht)).app X)
  natural f := Sheaf.Map.ext (fun x => DG.Hom.ext (fun a =>
    (congrArg (res T x) (s.natural f a).symm).trans (pull_res T f rfl _).symm))

lemma graft_apply (s : Stamp A T) (X) (x : X.space.pt σ) (a : A) :
    (graft σ ht s).app X x a = res T x (s.app X a) := rfl

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
