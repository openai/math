module

public import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.SecFamily
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Effective fpqc descent of QC modules

For a family jointly surjective for the fpqc topology (e.g. a Zariski open
cover), a QC module can be given by a family of QC modules together with
identifications on pairwise pullbacks satisfying the cocycle condition.
We present the cocycle pointwise on pairs with equal images.

We first descend to the image subspace (union of the pointwise images);
this step is formal. We then extend across this fpqc dense monomorphism
using flat base change of sections.
-/

noncomputable section
open CategoryTheory

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X : Space k}
variable {ι : Type*} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X} {M : ∀ i, QC (Y i)}

/-- A descent cocycle. -/
structure Cocycle (f : ∀ i, Y i ⟶ X) (M : ∀ i, QC (Y i)) where
  /-- Comparison over a common point -/
  tr {i j} {A} (y : Y i A) (z : Y j A) (e : (f i).app y = (f j).app z) :
    (M i).obj y →ₗ[A] (M j).obj z
  refl {i} {A} (y : Y i A) (m) : tr y y rfl m = m
  trans {i j l} {A} (y : Y i A) (z : Y j A) (t : Y l A) (e e') (m) :
    tr z t e' (tr y z e m) = tr y t (e.trans e') m
  naturality {i j} {A B} {y : Y i A} {z : Y j A} (φ : A ⟶ B)
    (e : (f i).app y = (f j).app z) (m) :
    (M j).map φ rfl (tr y z e m) =
      tr ((Y i).map φ y) ((Y j).map φ z) (by simp only [Space.Hom.naturality, e])
        ((M i).map φ rfl m)

namespace Cocycle

variable (c : Cocycle f M)
variable {i j : ι} {A B : CommAlgCat.{0} k}

lemma map_tr {y : Y i A} {z : Y j A} {u : Y i B} {v : Y j B}
    (φ : A ⟶ B) (e : (f i).app y = (f j).app z)
    (h : (Y i).map φ y = u) (h' : (Y j).map φ z = v) (m) :
    (M j).map φ h' (c.tr y z e m) =
      c.tr u v (by subst u v; simp only [Space.Hom.naturality, e]) ((M i).map φ h m) := by
  subst u v
  exact c.naturality φ e m

lemma bijective (y : Y i A) (z : Y j A) (e) : Function.Bijective (c.tr y z e) :=
  Function.bijective_iff_has_inverse.mpr ⟨c.tr z y e.symm,
    fun m => (c.trans _ _ _ e e.symm m).trans (c.refl ..),
    fun m => (c.trans _ _ _ e.symm e m).trans (c.refl ..)⟩

open Space

/-- Construct from morphisms on overlaps. -/
def ofOverlap
    (g : ∀ i j, (pull (pb.fst (f i) (f j))).obj (M i) ⟶
          (pull (pb.snd (f i) (f j))).obj (M j))
    (refl : ∀ i ⦃A⦄ (y : Y i A) (m), (g i i).app ⟨(y, y), rfl⟩ m = m)
    (trans : ∀ i j l ⦃A⦄ (y : Y i A) (z : Y j A) (t : Y l A) (e e') (m),
      (g j l).app ⟨(z, t), e'⟩ ((g i j).app ⟨(y, z), e⟩ m) =
        (g i l).app ⟨(y, t), e.trans e'⟩ m) :
    Cocycle f M where
  tr y z e := (g _ _).appL ⟨(y, z), e⟩
  refl y m := refl _ y m
  trans y z t e e' m := trans _ _ _ y z t e e' m
  naturality {i j _ _ y z} φ e m :=
    ((g i j).naturality (x := ⟨(y, z), e⟩) φ rfl m).symm

/-- Compatibility of identifications with the cocycle. -/
def Compatible {N : QC X} (a : ∀ i, (pull (f i)).obj N ≅ M i) : Prop :=
  ∀ i j ⦃A⦄ (y : Y i A) (z : Y j A) (e : (f i).app y = (f j).app z) (m),
    c.tr y z e ((a i).hom.app y m) = (a j).hom.app z (N.move e m)

end Cocycle
end OAI.NumberTheory.Langlands.AG.QC
end

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X : Space k}
variable {ι : Type*} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X} {M : ∀ i, QC (Y i)}

namespace Cocycle

variable (c : Cocycle f M)
variable {A B C : CommAlgCat.{0} k}
variable {i j l : ι}

/-- Transition between points over a morphism. -/
def along (φ : A ⟶ B) (y : Y i A) (z : Y j B)
    (h : X.map φ ((f i).app y) = (f j).app z) :
    (M i).obj y →ₛₗ[φ.hom.toRingHom] (M j).obj z :=
  (c.tr _ z (((f i).naturality φ y).trans h)).comp ((M i).mapL φ rfl)

lemma bc_along (φ : A ⟶ B) (y : Y i A) (z : Y j B) (h) :
    IsBC (c.along φ y z h) :=
  (IsBC.bijective_iff.mpr (c.bijective ..)).comp ((M i).isBC φ rfl)

lemma along_apply (φ : A ⟶ B) (y : Y i A) (z : Y j B) (h)
    {u : Y i B} (e : (Y i).map φ y = u) (m) :
    c.along φ y z h m =
      c.tr u z (by rw [← e, (f i).naturality, h]) ((M i).map φ e m) := by
  subst u; rfl

lemma along_id (y : Y i A) (m) :
    c.along (𝟙 _) y y (X.map_id _) m = m := by
  rw [c.along_apply _ _ _ _ ((Y i).map_id _), c.refl, (M i).map_id]

lemma along_along (φ : A ⟶ B) (ψ : B ⟶ C) (y : Y i A) (z : Y j B) (t : Y l C)
    (h h') (m) :
    c.along ψ z t h' (c.along φ y z h m) =
      c.along (φ ≫ ψ) y t (by rw [X.map_comp, h, h']) m := by
  rw [c.along_apply ψ _ _ _ rfl, c.along_apply φ _ _ _ rfl, c.naturality,
    c.trans, (M i).map_map, c.along_apply _ _ _ _ ((Y i).map_comp φ ψ y)]

def image (f : ∀ i, Y i ⟶ X) : Subsp X where
  mem x := ∃ i y, (f i).app y = x
  map φ := by
    rintro x ⟨i, y, rfl⟩
    exact ⟨i, _, (f i).naturality φ y⟩

def ix (x : (image f).space A) : ι := x.property.choose
def rep (x : (image f).space A) : Y (ix x) A := x.property.choose_spec.choose
lemma eq_rep (x : (image f).space A) : (f _).app (rep x) = x.val :=
  x.property.choose_spec.choose_spec

def onImage : QC (image f).space :=
  QC.mk' (fun x => (M _).obj (rep x))
    (fun {A B x y} φ e => c.along φ (rep x) (rep y)
      (by rw [eq_rep, eq_rep, ← e]; rfl))
    (fun x => c.along_id _)
    (fun φ ψ _ _ _ => c.along_along φ ψ ..)
    (fun _ _ => c.bc_along ..)

def includePoint (f : ∀ i, Y i ⟶ X) (y : Y i A) : (image f).space A :=
  ⟨_, i, y, rfl⟩

def includeMap (f : ∀ i, Y i ⟶ X) (i : ι) : Y i ⟶ (image f).space where
  app := includePoint f
  naturality φ y := Subtype.ext ((f i).naturality φ y)

def compare (i : ι) : (pull (includeMap f i)).obj c.onImage ⟶ M i :=
  Hom.mk'
    (fun y => c.tr (rep (includePoint f y)) y (eq_rep _))
    (by
      intro A B y z φ e m
      subst z
      let x := includePoint f y
      let x' := includePoint f ((Y i).map φ y)
      have h : X.map φ ((f _).app (rep x)) = (f _).app (rep x') := by
        rw [eq_rep, eq_rep]
        exact ((f i).naturality φ y).symm
      change c.tr (rep x') ((Y i).map φ y) (eq_rep x')
          (c.along φ _ _ h m) =
        (M i).map φ rfl (c.tr (rep x) y (eq_rep x) m)
      erw [c.along_apply φ _ _ _ rfl, c.trans, c.naturality])

variable {N : QC X} (d : (pull (image f).ι).obj N ⟶ c.onImage)

def leg (i : ι) : (pull (f i)).obj N ⟶ M i :=
  (pull (includeMap f i)).map d ≫ c.compare i

lemma leg_app (y : Y i A) (x : (image f).space A)
    (e : x.val = (f i).app y) (m : N.obj x.val) :
    (c.leg d i).app y (N.move e m) =
      c.tr (rep x) y ((eq_rep x).trans e) (d.app x m) := by
  obtain rfl : x = includePoint f y := Subtype.ext e
  rfl

lemma leg_compat (y : Y i A) (z : Y j A) (e) (m) :
    c.tr y z e ((c.leg d i).app y m) =
      (c.leg d j).app z (N.move e m) :=
  (c.trans (rep (includePoint f y)) y z (eq_rep _) e _).trans
    (c.leg_app d z (includePoint f y) e m).symm

lemma leg_bijective (y : Y i A)
    (hd : Function.Bijective (d.app (includePoint f y))) :
    Function.Bijective ((c.leg d i).app y) :=
  (c.bijective (rep (includePoint f y)) y (eq_rep _)).comp hd

lemma exists_leg (hf : FpqcJoint f) :
    ∃ (N : QC X) (a : ∀ i, (pull (f i)).obj N ⟶ M i),
      (∀ i ⦃A⦄ (y : Y i A), Function.Bijective ((a i).app y)) ∧
      (∀ i j ⦃A⦄ (y : Y i A) (z : Y j A) (e) (m),
        c.tr y z e ((a i).app y m) = (a j).app z (N.move e m)) := by
  have h : FpqcSurj (image f).ι := by
    intro A x
    refine (hf x).mono ?_
    exact fun φ e => ⟨⟨_, e⟩, rfl⟩
  obtain ⟨S⟩ := SecFamily.nonempty h.shortOver c.onImage
  exact ⟨_, c.leg (S.fromExtend h), fun _ _ y =>
    c.leg_bijective _ y (S.bijective_atPoint _), fun _ _ _ => c.leg_compat _⟩

end Cocycle

/-- Effective descent of quasi-coherent modules. -/
public theorem Cocycle.exists_glue (c : Cocycle f M) (h : FpqcJoint f) :
    ∃ (N : QC X) (a : ∀ i, (pull (f i)).obj N ≅ M i), c.Compatible a := by
  obtain ⟨N, a, b, h⟩ := c.exists_leg h
  have (i : ι) : IsIso (a i) := isIso_of_app_bijective _ (b i)
  exact ⟨N, fun i => asIso (a i), h⟩

end OAI.NumberTheory.Langlands.AG.QC

namespace OAI.NumberTheory.Langlands.AG

open QC

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}

public lemma FpqcSurj.pull_faithful (h : FpqcSurj f) : (pull f).Faithful where
  map_injective e := h.joint.qc_ext fun _ => e

set_option backward.isDefEq.respectTransparency.types false in
/-- Invariance of QC under fpqc-local equivalence. -/
public lemma FpqcSurj.pull_isEquivalence (h : FpqcSurj f)
    (inj : ∀ ⦃A⦄ ⦃x y : X A⦄, f.app x = f.app y →
      FLocal A fun φ => X.map φ x = X.map φ y) :
    (pull f).IsEquivalence where
  faithful := h.pull_faithful
  full := by
    constructor
    intro M N g
    refine Exists.imp (fun a ha => ha ()) (h.joint.exists_qc_hom (fun _ => g) ?_)
    intro _ _ A x y e m
    refine eq_of_fLocal ((inj e).mono ?_)
    intro B φ eq
    -- y maps to y', x also to y'. Use point-dependent naturality.
    have H := g.naturality φ eq m
    have H' := g.naturality φ (x := y) rfl (M.move e m)
    simp only [pull_obj_map, M.map_move] at H H'
    apply (N.moveEquiv (f.naturality φ y).symm).injective
    simp only [N.map_move, moveEquiv_apply, move_map]
    exact H.symm.trans H'
  essSurj := by
    constructor
    intro M
    -- There is canonical transport of elements between locally equal points.
    have ex (A) (x y : X A) (e : f.app x = f.app y) (m : M.obj x) :
        ∃ n : M.obj y, ∀ ⦃B⦄ (φ : A ⟶ B) ⦃z⦄ (hx : X.map φ x = z)
          (hy : X.map φ y = z), M.map φ hy n = M.map φ hx m := by
      refine Exists.imp ?_ (exists_value (M := M) (x := y)
        (fun {_} φ {z} _ n => ∃ hx : X.map φ x = z, M.map φ hx m = n) ?_ ?_ ?_)
      · exact fun t ht _ φ _ hx hy => ht φ hy ⟨hx, rfl⟩
      · rintro B C φ ψ z t hy h' _ ⟨hx, rfl⟩
        exact ⟨by rw [X.map_comp, hx, h'], (M.map_map ..).symm⟩
      · rintro B φ z hy _ _ ⟨hx, rfl⟩ ⟨_, rfl⟩
        rfl
      · exact (inj e).mono fun _ hx => ⟨_, hx, rfl⟩
    choose t T using ex
    let c : Cocycle (fun _ : Unit => f) (fun _ => M) := {
      tr := fun x y e => {
        toFun := t _ x y e
        map_add' := fun u v => eq_of_fLocal ((inj e).mono fun φ hx => by
          rw [T _ _ _ _ _ φ hx, M.map_add', M.map_add',
            T _ _ _ _ _ φ hx, T _ _ _ _ _ φ hx])
        map_smul' := fun a u => eq_of_fLocal ((inj e).mono fun φ hx => by
          rw [T _ _ _ _ _ φ hx, M.map_smul', M.map_smul', T _ _ _ _ _ φ hx]; rfl)
      }
      refl := fun x m => eq_of_fLocal (.of_forall fun φ => T _ x x _ m φ rfl rfl)
      trans := by
        intro _ _ _ A x y z e e' m
        change t _ _ _ e' (t _ _ _ e m) = t _ _ _ _ m
        refine eq_of_fLocal (((inj e).and (inj e')).mono ?_)
        rintro B φ ⟨hx, hy⟩
        rw [T _ _ _ _ _ φ hy, T _ _ _ _ _ φ (hx.trans hy), T _ _ _ _ _ φ (hx.trans hy)]
      naturality := by
        intro _ _ A B x y φ e m
        change M.map φ rfl (t _ _ _ e m) = t _ _ _ _ (M.map φ rfl m)
        refine eq_of_fLocal (((inj e).base φ).mono ?_)
        intro C ψ hx
        rw [M.map_map]
        rw [X.map_comp _ _ y] at hx
        rw [T _ _ _ _ _ _ hx]
        rw [X.map_comp] at hx
        rw [T _ _ _ _ _ _ hx, M.map_map]
    }
    obtain ⟨N, a, _⟩ := c.exists_glue h.joint
    exact ⟨N, ⟨a ()⟩⟩

public lemma ZarEquiv.pull_isEquivalence (h : ZarEquiv f) : (pull f).IsEquivalence :=
  h.surj.fpqc.pull_isEquivalence fun _ _ _ e => (h.inj e).fpqc

end OAI.NumberTheory.Langlands.AG
