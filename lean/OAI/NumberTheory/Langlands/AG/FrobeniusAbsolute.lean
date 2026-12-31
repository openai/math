module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange
public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import OAI.NumberTheory.Langlands.AG.Space

/-!
# Frobenius on quasi-coherent modules

`QC.frobPull` is pullback by **absolute** Frobenius. Works for any Space over
any ring of characteristic dividing p. Defined by a strict formula (precomposition).

Over a perfect base, also define pushforward. These relate by the identity
`QC.frobPull_baseChange` to ordinary pull-push along the **relative**
Frobenius.

We prove adjunction and compatibility with pullback.
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace QC

variable {l : Type} [CommRing l]
  (σ : k →+* l) (τ : l →+* k)

-- BC along invertible σ has an equivalence. Factor as two cancellations
-- by two-out-of-six.

lemma baseChange_comp_equiv (h : τ.comp σ = .id k) :
    (baseChange (X := X) σ ⋙ baseChange τ).IsEquivalence := by
  refine (congrArg Functor.IsEquivalence (baseChange_comp (X := X) σ τ)).mp ?_
  rw [h, baseChange_id]
  exact inferInstanceAs (𝟭 (QC X)).IsEquivalence

lemma baseChange_faithful (h : τ.comp σ = .id k) :
    (baseChange (X := X) σ).Faithful :=
  letI := baseChange_comp_equiv (X := X) σ τ h
  Functor.Faithful.of_comp _ (baseChange τ)

lemma baseChange_full (h : τ.comp σ = .id k) (h' : σ.comp τ = .id l) :
    (baseChange (X := X) σ).Full :=
  letI := baseChange_faithful (X := X.baseChange σ) τ σ h'
  letI := baseChange_comp_equiv (X := X) σ τ h
  Functor.Full.of_comp_faithful _ (baseChange τ)

lemma baseChange_isEquivalence (h : τ.comp σ = .id k) (h' : σ.comp τ = .id l) :
    (baseChange (X := X) σ).IsEquivalence := by
  have := baseChange_faithful (X := X.baseChange σ) τ σ h'
  have := baseChange_full (X := X.baseChange σ) τ σ h' h
  have := baseChange_comp_equiv (X := X) σ τ h
  exact ⟨baseChange_faithful _ _ h, baseChange_full _ _ h h',
    Functor.essSurj_of_comp_fully_faithful _ (baseChange τ)⟩

instance (e : k ≃+* l) :
    (baseChange (X := X) e.toRingHom).IsEquivalence :=
  baseChange_isEquivalence _ e.symm.toRingHom
    (RingHom.ext e.symm_apply_apply) (RingHom.ext e.apply_symm_apply)

end QC

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

/-- Frobenius as a morphism between twisted algebras. -/
def twistedFrobAlg (σ τ : k →+* k) (h : ∀ a, σ a ^ p = τ a)
    (A : CommAlgCat.{0} k) : restrictAlg σ A ⟶ restrictAlg τ A :=
  ConcreteCategory.ofHom (C := CommAlgCat k) {
    toRingHom := pfrob A p
    commutes' r := by
      change (algebraMap k A (σ r)) ^ p = algebraMap k A (τ r)
      rw [← map_pow, h]
  }

lemma twistedFrobAlg_nat (σ τ : k →+* k) (h : ∀ a, σ a ^ p = τ a) (φ : A ⟶ B) :
    restrictMap σ φ ≫ twistedFrobAlg p σ τ h B =
    twistedFrobAlg p σ τ h A ≫ restrictMap τ φ := by
  ext a
  exact (map_pow φ.hom (show A from a) p).symm

/-- Frobenius as a morphism from the given algebra. -/
def relFrobAlg (A : CommAlgCat.{0} k) : A ⟶ restrictAlg (pfrob k p) A :=
  twistedFrobAlg p (.id k) _ (fun _ ↦ rfl) A

lemma relFrobAlg_nat (φ : A ⟶ B) :
    φ ≫ relFrobAlg p B = relFrobAlg p A ≫ restrictMap (pfrob k p) φ :=
  twistedFrobAlg_nat p (.id k) (pfrob k p) (fun _ ↦ rfl) φ

namespace Space

/-- Relative Frobenius with twist on both sides. -/
def twistedFrob (X : Space k) (σ τ : k →+* k) (h : ∀ a, σ a ^ p = τ a) :
    X.baseChange σ ⟶ X.baseChange τ where
  app := X.map (twistedFrobAlg p σ τ h _)
  naturality φ _ := by
    change X.map _ (X.map _ _) = X.map _ (X.map _ _)
    erw [← map_comp, ← map_comp, twistedFrobAlg_nat]

/-- Relative Frobenius. -/
def relFrob (X : Space k) : X ⟶ X.baseChange (pfrob k p) :=
  X.twistedFrob p (.id k) (pfrob k p) (fun _ ↦ rfl)

lemma relFrob_app (x : X A) :
    (X.relFrob p).app x = X.map (relFrobAlg p A) x := rfl

@[reassoc]
lemma relFrob_nat (f : X ⟶ Y) :
    X.relFrob p ≫ f.baseChange (pfrob k p) = f ≫ Y.relFrob p :=
  hom_ext fun _ x ↦ f.naturality (relFrobAlg p _) x

variable [PerfectRing k p]

/-- The relative Frobenius, base-changed along inverse Frobenius,
is `rootProjHom`. Rewrite version. -/
lemma relFrob_baseChange {α : Sort*}
    (g : (σ : k →+* k) → (X.baseChange (rootTwist p) ⟶ X.baseChange σ) → α) :
    g ((rootTwist p).comp (pfrob k p)) ((X.relFrob p).baseChange (rootTwist p : k →+* k) : _) =
      g (.id k) (X.rootProjHom p) := by
  have h (a : k) : rootTwist p a ^ p = (rootTwist p).comp (pfrob k p) a :=
    (map_pow (rootTwist p) a p).symm
  have e : (rootTwist p).comp (pfrob k p) = .id k :=
    RingHom.ext (pfrobEquiv_symm_pfrob k p)
  change g _ (X.twistedFrob p _ _ h) = _
  revert h
  rw [e]
  intro h
  rfl

end Space

namespace QC

/-- Absolute Frobenius pullback. -/
def frobPull (X : Space k) : QC X ⥤ QC X :=
  baseChange (pfrob k p) ⋙ pull (X.relFrob p)

instance : (frobPull p X).Additive where
  map_add := by intros; rfl

lemma pull_frobPull (f : X ⟶ Y) :
    pull f ⋙ frobPull p X = frobPull p Y ⋙ pull f := by
  change baseChange (pfrob k p) ⋙ pull (X.relFrob p ≫ f.baseChange (pfrob k p)) = _
  rw [Space.relFrob_nat]
  rfl

/-- Pointwise semilinear map to the pullback. -/
def toFrobPull (M : QC X) (x : X A) :
    M.obj x →ₛₗ[pfrob A p] ((frobPull p X).obj M).obj x :=
  M.mapL (relFrobAlg p A) rfl

lemma isBC_toFrobPull (M : QC X) (x : X A) : IsBC (M.toFrobPull p x) :=
  M.isBC (relFrobAlg p A) rfl

lemma toFrobPull_nat {M N : QC X} (f : M ⟶ N) (x : X A) (v : M.obj x) :
    ((frobPull p X).map f).app x (M.toFrobPull p x v) =
    N.toFrobPull p x (f.app x v) :=
  f.naturality (relFrobAlg p A) rfl v

lemma toFrobPull_map {x : X A} {y : X B} (M : QC X) (φ : A ⟶ B)
    (h : X.map φ x = y) (v : M.obj x) :
    M.toFrobPull p y (M.map φ h v) =
      ((frobPull p X).obj M).map φ h (M.toFrobPull p x v) := by
  have e : X.map (restrictMap (pfrob k p) φ) (X.map (relFrobAlg p A) x) =
      X.map (relFrobAlg p B) y := by
    rw [← X.map_comp, ← relFrobAlg_nat, X.map_comp, h]
  change M.map (relFrobAlg p B) (Eq.refl (X.map (relFrobAlg p B) y)) (M.map _ h v) =
    M.map _ e (M.map _ rfl v)
  rw [map_map, map_map]
  congr 1
  exact relFrobAlg_nat p φ

variable [PerfectRing k p]

instance : (baseChange (X := X) (rootTwist p)).IsEquivalence :=
  inferInstanceAs (baseChange (X := X)
    (pfrobEquiv k p).symm.toRingHom).IsEquivalence

lemma frobPull_baseChange (X : Space k) :
    frobPull p X ⋙ baseChange (rootTwist p) = pull (X.rootProjHom p) := by
  let r : k →+* k := rootTwist p
  have a := congrArg (fun F => F ⋙ pull ((X.relFrob p).baseChange r :
      _ ⟶ X.baseChange (r.comp (pfrob k p)))) (baseChange_comp (X := X) (pfrob k p) r)
  have b := Space.relFrob_baseChange (X := X) p fun σ f => baseChange σ ⋙ pull f
  have c := congrArg (fun F : QC X ⥤ QC X => F ⋙ pull (X.rootProjHom p)) baseChange_id
  exact (a.symm.trans b).trans c

noncomputable section

/-- Absolute Frobenius pushforward. -/
def frobPush (X : Space k) : QC X ⥤ QC X :=
  baseChange (rootTwist p) ⋙ push (X.rootProjHom p)

instance : (frobPush p X).Additive where
  map_add {_ _} f g :=
    (push (X.rootProjHom p)).map_add (f := (baseChange (rootTwist p)).map f)
      (g := (baseChange (rootTwist p)).map g)

/-- The absolute Frobenius adjunction via the relative adjunction. -/
def frobPullPushAdj (X : Space k) [HasPush (X.rootProjHom p)] :
    frobPull p X ⊣ frobPush p X :=
  (pullPushAdj (X.rootProjHom p)).restrictFullyFaithful
    (.ofFullyFaithful (𝟭 (QC X)))
    (.ofFullyFaithful (baseChange (X := X) (rootTwist p)))
    (eqToIso (frobPull_baseChange p X).symm)
    (Iso.refl _)

/-- Absolute Frobenius pushforward commutes with pushforward. -/
def frobPushComm (f : X ⟶ Y) [HasPush f]
    [HasPush (X.rootProjHom p)] [HasPush (Y.rootProjHom p)] :
    frobPush p X ⋙ push f ≅ push f ⋙ frobPush p Y :=
  (((pullPushAdj f).comp (frobPullPushAdj p X)).ofNatIsoLeft
    (eqToIso (pull_frobPull p f))).rightAdjointUniq
      ((frobPullPushAdj p Y).comp (pullPushAdj f))

end

end QC
end OAI.NumberTheory.Langlands.AG
