module

public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Sheafification

Every functor of points has an associated Zariski sheaf. A point of the
sheafification is a relation expressing whether a given lift on some affine
test represents it (lifts locally available, and agreeing with each other
up to local equality).
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Space

variable {k : Type} [CommRing k]
variable {X : Space k}

/-- Large version before shrinking. -/
@[ext]
structure Raw (X : Space k) (A : CommAlgCat.{0} k) where
  has : ∀ {B}, (A ⟶ B) → X B → Prop
  cover : ZLocal A fun φ => ∃ x, has φ x
  map {B C} (ψ : B ⟶ C) {φ : A ⟶ B} {x} :
    has φ x → has (φ ≫ ψ) (X.map ψ x)
  sat {B} {φ : A ⟶ B} {x} :
    (ZLocal B fun ψ => has (φ ≫ ψ) (X.map ψ x)) → has φ x
  uniq {B} {φ : A ⟶ B} {x y} : has φ x → has φ y → LocEq x y

variable {A B : CommAlgCat.{0} k}

namespace Raw

def base (P : Raw X A) (φ : A ⟶ B) : Raw X B where
  has ψ := P.has (φ ≫ ψ)
  cover := P.cover.base φ
  map ψ _ _ h := P.map ψ h
  sat h := P.sat h
  uniq h := P.uniq h

lemma ext_common (P Q : Raw X A)
    (h : ZLocal A fun φ => ∃ x, P.has φ x ∧ Q.has φ x) : P = Q := by
  suffices ∀ P Q : Raw X A, (ZLocal A fun φ => ∃ x, P.has φ x ∧ Q.has φ x) →
      ∀ {B} {φ : A ⟶ B} {x}, P.has φ x → Q.has φ x by
    ext B φ x
    refine ⟨this _ _ h, this _ _ (h.mono ?_)⟩
    rintro _ _ ⟨y, hP, hQ⟩
    exact ⟨y, hQ, hP⟩
  intro P Q h B φ x hx
  apply Q.sat
  apply (h.base φ).bind
  rintro _ ψ ⟨y, hP, hQ⟩
  apply (P.uniq (P.map ψ hx) hP).mono
  intro _ ρ e
  rw [map_comp, e]
  exact Q.map ρ hQ

lemma ext_local (P Q : Raw X A)
    (h : ZLocal A fun φ => P.base φ = Q.base φ) : P = Q := by
  apply P.ext_common
  apply (h.and P.cover).mono
  rintro _ φ ⟨e, x, hx⟩
  exact ⟨x, hx, show (Q.base φ).has (𝟙 _) x from e ▸ (show (P.base φ).has (𝟙 _) x from hx)⟩

/-- Detected using small tests on basic opens. -/
instance : Small.{0} (Raw X A) := by
  apply small_of_injective (f := fun P : Raw X A => fun s : A => P.has (toAway s))
  intro P Q e
  apply ext_common
  intro p
  obtain ⟨s, hs, x, hx⟩ := (P.cover p).exists_away
  have hQ : Q.has (toAway s) x := Eq.mp (congrFun (congrFun e s) x) hx
  exact .of_away hs fun ψ => ⟨_, P.map ψ hx, Q.map ψ hQ⟩

def single (x : X A) : Raw X A where
  has φ y := LocEq (X.map φ x) y
  cover := .of_forall fun _ => ⟨_, .refl _⟩
  map ψ _ _ h := by rw [map_comp]; exact h.map ψ
  sat h := LocEq.of_local (h.mono fun _ e => by rwa [← map_comp])
  uniq a b := a.symm.trans b

lemma single_eq {x : X A} {P : Raw X A} :
    single x = P ↔ P.has (𝟙 _) x := by
  constructor
  · rintro rfl
    exact .of_eq (map_id _ _)
  · intro h
    exact ext_common _ _ (.of_forall fun φ => ⟨_, LocEq.refl _, P.map φ h⟩)

end Raw

def smallEquiv : Raw X A ≃ Shrink.{0} (Raw X A) := equivShrink _

def smallSpace (X : Space k) : Space k where
  obj A := Shrink (Raw X A)
  map φ p := smallEquiv ((smallEquiv.symm p).base φ)
  map_id p := Equiv.apply_symm_apply _ _
  map_comp φ ψ p := by rw [Equiv.symm_apply_apply]; rfl

def large : (smallSpace X) A ≃ Raw X A := smallEquiv.symm

lemma large_map (φ : A ⟶ B) (p : (smallSpace X) A) :
    large ((smallSpace X).map φ p) = (large p).base φ :=
  Equiv.symm_apply_apply _ _

def smallMap (X : Space k) : X ⟶ smallSpace X where
  app x := large.symm (Raw.single x)
  naturality φ x := by
    apply large.injective
    rw [large_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Raw.single_eq]
    exact LocEq.refl _

lemma small_zarEquiv : ZarEquiv (smallMap X) := by
  constructor
  · intro A x y e
    have t : Raw.single y = Raw.single x := large.symm.injective e.symm
    have : LocEq (X.map (𝟙 _) x) y := Raw.single_eq.mp t
    rwa [map_id] at this
  · intro A p
    apply (large p).cover.mono
    rintro _ φ ⟨x, hx⟩
    exact ⟨x, congrArg large.symm (Raw.single_eq.mpr hx)⟩

instance : ZariskiSep (smallSpace X) where
  eq_of_locEq {A p q} h := large.injective (Raw.ext_local _ _ (h.mono fun φ e => by
    rw [← large_map, ← large_map, e]))

instance : Zariski (smallSpace X) := by
  apply Zariski.mk'
  intro A S hS f
  let F {B} (φ : A ⟶ B) (h : S.mem φ) := large (f.app ⟨φ, h⟩)
  have nat {B C} (φ : A ⟶ B) (h : S.mem φ) (ψ : B ⟶ C) :
      F (φ ≫ ψ) (S.map ψ h) = (F φ h).base ψ := by
    change large (f.app (S.space.map ψ ⟨φ, h⟩)) = _
    erw [Hom.naturality, large_map]
  let R {B} (φ : A ⟶ B) (x : X B) :=
    ∀ ⦃C⦄ (ψ : B ⟶ C) (h : S.mem (φ ≫ ψ)), (F _ h).has (𝟙 _) (X.map ψ x)
  have agree {B} (φ : A ⟶ B) (h : S.mem φ) (x) :
      R φ x ↔ (F φ h).has (𝟙 _) x := by
    constructor
    · intro r
      have := r (𝟙 _) h
      rwa [map_id] at this
    · intro r _ ψ h'
      rw [nat φ h ψ]
      exact (F φ h).map ψ r
  let P : Raw X A := {
    has := R
    map := by
      intro _ _ ψ φ x h _ ρ h'
      rw [← map_comp]
      exact h (ψ ≫ ρ) h'
    sat := by
      intro _ φ x h _ ψ h'
      apply Raw.sat
      apply (h.base ψ).mono
      intro _ ρ r
      have t := (agree ((φ ≫ ψ) ≫ ρ) (S.map ρ h') _).mp r
      rw [nat _ h' ρ, map_comp] at t
      exact t
    uniq := by
      intro _ φ x y hx hy
      exact .of_local ((hS.base φ).mono fun ψ h => (F _ h).uniq (hx ψ h) (hy ψ h))
    cover := hS.bind fun φ h => (F φ h).cover.mono (by
      rintro _ ψ ⟨x, hx⟩
      refine ⟨x, (agree (φ ≫ ψ) (S.map ψ h) _).mpr ?_⟩
      rw [nat _ h ψ]
      exact hx) }
  refine ⟨large.symm P, fun _ φ h => large.injective ?_⟩
  rw [large_map, Equiv.apply_symm_apply]
  change _ = F φ h
  ext _ ψ x
  change R (φ ≫ ψ) x ↔ _
  rw [agree (φ ≫ ψ) (S.map ψ h), nat _ h ψ]
  rfl

public theorem exists_sheafification (X : Space k) :
    ∃ Y : Space k, Zariski Y ∧ ∃ i : X ⟶ Y, ZarEquiv i :=
  ⟨smallSpace X, inferInstance, _, small_zarEquiv⟩

public section

/-- The associated sheaf in the Zariski topology. -/
def sheafify (X : Space k) : Space k := X.exists_sheafification.choose

instance : Zariski X.sheafify := X.exists_sheafification.choose_spec.1

/-- Sheafification unit. Use `ZarEquiv.desc` to construct maps out. -/
def toSheafify (X : Space k) : X ⟶ X.sheafify :=
  X.exists_sheafification.choose_spec.2.choose

theorem zarEquiv_toSheafify (X : Space k) : ZarEquiv X.toSheafify :=
  X.exists_sheafification.choose_spec.2.choose_spec

end

end OAI.NumberTheory.Langlands.AG.Space
