module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandCore

/-!
# Étale paths

Concrete tests used for stalk generization. No path category; we
compute with actual rings and points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

/-- Absolutely integrally closed local domain, as a test ring. -/
structure Capsule where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [loc : IsLocalRing R]
  splits : ∀ p : Polynomial R, p.Monic → p.Splits

attribute [instance] Capsule.ring Capsule.domain Capsule.loc

@[instance_reducible]
def Capsule.field (k : Type) [Field k] [IsAlgClosed k] : Capsule where
  R := k
  splits p _ := IsAlgClosed.splits p

/-- A path from x to y: x and y factor through a common test
(local absolutely integrally closed domain), x landing at the closed point. -/
structure Jet {X : Land} (x y : X.Pt) where
  test : Capsule
  scm : Spec (.of test.R) ⟶ X.scm
  left : test.R →+* Ω x.color
  right : test.R →+* Ω y.color
  left_eq : Spec.map (CommRingCat.ofHom left) ≫ scm = x.scm
  right_eq : Spec.map (CommRingCat.ofHom right) ≫ scm = y.scm
  isLocal : IsLocalHom left

namespace Jet

variable {X Y Z : Land} {x y x' y' x'' y'' : X.Pt}

abbrev R (t : Jet x y) : Type := t.test.R

@[instance_reducible]
def map (t : Jet x y) (f : X ⟶ Y) : Jet (f x) (f y) where
  test := t.test
  scm := t.scm ≫ f.scm
  left := t.left
  right := t.right
  left_eq := by rw [← Category.assoc, t.left_eq, Land.apply_scm]
  right_eq := by rw [← Category.assoc, t.right_eq, Land.apply_scm]
  isLocal := t.isLocal

theorem scm_map (t : Jet x y) (f : X ⟶ Y) : (t.map f).scm = t.scm ≫ f.scm := rfl

theorem map_id (t : Jet x y) : t.map (𝟙 X) = t := by
  cases t
  unfold map
  simp

theorem map_comp (t : Jet x y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    t.map (f ≫ g) = (t.map f).map g := by
  unfold map
  simp

/-- Paths on an algebraically closed test field. -/
@[instance_reducible]
def ofField (k : Type) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ X.scm)
    (a : k →+* Ω x.color) (b : k →+* Ω y.color)
    (ha : Spec.map (CommRingCat.ofHom a) ≫ s = x.scm)
    (hb : Spec.map (CommRingCat.ofHom b) ≫ s = y.scm) : Jet x y where
  test := Capsule.field k
  scm := s
  left := a
  right := b
  left_eq := ha
  right_eq := hb
  isLocal := inferInstanceAs (IsLocalHom a)

@[instance_reducible]
def refl (x : X.Pt) : Jet x x :=
  ofField _ x.scm (.id _) (.id _) (by simp) (by simp)

theorem specializes (t : Jet x y) : y.top ⤳ x.top := by
  let := t.isLocal
  have e : Spec.map (CommRingCat.ofHom t.left) (IsLocalRing.closedPoint _) =
      IsLocalRing.closedPoint t.R := IsLocalRing.comap_closedPoint t.left
  unfold Land.Pt.top
  rw [← t.left_eq, ← t.right_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e]
  exact (IsLocalRing.specializes_closedPoint _).map t.scm.continuous

/-- Path equality, allowing endpoints not definitionally equal. -/
structure Same (t : Jet x y) (u : Jet x' y') : Prop where
  src : x = x'
  tgt : y = y'
  eq : t ≍ u

variable {t : Jet x y} {u : Jet x' y'} {v : Jet x'' y''}

@[refl]
theorem Same.refl (t : Jet x y) : t.Same t := ⟨rfl, rfl, .rfl⟩

theorem Same.of_eq {t u : Jet x y} (h : t = u) : t.Same u := by cases h; rfl

theorem Same.to_eq {t u : Jet x y} (h : t.Same u) : t = u := eq_of_heq h.eq

@[symm]
theorem Same.symm (h : t.Same u) : u.Same t :=
  ⟨h.src.symm, h.tgt.symm, h.eq.symm⟩

theorem Same.trans (h : t.Same u) (k : u.Same v) : t.Same v :=
  ⟨h.src.trans k.src, h.tgt.trans k.tgt, h.eq.trans k.eq⟩

theorem Same.map {f g : X ⟶ Y} (h : t.Same u) (e : f = g) :
    (t.map f).Same (u.map g) := by
  obtain ⟨rfl, rfl, h⟩ := h
  cases h
  cases e
  rfl

variable {a b : Y.Pt}

/-- Same test and legs, lifting just the map part. -/
theorem over {f : Y ⟶ X} (t : Jet (f a) (f b))
    (s : Spec (.of t.R) ⟶ Y.scm) (e : s ≫ f.scm = t.scm)
    (hl : Spec.map (CommRingCat.ofHom t.left) ≫ s = a.scm)
    (hr : Spec.map (CommRingCat.ofHom t.right) ≫ s = b.scm) :
    ∃ u : Jet a b, u.map f = t :=
  ⟨⟨t.test, s, t.left, t.right, hl, hr, t.isLocal⟩, by
    cases t
    unfold map
    simp only [mk.injEq, true_and]
    simp [e]⟩

theorem map_refl (a : Y.Pt) (f : Y ⟶ X) : (refl a).map f = refl (f a) := by
  simp [refl, ofField, map]

end Jet

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
