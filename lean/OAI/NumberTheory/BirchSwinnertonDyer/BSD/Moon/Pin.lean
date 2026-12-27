module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Finite.Basic

/-!
# Galois actions: pins and flights

We pin a geometric point on a field to the conventional algebraic closure.
An element of the Galois group gives a path between any two pins.

We act on stalks of an arbitrary box over a field. This is a left action;
the legs of our path on the algebraic closure go via the first pin,
and via σ followed by the second pin, respectively.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] section

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon

/-! ### Affine paths -/

section

variable {R S : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
  [CommRing S] [IsNoetherianRing S] [Countable S]
  {x y z : (spec R).Pt}

theorem specMap_ring_scm (f : spec S ⟶ spec R) :
    Spec.map (CommRingCat.ofHom f.ring) = f.scm := by
  rw [← specMap_scm, specMap_of_ring]

theorem pt_ring_scm (x : (spec R).Pt) :
    Spec.map (CommRingCat.ofHom x.ring) = x.scm :=
  specMap_ring_scm _

theorem pt_ring_map (x : (spec R).Pt) (f : spec R ⟶ spec S) :
    (f x).ring = x.ring.comp f.ring := Land.comp_ring ..

private theorem spec_inj {R S : Type} [CommRing R] [CommRing S] {i j : R →+* S}
    (h : Spec.map (CommRingCat.ofHom i) = Spec.map (CommRingCat.ofHom j)) : i = j :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- Affine path in coordinates. -/
def Jet.ring (t : Jet x y) : R →+* t.R := (Spec.preimage t.scm).hom

theorem Jet.ring_scm (t : Jet x y) :
    Spec.map (CommRingCat.ofHom t.ring) = t.scm :=
  Spec.map_preimage _

theorem Jet.left_ring (t : Jet x y) : t.left.comp t.ring = x.ring := by
  apply spec_inj
  rw [CommRingCat.ofHom_comp, Spec.map_comp, ring_scm, t.left_eq, pt_ring_scm]

theorem Jet.right_ring (t : Jet x y) : t.right.comp t.ring = y.ring := by
  apply spec_inj
  rw [CommRingCat.ofHom_comp, Spec.map_comp, ring_scm, t.right_eq, pt_ring_scm]

theorem Jet.ring_map (t : Jet x y) (f : spec R ⟶ spec S) :
    (t.map f).ring = t.ring.comp f.ring := by
  apply spec_inj
  rw [CommRingCat.ofHom_comp, Spec.map_comp, ring_scm, ring_scm, scm_map, specMap_ring_scm]

variable (c : Capsule) (i : R →+* c.R)
  (a : c.R →+* Ω x.color) (b : c.R →+* Ω y.color)

/-- Path from coordinates on an affine base. -/
@[instance_reducible]
def Jet.ofRing (hl : a.comp i = x.ring) (hr : b.comp i = y.ring) (h : IsLocalHom a) :
    Jet x y where
  test := c
  scm := Spec.map (CommRingCat.ofHom i)
  left := a
  right := b
  left_eq := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hl, pt_ring_scm]
  right_eq := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hr, pt_ring_scm]
  isLocal := h

theorem Jet.ring_ofRing (hl hr h) :
    (Jet.ofRing (x := x) (y := y) c i a b hl hr h).ring = i :=
  spec_inj (Jet.ring_scm _)

theorem Jet.ring_refl (x : (spec R).Pt) : (Jet.refl x).ring = x.ring :=
  spec_inj ((Jet.ring_scm _).trans (pt_ring_scm x).symm)

private theorem jet_scm {a b : (spec R).Pt} {t : Jet x y} {s : Jet a b}
    {i : t.R →+* s.R} (e : i.comp t.ring = s.ring) :
    Spec.map (CommRingCat.ofHom i) ≫ t.scm = s.scm := by
  rw [← t.ring_scm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, s.ring_scm]

variable (A : Box (spec R))

theorem Box.fly_comp_ring (s : Jet x y) (t : Jet y z) (u : Jet x z)
    (i : u.R →+* s.R) (j : u.R →+* t.R)
    (hi : i.comp u.ring = s.ring) (hj : j.comp u.ring = t.ring)
    (hx : s.left.comp i = u.left)
    (hy : s.right.comp i = t.left.comp j)
    (hz : t.right.comp j = u.right) :
    (A.fly t).comp (A.fly s) = A.fly u :=
  A.fly_comp s t u i j (jet_scm hi) (jet_scm hj) hx hy hz

theorem Box.fly_refine_ring (s t : Jet x y) (i : t.R →+* s.R)
    (hi : i.comp t.ring = s.ring)
    (hx : s.left.comp i = t.left)
    (hy : s.right.comp i = t.right) :
    A.fly s = A.fly t :=
  A.fly_refine s t i (jet_scm hi) hx hy

end

/-! ### Pins -/

/-- As elsewhere, use the algebraic closure and its entire Galois group. -/
abbrev Gabs (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

/-- A point together with a marking of algebraic elements. -/
structure Pin (K : Type) [Field K] [Countable K] where
  pt : (spec K).Pt
  root : AlgebraicClosure K →+* Ω pt.color
  over : root.comp (algebraMap _ _) = pt.ring

variable {K L : Type} [Field K] [Countable K] [Field L] [Countable L]

namespace Pin

theorem extends_ac {K L : Type} [Field K] [Field L] [IsAlgClosed L] (i : K →+* L) :
    ∃ j : AlgebraicClosure K →+* L, j.comp (algebraMap _ _) = i := by
  let := i.toAlgebra
  let j : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  exact ⟨j.toRingHom, RingHom.ext fun x => j.commutes x⟩

@[instance_reducible]
def onPt (x : (spec K).Pt) : Pin K :=
  ⟨x, (extends_ac x.ring).choose, (extends_ac x.ring).choose_spec⟩

@[simp] theorem pt_onPt (x : (spec K).Pt) : (onPt x).pt = x := rfl

theorem pt_surj : Function.Surjective (pt (K := K)) :=
  fun x => ⟨onPt x, rfl⟩

/-- Fix a pin to evaluate stalks. -/
def std (K : Type) [Field K] [Countable K] : Pin K := by
  have : CharP K (Color.of K).val := inferInstanceAs (CharP K (ringChar K))
  exact onPt ⟨Color.of K, specMap (Ω.rich _ K).some⟩

instance : Nonempty (Pin K) := ⟨std K⟩

@[simp] theorem root_algebraMap (p : Pin K) (r : K) :
    p.root (algebraMap K _ r) = p.pt.ring r :=
  DFunLike.congr_fun p.over r

/-- Via a map on algebraic closures. -/
@[instance_reducible]
def map (p : Pin L) (f : spec L ⟶ spec K)
    (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : j.comp (algebraMap _ _) = (algebraMap _ _).comp f.ring) : Pin K where
  pt := f p.pt
  root := p.root.comp j
  over := by rw [pt_ring_map, RingHom.comp_assoc, h, ← RingHom.comp_assoc, p.over]

/-- Path across pins via a Galois element. -/
@[instance_reducible]
def jet (p q : Pin K) (σ : Gabs K) : Jet p.pt q.pt :=
  Jet.ofRing (Capsule.field (AlgebraicClosure K)) (algebraMap _ (AlgebraicClosure K))
    p.root (q.root.comp σ.toRingEquiv.toRingHom) p.over (by
      ext k
      exact (congrArg q.root (σ.commutes k)).trans (q.root_algebraMap k))
    (inferInstanceAs (IsLocalHom p.root))

theorem jet_ring (p q : Pin K) (σ : Gabs K) :
    (p.jet q σ).ring = algebraMap K (AlgebraicClosure K) :=
  Jet.ring_ofRing ..

end Pin

namespace Box

variable (A : Box (spec K))

theorem fly_pin_comp (p q r : Pin K) (σ τ : Gabs K) :
    (A.fly (q.jet r τ)).comp (A.fly (p.jet q σ)) = A.fly (p.jet r (τ * σ)) :=
  A.fly_comp_ring _ _ _ (.id (AlgebraicClosure K)) σ.toRingEquiv.toRingHom
    (by rw [Pin.jet_ring, Pin.jet_ring]; rfl)
    (by rw [Pin.jet_ring, Pin.jet_ring]; exact RingHom.ext σ.commutes) rfl rfl rfl

theorem fly_pin_comp_apply (p q r : Pin K) (σ τ : Gabs K) (a) :
    A.fly (q.jet r τ) (A.fly (p.jet q σ) a) = A.fly (p.jet r (τ * σ)) a :=
  DFunLike.congr_fun (A.fly_pin_comp ..) a

theorem fly_pin_one (p : Pin K) : A.fly (p.jet p 1) = (A.stalk p.pt).id := by
  rw [← A.fly_refl]
  exact (A.fly_refine_ring _ _ p.root (by rw [Pin.jet_ring, p.over, Jet.ring_refl]) rfl rfl).symm

theorem bijective_fly_pin (p q : Pin K) (σ : Gabs K) :
    Function.Bijective (A.fly (p.jet q σ)) := by
  constructor
  · intro a b e
    have := congrArg (A.fly (q.jet p σ⁻¹)) e
    rw [fly_pin_comp_apply, fly_pin_comp_apply, inv_mul_cancel, fly_pin_one] at this
    exact this
  · exact fun b => ⟨A.fly (q.jet p σ⁻¹) b, by
      rw [fly_pin_comp_apply, mul_inv_cancel, fly_pin_one]; rfl⟩

/-- The action of Galois on the stalk over a field. -/
def gal (p : Pin K) (σ : Gabs K) : (A.stalk p.pt).Hom (A.stalk p.pt) :=
  A.fly (p.jet p σ)

@[simp] theorem gal_one (p : Pin K) : A.gal p 1 = (A.stalk p.pt).id :=
  A.fly_pin_one p

theorem gal_mul (p : Pin K) (σ τ : Gabs K) : A.gal p (σ * τ) = (A.gal p σ).comp (A.gal p τ) :=
  (A.fly_pin_comp ..).symm

theorem gal_mul_apply (p : Pin K) (σ τ : Gabs K) (a) :
    A.gal p (σ * τ) a = A.gal p σ (A.gal p τ a) :=
  (A.fly_pin_comp_apply ..).symm

def galEnd (p : Pin K) : Gabs K →* AddMonoid.End (A.stalk p.pt) where
  toFun σ := (A.gal p σ).toAddMonoidHom
  map_one' := by rw [gal_one]; rfl
  map_mul' _ _ := by rw [gal_mul]; rfl

theorem gal_pin (p q : Pin K) (σ : Gabs K) :
    (A.gal q σ).comp (A.fly (p.jet q 1)) = (A.fly (p.jet q 1)).comp (A.gal p σ) := by
  rw [gal, gal, fly_pin_comp, fly_pin_comp, one_mul, mul_one]

theorem bijective_gal (p : Pin K) (σ : Gabs K) :
    Function.Bijective (A.gal p σ) :=
  A.bijective_fly_pin ..

/-- Via a map on algebraic closures, with compatible Galois elements. -/
theorem fly_pin_pull (f : spec L ⟶ spec K)
    (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : j.comp (algebraMap _ _) = (algebraMap _ _).comp f.ring)
    (p q : Pin L) (σ : Gabs K) (τ : Gabs L)
    (e : ∀ x, τ (j x) = j (σ x)) :
    (pull f A).fly (p.jet q τ) = A.fly ((p.map f j h).jet (q.map f j h) σ) := by
  rw [← A.fly_map]
  refine A.fly_refine_ring _ _ j ?_ rfl ?_
  · rw [Jet.ring_map, Pin.jet_ring, Pin.jet_ring]
    exact h
  · exact RingHom.ext fun x => congrArg q.root (e x)

theorem gal_pull (f : spec L ⟶ spec K)
    (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : j.comp (algebraMap _ _) = (algebraMap _ _).comp f.ring)
    (p : Pin L) (σ : Gabs K) (τ : Gabs L)
    (e : ∀ x, τ (j x) = j (σ x)) :
    (pull f A).gal p τ = A.gal (p.map f j h) σ :=
  A.fly_pin_pull f j h p p σ τ e

end Box

end BSD.Moon
end

namespace BSD.Moon

/-! ### Finite fields -/

private theorem exists_fr (K : Type) [Field K] [Finite K] :
    ∃ σ : Gabs K, ∀ x, σ⁻¹ x = x ^ Nat.card K := by
  let := Fintype.ofFinite K
  exact ⟨(FiniteField.frobeniusAlgEquivOfAlgebraic K _)⁻¹,
    by rw [inv_inv, Nat.card_eq_fintype_card]; intro; rfl⟩

/-- Geometric Frobenius. -/
def fr (K : Type) [Field K] [Finite K] : Gabs K := (exists_fr K).choose

variable (K L : Type) [Field K] [Finite K] [Field L] [Finite L]

theorem fr_inv (x) : (fr K)⁻¹ x = x ^ Nat.card K :=
  (exists_fr K).choose_spec x

theorem fr_apply_pow (x) : (fr K x) ^ Nat.card K = x := by rw [← fr_inv]; simp

theorem fr_pow_apply_pow (n : ℕ) (x) : ((fr K ^ n) x) ^ (Nat.card K ^ n) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, pow_mul, fr_apply_pow, ih]

theorem fr_map (n : ℕ) (h : Nat.card L = Nat.card K ^ n)
    (j : AlgebraicClosure K →+* AlgebraicClosure L) (x) :
    fr L (j x) = j ((fr K ^ n) x) := by
  apply (fr L)⁻¹.injective
  rw [fr_inv, fr_apply_pow, fr_inv, h, ← map_pow, fr_pow_apply_pow]

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
