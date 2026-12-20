module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod
public import OAI.NumberTheory.BSD.RADCOM.Prime

/-!
# Common curve model

The RADCOM constructions use short integral equations internally.
`Curve.Point` repackages the Mathlib affine point type with a fixed
choice of `DecidableEq` for the addition law; `Curve.pointEquiv` bridges
to the usual type and instances. Conventions intentionally compatible
with RankCircuits.EC (especially Atlas and Standard).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Short integral nonsingular Weierstrass equation. -/
@[ext] structure Curve where
  a : ℤ
  b : ℤ
  disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

namespace Curve

/-- The auxiliary curve M. -/
def aux : Curve := ⟨-1, 0, by decide⟩

variable (E : Curve)

/-- Integral equation before base change. -/
def integral : WeierstrassCurve ℤ := ⟨0, 0, 0, E.a, E.b⟩

def weier (R : Type*) [CommRing R] : WeierstrassCurve R :=
  E.integral.map (Int.castRingHom R)

/-- Our smooth bases (also excluding characteristics two and three). -/
class Smooth (R : Type*) [CommRing R] : Prop where
  two : IsUnit (2 : R)
  three : IsUnit (3 : R)
  discr : IsUnit ((↑(4 * E.a ^ 3 + 27 * E.b ^ 2 : ℤ) : R))

variable {R S : Type*} [CommRing R] [CommRing S]
variable {F L : Type*} [Field F] [Field L]

theorem integral_delta :
    E.integral.Δ = -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2) := by
  simp [integral, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

instance [h : E.Smooth R] : (E.weier R).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, weier, WeierstrassCurve.map_Δ, integral_delta,
    map_mul, map_neg, map_ofNat, show (16:R) = 2^4 by norm_num]
  exact (h.two.pow _).neg.mul h.discr

theorem smooth_map (f : R →+* S) [h : E.Smooth R] : E.Smooth S where
  two := by simpa only [map_ofNat] using h.two.map f
  three := by simpa only [map_ofNat] using h.three.map f
  discr := by simpa only [map_intCast] using h.discr.map f

instance [CharZero F] : E.Smooth F where
  two := isUnit_iff_ne_zero.mpr (by norm_num)
  three := isUnit_iff_ne_zero.mpr (by norm_num)
  discr := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr E.disc)

/-- Excluding 2, 3 and primes dividing the discriminant of this equation. -/
def Good (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬(p.val : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2

theorem Good.smooth {E : Curve} {p : Nat.Primes} (h : E.Good p)
    (F : Type*) [Field F] [CharP F p.val] : E.Smooth F := by
  have h5 := h.1
  have hp (m : ℕ) (hm : 0 < m) (hm' : m < 5) : IsUnit (m : F) := by
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff F p.val]
    exact Nat.not_dvd_of_pos_of_lt hm (hm'.trans_le h5)
  exact ⟨by simpa using hp 2 (by decide) (by decide),
    by simpa using hp 3 (by decide) (by decide),
    isUnit_iff_ne_zero.mpr ((CharP.intCast_eq_zero_iff F p.val _).not.mpr h.2)⟩

open Filter in
theorem eventually_good : ∀ᶠ p in cofinite, E.Good p := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_ge_atTop 5),
    ht.eventually (eventually_gt_atTop (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs)]
    with p h hp
  exact ⟨h, fun hd => hp.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hd E.disc)⟩

/-- Points over a field (smooth locus, all points when smooth). -/
def Point (F : Type*) [Field F] := (E.weier F).toAffine.Point

/-- The normalized choices of group laws use classical decidability. -/
instance : AddCommGroup (E.Point F) := by
  classical
  exact inferInstanceAs (AddCommGroup (E.weier F).toAffine.Point)

def pointEquiv (F : Type*) [Field F] [d : DecidableEq F] :
    E.Point F ≃+ (E.weier F).toAffine.Point where
  toFun P := P
  invFun P := P
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := by
    obtain rfl : d = Classical.typeDecidableEq F := Subsingleton.elim _ _
    exact fun _ _ => rfl

/-- Trace at good primes. -/
def tr (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - (Nat.card (E.Point (ZMod p.val)) : ℤ)

/-- Short Weierstrass equation predicate. -/
def On (x y : R) : Prop := y ^ 2 = x ^ 3 + E.a * x + E.b

theorem equation_iff (x y : R) : (E.weier R).toAffine.Equation x y ↔ E.On x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [On, weier, integral, WeierstrassCurve.toAffine]

/-- Affine point constructor when smooth. -/
def affine [E.Smooth F] (x y : F) (h : E.On x y) : E.Point F :=
  WeierstrassCurve.Affine.Point.mk ((E.equation_iff x y).mpr h)

@[simp]
theorem affine_ne_zero [E.Smooth F] (x y : F) (h : E.On x y) :
    E.affine x y h ≠ 0 := nofun

@[elab_as_elim]
theorem cases [E.Smooth F] {motive : E.Point F → Prop}
    (zero : motive 0)
    (affine : ∀ x y h, motive (E.affine x y h))
    (P : E.Point F) : motive P := by
  cases P with
  | zero => exact zero
  | some x y h => exact affine x y ((E.equation_iff _ _).mp h.1)

def map (f : F →+* L) : E.Point F →+ E.Point L := by
  classical
  exact WeierstrassCurve.Affine.Point.map (W' := E.integral.toAffine) f.toIntAlgHom

theorem map_injective (f : F →+* L) : Function.Injective (E.map f) := by
  classical
  exact WeierstrassCurve.Affine.Point.map_injective (W' := E.integral.toAffine) f.toIntAlgHom

@[simp]
theorem map_eq_zero (f : F →+* L) (P : E.Point F) : E.map f P = 0 ↔ P = 0 := by
  rw [← map_zero (E.map f), (E.map_injective f).eq_iff]

@[simp]
theorem map_id (P : E.Point F) : E.map (RingHom.id F) P = P := by
  cases P <;> rfl

theorem map_map {M : Type*} [Field M] (f : F →+* L) (g : L →+* M) (P : E.Point F) :
    E.map g (E.map f P) = E.map (g.comp f) P := by
  cases P <;> rfl

variable {E}

namespace Point

def x : E.Point F → F
  | .zero => 0
  | .some x _ _ => x

def y : E.Point F → F
  | .zero => 0
  | .some _ y _ => y

theorem on {P : E.Point F} (h : P ≠ 0) : E.On P.x P.y := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hn => exact (E.equation_iff _ _).mp hn.1

@[simp] theorem x_zero : (0 : E.Point F).x = 0 := rfl
@[simp] theorem y_zero : (0 : E.Point F).y = 0 := rfl

@[simp] theorem x_affine [E.Smooth F] (x y : F) (h : E.On x y) : (E.affine x y h).x = x := rfl
@[simp] theorem y_affine [E.Smooth F] (x y : F) (h : E.On x y) : (E.affine x y h).y = y := rfl

theorem affine_xy [E.Smooth F] {P : E.Point F} (h : P ≠ 0) :
    E.affine P.x P.y (on h) = P := by
  cases P
  · exact (h rfl).elim
  · rfl

@[ext (iff := false)]
theorem ext {P Q : E.Point F} (h : P = 0 ↔ Q = 0) (hx : P.x = Q.x) (hy : P.y = Q.y) :
    P = Q := by
  cases P with
  | zero => exact (h.mp rfl).symm
  | some x y _ =>
    cases Q with
    | zero => exact h.mpr rfl
    | some u v _ =>
      obtain rfl : x = u := hx
      obtain rfl : y = v := hy
      rfl

@[simp] theorem x_map (f : F →+* L) (P : E.Point F) : (E.map f P).x = f P.x := by
  cases P
  · exact (map_zero f).symm
  · rfl

@[simp] theorem y_map (f : F →+* L) (P : E.Point F) : (E.map f P).y = f P.y := by
  cases P
  · exact (map_zero f).symm
  · rfl

@[simp] theorem x_neg (P : E.Point F) : (-P).x = P.x := by cases P <;> rfl

@[simp] theorem y_neg (P : E.Point F) : (-P).y = -P.y := by
  cases P with
  | zero => exact neg_zero.symm
  | some x y _ =>
    change (E.weier F).toAffine.negY x y = -y
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, weier, integral]

end Point

end Curve
end OAI.NumberTheory.BSD.RADCOM
