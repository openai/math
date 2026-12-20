module
public import OAI.NumberTheory.BSD.AG.Curve.Coord
public import OAI.NumberTheory.BSD.Curve
import OAI.NumberTheory.RankCircuits.EC.Standard

/-!
# Field points

Additive comparison with Mathlib's Weierstrass curve group. The base
field need not be algebraically closed or of characteristic zero;
assume `Smooth`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo shortCurve)
open WeierstrassCurve

variable (E : Geo)

section equation

open RankCircuits.EC (shortCurve_delta discriminant)

variable {A : Type} [CommRing A]

theorem isElliptic [Smooth E A] : (E.over A).IsElliptic := by
  rw [isElliptic_iff, Geo.over, map_Δ, shortCurve_delta, discriminant]
  simp only [Int.coe_castRingHom]
  push_cast
  rw [show (16:A) = 2^4 by norm_num]
  exact ((Smooth.two E A).pow 4).neg.mul (Smooth.isUnit_disc E A)

theorem equation_iff (x y : A) :
    (E.over A).toAffine.Equation x y ↔ y^2 = x^3 + E.a*x + E.b := by
  simp [Affine.equation_iff, Geo.over, shortCurve, toAffine]

theorem negY (x y : A) :
    (E.over A).toAffine.negY x y = -y := by
  simp [Affine.negY, Geo.over, shortCurve, toAffine]

theorem nonsingular_iff [Nontrivial A] [Smooth E A] (x y : A) :
    (E.over A).toAffine.Nonsingular x y ↔ y^2 = x^3 + E.a*x + E.b := by
  have : (E.over A).toAffine.IsElliptic := isElliptic E
  rw [← Affine.equation_iff_nonsingular, equation_iff]

end equation

variable (K L : Type) [Field K] [Field L]

/-- Map on points before proving additivity. -/
def barePoint : (E.over K).toAffine.Point → Curve E (LR.of K)
  | .zero => 0
  | .some x y _ => mk E 1 x y

@[simp] theorem barePoint_zero : barePoint E K 0 = 0 := rfl

section coord

variable [CoordAPI] [Smooth E K]

theorem barePoint_some {x y : K} (h : (E.over K).toAffine.Nonsingular x y) :
    Z E (barePoint E K (.some x y h)) = 1 ∧
    X E (barePoint E K (.some x y h)) = x ∧
    Y E (barePoint E K (.some x y h)) = y :=
  coords_mk (R := LR.of K)
    (show IsCoord E (1 : K) x y from .affine ((nonsingular_iff E x y).mp h))

theorem barePoint_nonzero {x y : K} (h : (E.over K).toAffine.Nonsingular x y) :
    barePoint E K (.some x y h) ≠ 0 := by
  rw [Ne, ← Z_eq_zero, (barePoint_some E K h).1]
  exact one_ne_zero

theorem barePoint_injective : Function.Injective (barePoint E K) := by
  rintro (_|⟨x,y,h⟩) (_|⟨x',y',h'⟩) e
  · rfl
  · exact (barePoint_nonzero E K h' e.symm).elim
  · exact (barePoint_nonzero E K h e).elim
  · rw [Affine.Point.some.injEq]
    obtain ⟨-,r,r'⟩ := barePoint_some E K h
    rw [e] at r r'
    exact ⟨r.symm.trans (barePoint_some E K h').2.1,
           r'.symm.trans (barePoint_some E K h').2.2⟩

theorem point_nonsingular {p : Curve E (LR.of K)} (hp : p ≠ 0) :
    (E.over K).toAffine.Nonsingular (X E p) (Y E p) := by
  rw [nonsingular_iff]
  simpa [Z_one hp] using (coord p).equation

theorem barePoint_surjective : Function.Surjective (barePoint E K) := by
  intro p
  by_cases hp : p = 0
  · exact ⟨0, hp.symm⟩
  · have h := point_nonsingular E K hp
    obtain ⟨hz,hx,hy⟩ := barePoint_some E K h
    exact ⟨.some _ _ h, ext (hz.trans (Z_one hp).symm) hx hy⟩

end coord

variable [DecidableEq K] [DecidableEq L]

/-- Mathlib point field change in this short model. -/
def fieldMap (f : K →+* L) :
    (E.over K).toAffine.Point →+ (E.over L).toAffine.Point :=
  Affine.Point.map (W' := (shortCurve E.a E.b).toAffine) f.toIntAlgHom

theorem barePoint_natural [CoordAPI] [Smooth E K]
    (f : K →+* L) (P : (E.over K).toAffine.Point) :
    barePoint E L (fieldMap E K L f P) =
      (Curve E).map (S := LR.of L) f (barePoint E K P) := by
  have : Smooth E L := Smooth.map E f
  cases P with
  | zero =>
    change barePoint E L (fieldMap E K L f 0) =
      (Curve E).map (S := LR.of L) f (barePoint E K 0)
    rw [map_zero, barePoint_zero, barePoint_zero, Space.map_zero]
  | some x y h =>
    have h' : (E.over L).toAffine.Nonsingular (f x) (f y) :=
      (nonsingular_iff E _ _).mpr (by
        simpa using congrArg f ((nonsingular_iff E _ _).mp h))
    change barePoint E L (.some _ _ h') = _
    obtain ⟨hz,hx,hy⟩ := barePoint_some E K h
    obtain ⟨hz',hx',hy'⟩ := barePoint_some E L h'
    obtain ⟨z'',x'',y''⟩ := coords_map
      (barePoint E K (.some _ _ h)) (S := LR.of L) f
    exact ext (by rw [hz', z'', hz, map_one])
      (by rw [hx', x'', hx]) (by rw [hy', y'', hy])

def BareAdditive : Prop :=
  ∀ P Q, barePoint E K (P+Q) = barePoint E K P + barePoint E K Q

theorem bareAdditive_desc [CoordAPI] [Smooth E K] (f : K →+* L) (h : BareAdditive E L) :
    BareAdditive E K := by
  intro P Q
  apply map_injective (R := LR.of K) (S := LR.of L) E f.injective
  rw [Space.map_add]
  rw [← barePoint_natural E K L, ← barePoint_natural E K L,
      ← barePoint_natural E K L, map_add]
  exact h _ _

open scoped Classical in
/-- Comparison homomorphism; see `PointAPI` for the obligation ensuring
this is the expected point map on good bases. -/
@[irreducible]
def point : (E.over K).toAffine.Point →+ Curve E (LR.of K) :=
  if h : BareAdditive E K then
    { toFun := barePoint E K
      map_zero' := rfl
      map_add' := h }
  else 0

class PointAPI : Prop where
  additive (E : Geo) (K : Type) [Field K] [DecidableEq K] [Smooth E K] :
    BareAdditive E K

variable [PointAPI] [Smooth E K]

theorem point_eq : ⇑(point E K) = barePoint E K := by
  unfold point
  rw [dite_eq_left (PointAPI.additive E K)]
  rfl

variable [CoordAPI]

theorem point_bijective : Function.Bijective (point E K) := by
  rw [point_eq]
  exact ⟨barePoint_injective E K, barePoint_surjective E K⟩

theorem point_injective : Function.Injective (point E K) :=
  (point_bijective E K).1

theorem point_surjective : Function.Surjective (point E K) :=
  (point_bijective E K).2

def pointEquiv : (E.over K).toAffine.Point ≃+ Curve E (LR.of K) :=
  AddEquiv.ofBijective _ (point_bijective E K)

@[simp]
theorem pointEquiv_apply (P : (E.over K).toAffine.Point) :
    pointEquiv E K P = point E K P := rfl

@[simp]
theorem point_eq_zero_iff (P : (E.over K).toAffine.Point) :
    point E K P = 0 ↔ P = 0 := by
  rw [← (point_injective E K).eq_iff, map_zero]

@[simp]
theorem Z_point_some {x y : K} (h : (E.over K).toAffine.Nonsingular x y) :
    Z E (point E K (.some _ _ h)) = 1 := by
  rw [point_eq]
  exact (barePoint_some E K h).1

@[simp]
theorem X_point_some {x y : K} (h : (E.over K).toAffine.Nonsingular x y) :
    X E (point E K (.some _ _ h)) = x := by
  rw [point_eq]
  exact (barePoint_some E K h).2.1

@[simp]
theorem Y_point_some {x y : K} (h : (E.over K).toAffine.Nonsingular x y) :
    Y E (point E K (.some _ _ h)) = y := by
  rw [point_eq]
  exact (barePoint_some E K h).2.2

theorem point_natural (f : K →+* L) (P : (E.over K).toAffine.Point) :
    point E L (fieldMap E K L f P) =
      (Curve E).map (S := LR.of L) f (point E K P) := by
  have : Smooth E L := Smooth.map E f
  rw [point_eq, point_eq]
  exact barePoint_natural E K L f P

end OAI.NumberTheory.BSD.AG.Curve
