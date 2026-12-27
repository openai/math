module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Square

/-!
# Completing the square; roots and evaluation expressions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
open Common Common.Cubic

/-! The formulas in this file are meant for characteristic zero. -/

variable {K L : Type} [Field K] [Field L]

section
variable (V : WeierstrassCurve K)

def shear (u : K) : K := (V.a₁ * u + V.a₃) / 2

def coeff2 : K := V.a₂ + V.a₁ ^ 2 / 4
def coeff1 : K := V.a₄ + V.a₁ * V.a₃ / 2
def coeff0 : K := V.a₆ + V.a₃ ^ 2 / 4

/-- Right side after completing the square. -/
def rhs (u : K) : K := u^3 + coeff2 V * u^2 + coeff1 V * u + coeff0 V

/-- Derivative of the right side. -/
def rhs' (u : K) : K := 3 * u^2 + 2 * coeff2 V * u + coeff1 V

/-- A root of the cubic on the right. -/
@[ext] structure Root where
  a : K
  eq_zero : rhs V a = 0

theorem map_shear (i : K →+* L) (u : K) :
    i (shear V u) = shear (V.map i) (i u) := by simp [map_ofNat, shear]

theorem map_rhs (i : K →+* L) (u : K) :
    i (rhs V u) = rhs (V.map i) (i u) := by simp [map_ofNat, rhs, coeff2, coeff1, coeff0]

theorem map_rhs' (i : K →+* L) (u : K) :
    i (rhs' V u) = rhs' (V.map i) (i u) := by simp [map_ofNat, rhs', coeff2, coeff1]

theorem equation_iff [CharZero K] (u v : K) :
    V.toAffine.Equation u v ↔ (v + shear V u)^2 = rhs V u := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change v^2 + V.a₁ * u * v + V.a₃ * v = u^3 + V.a₂ * u^2 + V.a₄ * u + V.a₆ ↔ _
  unfold shear rhs coeff0 coeff1 coeff2
  constructor <;> intro h <;> linear_combination h

end

variable {V : WeierstrassCurve K}

/-- Adjusted second coordinate (for use on the affine part). -/
def ordinate (P : Point V) : K := y P + shear V (x P)

lemma map_ordinate (P : Point V) (i : K →+* L)
    {U : WeierstrassCurve L} (h : V.map i = U) :
    i (ordinate P) = ordinate (P.map i h) := by
  subst h
  simp [ordinate, map_shear]

section
variable [CharZero K] [V.IsElliptic] {P : Point V}

lemma ordinate_sq (h : P ≠ 0) : ordinate P ^ 2 = rhs V (x P) :=
  (equation_iff ..).mp (equation h)

lemma dup_eq_zero (h : P ≠ 0) :
    2 • P = 0 ↔ ordinate P = 0 := by
  rw [two_nsmul, dup_zero_iff h, ordinate, shear]
  constructor
  · intro he; linear_combination he / 2
  · intro he; linear_combination 2*he

end

lemma ne_zero_of_dup [V.IsElliptic] {P : Point V} (h : 2 • P ≠ 0) : P ≠ 0 :=
  fun he => h (by rw [he, smul_zero])

lemma ordinate_ne [CharZero K] [V.IsElliptic] {P : Point V} (h : 2 • P ≠ 0) :
    ordinate P ≠ 0 :=
  mt (dup_eq_zero (ne_zero_of_dup h)).mpr h

/-! Roots. -/

namespace Root

variable (r s : Root V)

def map (i : K →+* L) : Root (V.map i) :=
  ⟨i r.a, by rw [← map_rhs, r.eq_zero, map_zero]⟩

@[simp] lemma a_map (i : K →+* L) : (r.map i).a = i r.a := rfl

def d : K := rhs' V r.a

@[simp] lemma d_map (i : K →+* L) : (r.map i).d = i r.d := (map_rhs' ..).symm

lemma rhs_expand (u : K) :
    rhs V u = (u-r.a) * ((u-r.a)^2 + (coeff2 V + 3*r.a)*(u-r.a) + r.d) := by
  have h := r.eq_zero
  unfold rhs at *
  rw [d, rhs']
  linear_combination h

lemma rhs'_expand (u : K) :
    rhs' V u = 3*(u-r.a)^2 + 2*(coeff2 V + 3*r.a)*(u-r.a) + r.d := by
  unfold d rhs'
  ring

lemma d_add (h : r.a ≠ s.a) :
    r.d + s.d = (r.a - s.a)^2 := by
  have he := s.eq_zero
  rw [r.rhs_expand] at he
  have hf := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h.symm)
  rw [show s.d = _ from r.rhs'_expand s.a]
  linear_combination 2*hf

section
variable [CharZero K]

lemma equation :
    V.toAffine.Equation r.a (-shear V r.a) := by
  rw [equation_iff, neg_add_cancel, r.eq_zero]
  simp

/-- Two-torsion point. -/
def point : Point V := .affine _ _ r.equation

@[simp] lemma x_point : x r.point = r.a := x_affine ..

@[simp] lemma y_point : y r.point = -shear V r.a := y_affine ..

@[simp] lemma ordinate_point : ordinate r.point = 0 := by
  simp [ordinate]

variable [V.IsElliptic] {P : Point V}

@[simp] lemma point_ne_zero : r.point ≠ 0 := by
  rw [Point.zero_eq_origin]; exact Point.affine_ne_origin _ _ _

@[simp] lemma two_point : 2 • r.point = 0 :=
  (dup_eq_zero r.point_ne_zero).mpr r.ordinate_point

@[simp] lemma neg_point : -r.point = r.point :=
  neg_eq_iff_add_eq_zero.mpr (by rw [← two_nsmul, two_point])

lemma x_eq (hP : P ≠ 0) : x P = r.a ↔ P = r.point := by
  rw [← x_point, x_eq_iff hP r.point_ne_zero, neg_point, or_self]

lemma x_ne (hP : 2 • P ≠ 0) : x P ≠ r.a := by
  rw [Ne, x_eq r (ne_zero_of_dup hP)]
  exact fun h => hP (by rw [h, two_point])

lemma exists_point (h : P ≠ 0) (hd : 2 • P = 0) :
    ∃ r : Root V, P = r.point := by
  have he := (dup_eq_zero h).mp hd
  let r : Root V := ⟨x P, by rw [← ordinate_sq h, he]; simp⟩
  exact ⟨r, (r.x_eq h).mp rfl⟩

lemma d_ne : r.d ≠ 0 := by
  intro h
  unfold d rhs' coeff2 coeff1 at h
  have he := r.equation
  rw [WeierstrassCurve.Affine.equation_iff_nonsingular,
    WeierstrassCurve.Affine.nonsingular_iff] at he
  rcases he.2 with h₁|h₂
  · apply h₁
    change V.a₁ * -shear V r.a = 3*r.a^2 + 2*V.a₂*r.a + V.a₄
    rw [shear]
    linear_combination -h
  · apply h₂
    change -shear V r.a = - -shear V r.a - V.a₁*r.a - V.a₃
    rw [shear]
    ring

end

variable [V.IsElliptic]

open scoped Classical in
/-- Representative of the descent square class at a point. -/
def value (P : Point V) : K :=
  if P = 0 then 1 else if x P = r.a then r.d else x P - r.a

@[simp] lemma value_zero : r.value 0 = 1 := _root_.ite_eq_left rfl

@[simp] lemma value_point [CharZero K] : r.value r.point = r.d := by simp [value]

lemma value_ne [CharZero K] (P : Point V) : r.value P ≠ 0 := by
  unfold value
  split
  · exact one_ne_zero
  split
  · exact r.d_ne
  · exact sub_ne_zero.mpr ‹_›

end Root

variable [V.IsElliptic] {U : WeierstrassCurve L} [U.IsElliptic]

/-- Push points by a field map. Definitionally also the group scheme
point map whenever that applies. -/
def push (i : K →+* L) (e : V.map i = U) : Point V →+ Point U where
  toFun P := P.map i e
  map_zero' := Point.map_zero i e
  map_add' _ _ := Point.map_add _ _ i e

@[simp] lemma x_push (P : Point V) (i : K →+* L) (e : V.map i = U) :
    x (push i e P) = i (x P) :=
  x_point_map P i e

@[simp] lemma ordinate_push (P : Point V) (i : K →+* L) (e : V.map i = U) :
    ordinate (push i e P) = i (ordinate P) :=
  (map_ordinate P i e).symm

@[simp] lemma push_eq_zero (P : Point V) (i : K →+* L) (e : V.map i = U) :
    push i e P = 0 ↔ P = 0 := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  refine iff_of_false ?_ h
  obtain ⟨a,b,_,rfl⟩ := exists_affine h
  simp [push, Point.map_affine, Point.zero_eq_origin, Point.affine_ne_origin]

lemma push_injective (i : K →+* L) (e : V.map i = U) : Function.Injective (push i e) := by
  intro P Q h
  rwa [← sub_eq_zero, ← push_eq_zero _ i e, map_sub, sub_eq_zero]

namespace Root

variable (r : Root V) (s : Root U)

omit [V.IsElliptic] [U.IsElliptic] in
lemma map_d (i : K →+* L) (e : V.map i = U) (h : i r.a = s.a) :
    i r.d = s.d := by
  simp [d, map_rhs', e, h]

lemma map_value (i : K →+* L) (e : V.map i = U) (h : i r.a = s.a) (P) :
    i (r.value P) = s.value (push i e P) := by
  classical
  rw [value, value]
  simp only [push_eq_zero, x_push, ← h, i.injective.eq_iff]
  split
  · exact map_one _
  split
  · exact map_d r s i e h
  · exact map_sub ..

lemma map_point [CharZero K] [CharZero L]
    (i : K →+* L) (e : V.map i = U) (h : i r.a = s.a) :
    push i e r.point = s.point :=
  (s.x_eq (by simp)).mp (by simpa)

end Root
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
