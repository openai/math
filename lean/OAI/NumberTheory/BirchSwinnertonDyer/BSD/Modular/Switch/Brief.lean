module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Short Weierstrass coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open WeierstrassCurve

namespace BSD.Modular.Switch

/-- Coefficients for a short Weierstrass model `y² = x³ + ax + b`
with nonzero discriminant (used in characteristic zero). -/
@[ext]
structure Brief (K : Type*) [Field K] where
  a : K
  b : K
  hΔ : 4*a^3 + 27*b^2 ≠ 0

namespace Brief

variable {K L M : Type*} [Field K] [Field L] [Field M]
variable (E : Brief K)

def curve : WeierstrassCurve K := ⟨0,0,0,E.a,E.b⟩
instance : E.curve.IsShortNF := ⟨rfl,rfl,rfl⟩

def Δ : K := -16 * (4*E.a^3 + 27*E.b^2)

@[simp] lemma curve_Δ : E.curve.Δ = E.Δ := E.curve.Δ_of_isShortNF

lemma Δ_ne [CharZero K] : E.Δ ≠ 0 :=
  mul_ne_zero (by norm_num) E.hΔ

instance [CharZero K] : E.curve.IsElliptic := ⟨by
  rw [curve_Δ]; exact isUnit_iff_ne_zero.mpr E.Δ_ne⟩

def j : K := 6912 * E.a ^ 3 / (4 * E.a ^ 3 + 27 * E.b ^ 2)

@[simp] lemma curve_j [CharZero K] : E.curve.j = E.j :=
  E.curve.j_of_isShortNF

lemma j_mul : E.j * E.Δ = (-48 * E.a)^3 := by
  rw [j, Δ, mul_comm (-16), ← mul_assoc, div_mul_cancel₀ _ E.hΔ]
  ring

lemma j_sub_mul : (E.j - 1728) * E.Δ = (-864 * E.b)^2 := by
  rw [sub_mul, j_mul, Δ]
  ring

section
variable (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]

def ofShort : Brief K where
  a := W.a₄
  b := W.a₆
  hΔ := by
    have := W.Δ'.ne_zero
    rw [W.coe_Δ', W.Δ_of_isShortNF] at this
    exact right_ne_zero_of_mul this

@[simp] lemma curve_ofShort : (ofShort W).curve = W := by
  ext
  · exact W.a₁_of_isShortNF.symm
  · exact W.a₂_of_isShortNF.symm
  · exact W.a₃_of_isShortNF.symm
  · rfl
  · rfl

@[simp] lemma ofShort_curve [CharZero K] : ofShort E.curve = E := rfl
end

def map (f : K →+* L) : Brief L where
  a := f E.a
  b := f E.b
  hΔ := by simpa only [map_add,map_mul,map_ofNat,map_pow] using (map_ne_zero f).mpr E.hΔ

@[simp] lemma map_a (f : K →+* L) : (E.map f).a = f E.a := rfl
@[simp] lemma map_b (f : K →+* L) : (E.map f).b = f E.b := rfl

@[simp] lemma map_Δ (f : K →+* L) : (E.map f).Δ = f E.Δ := by
  simp [Δ, map_ofNat]

@[simp] lemma map_j (f : K →+* L) : (E.map f).j = f E.j := by
  simp [j, map_ofNat]

lemma curve_map (f : K →+* L) : (E.map f).curve = E.curve.map f := by
  ext <;> simp [curve]

@[simp] lemma map_id : E.map (RingHom.id K) = E := rfl
lemma map_map (f : K →+* L) (g : L →+* M) : (E.map f).map g = E.map (g.comp f) := rfl

abbrev cast (L : Type*) [Field L] [CharZero L] (E : Brief ℚ) := E.map (algebraMap ℚ L)

/-- Affine coordinate relation. -/
def Eqn (x y : K) : Prop := y^2 = x^3 + E.a*x + E.b

lemma equation_iff (x y : K) : E.curve.toAffine.Equation x y ↔ E.Eqn x y := by
  simp [Affine.equation_iff, curve, Eqn, toAffine]

lemma eqn_map_iff (f : K →+* L) (x y : K) : (E.map f).Eqn (f x) (f y) ↔ E.Eqn x y := by
  simp only [Eqn,map_a,map_b,← map_pow,← map_mul,← map_add]
  exact f.injective.eq_iff

variable {E} {x y : K}

lemma Eqn.map (h : E.Eqn x y) (f : K →+* L) : (E.map f).Eqn (f x) (f y) :=
  (eqn_map_iff ..).2 h

lemma Eqn.neg (h : E.Eqn x y) : E.Eqn x (-y) := by
  simpa [Eqn] using h

lemma Eqn.y_eq {z : K} (h : E.Eqn x y) (h' : E.Eqn x z) : y = z ∨ y = -z :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans h'.symm)

/-- Points of the short curve (type synonym to streamline the point calculations). -/
def Pt (E : Brief K) := E.curve.toAffine.Point

open Classical in
instance : AddCommGroup E.Pt := inferInstanceAs (AddCommGroup E.curve.toAffine.Point)

def Pt.X : E.Pt → K
  | .zero => 0
  | .some x _ _ => x

def Pt.Y : E.Pt → K
  | .zero => 0
  | .some _ y _ => y

variable [CharZero K]

def Eqn.pt (h : E.Eqn x y) : E.Pt :=
  Affine.Point.mk ((equation_iff ..).2 h)

@[simp] lemma Eqn.pt_ne (h : E.Eqn x y) : h.pt ≠ 0 := Affine.Point.some_ne_zero _
@[simp] lemma Eqn.pt_X (h : E.Eqn x y) : h.pt.X = x := rfl
@[simp] lemma Eqn.pt_Y (h : E.Eqn x y) : h.pt.Y = y := rfl

@[simp] lemma Eqn.pt_eq {x' y' : K} {h : E.Eqn x y} {h' : E.Eqn x' y'} :
    h.pt = h'.pt ↔ x = x' ∧ y = y' := Affine.Point.some.injEq .. |>.to_iff

@[simp] lemma Eqn.neg_pt (h : E.Eqn x y) : -h.pt = h.neg.pt :=
  (Affine.Point.some.injEq ..).mpr ⟨rfl, by simp [Affine.negY, curve, toAffine]⟩

namespace Pt

variable {P Q : E.Pt}

omit [CharZero K] in
lemma eqn (h : P ≠ 0) : E.Eqn P.X P.Y := by
  cases P with
  | zero => contradiction
  | some _ _ e => exact (equation_iff ..).1 e.1

@[simp] lemma eqn_pt (h : P ≠ 0) : (eqn h).pt = P := by
  cases P <;> [contradiction; rfl]

lemma aff (h : P ≠ 0) : ∃ x y, ∃ e : E.Eqn x y, P = e.pt :=
  ⟨_,_,eqn h,(eqn_pt h).symm⟩

omit [CharZero K] in
@[simp] lemma X_zero : (0 : E.Pt).X = 0 := rfl
omit [CharZero K] in
@[simp] lemma Y_zero : (0 : E.Pt).Y = 0 := rfl

@[simp] lemma X_neg (P : E.Pt) : (-P).X = P.X := by
  obtain rfl|h := eq_or_ne P 0
  · simp
  · obtain ⟨_,_,_,rfl⟩ := aff h
    simp

@[simp] lemma Y_neg (P : E.Pt) : (-P).Y = -P.Y := by
  obtain rfl|h := eq_or_ne P 0
  · simp
  · obtain ⟨_,_,_,rfl⟩ := aff h
    simp

lemma ext (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.X = Q.X) (hy : P.Y = Q.Y) : P = Q := by
  rw [← eqn_pt hP, ← eqn_pt hQ, Eqn.pt_eq]
  exact ⟨hx,hy⟩

lemma X_eq (hP : P ≠ 0) (hQ : Q ≠ 0) : P.X = Q.X ↔ P = Q ∨ P = -Q := by
  constructor
  · intro hx
    rcases (eqn hP).y_eq (show E.Eqn P.X Q.Y by rw [hx]; exact eqn hQ) with h|h
    · exact .inl (ext hP hQ hx h)
    · exact .inr (ext hP (neg_ne_zero.mpr hQ) (by simpa) (by simpa))
  · rintro (rfl|rfl) <;> simp

lemma Y_zero_iff : P.Y = 0 ↔ P + P = 0 := by
  obtain rfl|hp := eq_or_ne P 0
  · simp
  rw [← neg_eq_self, ← Y_neg, ← neg_eq_iff_add_eq_zero]
  exact ⟨ext (neg_ne_zero.mpr hp) hp (X_neg _), congrArg _⟩

def tan (P : E.Pt) : K := (3*P.X^2+E.a)/(2*P.Y)

lemma double (hy : P.Y ≠ 0) :
    P + P ≠ 0 ∧ (P+P).X = P.tan^2 - 2*P.X ∧
    (P+P).Y = P.tan * (P.X - (P+P).X) - P.Y := by
  refine ⟨Y_zero_iff.not.mp hy, ?_⟩
  classical
  cases P with
  | zero => contradiction
  | some x y h =>
    have e : y ≠ E.curve.toAffine.negY x y := by
      simp [Affine.negY, toAffine, curve]
      exact Ne.symm (mt neg_eq_self.mp hy)
    have a := Affine.Point.add_self_of_Y_ne (h₁ := h) e
    change (_ : E.Pt) + _ = _ at a
    rw [a]
    simp only [tan, X, Y, Affine.slope_of_Y_ne rfl e]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, toAffine]
    constructor <;> ring

def sec (P Q : E.Pt) : K := (P.Y - Q.Y)/(P.X - Q.X)

lemma plus (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.X ≠ Q.X) :
    P + Q ≠ 0 ∧ (P+Q).X = (P.sec Q)^2 - P.X - Q.X ∧
    (P+Q).Y = P.sec Q * (P.X - (P+Q).X) - P.Y := by
  refine ⟨fun h => hx ((X_eq hP hQ).2 (.inr (eq_neg_of_add_eq_zero_left h))), ?_⟩
  classical
  cases P with
  | zero => contradiction
  | some x y h =>
    cases Q with
    | zero => contradiction
    | some z w g =>
      change x ≠ z at hx
      have a := Affine.Point.add_of_X_ne (h₁ := h) (h₂ := g) hx
      change (_ : E.Pt) + _ = _ at a
      rw [a]
      simp only [sec, X, Y, Affine.slope_of_X_ne hx]
      simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve, toAffine]
      constructor <;> ring

end Pt

omit [CharZero K] in
/-- A coefficient change for a model. -/
structure Iso (E : Brief K) (D : Brief L) where
  f : K →+* L
  u : L
  ne : u ≠ 0
  a : D.a = u^4 * f E.a
  b : D.b = u^6 * f E.b

namespace Iso

variable {D : Brief L} (i : E.Iso D)

omit [CharZero K] in
lemma eqn (e : E.Eqn x y) :
    D.Eqn (i.u^2 * i.f x) (i.u^3 * i.f y) := by
  have h := e.map i.f
  simp only [Eqn, map_a, map_b] at h
  rw [Eqn, i.a, i.b, mul_pow, h]
  ring

variable [CharZero L]

section
omit [CharZero K]

open Classical in
def app (P : E.Pt) : D.Pt :=
  if h : P = 0 then 0 else (i.eqn (Pt.eqn h)).pt

@[simp] lemma app_zero : i.app 0 = 0 := by simp [app]
@[simp] lemma app_eq_zero (P : E.Pt) : i.app P = 0 ↔ P = 0 := by
  unfold app
  split <;> simp_all

@[simp] lemma app_X (P : E.Pt) : (i.app P).X = i.u^2 * i.f P.X := by
  unfold app
  split <;> simp_all

@[simp] lemma app_Y (P : E.Pt) : (i.app P).Y = i.u^3 * i.f P.Y := by
  unfold app
  split <;> simp_all

end

@[simp] lemma app_neg (P : E.Pt) : i.app (-P) = -i.app P := by
  obtain rfl|h := eq_or_ne P 0
  · simp
  apply Pt.ext <;> simp [h]

lemma app_add (P Q : E.Pt) : i.app (P+Q) = i.app P + i.app Q := by
  obtain rfl|hP := eq_or_ne P 0
  · simp
  obtain rfl|hQ := eq_or_ne Q 0
  · simp
  obtain h|h := eq_or_ne (P+Q) 0
  · rw [h, eq_neg_of_add_eq_zero_left h, app_neg, neg_add_cancel, app_zero]
  obtain hx|hx := eq_or_ne P.X Q.X
  · obtain rfl := ((Pt.X_eq hP hQ).mp hx).resolve_right (mt eq_neg_iff_add_eq_zero.mp h)
    have hy := Pt.Y_zero_iff.not.mpr h
    have ht : (i.app P).tan = i.u * i.f P.tan := by
      simp only [Pt.tan,app_X,app_Y,i.a,map_mul,map_add,map_pow,map_div₀,map_ofNat]
      field_simp [i.ne]
    obtain ⟨_,xe,ye⟩ := Pt.double hy
    obtain ⟨hd,xd,yd⟩ := Pt.double (show (i.app P).Y ≠ 0 by simp [i.ne,hy])
    apply Pt.ext (by simpa) hd
    · simp only [xd, ht, app_X, xe, map_sub, map_pow, map_mul, map_ofNat]; ring
    · simp only [yd,xd, ht, app_X,app_Y, ye,xe,map_sub,map_pow,map_mul,map_ofNat]; ring
  · have nx : (i.app P).X ≠ (i.app Q).X := by
      rwa [app_X,app_X,Ne,mul_right_inj' (pow_ne_zero _ i.ne),i.f.injective.eq_iff]
    have ht : (i.app P).sec (i.app Q) = i.u * i.f (P.sec Q) := by
      simp only [Pt.sec,app_X,app_Y,map_div₀,map_sub]
      rw [← mul_sub, ← mul_sub]
      field_simp [i.ne]
    obtain ⟨_,xe,ye⟩ := Pt.plus hP hQ hx
    obtain ⟨hd,xd,yd⟩ := Pt.plus (by simpa) (by simpa) nx
    apply Pt.ext (by simpa) hd
    · simp only [xd, ht, app_X, xe, map_sub, map_pow]; ring
    · simp only [yd,xd, ht, app_X,app_Y, ye,xe,map_sub,map_pow,map_mul]; ring

def hom : E.Pt →+ D.Pt where
  toFun := i.app
  map_zero' := i.app_zero
  map_add' := i.app_add

lemma injective : Function.Injective i.hom :=
  (injective_iff_map_eq_zero i.hom).mpr fun P => (i.app_eq_zero P).mp

@[simp] lemma hom_X (P : E.Pt) : (i.hom P).X = i.u^2 * i.f P.X := i.app_X P
@[simp] lemma hom_Y (P : E.Pt) : (i.hom P).Y = i.u^3 * i.f P.Y := i.app_Y P
@[simp] lemma hom_pt (e : E.Eqn x y) : i.hom e.pt = (i.eqn e).pt :=
  _root_.dite_eq_right (Eqn.pt_ne e)

end Iso

namespace Pt

variable [CharZero L] {D : Brief L} (f : K →+* L) (e : E.map f = D)

def mapIso (e : E.map f = D) : E.Iso D :=
  ⟨f,1,one_ne_zero,by simp [← e],by simp [← e]⟩

def map (e : E.map f = D) : E.Pt →+ D.Pt := (mapIso f e).hom

lemma map_injective : Function.Injective (map f e) := (mapIso f e).injective

@[simp] lemma map_X (P : E.Pt) : (map f e P).X = f P.X := by simp [map,mapIso]
@[simp] lemma map_Y (P : E.Pt) : (map f e P).Y = f P.Y := by simp [map,mapIso]

@[simp] lemma map_eq_zero (P : E.Pt) : map f e P = 0 ↔ P = 0 :=
  (mapIso f e).app_eq_zero P

@[simp] lemma map_pt (h : E.Eqn x y) :
    map f e h.pt = (show D.Eqn (f x) (f y) from e ▸ h.map f).pt := by
  apply Pt.ext <;> simp

end Pt

end Brief

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
