module
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! Scaling points on short Weierstrass curves. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

open WeierstrassCurve

variable {K L : Type*} [Field K] [Field L]

/-- Scaling input. -/
public structure Scaling (W : WeierstrassCurve K) (V : WeierstrassCurve L)
    (f : K →+* L) (s : L) : Prop where
  ne : s ≠ 0
  a : V.a₄ = s^4 * f W.a₄
  b : V.a₆ = s^6 * f W.a₆

namespace Scaling

variable {W : WeierstrassCurve K} {V : WeierstrassCurve L} {f : K →+* L} {s : L}
variable [W.IsShortNF] [V.IsShortNF]
variable (h : Scaling W V f s)
include h


public lemma disc : V.Δ = s^12 * f W.Δ := by
  rw [Δ_of_isShortNF,Δ_of_isShortNF,h.a,h.b]
  simp [map_ofNat]
  ring

public lemma elliptic : W.IsElliptic ↔ V.IsElliptic := by
  have e : IsUnit V.Δ ↔ IsUnit W.Δ := by
    simp only [isUnit_iff_ne_zero,h.disc,mul_ne_zero_iff,map_ne_zero_iff _ f.injective]
    rw [and_iff_right (pow_ne_zero 12 h.ne)]
  exact ⟨fun k ↦ ⟨e.mpr k.isUnit⟩,fun k ↦ ⟨e.mp k.isUnit⟩⟩

-- Keep h for dot notation (to infer curve pair).
omit h in
private lemma neg : (h : Scaling W V f s) → (x y : K) →
    V.toAffine.negY (s^2 * f x) (s^3 * f y) =
      s^3 * f (W.toAffine.negY x y) := fun _ x y => by
  simp [Affine.negY]

public lemma equation (x y : K) :
    V.toAffine.Equation (s^2 * f x) (s^3 * f y) ↔ W.toAffine.Equation x y := by
  rw [Affine.equation_iff,Affine.equation_iff]
  conv_rhs =>
    rw [← f.injective.eq_iff, ← mul_right_inj' (pow_ne_zero 6 h.ne)]
  apply iff_of_eq; congr 1 <;> simp [h.a,h.b] <;> ring


public lemma c4 : V.c₄ = s^4 * f W.c₄ := by
  rw [c₄_of_isShortNF,c₄_of_isShortNF,h.a,map_mul,map_neg,map_ofNat]; ring

public lemma j_eq [W.IsElliptic] [V.IsElliptic] : V.j = f W.j := by
  rw [j,j,Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val]
  change V.Δ⁻¹ * _ = f (W.Δ⁻¹ * _)
  rw [h.disc,h.c4,map_mul,map_pow,map_inv₀,mul_inv,mul_pow,← pow_mul,
    mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero _ h.ne),one_mul]

private lemma sy (x y z : K) :
    s^3 * f y = V.toAffine.negY (s^2 * f x) (s^3 * f z) ↔ y = W.toAffine.negY x z := by
  rw [h.neg,mul_right_inj' (pow_ne_zero _ h.ne),f.injective.eq_iff]

public lemma slope [DecidableEq K] [DecidableEq L]
    (x u y v : K) (n : ¬(x = u ∧ y = W.toAffine.negY u v)) :
    V.toAffine.slope (s^2 * f x) (s^2 * f u) (s^3 * f y) (s^3 * f v) =
      s * f (W.toAffine.slope x u y v) := by
  rcases eq_or_ne x u with rfl|ne
  · have k := (not_and_or.mp n).resolve_left (not_not.mpr rfl)
    rw [Affine.slope_of_Y_ne rfl (mt (h.sy ..).mp k),Affine.slope_of_Y_ne rfl k,h.neg]
    simp [h.a,map_ofNat]
    simp only [div_eq_mul_inv]
    field_simp [h.ne]
  · rw [Affine.slope_of_X_ne (mt (mul_right_inj' (pow_ne_zero _ h.ne)).mp
      (f.injective.ne ne)),Affine.slope_of_X_ne ne]
    simp only [map_mul,map_inv₀,map_sub,← mul_sub,div_eq_mul_inv,mul_inv]
    field_simp [h.ne]


variable [W.IsElliptic] [V.IsElliptic]

public lemma nonsing (x y : K) :
    V.toAffine.Nonsingular (s^2 * f x) (s^3 * f y) ↔ W.toAffine.Nonsingular x y := by
  rw [← Affine.equation_iff_nonsingular,← Affine.equation_iff_nonsingular,h.equation]

private def send (h : Scaling W V f s) : W.toAffine.Point → V.toAffine.Point
  | .zero => 0
  | .some x y e => .some _ _ ((h.nonsing x y).mpr e)

variable [DecidableEq K] [DecidableEq L]

private lemma add (P Q : W.toAffine.Point) : send h (P+Q) = send h P + send h Q := by
  rcases P with _|⟨x,y,xy⟩
  · change send h (0+Q) = 0 + _
    simp
  rcases Q with _|⟨u,v,uv⟩
  · change send h (_+0) = _ + 0
    simp
  have e : (s^2 * f x = s^2 * f u ∧
      s^3 * f y = V.toAffine.negY (s^2 * f u) (s^3 * f v)) ↔
      x = u ∧ y = W.toAffine.negY u v := by
    rw [h.sy,mul_right_inj' (pow_ne_zero _ h.ne),f.injective.eq_iff]


  rw [show send h (.some x y xy) = _ from send.eq_2 ..,send.eq_2]
  by_cases n : x = u ∧ y = W.toAffine.negY u v
  · rw [Affine.Point.add_of_Y_eq n.1 n.2,Affine.Point.add_of_Y_eq (e.mpr n).1 (e.mpr n).2]
    rfl
  rw [Affine.Point.add_some n,Affine.Point.add_some (mt e.mp n),send.eq_2,
    Affine.Point.some.injEq,h.slope _ _ _ _ n]
  constructor <;> simp [Affine.addX,Affine.addY,Affine.negAddY,Affine.negY] <;> ring


public section

def hom (h : Scaling W V f s) : W.toAffine.Point →+ V.toAffine.Point where
  toFun := send h
  map_add' := add h
  map_zero' := rfl

lemma some {x y : K} (e : W.toAffine.Nonsingular x y) :
    h.hom (.some x y e) = .some _ _ ((h.nonsing x y).mpr e) := by rfl

lemma injective : Function.Injective h.hom :=
  (injective_iff_map_eq_zero _).mpr (by
    rintro (_|⟨x,y,e⟩) k
    · rfl
    · rw [h.some] at k; cases k)

lemma surjective (hf : Function.Surjective f) : Function.Surjective h.hom := by
  rintro (_|⟨x,y,e⟩)
  · exact ⟨0,h.hom.map_zero⟩
  obtain ⟨u,hu⟩ := hf (x / s^2)
  obtain ⟨v,hv⟩ := hf (y / s^3)
  have a : s^2 * f u = x := by rw [hu,mul_div_cancel₀ _ (pow_ne_zero _ h.ne)]
  have b : s^3 * f v = y := by rw [hv,mul_div_cancel₀ _ (pow_ne_zero _ h.ne)]
  subst x y
  exact ⟨_,h.some ((h.nonsing u v).mp e)⟩

end
end Scaling
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
