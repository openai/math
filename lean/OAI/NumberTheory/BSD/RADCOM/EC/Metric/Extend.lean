module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ValProper
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Kummer

/-!
# Valuative extension on the curve
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Proj

open Function AG

variable {E : Curve}

variable {K : Type} [Field K] (O : ValuationSubring K)

private theorem affine_mem {x y : K} (h : E.On x y) (hx : x ∈ O) :
    ∃ P : E.Proj O, P.map O.subtype = affine x y h := by
  have hy : y ∈ O := by
    have : y ^ 2 ∈ O := h.symm ▸ add_mem
      (add_mem (pow_mem hx _) (mul_mem (intCast_mem O _) hx)) (intCast_mem O _)
    rwa [← O.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le (n := 2) (by decide),
      O.valuation_le_one_iff] at this
  have h' : E.On (⟨x,hx⟩ : O) ⟨y,hy⟩ := by
    unfold On
    apply O.subtype_injective
    rw [map_pow, map_add, map_add, map_pow, map_mul, map_intCast, map_intCast]
    exact h
  exact ⟨_, map_affine _ _ _ h'⟩

private theorem valuation_eq {x y : K} (h : E.On x y) (hx : 1 < O.valuation x) :
    O.valuation y ^ 2 = O.valuation x ^ 3 := by
  have hlow : O.valuation (E.a * x + E.b) ≤ O.valuation x := by
    refine (O.valuation.map_add ..).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_of_le_one_left (zero_le_one.trans hx.le)
        ((O.valuation_le_one_iff _).mpr (intCast_mem O _))
    · exact ((O.valuation_le_one_iff _).mpr (intCast_mem O _)).trans hx.le
  rw [← map_pow, h, add_assoc, ← map_pow]
  apply O.valuation.map_add_eq_of_lt_left
  refine hlow.trans_lt ?_
  rw [map_pow]
  simpa using pow_lt_pow_right₀ hx (show 1 < 3 by decide)

private theorem lift_scale (Q : E.Proj K) (u : K) (hne : u ≠ 0)
    (hx : O.valuation (Q.scale u).x = 1)
    (hy : (Q.scale u).y = (Q.scale u).x)
    (hz : O.valuation (Q.scale u).z < 1) :
    ∃ P : E.Proj O, P.map O.subtype = Q := by
  let X : O := ⟨_, (O.valuation_le_one_iff _).mp hx.le⟩
  let Z : O := ⟨_, (O.valuation_le_one_iff _).mp hz.le⟩
  have hX : IsUnit X := (O.valuation_eq_one_iff _).mpr hx
  have hZ : ¬ IsUnit Z := (O.valuation_eq_one_iff _).not.mpr hz.ne
  have he : X^2 = X^3 + E.a * X * Z^4 + E.b * Z^6 := by
    apply O.subtype_injective
    simp only [map_add, map_mul, map_pow, map_intCast]
    exact (congrArg (· ^ 2) hy.symm).trans (Q.good.eqn_scale u)
  let P : E.Proj O := ⟨⟨X,X,Z⟩, he, .inr ⟨hZ, hX, rfl⟩⟩
  exact ⟨P, (P.map_eq O.subtype (Q := Q) (isUnit_iff_ne_zero.mpr hne) (Raw.ext rfl hy.symm rfl)).1⟩

private theorem affine_notMem {x y : K} (h : E.On x y) (hx : x ∉ O) :
    ∃ P : E.Proj O, P.map O.subtype = affine x y h := by
  rw [← O.valuation_le_one_iff, not_le] at hx
  have he := valuation_eq O h hx
  have hxy : O.valuation x < O.valuation y := by
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (n := 2) (by decide)).mp
    rw [he]
    exact pow_lt_pow_right₀ hx (by decide)
  have hxpos := zero_lt_one.trans hx
  have hypos := hxpos.trans hxy
  have hxne := O.valuation.zero_iff.not.mp hxpos.ne'
  have hyne := O.valuation.zero_iff.not.mp hypos.ne'
  apply lift_scale O _ (x/y) (div_ne_zero hxne hyne)
  · rw [Raw.scale_x, x_affine, map_mul, map_pow, map_div₀, div_pow, ← mul_div_assoc,
      ← pow_succ', he, div_self (pow_pos hxpos _).ne']
  · rw [Raw.scale_y, Raw.scale_x, y_affine, x_affine, pow_succ' _ 2, ← mul_assoc,
      mul_div_cancel₀ _ hyne]
  · rw [Raw.scale_z, z_affine, one_mul, map_div₀]
    exact (div_lt_one₀ hypos).mpr hxy

theorem map_val_bijective : Bijective (map (E := E) O.subtype) := by
  refine ⟨map_injective O.subtype_injective, ?_⟩
  intro P
  induction P using Proj.cases with
  | zero => exact ⟨0, map_zero _⟩
  | affine x y h =>
    by_cases hx : x ∈ O
    · exact affine_mem O h hx
    · exact affine_notMem O h hx

instance {A : Type} [CommRing A] : (E.X A).ValProper where
  bijective V _ _ f hf := by
    change Bijective (map (E := E) f.toRingHom)
    rw [show f.toRingHom = V.subtype from RingHom.ext hf]
    exact map_val_bijective V

end OAI.NumberTheory.BSD.RADCOM.Curve.Proj
