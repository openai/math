module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike.Shelter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerPolar


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
open Common Hodge _root_.CategoryTheory CategoryTheory
open scoped LocalIntAlgebra

open scoped _root_.Matrix TensorProduct

variable {p : Nat.Primes} {E : EC ℚ} {K : Base p} (M : Post E K) [M.scheme.IsSmooth]
    (e : M.scheme.CharPairing K)

open BDR

/-- Logarithm of the model exponential in period units. -/
def rate (w : M.scheme.Lie) : K :=
  p^2 * E.readingOver _ (M.lie w)

/-- i-th Tate coordinate on the model, as a multiplicative character. -/
def char (i : E.cofShape) : M.scheme.TateChar K :=
  GS.IntArc.asChar (digit M i)

/-- Reading the tangent by the differential of the character. -/
def incline (w : M.scheme.Lie) (i : E.cofShape) : CpInt p :=
  GS.Gm.dlog _ ((e.test (char M i)).diff (M.scheme.lieExtend (CpInt p) w))

lemma norm_small (K : Base p) (H : Type) [NontriviallyNormedField H] [NormedAlgebra K H] :
    ‖(p : H)‖ < 1 := by
  rw [← map_natCast (algebraMap K H), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] K),
    norm_algebraMap']
  exact Padic.norm_p_lt_one

/-- First term of the polar part. -/
lemma ridge_first [M.scheme.Separated] [M.scheme.FiniteType]
    (results : M.scheme.IntTateResults K)
    (w : M.scheme.Lie) (hr : rate M w ≠ 0)
    (x : DR K (E.Hull K)) (hx : E.level K x = -1) (i) :
    let b := t p * Periods.col p x.val i
    b ∈ plus p ∧
      algebraMap K (Cp p) (rate M w) * residue b = p^2 * incline M e w i := by
  let r := rate M w
  let w' := -(p.val^2 • w)
  let d := DR.map K (E.via K).hom (r • x)
  let Y := Stratum E K
  have hd : Tangent.mk K _ d = (Y.lieChart K).symm (M.lie w') := by
    rw [(Y.lieChart K).eq_symm_apply, ← sub_eq_zero,
      ← E.readingOver_zero_iff, map_sub, sub_eq_zero]
    rw [show Tangent.mk K _ d = Tangent.map K (E.via K).hom (Tangent.mk K _ (r • x))
      from (Tangent.map_mk ..).symm]
    change E.level K (r • x) = _
    rw [map_smul, hx, smul_eq_mul, mul_neg_one, map_neg, map_neg, map_nsmul, map_nsmul,
      nsmul_eq_mul, Nat.cast_pow]
    rfl

  let l := LinearMap.proj i ∘ₗ (E.via K).inv.hom
  have h := M.pole_residue e (Y.lieComparison K).noCrisFixed
    (J := (Y.lieChart K).symm.toLinearMap.toAddMonoidHom) (Y.isLieChart K)
    results w' d hd l (digit M i) (fun t => by
      have hh := E.via_inv_tensor K (code M t)
      change (E.via K).inv ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (tunnel E K).hom (code M t)) = _ at hh
      rw [decode] at hh
      exact congrFun hh.symm i)
  have he : d.val l = r • Periods.col p x.val i := by
    change (r • x).val (l.comp (E.via K).hom.hom) = _
    dsimp only [l]
    rw [LinearMap.comp_assoc, ← CRep.hom_comp, Iso.hom_inv_id]
    rfl
  rw [he] at h
  constructor
  · have hz := (h.smul r⁻¹).regular
    rw [inv_smul_smul₀ hr, mem_fil_zero] at hz
    exact hz
  · have hz := h.residue
    dsimp only [w'] at hz
    rw [mul_smul_comm, LinearMap.map_smul_of_tower, Algebra.smul_def, map_neg, map_neg,
      map_neg, map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, Nat.cast_pow] at hz
    push_cast at hz
    rw [neg_neg] at hz
    exact hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
