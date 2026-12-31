module

public import OAI.GroupTheory.Langlands.GC.Range
public import OAI.NumberTheory.Langlands.RatComp
import OAI.NumberTheory.Langlands.FinPlace.Valuation

/-!
# Isolating a rational place modulo positive units
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace Pin

open NumberTheory.Langlands

open _root_.NumberField

def Quiet : (v : Place ℚ) → Additive v.Compˣ → Prop
  | .finite w, x => ordInt (x.toMul.val : w.Comp) = 0
  | .infinite w, x => 0 < w.ratCompEquiv x.toMul.val

theorem quiet_finite (w : FinPlace ℚ) (x) :
    Quiet w.toPlace x ↔ ordInt (x.toMul.val : w.Comp) = 0 := Iff.rfl

def point : Place ℚ → Additive ℚˣ
  | .finite w => .ofMul (Units.mk0 (w.p.val : ℚ) (Nat.cast_ne_zero.mpr w.p.prop.ne_zero))
  | .infinite _ => .ofMul (-1)

abbrev up (v : Place ℚ) : Additive ℚˣ →+ Additive v.Compˣ :=
  (Units.map v.loc.base.toMonoidHom).toAdditive

private theorem finite_val (v : Place ℚ) (w : FinPlace ℚ) :
    (up v (point w.toPlace)).toMul.val = w.p.val :=
  map_natCast v.loc.base _

private theorem infinite_val (v : Place ℚ) (w : InfinitePlace ℚ) :
    (up v (point w.toPlace)).toMul.val = -1 := by
  change v.loc.base (-1) = -1
  simp

theorem away (v w : Place ℚ) (ne : v ≠ w) : Quiet v (up v (point w)) := by
  cases v with
  | finite v =>
    rw [quiet_finite, ← WithTop.coe_eq_coe,coe_ordInt (Units.ne_zero _),WithTop.coe_zero,
      ord_eq_zero]
    cases w with
    | infinite w => rw [infinite_val,norm_neg,norm_one]
    | finite w =>
      have n : (resChar v.Comp).val ≠ w.p.val := by
        rw [v.resChar_comp]
        exact fun e ↦ ne (congrArg _ (FinPlace.p_injective (Subtype.ext e)))
      rw [finite_val]
      exact norm_natCast_one_of_coprime _
        ((norm_resChar _).trans_lt
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast (resChar v.Comp).prop.one_lt)))
        ((Nat.coprime_primes (resChar v.Comp).prop w.p.prop).mpr n)
  | infinite v =>
    cases w with
    | infinite w => exact (ne (congrArg _ (Subsingleton.elim v w))).elim
    | finite w =>
      rw [Quiet,finite_val,map_natCast]
      exact_mod_cast w.p.prop.pos

theorem spans (v : Place ℚ) (x : Additive v.Compˣ) :
    ∃ i : ℤ, Quiet v (x - i • up v (point v)) := by
  cases v with
  | infinite v =>
    have k := (map_ne_zero v.ratCompEquiv).mpr x.toMul.ne_zero
    rcases lt_or_gt_of_ne k with k|k
    · refine ⟨1,?_⟩
      rw [Quiet,one_smul,toMul_sub,Units.val_div_eq_div_val,infinite_val,div_neg,div_one,map_neg]
      exact neg_pos.mpr k
    · exact ⟨0,by rw [zero_smul,sub_zero]; exact k⟩
  | finite v =>
    let q : Additive v.Compˣ →+ ℤ :=
      (ordHom _).toMonoidHom.toAdditive
    have e : q (up v.toPlace (point v.toPlace)) = 1 := by
      change ordInt _ = _
      rw [← WithTop.coe_eq_coe,coe_ordInt (Units.ne_zero _),finite_val,v.ord_comp_p]
      simp
    exact ⟨q x, show q _ = 0 by rw [map_sub,map_zsmul,e,zsmul_one]; simp⟩


theorem quiet_power (w : InfinitePlace ℚ) (x) (h : Quiet w.toPlace x)
    (n : ℕ) [NeZero n] :
    ∃ y, n • y = x := by
  change 0 < w.ratCompEquiv x.toMul.val at h
  obtain ⟨y,hy⟩ := w.ratCompEquiv.surjective (w.ratCompEquiv x.toMul.val ^ (n : ℝ)⁻¹)
  have ne := (map_ne_zero w.ratCompEquiv).mp (show w.ratCompEquiv y ≠ 0 by
    rw [hy]; exact (Real.rpow_pos_of_pos h _).ne')
  refine ⟨Additive.ofMul (Units.mk0 y ne),
    Additive.toMul.injective (Units.ext (show y ^ n = x.toMul.val from ?_))⟩
  exact w.ratCompEquiv.injective (by
    change w.ratCompEquiv _ = w.ratCompEquiv _
    rw [map_pow,hy,← Real.rpow_mul_natCast h.le,inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr (NeZero.ne n)),Real.rpow_one])

end Pin

end OAI.GroupTheory.Langlands.GC
