module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Vol
public import OAI.NumberTheory.Langlands.PolarBasic

/-!
# Symmetric volume lemmas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet

open Filter Blk
open scoped Ac Classical

variable {F : Type} [Field F] (S : Sheet F)
  {B : Type} {s : Assay F B} {p : B → ℕ+} {A D E A' D' : Row s.C}
  {R R' T T' C C' : Type}

lemma rel_bounded [CharZero F] : (S.rel s p).Bounded :=
  fun x => S.bounds x

namespace Sym

variable {S} (H : S.Sym s p)

lemma bounded [CharZero F] : H.volume.W.Bounded := S.rel_bounded

/-- Monotonicity with compatible regular quotient arrow, over the
trivial tariff. -/
lemma regular_proj (ht : S.Trivial) {x : s.Page p A} {y : s.Page p A'} {f}
    (w : S.Witness x f y)
    (π : A.Proj D) (π' : A'.Proj D')
    {g : Mor D.obj D'.obj} (hg : s.Regular S.U g)
    (he : π.hom ≫ₐ g = f ≫ₐ π'.hom) :
    H.volume.val x π ≤ H.volume.val y π' := by
  have hw : S.Witness (x.proj π) g (y.proj π') :=
    (Witness.proj_iff ..).mpr (by rw [he]; exact w.seq (.proj _))
  rw [volume_val,volume_val,H.offset_eq hg.same, hg.dim_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (H.regular ht hw hg) _) D'.dim_pos.le

lemma mono {x y : s.Page p A} (w : S.Witness x (aid _) y) :
    H.val x ≤ H.val y := by
  have h := H.volume.pre w (.refl A) (.refl A) (by simp)
  rwa [volume_val, volume_val, x.proj_refl, y.proj_refl, mul_le_mul_iff_right₀ A.dim_pos,
    sub_le_sub_iff_right] at h

lemma mono_iso {x : s.Page p A} {y : s.Page p D} {e : A.Iso D}
    (w : S.Witness x e.hom y) : H.val x ≤ H.val y := by
  have h := H.volume.pre w ((Row.Proj.refl A).seq e.proj) (.refl D)
    (by simp [Row.Proj.seq, Row.Proj.refl, Row.Iso.proj, Row.Iso.refl])
  rwa [H.volume.post, volume_val, volume_val, e.dim_eq,
    H.offset_eq e.same, x.proj_refl, y.proj_refl, mul_le_mul_iff_right₀ D.dim_pos,
    sub_le_sub_iff_right] at h

lemma iso {x : s.Page p A} {y : s.Page p D} {e : A.Iso D}
    (w : (S.rel s p).Iso x e y) : H.val x = H.val y :=
  le_antisymm (H.mono_iso w.1) (H.mono_iso (e := e.symm) w.2)

lemma volume_gap (x y : s.Page p A) :
    H.volume.gap x y =
      H.val ((x.pair .rfl y).proj (.fold A)) - H.val y := by
  rw [Charts.Volume.gap,H.volume_v_refl]
  rw [show (s.charts p).sum .rfl x y = x.pair .rfl y from rfl,H.volume_v,
    sub_sub_sub_cancel_right]

end Sym
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
