module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFExact

/-!
# Torsion and bundle operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

section

variable {C G : Ac} [Abel C] [Abel G] {F : AF C G} {X Y : C}

theorem map_eq_zero_iff_range (hf : F.Exact) (f : Mor X Y) :
    F.map f = 0 ↔ IsZeroA (F f.range.obj) := by
  have e : F.map f.factor ≫ₐ F.map f.range.incl = F.map f := by
    rw [← F.map_seq, f.factor_incl]
  constructor
  · intro h
    apply (hf.map_epic f.factor_epic).cancel.mp
    apply (hf.map_monic f.range.incl_monic).cancel.mp
    simp [e, h]
  · intro h
    rw [← e, h.eq_from (F.map f.range.incl), Mor.seq_zero]

theorem detectInto_iff (hf : F.Exact) :
    DetectInto F Y ↔ ∀ U : Sb Y, IsZeroA (F U.obj) → IsZeroA U.obj := by
  constructor
  · intro h U hu
    have e : U.incl = 0 := h (hu.eq_from _)
    apply U.incl_monic.cancel.mp
    simp [e]
  · intro h X f e
    have h' := h f.range ((map_eq_zero_iff_range hf f).mp e)
    exact f.factor_incl.symm.trans (by rw [h'.eq_to f.factor, Mor.zero_seq])

end

namespace Arith

variable (R : Arith) {X Y Z : R.C}

theorem rk_exact {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    R.rk Y = R.rk X + R.rk Z := R.rank_exact (R.exact h)

theorem rk_iso (e : IsoA X Y) : R.rk X = R.rk Y := R.rank_iso (R.η.iso e)

protected theorem rk_nonneg (X : R.C) : 0 ≤ R.rk X := R.rank_nonneg _

theorem rk_eq_zero : R.rk X = 0 ↔ IsTorsion X :=
  R.rank_eq_zero.trans ⟨fun h => ⟨h⟩, fun h => h.zero⟩

@[simp] theorem rk_bip (X Y : R.C) : R.rk (bip X Y) = R.rk X + R.rk Y :=
  R.rk_exact (bip.short_inl X Y)

@[simp] theorem rk_unit : R.rk (tUnit R.C) = 1 :=
  (R.rank_iso R.ηT.unit.symm).trans R.rank_unit

@[simp] theorem rk_tensor (X Y : R.C) : R.rk (X ⊗ₒ Y) = R.rk X * R.rk Y :=
  (R.rank_iso (R.ηT.mul X Y).symm).trans (R.rank_tensor ..)

theorem rightExact_right (X : R.C) : (tRight X).RightExact :=
  (R.rightExact_left X).of_iso ⟨tBraid X, fun _ => tBraid_nat ..⟩

theorem exact_left (X : R.C) [IsBundle X] : (tLeft X).Exact :=
  R.exact_left' X IsBundle.detectInto

theorem exact_right (X : R.C) [IsBundle X] : (tRight X).Exact :=
  (R.exact_left X).of_iso ⟨tBraid X, fun _ => tBraid_nat ..⟩

@[simp] theorem deg_tensor (X Y : R.C) [IsBundle X] :
    R.deg (X ⊗ₒ Y) = R.rk X * R.deg Y + R.deg X * R.rk Y :=
  R.deg_tensor' X Y IsBundle.detectInto

@[simp] theorem deg_tensor_right (X Y : R.C) [IsBundle Y] :
    R.deg (X ⊗ₒ Y) = R.rk X * R.deg Y + R.deg X * R.rk Y := by
  rw [R.deg_iso (tBraid X Y), R.deg_tensor, add_comm]
  rw [mul_comm, mul_comm (R.rk Y)]

@[simp] theorem deg_unit : R.deg (tUnit R.C) = 0 := by
  simpa using R.deg_iso (tLUnit (tUnit R.C))

theorem deg_pos [h : IsTorsion X] (hn : ¬ IsZeroA X) : 0 < R.deg X := R.deg_pos' X h.zero hn

theorem deg_eq_zero [IsTorsion X] : R.deg X = 0 ↔ IsZeroA X :=
  ⟨fun h => by_contra fun hn => (R.deg_pos hn).ne' h, R.deg_eq_zero_of⟩

theorem deg_nonneg (X : R.C) [IsTorsion X] : 0 ≤ R.deg X := by
  by_cases h : IsZeroA X
  · exact (R.deg_eq_zero.mpr h).ge
  exact (R.deg_pos h).le

theorem torsion_exact {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    IsTorsion Y ↔ IsTorsion X ∧ IsTorsion Z := by
  simp only [← R.rk_eq_zero]
  rw [R.rk_exact h]
  exact add_eq_zero_iff_of_nonneg (R.rk_nonneg X) (R.rk_nonneg Z)

theorem torsion_bundle_eq_zero [h : IsTorsion X] [IsBundle Y] (f : Mor X Y) : f = 0 :=
  IsBundle.detect (h.zero.eq_from _)

theorem isZero_bundle_torsion [IsBundle X] [IsTorsion X] : IsZeroA X :=
  R.torsion_bundle_eq_zero _

theorem rk_eq_zero_bundle [IsBundle X] : R.rk X = 0 ↔ IsZeroA X :=
  R.rk_eq_zero.trans ⟨fun _ => R.isZero_bundle_torsion, fun h => ⟨R.η.map_isZero h⟩⟩

theorem η_monic_iff [IsBundle X] (f : Mor X Y) : (R.η.map f).Monic ↔ f.Monic := by
  refine ⟨fun h => f.exact_ker.monic_iff.mpr (IsBundle.detect ?_), R.exact.map_monic⟩
  exact (R.exact.map_exact f.exact_ker).monic_iff.mp h

variable {R}

namespace IsTorsion

@[simp] theorem rk_eq (X : R.C) [IsTorsion X] : R.rk X = 0 := R.rk_eq_zero.mpr inferInstance

theorem of_isZero (h : IsZeroA X) : IsTorsion X := ⟨R.η.map_isZero h⟩

instance : IsTorsion (0 : R.C) := of_isZero (IsZeroA.zero R.C)

instance [IsTorsion X] [IsTorsion Y] : IsTorsion (bip X Y) := R.rk_eq_zero.mp (by simp)
instance [IsTorsion X] : IsTorsion (X ⊗ₒ Y) := R.rk_eq_zero.mp (by simp)
instance [IsTorsion Y] : IsTorsion (X ⊗ₒ Y) := R.rk_eq_zero.mp (by simp)

theorem of_monic [IsTorsion Y] {f : Mor X Y} (hf : f.Monic) : IsTorsion X :=
  ((R.torsion_exact ⟨hf, f.exact_range, f.range.proj_epic⟩).mp inferInstance).1

theorem of_epic [IsTorsion X] {f : Mor X Y} (hf : f.Epic) : IsTorsion Y :=
  ((R.torsion_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩).mp inferInstance).2

theorem of_iso [IsTorsion Y] (e : IsoA X Y) : IsTorsion X := of_monic e.hom_monic

instance [IsTorsion X] (S : Sb X) : IsTorsion S.obj := of_monic S.incl_monic
instance [IsTorsion X] (S : Sb X) : IsTorsion S.quot := of_epic S.proj_epic

theorem of_exact [IsTorsion X] [IsTorsion Z] {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) : IsTorsion Y :=
  (R.torsion_exact h).mpr ⟨inferInstance, inferInstance⟩

end IsTorsion

namespace IsBundle

theorem of_monic [IsBundle Y] {f : Mor X Y} (hf : f.Monic) : IsBundle X := by
  constructor
  intro Z g hg
  apply hf.cancel.mp
  rw [Mor.zero_seq]
  exact detect (by simp [hg])

theorem of_iso [IsBundle Y] (e : IsoA X Y) : IsBundle X := of_monic e.hom_monic

theorem of_isZero (h : IsZeroA X) : IsBundle X := of_iso h.isoZero

instance [IsBundle X] (S : Sb X) : IsBundle S.obj := of_monic S.incl_monic

theorem of_exact [IsBundle X] [IsBundle Z] {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) : IsBundle Y := by
  constructor
  intro W p hp
  have e : p ≫ₐ g = 0 := detect (by simp [hp])
  let q := h.exact.lift h.monic p e
  have hq : q ≫ₐ f = p := h.exact.lift_seq ..
  have : q = 0 := by
    apply detect
    apply (R.exact.map_monic h.monic).cancel.mp
    rw [← AF.map_seq, hq, hp, Mor.zero_seq]
  rw [← hq, this, Mor.zero_seq]

end IsBundle

theorem isBundle_iff :
    IsBundle X ↔ ∀ U : Sb X, IsTorsion U.obj → IsZeroA U.obj := by
  constructor
  · intro h U hu
    exact R.isZero_bundle_torsion
  · intro h
    constructor
    exact (detectInto_iff R.exact).mpr fun U hu => h U ⟨hu⟩

end Arith
end OAI.NumberTheory.Langlands.ArithmeticIntersections
