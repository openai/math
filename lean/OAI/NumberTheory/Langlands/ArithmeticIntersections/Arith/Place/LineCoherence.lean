module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Coherence of lines and of shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) {a b c d e f : ℝ}

theorem lineMul_braid (h : a + b = c) (k : b + a = c) :
    (tBraid (v.line a) (v.line b)).hom ≫ₐ (v.lineMul k).hom = (v.lineMul h).hom := by
  apply ((v.lineBundle a).tensor (v.lineBundle b)).map_injective (v.lineBundle c)
  rw (transparency := .instances) [Bundle.map_seq _ ((v.lineBundle b).tensor (v.lineBundle a)),
    Bundle.map_tBraid_hom,
    v.map_lineMul_hom, v.map_lineMul_hom]
  exact (tBraid_tLUnit (tUnit R.G)).trans (congrArg IsoA.hom tLUnit_tUnit.symm)

theorem lineMul_zero_add (a : ℝ) :
    (v.lineMul (zero_add a)).hom =
    v.lineUnit.hom ▷ₐ v.line a ≫ₐ (tLUnit (v.line a)).hom := by
  apply ((v.lineBundle 0).tensor (v.lineBundle a)).map_injective (v.lineBundle a)
  rw (transparency := .instances) [Bundle.map_seq _ (R.unit.tensor (v.lineBundle a)),
    Bundle.map_tLUnit_hom, Bundle.map_tensor,
    Bundle.map_aid, v.map_lineUnit_hom, v.map_lineMul_hom]
  exact (by simp : (tLUnit (tUnit R.G)).hom =
    aid _ ⊗ₐ aid _ ≫ₐ (tLUnit (tUnit R.G)).hom)

theorem lineMul_add_zero (a : ℝ) :
    (v.lineMul (add_zero a)).hom =
    v.line a ◁ₐ v.lineUnit.hom ≫ₐ (tRUnit (v.line a)).hom := by
  rw [← v.lineMul_braid (add_zero a) (zero_add a), v.lineMul_zero_add,
    ← raₐ% (tBraid_nat (aid (v.line a)) v.lineUnit.hom), tBraid_tLUnit]

private theorem tLUnit_assoc {C : Ac} [Tensor C] :
    (tLUnit (tUnit C)).hom ▷ₐ tUnit C ≫ₐ (tLUnit _).hom =
    (tAssoc _ _ _).hom ≫ₐ tUnit C ◁ₐ (tLUnit _).hom ≫ₐ (tLUnit _).hom := by
  rw [← Mor.seq_assoc, tTriangle, tLUnit_tUnit]

theorem lineMul_assoc (hab : a + b = d) (hd : d + c = f)
    (hbc : b + c = e) (he : a + e = f) :
    (v.lineMul hab).hom ▷ₐ v.line c ≫ₐ (v.lineMul hd).hom =
    (tAssoc _ _ _).hom ≫ₐ v.line a ◁ₐ (v.lineMul hbc).hom ≫ₐ (v.lineMul he).hom := by
  apply (((v.lineBundle a).tensor (v.lineBundle b)).tensor
    (v.lineBundle c)).map_injective (v.lineBundle f)
  rw (transparency := .instances) [Bundle.map_seq _ ((v.lineBundle d).tensor (v.lineBundle c)),
    Bundle.map_seq _ ((v.lineBundle a).tensor ((v.lineBundle b).tensor (v.lineBundle c))),
    Bundle.map_seq _ ((v.lineBundle a).tensor (v.lineBundle e)), Bundle.map_tAssoc_hom,
    Bundle.map_tensor, Bundle.map_tensor, Bundle.map_aid, Bundle.map_aid,
    v.map_lineMul_hom, v.map_lineMul_hom, v.map_lineMul_hom, v.map_lineMul_hom]
  exact @tLUnit_assoc R.G _

theorem shiftMul_zero_add (a : ℝ) (X : R.C) :
    (v.shiftMul (zero_add a) X).hom = (v.shift a).map (v.shiftUnit X).hom := by
  rw [v.shiftMul_hom, v.lineMul_zero_add, v.shift_map, v.shiftUnit_hom]
  rw (transparency := .instances) [wr_seq, wl_seq, ← raₐ% (tAssoc_nat₂ X v.lineUnit.hom (v.line a)),
    tTriangle]

theorem shiftMul_add_zero (a : ℝ) (X : R.C) :
    v.shiftMul (add_zero a) X = v.shiftUnit (v.shift a X) := by
  apply IsoA.ext
  rw [v.shiftMul_hom, v.lineMul_add_zero, v.shiftUnit_hom]
  rw (transparency := .instances) [wl_seq,
    ← raₐ% (tAssoc_nat₃ X (v.line a) v.lineUnit.hom), tAssoc_tRUnit]
  rfl

theorem shiftUnit_tensor (X Y : R.C) :
    (v.shiftUnit (X ⊗ₒ Y)).hom = (tAssoc X Y _).hom ≫ₐ X ◁ₐ (v.shiftUnit Y).hom := by
  rw [v.shiftUnit_hom, v.shiftUnit_hom]
  rw (transparency := .instances) [wl_seq,
    ← raₐ% (tAssoc_nat₃ X Y v.lineUnit.hom), tAssoc_tRUnit]

theorem shiftMul_tensor (h : a + b = c) (X Y : R.C) :
    (v.shiftMul h (X ⊗ₒ Y)).hom ≫ₐ (tAssoc X Y _).hom =
    (v.shift b).map (tAssoc X Y (v.line a)).hom ≫ₐ
      (tAssoc X _ _).hom ≫ₐ X ◁ₐ (v.shiftMul h Y).hom := by
  rw [v.shiftMul_hom, v.shiftMul_hom, v.shift_map]
  rw (transparency := .instances) [Mor.seq_assoc, tAssoc_nat₃, wl_seq,
    raₐ% (tPentagon X Y (v.line a) (v.line b))]

theorem shiftMul_assoc (hab : a + b = d) (hd : d + c = f)
    (hbc : b + c = e) (he : a + e = f) (X : R.C) :
    (v.shift c).map (v.shiftMul hab X).hom ≫ₐ (v.shiftMul hd X).hom =
    (v.shiftMul hbc (v.shift a X)).hom ≫ₐ (v.shiftMul he X).hom := by
  rw [v.shift_map, v.shiftMul_hom, v.shiftMul_hom, v.shiftMul_hom, v.shiftMul_hom]
  rw (transparency := .instances) [wr_seq, Mor.seq_assoc, Mor.seq_assoc,
    raₐ% (tAssoc_nat₂ X (v.lineMul hab).hom (v.line c)),
    raₐ% (tAssoc_nat₃ X (v.line a) (v.lineMul hbc).hom),
    ← wl_seq, v.lineMul_assoc hab hd hbc he,
    wl_seq, wl_seq, raₐ% (tPentagon X (v.line a) (v.line b) (v.line c))]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
