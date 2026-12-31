module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.AtLShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LLift

/-!
# Read a bounded map on any shifted window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading

open scoped Ac

variable {R : Arith} (v : R.Place) {s t d : ℝ}

/-- Our presentation of [s−d,s]. -/
abbrev port (s d : ℝ) (A : R.Bundle) := v.tail d (A.shift v s).obj

abbrev drop (s d : ℝ) (A : R.Bundle) :
    Mor (v.shift s A.obj) (port v s d A) :=
  v.cutTail d _

theorem interval (hd : 0 ≤ d) (A : R.Bundle) :
    ShortExactA (v.trans (s - d) s A.obj) (drop v s d A) := by
  have h : s + -d = s - d := (sub_eq_add_neg ..).symm
  apply (v.cutTail_short hd (v.shift s A.obj)).of_iso
    (v.shiftMul h _) (.refl _) (.refl _)
  · simpa using v.lower_shift h (neg_nonpos.mpr hd) A.obj
  · simp [drop]

variable [v.Central] {A B : R.Bundle} {f : v.Lhom A B}

variable {v}
def integral (hf : v.HasBound f (t - s)) :
    Mor (v.formal (A.shift v s)) (v.formal (B.shift v t)) :=
  (v.formalTriv s A.obj).hom ≫ₐ hf.costLift ≫ₐ (v.formalTriv t B.obj).inv

/-- Apply an arrow bounded by the offset.
In central trivialisations this is exactly reading, on the width d window,
the integral arrow after clearing by the offset. -/
def read (hf : v.HasBound f (t - s)) (d : ℝ) :
    Mor (port v s d A) (port v t d B) :=
  v.readTail d (integral hf)

theorem conjugate (hf : v.HasBound f (t - s)) :
    v.formalToL (integral hf) =
      (v.atLShift A s).inv ≫ₐ f ≫ₐ (v.atLShift B t).hom := by
  change (bd _).map
          ((v.formalTriv s A.obj).hom ≫ₐ hf.costLift ≫ₐ (v.formalTriv t B.obj).inv) =
    ((bd _).map (v.formalTriv s A.obj).hom ≫ₐ (tauIso s (bd _ (v.formal A))).inv) ≫ₐ
      v.toBF f ≫ₐ (tauIso t _).hom ≫ₐ (bd _).map (v.formalTriv t B.obj).inv
  have et : tauIso (t - s) (bd _ (v.formal B)) =
      (tauIso s _).symm.trans (tauIso t _) := by
    rw [sub_eq_add_neg, add_comm, tauIso_add, tauIso_neg]
  rw [AF.map_seq, AF.map_seq, (hf.costLift_eq _).mp rfl, et,
    IsoA.trans_hom, IsoA.symm_hom]
  rw [Mor.seq_assoc _ (tauIso s _).inv, ← Mor.seq_assoc (tauIso s _).inv (v.toBF f),
    tauIso_inv_nat _ (v.toBF f)]
  simp only [Mor.seq_assoc]

theorem hom_nonneg (A : R.Bundle) (hs : 0 ≤ s) :
    (v.atLShift A s).hom =
      v.ambToL (A := A) (B := A.shift v s) (v.raise s A.obj) :=
  v.atLShift_hom A hs

theorem inv_nonpos (A : R.Bundle) (hs₀ : s ≤ 0) :
    (v.atLShift A s).inv =
      v.ambToL (A := A.shift v s) (B := A) (v.lower s A.obj) := by
  obtain ⟨s,hs,rfl⟩ : ∃ u, 0 ≤ u ∧ s = -u := ⟨_, neg_nonneg.mpr hs₀, (neg_neg s).symm⟩
  change (bd _).map (v.formalTriv (-s) A.obj).hom ≫ₐ
      (tauIso (-s) (bd _ (v.formal A))).inv =
    (bd _).map (v.formalMap (v.lower (-s) A.obj))
  rw [v.formalTriv_lower hs, AF.map_seq, tauIso_neg, IsoA.symm_inv, tauIso_hom hs,
    BF.bd_tau]

theorem formalToL_injective :
    Function.Injective (v.formalToL (A := A) (B := B)) :=
  bd_faithful

theorem formula (hf : v.HasBound f (t - s)) (d : ℝ) :
    read hf d =
      (v.tailTriv s d A.obj).hom ≫ₐ v.readTail d hf.costLift ≫ₐ
      (v.tailTriv t d B.obj).inv := by
  unfold read integral
  rw [v.readTail_seq, v.readTail_seq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading
