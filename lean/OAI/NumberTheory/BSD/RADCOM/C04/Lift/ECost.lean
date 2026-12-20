module

public import OAI.NumberTheory.BSD.RADCOM.C04.First.Arrow
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw

/-!
# Indicator cost in ENNReal
-/

@[expose] public section
noncomputable section
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift

/-- Positive part, retaining infinity. -/
def toENN : WithTop ℝ → ℝ≥0∞ := WithTop.map Real.toNNReal

theorem toENN_top : toENN ⊤ = ⊤ := rfl
theorem toENN_coe (x : ℝ) : toENN x = ENNReal.ofReal x := rfl

theorem toENN_eq_top {x : WithTop ℝ} : toENN x = ⊤ ↔ x = ⊤ :=
  WithTop.map_eq_top_iff

theorem toENN_zero : toENN 0 = 0 := ENNReal.ofReal_zero

theorem toENN_le_toENN {x y : WithTop ℝ} (hy : 0 ≤ y) : toENN x ≤ toENN y ↔ x ≤ y := by
  cases y
  · simp [toENN_top]
  cases x
  · simp [toENN_top, toENN_coe]
  rw [toENN_coe, toENN_coe, ENNReal.ofReal_le_ofReal_iff (WithTop.coe_le_coe.mp hy),
    WithTop.coe_le_coe]

theorem coe_toReal_toENN {x : WithTop ℝ} (hx : 0 ≤ x) (hne : toENN x ≠ ⊤) :
    ↑(toENN x).toReal = x := by
  cases x
  · exact (hne rfl).elim
  rw [toENN_coe, ENNReal.toReal_ofReal (WithTop.coe_le_coe.mp hx)]

theorem toENN_add {x y : WithTop ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    toENN (x + y) = toENN x + toENN y := by
  cases x
  · simp [toENN_top]
  cases y
  · simp [toENN_top]
  exact ENNReal.ofReal_add (WithTop.coe_le_coe.mp hx) (WithTop.coe_le_coe.mp hy)

theorem lowerSemicontinuous_toENN {X : Type*} [TopologicalSpace X] {f : X → WithTop ℝ}
    (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x => toENN (f x)) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr (fun a => ?_)
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  have e : a = toENN a.toReal := (ENNReal.ofReal_toReal ha).symm
  rw [e]
  have h : (0 : WithTop ℝ) ≤ a.toReal := WithTop.coe_le_coe.mpr ENNReal.toReal_nonneg
  simpa only [Set.preimage, Set.mem_Iic, toENN_le_toENN h] using
    hf.isClosed_preimage (↑a.toReal)

end OAI.NumberTheory.BSD.RADCOM.C04.Lift

namespace OAI.NumberTheory.HeckeWeil.AR.Arith
open OAI.NumberTheory.BSD.RADCOM.C04.Lift
universe u v
variable {P : Type v} {ν : P → ℝ} (A : Arith.{u} ν)

theorem eht_eq (x : A.L) : A.eht x = toENN (A.ht x) := rfl

theorem eht_ne_top (x : A.L) : A.eht x ≠ ⊤ ↔ A.ht x ≠ ⊤ :=
  not_congr toENN_eq_top

theorem eht_le_ofReal (x : A.L) {r : ℝ} (hr : 0 ≤ r) :
    A.eht x ≤ ENNReal.ofReal r ↔ A.ht x ≤ ↑r :=
  toENN_le_toENN (WithTop.coe_le_coe.mpr hr)

theorem ofReal_le_eht (x : A.L) (r : ℝ) :
    ENNReal.ofReal r ≤ A.eht x ↔ ↑r ≤ A.ht x :=
  toENN_le_toENN (x := ↑r) (A.ht_nonneg x)

theorem coe_toReal_eht {x : A.L} (hx : A.eht x ≠ ⊤) :
    ↑(A.eht x).toReal = A.ht x :=
  coe_toReal_toENN (A.ht_nonneg x) hx

theorem lowerSemicontinuous_eht [CutAPI.{u}] :
    LowerSemicontinuous A.eht :=
  lowerSemicontinuous_toENN (A.arith.lsc.comp continuous_ind)

variable [AngleAPI.{u,v}]

theorem eht_bot : A.eht ⊥ = 0 := by rw [eht_eq, A.ht_bot, toENN_zero]

theorem eht_top : A.eht ⊤ = 0 := by rw [eht_eq, A.ht_top, toENN_zero]

theorem eht_submod (x y : A.L) :
    A.eht (x ⊓ y) + A.eht (x ⊔ y) ≤ A.eht x + A.eht y := by
  simp_rw [eht_eq, ← toENN_add (A.ht_nonneg _) (A.ht_nonneg _)]
  exact (toENN_le_toENN (add_nonneg (A.ht_nonneg _) (A.ht_nonneg _))).mpr (A.ht_submod x y)

end OAI.NumberTheory.HeckeWeil.AR.Arith
