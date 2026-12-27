module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module

/-! Positive real scaling for the ordinary pole and seam geometry. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

instance : SMulMass ℝ Pole where
  mass_smul _ _ := Pole.width_smul ..

theorem Pole.apart_smul_both (a b : ℝ) {p q : Pole} (h : apart p q) :
    apart (a • p) (b • q) := by
  intro x
  rcases h x with h | h <;> simp [h]

theorem Seam.apart_smul_both (a b : ℝ) {p q : Seam} (h : apart p q) :
    apart (a • p) (b • q) := by
  intro x
  rcases h x with h | h <;> simp [h]

namespace GeoMap

variable {a : ℝ}

def smulOrd (P : Type*) [AddCommGroup P] [Module ℝ P] [PartialOrder P]
    [IsOrderedModule ℝ P] (ha : 0 ≤ a) : P →+o P where
  toFun x := a • x
  map_zero' := smul_zero _
  map_add' := smul_add _
  monotone' _ _ h := smul_le_smul_of_nonneg_left h ha

def stdScale (ha : 0 ≤ a) : GeoMap Pole Seam Pole Seam where
  pole := smulOrd _ ha
  seam := smulOrd _ ha
  scale := smulOrd _ ha
  mass_pole := mass_smul _
  mass_seam := mass_smul _
  rev_seam _ := (rev_smul ..).symm
  null_seam _ := smul_mem_nulls a
  apart_seam _ _ := Seam.apart_smul_both a a

theorem stdScale_apart (ha : 0 ≤ a) : (stdScale ha).PreservesApart :=
  fun _ _ => Pole.apart_smul_both a a

end GeoMap

variable {a : ℝ} {I : Type*} {U : Set I}

theorem SeamTuple.Fits.smul_real {s : SeamTuple I Seam} {b} (h : s.Fits U b) (ha : 0 ≤ a) :
    (a • s).Fits U (a • b) := h.map (GeoMap.stdScale ha)

theorem Twist.BigOn.smul_real [Finite I] {D : Twist I Pole Seam} {m} (h : D.BigOn U m)
    (ha : 0 ≤ a) : (a • D).BigOn U (a • m) := h.map (GeoMap.stdScale ha)

theorem Twist.WideWith.smul_real [Finite I] {D : Twist I Pole Seam} {m} (h : D.WideWith m)
    (ha : 0 ≤ a) : (a • D).WideWith (a • m) := h.map (GeoMap.stdScale ha)

theorem Twist.Wide.smul_real [Finite I] {D : Twist I Pole Seam} (h : D.Wide)
    (ha : 0 ≤ a) : (a • D).Wide := h.map (GeoMap.stdScale ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
