module

public import OAI.NumberTheory.Langlands.FinPlace.Relative

/-!
# Relative indices as functions of an explicit field embedding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
variable (w : FinPlace L) (v : FinPlace F) (f : F →+* L)

/-- Ramification index with respect to `f`. -/
def ramIdxOf : ℕ :=
  letI := f.toAlgebra; w.ramIdx F

/-- Inertia degree with respect to `f`. -/
def inertiaDegOf : ℕ :=
  letI := f.toAlgebra; w.inertiaDeg F

/-- All places over `v` are unramified. -/
def UnramOf : Prop := ∀ w : FinPlace L, w.restrict f = v → w.ramIdxOf f = 1

theorem ramIdxOf_pos : 0 < w.ramIdxOf f :=
  letI := f.toAlgebra; ramIdx_pos ..

theorem inertiaDegOf_pos : 0 < w.inertiaDegOf f :=
  letI := f.toAlgebra; inertiaDeg_pos ..

section

variable [Algebra F L]

omit [NumberField F] in
@[simp] theorem ramIdxOf_algebraMap :
    w.ramIdxOf (algebraMap F L) = w.ramIdx F := rfl

omit [NumberField F] in
@[simp] theorem inertiaDegOf_algebraMap :
    w.inertiaDegOf (algebraMap F L) = w.inertiaDeg F := rfl

@[simp] theorem unramOf_algebraMap :
    v.UnramOf (algebraMap F L) ↔ v.Unram L := Iff.rfl

end

variable {w v f}

theorem q_pow_inertiaDegOf (h : w.restrict f = v) :
    v.q ^ w.inertiaDegOf f = w.q :=
  letI := f.toAlgebra; q_pow_inertiaDeg h

theorem resDeg_mul_inertiaDegOf (h : w.restrict f = v) :
    v.resDeg * w.inertiaDegOf f = w.resDeg :=
  letI := f.toAlgebra; resDeg_mul h

theorem absRamIdx_mul_ramIdxOf (h : w.restrict f = v) :
    v.absRamIdx * w.ramIdxOf f = w.absRamIdx :=
  letI := f.toAlgebra; absRamIdx_mul h

end OAI.NumberTheory.Langlands.FinPlace
