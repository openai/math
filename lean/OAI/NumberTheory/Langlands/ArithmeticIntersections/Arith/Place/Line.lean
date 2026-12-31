module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Lines at a place

Lines form a monoidal functor, by testing generically. For line multiplication
use `v.lineMul (h : a + b = c)`; keeping the result index free avoids transports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Place

variable (v : Place R)

@[simp] theorem form_lineBundle (a : ℝ) : (v.lineBundle a).form = v.path a :=
  Form.form_rep _

theorem integral_step {a b : ℝ} (h : a ≤ b) :
    (v.lineBundle a).Integral (v.lineBundle b) (aid _) :=
  ((v.path a).le_iff (v.path b)).mp (v.path_mono h)

theorem map_step {a b : ℝ} (h : a ≤ b) :
    (v.lineBundle a).map (v.lineBundle b) (v.step a b) = aid _ := by
  rw [step, ite_eq_left h, dite_eq_left (v.integral_step h)]
  exact (v.integral_step h).choose_spec

@[simp] theorem step_self (a : ℝ) : v.step a a = aid _ :=
  (v.lineBundle a).map_injective _ ((v.map_step le_rfl).trans (Bundle.map_aid _).symm)

theorem step_seq_step {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    v.step a b ≫ₐ v.step b c = v.step a c := by
  apply (v.lineBundle a).map_injective (v.lineBundle c)
  rw [Bundle.map_seq _ (v.lineBundle b), v.map_step h, v.map_step k,
    v.map_step (h.trans k), Mor.aid_seq]
  rfl

theorem integral_lineUnit :
    (v.lineBundle 0).Integral R.unit (IsoA.refl _).hom ∧
    R.unit.Integral (v.lineBundle 0) (IsoA.refl _).inv := by
  have h : (v.lineBundle 0).form = R.unit.form := (v.form_lineBundle 0).trans v.path_zero
  rw [← Bundle.integral_form, ← Bundle.integral_form R.unit]
  exact ⟨(Form.le_iff _ _).mp h.le, (Form.le_iff _ _).mp h.ge⟩

/-- Line zero is the unit. -/
def lineUnit : IsoA (v.line 0) (tUnit R.C) :=
  v.integral_lineUnit.1.liftIso v.integral_lineUnit.2

@[simp] theorem map_lineUnit_hom :
    (v.lineBundle 0).map R.unit v.lineUnit.hom = aid _ :=
  Bundle.Integral.map_liftIso_hom v.integral_lineUnit.1 v.integral_lineUnit.2

@[simp] theorem map_lineUnit_inv :
    R.unit.map (v.lineBundle 0) v.lineUnit.inv = aid _ :=
  Bundle.Integral.map_liftIso_inv v.integral_lineUnit.1 v.integral_lineUnit.2

theorem integral_lineMul {a b c : ℝ} (h : a + b = c) :
    ((v.lineBundle a).tensor (v.lineBundle b)).Integral (v.lineBundle c) (tLUnit _).hom ∧
    (v.lineBundle c).Integral ((v.lineBundle a).tensor (v.lineBundle b)) (tLUnit _).inv := by
  subst c
  rw [← Bundle.integral_form, ← Bundle.integral_form (v.lineBundle _)]
  refine (Form.reframe_eq_iff _ _ (tLUnit (tUnit R.G))).mp ?_
  exact Eq.trans (v.path_add a b).symm (v.form_lineBundle _).symm

/-- Multiply lines. -/
def lineMul {a b c : ℝ} (h : a + b = c) :
    IsoA (v.line a ⊗ₒ v.line b) (v.line c) :=
  (v.integral_lineMul h).1.liftIso (v.integral_lineMul h).2

@[simp] theorem map_lineMul_hom {a b c : ℝ} (h : a + b = c) :
    ((v.lineBundle a).tensor (v.lineBundle b)).map (v.lineBundle c)
      (v.lineMul h).hom = (tLUnit _).hom :=
  Bundle.Integral.map_liftIso_hom (v.integral_lineMul h).1 (v.integral_lineMul h).2

@[simp] theorem map_lineMul_inv {a b c : ℝ} (h : a + b = c) :
    (v.lineBundle c).map ((v.lineBundle a).tensor (v.lineBundle b))
      (v.lineMul h).inv = (tLUnit _).inv :=
  Bundle.Integral.map_liftIso_inv (v.integral_lineMul h).1 (v.integral_lineMul h).2

theorem step_tensor_step {a b c a' b' c' : ℝ} (h : a + b = c) (h' : a' + b' = c')
    (ha : a ≤ a') (hb : b ≤ b') :
    v.step a a' ⊗ₐ v.step b b' ≫ₐ (v.lineMul h').hom =
    (v.lineMul h).hom ≫ₐ v.step c c' := by
  apply ((v.lineBundle _).tensor (v.lineBundle _)).map_injective (v.lineBundle _)
  rw [Bundle.map_seq _ ((v.lineBundle _).tensor (v.lineBundle _)),
    Bundle.map_seq _ (v.lineBundle _),
    Bundle.map_tensor, v.map_step ha, v.map_step hb,
    v.map_step (show c ≤ c' by subst c; subst c'; exact add_le_add ha hb),
    v.map_lineMul_hom, v.map_lineMul_hom, tMap_aid]
  exact (Mor.aid_seq (tLUnit (tUnit R.G)).hom).trans (Mor.seq_aid _).symm

/-- Shift by zero is the identity. -/
def shiftUnit (X : R.C) : IsoA (v.shift 0 X) X :=
  ((IsoA.refl X).tensor v.lineUnit).trans (tRUnit X)

/-- Two shifts compose to shifting by the sum. -/
def shiftMul {a b c : ℝ} (h : a + b = c) (X : R.C) :
    IsoA (v.shift b (v.shift a X)) (v.shift c X) :=
  (tAssoc X _ _).trans ((IsoA.refl X).tensor (v.lineMul h))

theorem shiftUnit_hom (X : R.C) :
    (v.shiftUnit X).hom = X ◁ₐ v.lineUnit.hom ≫ₐ (tRUnit X).hom := rfl

theorem shiftUnit_inv (X : R.C) :
    (v.shiftUnit X).inv = (tRUnit X).inv ≫ₐ X ◁ₐ v.lineUnit.inv := rfl

theorem shiftMul_hom {a b c : ℝ} (h : a + b = c) (X : R.C) :
    (v.shiftMul h X).hom =
      (tAssoc X _ _).hom ≫ₐ X ◁ₐ (v.lineMul h).hom := rfl

theorem shiftMul_inv {a b c : ℝ} (h : a + b = c) (X : R.C) :
    (v.shiftMul h X).inv =
      X ◁ₐ (v.lineMul h).inv ≫ₐ (tAssoc X _ _).inv := rfl

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
