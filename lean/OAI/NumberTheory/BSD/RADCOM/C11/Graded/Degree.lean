module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Fil
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Grading a degree along a filtration (definitions)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} {γ : Type} [Finite γ] {A : Type*}

structure Filters (d : Deg C.Cut A) (f : C.Fil γ) : Prop where
  valid : f.Valid
  lo (i) : d.Reg (f.lo i)
  hi (i) : d.Reg (f.hi i)

variable [C.Length] [AddCommGroup A] [Module ℝ A]

/-- Grade a degree along a filtration, with grade-dependent shifts.

A regular cut must split over grades; each grade must be regular in the
corresponding interval. The new degree is the sum of relative degrees, plus the
sum of shifts weighted by graded lengths.

Use with `d.Filters f`. -/
def gradeFil (d : Deg C.Cut A) (f : C.Fil γ) (s : γ → A) : Deg C.Cut A where
  Reg X := f.stack.box (fun i => (f.stack.pr i).map X) = X ∧ ∀ i, d.Reg (f.pull i X)
  deg X := let := Fintype.ofFinite γ
           ∑ i, (d.deg (f.pull i X) - d.deg (f.lo i)
            + (len (f.pull i X) - len (f.lo i)) • s i)

variable (d : Deg C.Cut A) (f : C.Fil γ) (s : γ → A)

theorem gradeFil_deg [Fintype γ] (X : C.Cut) :
    (d.gradeFil f s).deg X = ∑ i, (d.deg (f.pull i X) - d.deg (f.lo i)
      + (len (f.pull i X) - len (f.lo i)) • s i) := by
  simp only [gradeFil]
  rw [Subsingleton.elim (Fintype.ofFinite γ) inferInstance]

variable {B : Type*} [AddCommGroup B] [Module ℝ B]

omit [C.Length] [AddCommGroup A] [Module ℝ A] in
private theorem deg_ext {d e : Deg C.Cut A} (hr : d.Reg = e.Reg) (hd : d.deg = e.deg) :
    d = e := by
  cases d; cases e
  cases hr; cases hd; rfl

theorem map_gradeFil (l : A →ₗ[ℝ] B) :
    (d.gradeFil f s).map l = (d.map l).gradeFil f (fun i => l (s i)) := by
  let := Fintype.ofFinite γ
  apply deg_ext
  · rfl
  funext X
  change l ((d.gradeFil f s).deg X) = _
  rw [gradeFil_deg, map_sum, gradeFil_deg]
  simp only [map_add, map_sub, map_smul, map]

theorem Same.gradeFil {d e : Deg C.Cut A} (h : d.Same e) (f : C.Fil γ) (s : γ → A)
    (hf : d.Filters f) : (d.gradeFil f s).Same (e.gradeFil f s) where
  iff X := and_congr_right' (forall_congr' fun i => h.iff (f.pull i X))
  eq {_} hx := by
    let := Fintype.ofFinite γ
    rw [gradeFil_deg, gradeFil_deg]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.eq (hx.2 i), h.eq (hf.lo i)]

end OAI.NumberTheory.BSD.RADCOM.Deg
