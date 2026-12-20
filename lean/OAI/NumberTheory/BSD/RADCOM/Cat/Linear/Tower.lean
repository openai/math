module
public import Mathlib.Algebra.Algebra.Rat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs

/-!
# Restriction and scalar towers

When keeping action data over a smaller field (e.g. algebraic numbers) fixed
and introducing an action of a larger field (e.g. complex), compatibility is
recorded by a `Tower` proposition. One can also construct the smaller action from
the larger by restriction; this is not an instance globally to avoid diamonds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

section Tower
variable (C D : Sheet) (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Compatibility of two fields of scalars acting on the sheet. -/
class Tower [C.Linear K] [C.Linear L] : Prop where
  sca (X : C.Ob) (a : K) : X.sca (algebraMap K L a) = X.sca a

variable [C.Linear L]

/-- Restriction of scalars. -/
@[instance_reducible]
def restrictLinear : C.Linear K where
  scalar x := Linear.scalar (algebraMap K L x)
  add X x y := by rw [map_add]; exact Linear.add X _ _
  mul X x y := by rw [map_mul]; exact Linear.mul X _ _
  one X := by rw [map_one]; exact Linear.one (K := L) X

lemma tower_restrictLinear :
    letI := C.restrictLinear K L
    C.Tower K L := by
  let := C.restrictLinear K L
  exact ⟨fun _ _ => rfl⟩

variable [C.Linear K] [C.Tower K L]

theorem Tower.compatible [C.Tensor] [C.Compatible L] : C.Compatible K where
  tensor X Y a := by
    simpa only [Tower.sca] using Compatible.tensor X Y (algebraMap K L a)

variable {C D}

theorem Tower.smul (a : K) (f : C.Arr) : algebraMap K L a • f = a • f := by
  exact congrArg (fun u => u ⊚ f) (Tower.sca (L := L) f.tgt a)

variable [D.Linear K] [D.Linear L] [D.Tower K L]

theorem Tower.mapLinear (F : C.Map D) [F.Linear L] : F.Linear K where
  sca X h a := by
    simpa only [Tower.sca] using Map.Linear.sca (F := F) X h (algebraMap K L a)

end Tower

section rational
variable {C : Sheet}

open Classical in
/-- Rational multiple, defined regardless of whether linear structure is provided.
Use when designing first-order formulas before assuming linearity. -/
def Arr.qsmul (q : ℚ) (f : C.Arr) : C.Arr :=
  if h : Nonempty (C.Linear ℚ) then
    let := Classical.choice h
    q • f
  else f

lemma Arr.qsmul_on (q : ℚ) (f : C.Arr) : f.qsmul q :ₒ f.src ⟶ f.tgt := by
  unfold Arr.qsmul
  split
  next h =>
    let := Classical.choice h
    change (q • f) :ₒ _ ⟶ _
    exact ⟨rfl, ((Linear.scalar q).on _).tgt⟩
  next => exact ⟨rfl, rfl⟩

@[simp] lemma Arr.src_qsmul (q : ℚ) (f : C.Arr) : (f.qsmul q).src = f.src :=
  (f.qsmul_on q).src

@[simp] lemma Arr.tgt_qsmul (q : ℚ) (f : C.Arr) : (f.qsmul q).tgt = f.tgt :=
  (f.qsmul_on q).tgt

end rational

end OAI.NumberTheory.BSD.RADCOM.Sheet
