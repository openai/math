module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Raw
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Canon

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace SlotV

/-- Normalized vertex rank. -/
def scale : SlotV → ℝ
  | .tape w => max w 0
  | .slot B _ => B.mass

@[simp] theorem scale_tape (w : ℝ) : scale (.tape w) = max w 0 := rfl
@[simp] theorem scale_slot (B : Box) (w : ℝ) : scale (.slot B w) = B.mass := rfl

theorem scale_nonneg : ∀ i, 0 ≤ scale i
  | .tape _ => le_max_right ..
  | .slot B _ => B.mass_nonneg

end SlotV

namespace Sheet.Table

variable {C : Sheet}

section Joint
variable (F : C.RF) {ι : Type*} [Finite ι]

abbrev slots (B : ι → Box) (w : ℝ) : C.Stack ι :=
  stack (fun i ↦ F.S (B i) w)

@[simp] theorem slots_part (B : ι → Box) (w : ℝ) (i : ι) :
    (F.slots B w).part i = F.S (B i) w := rfl

def joint (B : ι → Box) (w : ℝ) : C.Arr :=
  (F.slots B w).lift (F.T w) (fun i ↦ F.eval (B i) w)

def jointRes (B : Box) (A : ι → Box) (w : ℝ) : C.Arr :=
  (F.slots A w).lift (F.S B w) (fun i ↦ F.res B (A i) w)

theorem joint_on (B : ι → Box) (w : ℝ) :
    F.joint B w :ₒ F.T w ⟶ (F.slots B w).total :=
  ⟨rfl,rfl⟩

theorem jointRes_on (B : Box) (A : ι → Box) (w : ℝ) :
    F.jointRes B A w :ₒ F.S B w ⟶ (F.slots A w).total :=
  ⟨rfl,rfl⟩

end Joint

variable {W : Coh}

def mult (X : W.C.Radial) : ℝ := W.r (X.obj 1)

/-- Multiplier. -/
def ρ (F : W.C.RF) : ℝ := F.tape.mult

@[simp] theorem tape_mult (F : W.C.RF) : F.tape.mult = F.ρ := rfl

/-- Tape conditions. -/
structure IsTape (X : W.C.Radial) (P : GoodSet) : Prop extends X.RadialLaws P where
  neutral (w : ℝ) : W.Neutral (X.obj w)
  rank (w : ℝ) : W.r (X.obj w) = X.mult * max w 0
  two {p q : Nat.Primes} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((X.rad p u (u+v)).copair (X.rad q v (u+v))).Iso

theorem IsTape.bundle {X : W.C.Radial} {P} (h : X.IsTape P) (w : ℝ) :
    W.Bundle (X.obj w) :=
  (h.neutral w).bundle

variable (F : W.C.RF)

def Bound (K : ℝ) : Prop :=
  ∀ (B : Box) (w : ℝ), W.d (F.S B w) ≤ F.ρ * B.vol * (w + K * B.allowance)

/-- Generic evaluation kernel. -/
def evalKer (B : Box) (w : ℝ) : W.G.Cut :=
  (W.η.arr (F.eval B w)).ker

/-- At widths where evaluation is generically epic, the loss from
the tape quotient by the kernel to the slot. -/
def defect (B : Box) (w : ℝ) : ℝ :=
  W.d (F.S B w) + W.deg (F.T w) (F.evalKer B w)

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
