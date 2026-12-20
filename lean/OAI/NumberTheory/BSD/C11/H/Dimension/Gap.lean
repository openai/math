module

public import OAI.NumberTheory.BSD.C11.Tape
public import OAI.NumberTheory.BSD.C11.H.Dimension.RotFrame
public import OAI.NumberTheory.BSD.Prob.Label.StageDefs
public import OAI.NumberTheory.BSD.Cat.Nary
public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
public import OAI.NumberTheory.BSD.C06.Split.Wire

@[expose] public noncomputable section
set_option autoImplicit false
open scoped Quaternion
open MeasureTheory OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C11

section
variable {C : Stage} [C.Full] [C.Tensor]

abbrev tapeObj (X : C.Obj) (ι : Type) [Finite ι] :=
  tensor (fun _ : ι => X)

abbrev TapeLabels (X : C.Obj) :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι],
    Label (tapeObj X ι).Cut (Tape ι)

namespace TapeLabels
variable {X : C.Obj} (x : TapeLabels X)

def add (ι κ : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    Label (tapeObj X ι ⊗ₒ tapeObj X κ).Cut (Tape (ι ⊕ κ)) :=
  (x (ι ⊕ κ)).iso (tensorSum _)

def HasTags (t : Label X.Cut Tag) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (i : ι),
    (x ι).map (fun z => z.2 i) = (Slot.single (fun _ => X) i).label t

structure Consistent : Prop where
  perm (ι κ : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : ι ≃ κ) :
    ((x ι).map Tape.gram).iso (tensorEquiv e (fun _ => X)) =
      (x κ).map (fun z => z.gram.res e)
  left (ι κ : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    (x.add ι κ).map (fun z => z.gram.left) =
      ((x ι).map Tape.gram).left (tapeObj X κ)

def Quality (a : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], Tape.Quality a (x ι).mass

end TapeLabels

abbrev BasisRow (a : ℕ) := Fin (4*a)

/-- Restriction events and coordinate functions for a unary and binary tape label. -/
structure Calibration (a : ℕ) (X : C.Obj)
    (s₁ : Label X.Cut (Tape (BasisRow a)))
    (s₂ : Label (X ⊗ₒ X).Cut (Tape (BasisRow a ⊕ BasisRow a))) where
  U : Set (Tape (BasisRow a))
  V : Set (Tape (BasisRow a ⊕ BasisRow a))
  y : Tape (BasisRow a) → Roster a
  o : Tape (BasisRow a ⊕ BasisRow a) → Photo a
  meas_U : MeasurableSet U
  meas_V : MeasurableSet V
  meas_y : Measurable y
  meas_o : Measurable o
  pos : 0 < len (s₁.ev U)
  square : s₂.cell V = ((s₁.cell U).left X).meet ((s₁.cell U).right X)
  unary : ∀ᵐ w ∂s₁.mass, w ∈ U → ∀ z t,
    ‖Roster.eval z t (y w)‖^2 = w.1 (fun _ => z) (fun i => ↑(t i))
  binary : ∀ᵐ w ∂s₂.mass, w ∈ V → ∀ z z' t t',
    ‖Photo.eval z z' t t' (o w)‖^2 =
      w.1 (Sum.elim (fun _ => z) (fun _ => z')) (fun i => ↑(Sum.elim t t' i))
  fr {Z} (i : Z ⟶ₒ X) (hi : Function.Injective i)
    (hj : Function.Injective (i ⊗ₕ i)) : i.range = s₁.ev U →
    ∃ f : RotFrame a Z, f.R.IsCocycle ∧
      f.Y = (s₁.viaMono i hi).map y ∧
      f.obs = (s₂.viaMono (i ⊗ₕ i) hj).map o

end

class DimensionStep : Prop where
  calibrate {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {X : C.Obj} (hx : X.vol = 1) {a : ℕ} [Nonempty (BasisRow a)]
    (x : TapeLabels X) (hq : x.Quality a) {t : Label X.Cut Tag} (ht : x.HasTags t)
    (hc : x.Consistent) :
    Nonempty (Calibration a (tapeObj X (BasisRow a)) (x _) (x.add _ _))
  pad {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {a : ℕ} {X : C.Obj} (f : RotFrame a X) (hf : f.R.IsCocycle) (S : C.Obj) :
    ∃ g : RotFrame a (X ⊗ₒ S), g.R.IsCocycle ∧
      g.Y = f.Y.left S ∧
      g.obs = (f.obs.left (S ⊗ₒ S)).iso (interchange X X S S)
  map {C D : Stage}
    [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
    [D.Full] [D.Tensor] [D.TensorFlat] [D.TensorVol]
    {a : ℕ} {X : C.Obj} {Z : D.Obj} (f : RotFrame a X) (hf : f.R.IsCocycle)
    {F : AddFun C D} [F.Exact] [F.Monoidal] [F.Vol]
    (hs : F.MapsSplit (Rot a)) (l : F.Link X Z) :
    ∃ g : RotFrame a Z, g.R.IsSplit ∧ g.Y = l.label f.Y ∧ g.obs = (l.tens l).label f.obs

end OAI.NumberTheory.BSD.C11
