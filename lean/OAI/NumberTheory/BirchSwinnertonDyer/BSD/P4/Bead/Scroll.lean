module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellGlass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gate

/-!
# Scrolls

Light unary plots with minimal supports. Our horizons and widths
(arch start and total pole) are **fixed**. We also use varying
arch durations, exp-linearly bounded.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open P2 Log SharedCat

structure Scroll (C : Context) where
  α : Type
  b : Budget α
  x : α → C.model.axes
  light : b.Light

/-- Nominal total width. -/
def nominal (C : Context) : Width := Finsupp.single infinity C.R.b

theorem totalPole_nominal (C : Context) : totalPole (nominal C) = C.R.ref :=
  Pole.uniform_single ..

namespace Scroll

variable {C : Context} (S : Scroll C)

/-- Unary window. -/
abbrev W : WX C where
  α := S.α
  I := Unit
  b := S.b
  B i := (hub C).B (S.x i)
  allows i := (hub C).allows (S.x i)

abbrev bead (s : Spec) (i : S.α) : Bead C := s.on C (S.x i)

abbrev master (C) : Scroll C where
  α := C.model.axes
  b := (hub C).b
  x := id
  light := hub_light C

/-- Step from master. -/
abbrev stem : (hub C).Step S.W := S.W.beadStep S.light ()

/-- Constant total pole. -/
def pole (P : Width) : S.W.P := Ctrl.const S.b.u (totalPole P)

/-- Width twist. -/
def twist (P : Width) : S.W.T := S.W.dial.axis (S.pole P)

@[simp] theorem pole_apply (P : Width) (i) : S.pole P i = totalPole P := rfl

theorem pole_mono : Monotone S.pole := fun _ _ h _ => Pole.uniform_le.mpr h

theorem twist_mono : Monotone S.twist := S.W.dial.axis.monotone'.comp S.pole_mono

theorem twist_unary (P : Width) : S.twist P = LegTwist.unary () (S.pole P) := rfl

theorem pole_nominal : S.pole (nominal C) = S.W.ref := by rw [pole, totalPole_nominal]

theorem twist_nominal : S.twist (nominal C) = LegTwist.base S.W.ref := by
  rw [twist_unary, S.pole_nominal]
  ext <;> simp

/-- Arch duration. -/
structure Run where
  j : S.α → ℕ
  ctrl : Bound.ExpLin S.b.u (fun i => j i)

/-- Start date for pane. -/
abbrev start (h : ℝ) := Ctrl.const S.b.u (-h)

namespace Run

variable {S} (n : S.Run)

def t : Cut (Ctrl S.b.u ℝ) := ⟨⟨fun i => n.j i, n.ctrl⟩, fun _ => Nat.cast_nonneg _⟩

def H : Cut S.W.P := (atlas (Ctrl S.b.u Pole)).cut false n.t

def z : Cut S.W.T := LegTwist.pinCut () n.H

/-- Stop date for pane. -/
abbrev stop (h : ℝ) := S.start h + n.t.val

theorem cuts : (Gate.arch () n.t).cuts S.W.dial = [n.z] := rfl

@[simp] lemma t_apply (i) : n.t.val i = n.j i := rfl

theorem H_eq : n.H.val = n.t.val • Ctrl.const _ Pole.H := rfl

theorem files {P : Width} {h} (he : P infinity = h) :
    S.W.dial.FilesArch (S.start h) (n.stop h) (S.pole P) n.z where
  aligned i x := by simp [PlaceOver.lab, totalPole, x.property, start, he]
  eq := by
    rw [stop, add_sub_cancel_left, posPart_eq_self.mpr n.t.2, ← n.H_eq]
    rfl

theorem z_mono {n n' : S.Run} (h : n.j ≤ n'.j) :
    n.z ≤ n'.z := by
  change (LegTwist.unary () n.H.val : S.W.T) ≤ LegTwist.unary () n'.H.val
  rw [LegTwist.unary_le_unary, H_eq, H_eq]
  exact fun i => smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (h i)) Pole.H_nonneg

/-- Pane VP. -/
abbrev paneVP (h : ℝ) : S.W.vp :=
  C.R.archVP S.b S.W.B (S.start h) (n.stop h)

theorem paneVP_raw (h : ℝ) (s : Spec) (i) :
    (n.paneVP h).raw i = (S.bead s i).paneObj h (n.j i) := rfl

end Run

/-- Wire VP. -/
abbrev wireVP (P : Width) : S.W.vp :=
  C.R.wireVP S.b S.W.B (S.pole P)

theorem wireVP_raw (P : Width) (s : Spec) (i) :
    (S.wireVP P).raw i = (S.bead s i).wireSec P := rfl

variable {S}

theorem step_twist {S' : Scroll C} (s : S.W.Step S'.W) (P : Width) :
    s.tm (S.twist P) = S'.twist P := by
  have h1 (Q) : s.tm.lin (S.twist Q) = S'.twist Q := by
    rw [twist_unary, twist_unary, WX.Step.tm_unary, pole, WX.Step.ctrl_const]
    rfl
  have h2 : s.tm (S.twist (nominal C)) = S'.twist (nominal C) := by
    rw [twist_nominal, twist_nominal, WX.Step.tm_base]
  rw [← sub_left_inj (a := S'.twist (nominal C))]
  nth_rw 1 [← h2]; rw [TMap.sub_apply, map_sub, h1, h1]

/-- Reindex data. -/
structure Batch (S : Scroll C) where
  β : Type
  c : Budget β
  r : β → S.α
  light : c.Light
  linLe : (S.b.comp r).LinLe c

namespace Batch
variable (f : S.Batch)

abbrev dst : Scroll C where
  α := f.β
  b := f.c
  x := S.x ∘ f.r
  light := f.light

abbrev step : S.W.Step f.dst.W where
  r := f.r
  e := Function.Embedding.refl _
  sub _ := ⟨Set.Subset.rfl, fun _ => rfl⟩
  linLe := f.linLe

abbrev run (n : S.Run) : f.dst.Run where
  j := n.j ∘ f.r
  ctrl := (n.ctrl.comp f.r).mono f.linLe.lin

theorem cut_z (n : S.Run) :
    f.step.tm.cut n.z = (f.run n).z := by
  rw [Run.z, WX.Step.tm_pinCut]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scroll.Batch
