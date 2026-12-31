module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Calc
public import OAI.NumberTheory.Langlands.Wires.Running.RunPP

/-!
Change of parameters in a form.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

variable {B : Cloud} {D : DiskChart}
variable [B.Central] {P : Pod B D} {H : Cloud} [H.Central]
variable {F : AF B.N H.N}

/-- Syntactic change only; compatibility with readings expressed separately. -/
structure Stencil (P : Pod B D) (L : AF B.N B.N) where
  ink {X Y} : Ink P X Y → Ink P (L X) (L Y)

variable {L : AF B.N B.N}
namespace Stencil
variable (s : Stencil P L)

def form {X d} (f : Form P X d) : Form P (L X) d :=
  ⟨f.w, f.pos, f.width, L f.U, L f.V, s.ink f.M, s.ink f.R⟩

section Strict
variable (z y : D.Pt) {m : B.W.MatMap B.W L} (k : m.Extension)
variable (hk : ∀ {X Y} (f : Ink P X Y), (s.ink f).atPt y = m.app (f.atPt z))
variable {X : B.N} {d : ℝ} (f : Form P X d)
include hk

lemma val :
    (s.form f).val (pt P y) = k.sub (f.val (pt P z)) := by
  rw [Form.val, Form.val, k.sub_push, Form.joint, Form.joint, k.sub_ker, Form.out, Form.out,
    k.arr_seq, k.arr_down]
  simp only [Form.eqn, Reading.co, pt, form, hk, k.arr_coeff]
  rfl


lemma gross {r : ℝ} (h : m.Scales r) :
    (s.form f).gross (pt P y) = f.gross (pt P z) * r := by
  simp only [Form.gross, Form.eqn, Reading.co, pt, form, hk]
  exact h _ _

include k in
lemma bill [ExtensionKit.{0,0}] {r : ℝ} (h : m.Scales r) :
    (s.form f).bill (pt P y) = f.bill (pt P z) * r := by
  rw [Form.bill, Form.bill, add_mul, s.gross z y hk f h,
    s.val z y k hk, k.sb_sub h]
end Strict

def right (P : Pod B D) (Z : B.N) : Stencil P (tRight Z) :=
  ⟨fun f => ⟨_, f.poly.wr Z⟩⟩

def move (P : Pod B D) (m : B.S.Move) : Stencil P (.id _) :=
  ⟨fun f => ⟨_, f.poly.move m⟩⟩

end Stencil
namespace Form
variable [ExtensionKit.{0,0}]
variable {X : B.N} {d : ℝ} (f : Form P X d)

section
variable (Z : B.N) (z : D.Pt)

def cyl : Form P (X ⊗ₒ Z) d := (Stencil.right P Z).form f

lemma val_cyl : (f.cyl Z).val (pt P z) = B.R.cyl Z (f.val (pt P z)) :=
  (Stencil.right P Z).val z z (B.R.whiskEx Z) (fun _ => rfl) f

omit [ExtensionKit] in
lemma gross_cyl : (f.cyl Z).gross (pt P z) = f.gross (pt P z) * B.W.rank Z :=
  (Stencil.right P Z).gross z z (fun _ => rfl) f (B.R.whisk_scales Z)

lemma bill_cyl : (f.cyl Z).bill (pt P z) = f.bill (pt P z) * B.W.rank Z :=
  (Stencil.right P Z).bill z z (B.R.whiskEx Z) (fun _ => rfl) f (B.R.whisk_scales Z)

end

section
variable (m : B.S.Move) (z : D.Pt)

def move : Form P X d := (Stencil.move P m).form f

lemma val_move : (f.move m).val (pt P z) = B.R.moveSb m (f.val (pt P z)) :=
  (Stencil.move P m).val z z (B.R.moveEx m) (fun _ => rfl) f

omit [ExtensionKit] in
lemma gross_move : (f.move m).gross (pt P z) = f.gross (pt P z) :=
  ((Stencil.move P m).gross z z (fun _ => rfl) f (B.R.move_scales m)).trans (mul_one _)

lemma bill_move : (f.move m).bill (pt P z) = f.bill (pt P z) :=
  ((Stencil.move P m).bill z z (B.R.moveEx m) (fun _ => rfl) f (B.R.move_scales m)).trans (mul_one _)

end

end Form
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
