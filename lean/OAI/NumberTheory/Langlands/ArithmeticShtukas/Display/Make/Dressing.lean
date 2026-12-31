module

import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Stencil
public import OAI.NumberTheory.Langlands.Wires.Extension
import OAI.NumberTheory.Langlands.Wires.RunningPeriod

/-!
Changing parameters in a form, with evaluation intertwiners. Left padding extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Wires.MatMap.Extension
variable {B : Cloud} {D : DiskChart} [B.Central] {P : Pod B D}
variable {H : Cloud} [H.Central] {X : B.N} {d : ℝ}

namespace Stencil
variable {L : AF B.N B.N} (s : Stencil P L)
variable {F F' : AF B.N H.N} (r : Reading P H F) (r' : Reading P H F')
variable {G : AF H.N H.N} {m : H.W.MatMap H.W G} (k : m.Extension)
variable (b : ∀ X, IsoA (G (F X)) (F' (L X)))

variable (h : ∀ {X Y} (t : Ink P X Y),
  m.app (r.mat t) ≫ₐ H.W.wire.map (b Y).hom =
  H.W.wire.map (b X).hom ≫ₐ r'.mat (s.ink t))
include h

lemma dressed (f : Form P X d) :
    (s.form f).val r' =
      ((H.W.eval d).map (b X).hom).push (k.sub (f.val r)) := by
  have square (e) {X Y} (t : Ink P X Y) :
      k.arr (r.co e t) ≫ₐ (H.W.eval e).map (b Y).hom =
      (H.W.eval e).map (b X).hom ≫ₐ r'.co e (s.ink t) := by
    rw [Reading.co, arr_coeff]
    have u := congrArg (fun g => H.W.coeff g e) (h t)
    rw [coeff_seq, coeff_seq] at u
    exact u
  have joint : (s.form f).joint r' =
      ((H.W.eval f.w).map (b f.U).hom).push (k.sub (f.joint r)) := by
    have hm : ((H.W.eval f.w).map (b f.V).hom).Monic :=
      ((H.W.eval f.w).iso (b f.V)).hom_monic
    have he : ((H.W.eval f.w).map (b f.U).hom).Epic :=
      ((H.W.eval f.w).iso (b f.U)).hom_epic
    rw [Form.joint, Form.joint, sub_ker, Form.eqn, Form.eqn,
      ← hm.ker_seq, square, Mor.ker_seq, he.push_pull]
    rfl
  have edge : (H.W.eval f.w).map (b f.U).hom ≫ₐ (s.form f).out r' =
      k.arr (f.out r) ≫ₐ (H.W.eval d).map (b X).hom := by
    have dn := H.W.coeff_down (H.W.wire.map (b X).hom) f.width
    rw [Form.out, Form.out, arr_seq, arr_down, Mor.seq_assoc]
    erw [← dn, ← Mor.seq_assoc (k.arr _), square, Mor.seq_assoc]
    rfl
  rw [Form.val, Form.val, sub_push, joint, ← Mor.seq_push (k.arr _)]
  erw [← Mor.seq_push, edge]

end Stencil

namespace Dress
variable (H)
def leftMM (Z : H.N) : H.W.MatMap H.W (tLeft Z) where
  app f := H.R.active.wl Z f
  app_wire f := H.R.active.wl_passive Z f
  app_seq f g := H.R.active.wl_seq Z f g
  app_add f g := H.R.active.wl_add Z f g

omit [H.Central] in
lemma scales (Z : H.N) : (leftMM H Z).Scales (H.W.rank Z) :=
  fun d _ _ f => (H.R.crk_wl d Z f).trans (mul_comm ..)

def left [ExtensionKit.{0,0}] (Z : H.N) : (leftMM H Z).Extension :=
  (leftMM H Z).extend (scales H Z)

lemma scalar_wl (Z : H.N) (t : ℝ) (X : H.N) :
    H.R.active.wl Z (H.W.scalar t X) = H.W.scalar t (Z ⊗ₒ X) := by
  rw [Active.wl, scalar_wr, scalar_seq, ← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv,
    AF.map_aid, Mor.aid_seq]

end Dress
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
