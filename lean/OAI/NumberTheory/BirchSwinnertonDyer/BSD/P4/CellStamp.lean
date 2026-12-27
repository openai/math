module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Match

/-!
# Transport of elementary twists and cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log

namespace LegTwist

variable {α : Type} {b : Budget α} {I P S : Type*}
  [AddCommGroup P] [PartialOrder P] [Controls P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Controls S] [ControlsFlip S]
variable (i : α)

@[simp] theorem eval_rectangle (p : I → Ctrl b.u P) :
    (rectangle p : Family b I P S).eval i = rectangle (fun a => p a i) := by
  simp [rectangle_eq_plain]

@[simp] theorem eval_unary (a : I) (p : Ctrl b.u P) :
    (unary a p : Family b I P S).eval i = unary a (p i) := by
  simp [unary_eq_plain]

@[simp] theorem eval_pair (a a' : I) (p : Ctrl b.u S) :
    (pair a a' p : Family b I P S).eval i = pair a a' (p i) := by
  simp [pair_eq_plain]

end LegTwist

namespace WX

variable {C : Context} (W : WX C)

section
variable (i : W.α) (a b : W.I)
open LegTwist

theorem stamp_eq_iff (d : W.T) (D : TT ℝ) :
    W.stamp i d = D ↔ d.eval i = D.restrict (W.k i) ∧ D.live C.R.ref ⊆ W.range i :=
  LegTwist.inflate_eq_iff ..

theorem stamp_lin_eq_iff (d : W.T) (D : TT ℝ) :
    (W.stamp i).lin d = D ↔ d.eval i = D.restrict (W.k i) ∧ D.live 0 ⊆ W.range i :=
  LegTwist.extend_eq_iff ..


@[simp] theorem stamp_base :
    W.stamp i (base W.ref) = base C.R.ref := by
  rw [stamp_apply,eval_base,show W.ref i = C.R.ref from rfl,inflate_base]

@[simp] theorem stamp_unary (p : W.P) :
    (W.stamp i).lin (unary a p) = unary (W.k i a) (p i) := by
  rw [stamp_lin,eval_unary,extend_unary]

@[simp] theorem stamp_pair (p : W.S) :
    (W.stamp i).lin (pair a b p) = pair (W.k i a) (W.k i b) (p i) := by
  rw [stamp_lin,eval_pair,extend_pair]

@[simp] theorem stamp_oneLeg (p : W.L) :
    (W.stamp i).lin (oneLeg a p) = oneLeg (W.k i a) (p i) := by
  rw [stamp_lin,eval_oneLeg,extend_oneLeg]

@[simp] theorem stamp_pinCut (p : Cut W.P) :
    (W.stamp i).cut (pinCut a p) = pinCut (W.k i a) ⟨p.val i,p.prop i⟩ :=
  Subtype.ext (stamp_unary ..)

@[simp] theorem stamp_edgeCut (p : Cut W.S) :
    (W.stamp i).cut (edgeCut a b p) = edgeCut (W.k i a) (W.k i b) ⟨p.val i,p.prop i⟩ :=
  Subtype.ext (stamp_pair ..)

end


namespace Step
variable {W} {V U : WX C} (s : W.Step V) (t : V.Step U)
variable {P : Type*} [AddCommGroup P] [Controls P]

/-- Reindex elementary controlled quantities. -/
def ctrl : Ctrl W.b.u P →+ Ctrl V.b.u P :=
  Ctrl.reindex s.r s.linLe.lin

@[simp] theorem ctrl_apply (x : Ctrl W.b.u P) (j) : s.ctrl x j = x (s.r j) := rfl


@[simp] theorem ctrl_const (x : P) : s.ctrl (Ctrl.const _ x) = Ctrl.const _ x := rfl

@[simp] theorem refl_ctrl (x : Ctrl W.b.u P) : (refl W).ctrl x = x := rfl

theorem trans_ctrl (x : Ctrl W.b.u P) : (s.trans t).ctrl x = t.ctrl (s.ctrl x) := rfl

theorem ctrl_mono [PartialOrder P] : Monotone (s.ctrl (P := P)) :=
  fun _ _ h j => h (s.r j)

@[simp] theorem ctrl_smul [Module ℝ P] [ControlsSMul P] (c : Ctrl W.b.u ℝ) (x : Ctrl W.b.u P) :
    s.ctrl (c • x) = s.ctrl c • s.ctrl x := rfl

@[simp] theorem ctrl_max [Lattice P] [ControlsLattice P] (x y : Ctrl W.b.u P) :
    s.ctrl (x ⊔ y) = s.ctrl x ⊔ s.ctrl y := rfl

@[simp] theorem ctrl_min [Lattice P] [ControlsLattice P] (x y : Ctrl W.b.u P) :
    s.ctrl (x ⊓ y) = s.ctrl x ⊓ s.ctrl y := rfl

@[simp] theorem ctrl_abs [Lattice P] [ControlsLattice P] (x : Ctrl W.b.u P) :
    s.ctrl |x| = |s.ctrl x| := rfl


def leg : W.L →+o V.L :=
  ClosedLeg.reindex s.r s.linLe

@[simp] theorem leg_apply (x : W.L) (j) : s.leg x j = x (s.r j) := rfl

@[simp] theorem refl_leg (x : W.L) : (refl W).leg x = x := rfl

theorem trans_leg (x : W.L) : (s.trans t).leg x = t.leg (s.leg x) := rfl


variable (a b : W.I)
open LegTwist

@[simp] theorem tm_base : s.tm (base W.ref) = base V.ref :=
  stamp_ext fun _ => by simp

@[simp] theorem tm_unary (p : W.P) :
    s.tm.lin (unary a p) = unary (s.e a) (s.ctrl p) :=
  stamp_lin_ext fun _ => by simp

@[simp] theorem tm_pair (p : W.S) :
    s.tm.lin (pair a b p) = pair (s.e a) (s.e b) (s.ctrl p) :=
  stamp_lin_ext fun _ => by simp

@[simp] theorem tm_oneLeg (p : W.L) :
    s.tm.lin (oneLeg a p) = oneLeg (s.e a) (s.leg p) :=
  stamp_lin_ext fun _ => by simp

@[simp] theorem tm_pinCut (p : Cut W.P) :
    s.tm.cut (pinCut a p) = pinCut (s.e a) ⟨s.ctrl p.val,fun j => p.prop (s.r j)⟩ :=
  Subtype.ext (tm_unary ..)

@[simp] theorem tm_edgeCut (p : Cut W.S) :
    s.tm.cut (edgeCut a b p) =
      edgeCut (s.e a) (s.e b) ⟨s.ctrl p.val,fun j => p.prop (s.r j)⟩ :=
  Subtype.ext (tm_pair ..)

end Step
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
