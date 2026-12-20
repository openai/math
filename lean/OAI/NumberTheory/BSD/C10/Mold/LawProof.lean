module
public import OAI.NumberTheory.BSD.C10.Scan.Tens
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Law

/-!
# Tilted laws of molds

The Deck assumption includes `Tilted`; apply the full grid/fiber
theory to the neutral bundles, with cylindrical penalties, and
restrict to the rectangle below the two mold cuts.
-/

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.C10.Mold
variable {G : PhaseGroup} {D : Deck G} {X Y : D.A.N.Obj}

private theorem push_penalty (p : Penalty X.Cut) (q : Penalty Y.Cut) :
    (p.push (· ⊗ₛ ⊤) + q.push (⊤ ⊗ₛ ·)).push D.A.nG.cut =
      ((D.A.nb X).rect (D.A.nb Y)).penalty
        (p.push D.A.nG.cut) (q.push D.A.nG.cut) := by
  simp only [Rect.penalty, Penalty.add_push, Penalty.push_push]
  refine congrArg₂ (· + ·) (p.push_congr fun U _ => ?_) (q.push_congr fun V _ => ?_)
  · rw [D.A.nG_cut, D.A.nG_cut]
    rfl
  · rw [D.A.nG_cut, D.A.nG_cut]
    rfl

public theorem laws : Laws where
  good_tens h k := h.tens k
  d_tens {G D X Y} M N {U V} h k := by
    have hp : (D.A.nb (X ⊗ₒ Y)).price (U ⊗ₛ V) =
        (D.A.nb X).price U * len V + len U * (D.A.nb Y).price V :=
      (D.A.nb X).price_tens _ h k
    rw [d, d, d, tens_shift, Cut.len_tens, hp]
    rw [add_mul, add_mul, mul_add, add_add_add_comm, mul_assoc,
      mul_left_comm (len U) N.shift]
  law_mass {G D X} M h p := by
    rw [law, Law.mass_shift]
    exact ((D.A.nb X).closed_D.penalize _).mass_lawOn h
  law_call {G D X} M h p t := by
    rw [law, Law.call_shift, ((D.A.nb X).closed_D.penalize _).call_lawOn h, W,
      Degree.pressureOn, neg_add_rev, neg_neg, sub_eq_add_neg]
  law_mean {G D X} M h := by
    rw [law, Penalty.zero_push, Degree.penalize_zero, Law.mean_shift, d,
      (D.A.nb X).closed_D.mean_lawOn h, (D.A.nb X).closed_D.mass_lawOn h,
      AC.Bundle.d_D, mul_comm]
  law_tens {G D X Y} M N h k p q := by
    rw [law, law, law, Law.shift_mul_shift, push_penalty, tens_cut, tens_shift]
    let B := D.A.nb X
    let C := D.A.nb Y
    have g := (B.tilted C).penalize (p.push D.A.nG.cut) (q.push D.A.nG.cut)
    have c := g.cellConv (B.closed_D.penalize _) (C.closed_D.penalize _)
      ((B ⊗ᵦ C).closed_D.penalize _)
    exact congrArg (Law.shift · _) (c.box h k)

end OAI.NumberTheory.BSD.C10.Mold
