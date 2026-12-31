module

public import OAI.NumberTheory.Langlands.Donor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact

/-!
# Donors on a tower

Each donor is at an actual arithmetic evaluation; stabilizer is of
its compact point. The auxiliary `embed` field of `Evaluators` isn't
used here; instead the choice of embedding when needed will be
parameterized by the choice of `PlaceTower`.

Warning: the instance depends on the tower; as with `Stabilizers`, beware
diamonds when transporting to another tower with definitionally
equal group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

open Classical in
instance : Evaluators T.K where
  eval p := (B.prime p).Eval
  embed {p} _ := (IsAlgClosed.lift : AlgClosure ℚ →ₐ[ℚ] QpBar p).toRingHom
  stab {p} e :=
    if _ : Nonempty (Level.full (T := T)).CompactPt then
      MulAction.stabilizer T.Z ((Level.full (T := T)).compactPt (some p) e)
    else ⊥

variable {T}

abbrev Donor.eval (d : Donor T.K) : (B.prime d.p).Eval := d.ω

theorem MotionEval.stab_eq [h : Nonempty (Level.full (T := T)).CompactPt]
    {p} (e : MotionEval T.K p) :
    e.stab = MulAction.stabilizer T.Z ((Level.full (T := T)).compactPt (some p) e) :=
  dite_eq_left h

end OAI.NumberTheory.Langlands
