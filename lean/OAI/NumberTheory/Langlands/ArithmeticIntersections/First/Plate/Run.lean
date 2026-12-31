module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Flashes

import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Panorama
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Primed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Sight

/-! # The first stage with prime supply -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
namespace Plate

open ArithmeticGeometry.Langlands

variable [Fire] [BoxBranchAPI] [ReadTheory]
  {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] [N.Grouped] [B.R.Grouping] [B.R.GroupingEval]
  (P : Plate N T C)

lemma medium (fl : Flashes o T) (rich : Rich T) : P.machine.Medium :=
  P.calibrated.medium (P.calibrated.mds (P.calibrated.probes fl rich)) P.amp

lemma primed (fl : Flashes o T) (rich : Rich T) : P.machine.Primed :=
  P.calibrated.primed (P.medium fl rich)

variable (full : P.machine.Full)
  {F : GField} {n : ℕ} {p : Nat.Primes} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
  {m : o.Axes} {W : o.Width} {f : Profile F.G} {a b : ℝ}
include full

lemma fit (hf : f.Step) (hw : f.mass ≤ W.w) :
    P.console.roller.Fits h v m W f :=
  P.calibrated.fits full.toMedium full.affine h v hf hw

lemma strip (hf : f.Step) (hw : f.mass ≤ W.w) (hab : a ≤ b) :
    P.machine.sp n v.1 (P.machine.slot F m W f) a b =
      (P.console.disk v).entry (bar (through T h v) f) m W a b :=
  P.calibrated.sp_eq h v hf (P.fit full h v hf hw) hab

end Plate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
