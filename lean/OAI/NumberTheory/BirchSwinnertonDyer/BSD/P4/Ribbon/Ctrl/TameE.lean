module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame

/-!
# Estimates for ribbon section peels

Follows from frame tameness by detection.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl
open Log Wide

variable {C : Context} {I : Type} {u : I → ℝ}
  {X Y : I → Ribbon} {D : I → C.R.Rect} {a : I → Pole (Place ℚ)}

theorem peelE (hy : Ctrl C u Y) (h : ∀ i, More C (X i) (D i) (Y i))
    (ma : SmallPole Place.sizeR u a) (ha : ∀ i, ((X i).wide C).High (a i)) :
    Knot.Tame C.R.plot (.basic u) (fun i => (X i).peelE C (D i) (Y i) (a i)) :=
  More.detect h (fun i => (h i).label)
    (hy.more_src h).frame_tame.here hy.frame_tame.here (hy.good_specs h) ma ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl
