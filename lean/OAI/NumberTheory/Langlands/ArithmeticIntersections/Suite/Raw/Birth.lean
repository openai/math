module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Portable

/-!
# Birth from a joint opening

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

/-- Pass from the opening data to the persistent raw generators. -/
theorem Raw.born [HaveSun] [HaveGroupingKit] {B : Base} [Full B.R] [B.Regular]
    {T : PlaceTower} {P : BX.Physical B T} {s : Spindle B.R} {d : Flow B s} {a : Archive B}
    (hp : P.Valid) (hs : s.Valid B.pal Set.univ 1) (hd : d.Good T) (ha : a.Valid)
    (hj : Marking.Joint (a.marking ⊔ (d.marking T ⊔ P.marking))) :
    Raw.Valid (B := B) ⟨s,d,P.system,a⟩ :=
  ⟨hs,hd,hp.portable,ha,hj.mono (sup_le_sup_left (sup_le_sup_left P.portable_marking_le _) _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
