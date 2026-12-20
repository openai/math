module
public import OAI.NumberTheory.EllipticRank.Arrow.Ensemble

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire hall HX.Zone.obj

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

@[internal] def sum (a b : z.Table) : z.Table := Housing.Stencil.Sum z.env z.stock a b

theorem play_sum {a b} (ha : z.Valid a) (hb : z.Valid b) (h : z.Valid (z.sum a b)) :
    z.play m (z.sum a b) = z.play m a + z.play m b := by
  have := z.instWholeHall m
  apply Chime.adds (d := z.play m a)
  apply z.quartet m ha hb h ha
  intro w hw
  pstd with ha hb h hw
  exact (P.voice hw).playAdd a b ha hb h

/-- Square equation on the nose from Voice.square at good worlds:
via quartet (echo ⇒ report rank) and Chime.squares (response argument).
Note order: here `ab=cd`. -/
theorem play_square {a b c d} (ha : z.Valid a) (hb : z.Valid b)
    (hc : z.Valid c) (hd : z.Valid d)
    (h : Housing.Stencil.Comm z.env z.stock a b c d) :
    (z.play m a).comp (z.play m b) = (z.play m c).comp (z.play m d) := by
  have := z.instWholeHall m
  apply Chime.squares
  apply z.quartet m hb hd ha hc
  intro w hw
  pstd with ha hb hc hd h hw
  exact (P.voice hw).square b d a c hb hd ha hc h

end OAI.NumberTheory.EllipticRank.Casting.Performance
