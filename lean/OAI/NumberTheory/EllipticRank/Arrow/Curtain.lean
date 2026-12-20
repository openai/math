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

/-- Gate invariance by two applications plus dummies in a report.
Voice echo has mask error `b - pulse + s` which is OK since `b`
is bounded by posted rate through negligible error (`Sharp`). -/
theorem play_keeps (a) {u} (sharp : z.Sharp u) :
    let X := z.line m (z.mask u)
    ((z.play m a).prod (z.play m a)).image X ≤ X := by
  dsimp only
  by_cases ha : z.Valid a
  swap
  · rw [Hom.image_le_iff,z.play_invalid m ha]
    intro x _
    have h :
        (0 : z.hall m ⟶ₕ z.hall m).prod (0 : z.hall m ⟶ₕ z.hall m) = 0 := by ext; simp
    simp [h]
  have := z.instWholeHall m
  obtain ⟨b,hb,le⟩ := sharp
  apply Chime.keeps (c := z.play m a) (d := z.play m a)
  apply z.ensemble m ha ha ha ha
  intro w hw
  refine ⟨b - z.pulse w (z.mask u) + z.s, by trop, ?_⟩
  pstd with ha hb hw
  exact (P.voice hw).keeps a ha u b hb

set_option maxHeartbeats 600000 in
private theorem plain_fee {u b a} (hb : z.Limit u b) (ha : z.Admits a)
    {w} (hw : z.input.Good w) :
    let n := z.note (z.mask u)
    z.input.feeMap (z.input.prodOre n n) (Chime.twice (z.hall m) (z.slot a)) w ≤
      b + z.s := by
  dsimp only
  pstd with ha hb hw
  exact le_of_eq_of_le (P.on_plain w u a) ((P.voice hw).keepsSlot a ha u b hb)

/-- Scalar invariance by two-slot sum rank. -/
theorem button_keeps (a) {u} (sharp : z.Sharp u) :
    let X := z.line m (z.mask u)
    ((z.button m a).prod (z.button m a)).image X ≤ X := by
  dsimp only
  by_cases ha : z.Admits a
  swap
  · rw [Hom.image_le_iff,z.button_invalid m ha]
    intro x _
    have h :
        (0 : z.hall m ⟶ₕ z.hall m).prod (0 : z.hall m ⟶ₕ z.hall m) = 0 := by ext; simp
    simp [h]
  have := z.instWholeHall m
  obtain ⟨b,hb,le⟩ := sharp
  rw [z.button_eq m ha]
  apply Chime.keeps_plain
  have h := z.fine_note (z.mask u)
  rw [zone_line, ← m.prod_ingot h h]
  apply m.dim_image_le (z.input.fine_prodOre h h)
  intro w hw
  have := z.plain_fee m hb ha hw
  dsimp only at this
  rtrop only [this,z.dim_line m (z.mask u),le]

end OAI.NumberTheory.EllipticRank.Casting.Performance
