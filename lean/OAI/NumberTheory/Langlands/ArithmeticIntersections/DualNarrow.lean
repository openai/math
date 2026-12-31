module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Narrow

/-!
# Artin labels down to smaller bandwidths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Artin.back
    {B : Base} {F : GField} {L M : ℝ} {t : Tape B.P M} {l : t.Label F.G}
    (hl : l.Artin F) (h : L ≤ M) (hL : 0 < L) : (l.narrow h).Artin F where
  tape := hl.tape.narrow h hL
  full := hl.full.narrow h
  uses := hl.uses
  label := hl.label.narrow h
  priced := {
    rational H w s := hl.priced.rational (H.relax h) w s
    price H w s := hl.priced.price (H.relax h) w s }
  localAt hp := (hl.localAt hp).narrow h

theorem haveArtinLabel [HaveSpindle] [Base.HaveDual] [DualSpindleAPI] :
    Base.HaveArtinLabel where
  exists_tape B _ F := by
    obtain ⟨d,hd⟩ := exists_dualSpindle B
    have h : (1/50 : ℝ) ≤ 0.54 := by norm_num
    exact ⟨d.tape.narrow h, (d.label F).narrow h, (hd.laws.artin F).back h (by norm_num)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
