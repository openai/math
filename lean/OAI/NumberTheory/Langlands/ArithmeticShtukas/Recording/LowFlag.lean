module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Listen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.WireSys.Echo.FlagEcho

/-! Quiet-axis flags in recordings and their placements. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
open FundamentalCurve Filter WireSys
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
variable [D.Complete] {X : B.R.N} (x : L.unary.Flag X)

lemma quiet_flag (r : Recording L D p) :
    ∀ᶠ z in residual _, r.duo.flag ((L.axis false).flag x) z = r.still.flag x := by
  refine RankEcho.score2_eq _ _ _ (fun t => ?_)
  simp only [Emb.ge_flag]
  exact (r.quiet _).mono fun _ h => h.symm

variable {J : Type} [Finite J] {a : J → T.Z} {k : J → ℤ}
variable {r : Recording L D p}

lemma Lags.low_flag {g} (h : r.Lags a k g) :
    g.flag ((L.axis none).flag x) = r.still.flag x := by
  ext t
  rw [Spec.ge_flag, Emb.ge_flag, Emb.ge_flag, h none]
  rw [turn]
  congr 1
  exact L.unaryAct.act_one_app _

lemma Solo.low_flag {g y} (h : r.Solo a y k g) :
    ∀ᶠ z in residual _, r.duo.flag (g.flag ((L.axis none).flag x)) z = r.still.flag x := by
  suffices g.flag ((L.axis none).flag x) = (L.axis false).flag x by
    rw [this]
    exact r.quiet_flag x
  ext t
  rw [Spec.ge_flag, Emb.ge_flag, Emb.ge_flag, h none, channel, liftTurn]
  congr 1
  exact L.unaryAct.act_one_app _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
