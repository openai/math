module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Source
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual

/-!
# A requisite germ ingredient
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
open FundamentalCurve ArithmeticIntersections

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {J : Type} [Finite J]
  {x : J} [RankQuotients.{0}]

/-- A site reading a single prime after some specialization. -/
structure Watches (e : T.Active x) (q : PPoint e.base.P)
    (f : (T.prod J).Spec (T.prod J)) (s : Site M (T.prod J)) : Prop where
  spec {d} (hd : 0 < d) :
    ∃ g : (T.prod J).Spec (s.sys hd), ∀ {X} (p : (T.prod J).pred X), g.sp p = s.view d p
  val {V : B.R.N → Type} {I : Type} {X} {d} (hd : 0 < d)
      (t : PPTrial V I X) (p : ∀ {Y}, V Y → (T.prod J).pred Y) (a : I → ℝ) :
    s.val d t p a =
      (e.primeRead q (deltaPrime q.1 * d)).val t
        (fun v => f.sp (p v)) (fun k => deltaPrime q.1 * a k) / deltaPrime q.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
