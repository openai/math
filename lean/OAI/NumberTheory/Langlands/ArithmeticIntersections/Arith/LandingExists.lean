module

public import OAI.NumberTheory.Langlands.ED.Landing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.RelA.RelABasic

/-!
# Recovering any diagram in an arithmetic limit

In particular the landing clause (for the reference family) in
`Raise.Reference` costs no generality for an arithmetic limit.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED

variable {I : Type} {U : UFrame I} {R : I → Arith} {S L : Arith} {m : Map S L}
variable {A C : ∀ i, (R i).Bundle} {B D : S.Bundle}

theorem Bridge.exists_lifts_alim {a : ALim U R m}
    (b : Bridge a.pass A B) (d : Bridge a.pass C D) (f : Mor B.obj D.obj) :
    ∃ r, b.Lifts d r f := by
  obtain ⟨X, hx⟩ := (b.bip d).exists_recover (B.rat_map D f)
  exact ⟨fun i => RelA.ofSb (X i), ⟨by simpa using hx⟩⟩

variable [Division] {d : Type} [Fintype d]

theorem ALim.exists_lands (a : ALim U R m) (F : Diagram d S.B) :
    ∃ X, Lands a.pass X F := by
  choose X hb using fun W => a.exists_bridge (F W)
  let b W := (hb W).some
  choose r hr using fun W V (f : Division.Arrow W V) =>
    (b W).exists_lifts_alim (b V) (F.map f)
  exact ⟨fun i => ⟨fun W => X W i, fun f => r _ _ f i⟩, ⟨⟨b, fun f => hr _ _ f⟩⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
