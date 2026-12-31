module

public import OAI.NumberTheory.Langlands.AG.Actor

/-! # Testing invariance on principal ideals -/

public section

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] (p : ℕ)

class IdealTestAPI : Prop where
  charted {X : Space k} (hx : Charted X) {I J : QIdeal X}
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] [IsLocalRing A] (x : X A),
      I.val x = J.val x) : I = J

variable {k} [IdealTestAPI k p] {X : Space k}

lemma GD.surcharge_test {G : GD X} {I : QIdeal X}
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] [IsLocalRing A] (a : G.arr A) (d : A),
      I.val (G.src.app a) = Ideal.span {d} → I.val (G.tgt.app a) = Ideal.span {d}) :
    G.Surcharge I := by
  intro Z hz a hp
  apply IdealTestAPI.charted (p := p) hz
  intro A _ _ z
  obtain ⟨d,hd⟩ := hp z
  exact hd.trans (h _ d hd).symm

end OAI.NumberTheory.Langlands.AG
