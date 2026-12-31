module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.ClearRank

/-! Neutral bundle and clear cut. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
variable {R : Arith}

structure Lucid (A : R.Bundle) (X : A.Cut) : Prop where
  neutral : A.Neutral
  clear : A.Clear X

namespace Lucid
variable {A B : R.Bundle} {X Y : A.Cut} {f : Mor A.gen B.gen}

lemma rational (h : Lucid A X) : A.Rational X :=
  Bundle.d_ne_bot.mp (by rw [show A.d X = 0 from h.clear]; simp)

lemma quotient (h : Lucid A X) : h.rational.quotBundle.Neutral :=
  Bundle.neutral_quotBundle_of_clear h.neutral _ h.clear

lemma push (h : Lucid A X) (b : B.Neutral) (m : A.Integral B f) :
    Lucid B (f.push X) := by
  obtain ⟨g,rfl⟩ := m
  obtain ⟨u,k⟩ := (R.exists_sub_nGen_iff h.neutral.inN X).mpr h.clear
  let r : Mor h.neutral.inN b.inN := g
  have l := R.clear_sub_nGen (r.push u)
  rw [R.exact_nGen.sub_push,k] at l
  exact ⟨b,l⟩

lemma pull (a : A.Neutral) {Y : B.Cut} (h : Lucid B Y) (m : A.Integral B f) :
    Lucid A (f.pull Y) := by
  obtain ⟨g,rfl⟩ := m
  obtain ⟨u,k⟩ := (R.exists_sub_nGen_iff h.neutral.inN Y).mpr h.clear
  let r : Mor a.inN h.neutral.inN := g
  have l := R.clear_sub_nGen (r.pull u)
  rw [R.exact_nGen.sub_pull,k] at l
  exact ⟨a,l⟩

variable [Coherent R]

lemma top (a : A.Neutral) : Lucid A ⊤ := ⟨a,a.isRankSub_clear.top_mem⟩

lemma bot (a : A.Neutral) : Lucid A ⊥ := ⟨a,a.isRankSub_clear.bot_mem⟩

lemma sup (h : Lucid A X) (g : Lucid A Y) : Lucid A (X ⊔ Y) :=
  ⟨h.neutral,h.neutral.isRankSub_clear.sup_mem h.clear g.clear⟩

lemma inf (h : Lucid A X) (g : Lucid A Y) : Lucid A (X ⊓ Y) :=
  ⟨h.neutral,h.neutral.isRankSub_clear.inf_mem h.clear g.clear⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Lucid
