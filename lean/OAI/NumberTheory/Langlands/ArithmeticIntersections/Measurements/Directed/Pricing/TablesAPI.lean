module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {L K S : Label I}

/-- A stack of two ordinary gates, sharing an intermediate bath.
First the A agent, then B at a (weakly) later time. -/
structure Stack (S L : Label I) where
  src : Block I
  mid : Block I
  tgt : Block I
  rateA : ℝ
  rateB : ℝ
  mA (i : I) : S i → L i → Matrix (mid.box i).Ix (src.box i).Ix ℚ
  mB (i : I) : S i → L i → Matrix (tgt.box i).Ix (mid.box i).Ix ℚ

namespace Stack

abbrev gateA (u : Stack S L) : Gate S L :=
  ⟨⟨u.src,u.mid,u.rateA⟩,u.mA⟩
abbrev gateB (u : Stack S L) : Gate S L :=
  ⟨⟨u.mid,u.tgt,u.rateB⟩,u.mB⟩

abbrev rate (u : Stack S L) := u.rateA + u.rateB

abbrev both (u : Stack S L) : Gate S L :=
  ⟨⟨u.src,u.tgt,u.rate⟩,fun i s l => u.mB i s l * u.mA i s l⟩

abbrev offer (C : Ac.{0}) [Tensor C] [QLinear C] {H : Type}
    (u : Stack S L) (x : H) (a b : ℝ) : Offer C H (S ×ₗ L) :=
  { u.both.offer C (x,0) with bill := a*u.rateA + b*u.rateB }

structure Valid (t : Timer I) (p q : Info L) (u : Stack S L) : Prop where
  gateA : u.gateA.Valid t
  gateB : u.gateB.Valid t
  readA : u.gateA.Reads p
  readB : u.gateB.Reads q

theorem Valid.both {t : Timer I} {p q} {u : Stack S L}
    (h : u.Valid t p q) : u.both.Valid t :=
  ⟨h.gateA.src,h.gateB.tgt,h.gateA.rate.trans h.gateB.rate⟩

end Stack

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

/-- Allow stacks instead of two separate agents. -/
def stacked (w : World I C H) (x : H) (a b : ℝ) (p q : Info L) : Player w L where
  permits z := ∃ u, Stack.Valid w.t p q u ∧ z = u.offer C x a b
  legal := by
    rintro _ _ ⟨_,h,rfl⟩
    have e := h.both.legal w.k (x,0)
    exact ⟨⟨e.src,e.tgt,e.rate⟩,e.budget⟩
  adapt := by
    rintro _ _ _ ⟨u,h,rfl⟩ f
    exact ⟨{ u with mA := fun i s => u.mA i (f i s), mB := fun i s => u.mB i (f i s) },
      ⟨h.gateA,h.gateB,fun i s => h.readA i _,fun i s => h.readB i _⟩,rfl⟩

/-- Main ordinary-player lemmas at a world. -/
class TableLaw (w : World I C H) : Prop where
  par_hi {L K : Label I} {P : Player w L} {Q : Player w K} {ε z}
      (h : (P.par Q).Hit ε z) : ∃ x y, z = x+y ∧ P.Hit ε x ∧ Q.Hit ε y
  par_lo {L K : Label I} {P : Player w L} {Q : Player w K} {ε δ x y} :
    P.Hit ε x → Q.Hit δ y → (P.par Q).Hit (ε+δ) (x+y)
  move_click {L : Label I} {P : Player w L} {x} (y) {p ε z h}
      (hp : Small w.t (Info.quotient p) h) (a : (P * agent w x p).Click ε z) :
      (P * agent w y p).Click ε (z-(ε+h)*w.g.dist x y)
  split_click {L : Label I} {P : Player w L} {x} {p q : Info L} {ε z} (m : Modest w.t L) :
    (P * agent w x (p ⊓ q)).Click ε z →
    (P * (agent w x p * agent w x q)).Click ε z
  stack_click {L : Label I} {P : Player w L} {x a b p q ε z} (m : Modest w.t L) (ab : a ≤ b) :
    (P * stacked w x a b p q).Click ε z →
    (P * (agent w (x,a) p * agent w (x,b) q)).Click ε z

class Tables : Prop where
  law : ∀ {I C H} [Tensor C] [QLinear C] [Zero H] (w : World I C H), TableLaw w

attribute [instance] Tables.law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
