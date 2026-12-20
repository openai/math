module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Portfolio
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ProgEval
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Slots
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Law

/-! Recording compatible evaluations along a portfolio. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Portfolio

variable {s : Kit} {Ω : Samples} {I : Type 1} [LE I] {G : Sheet}

structure Record (p : Portfolio s Ω I) (Φ : s.N.Map G) where
  eval (i : I) : (p.prog i).Eval Φ

namespace Record
variable {p : Portfolio s Ω I} {Φ : s.N.Map G}
variable (r : p.Record Φ)

abbrev run {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C)
    (y : Φ.Link) : Run s (Ω.power C) (a : D → C) G.Cut where
  Idx := I
  stage i := (p.prog i).stage a y.src
  eval i := (r.eval i).atWord C y

variable [G.Tensor] [G.Rectangle] [Φ.Sym] [Φ.PP]

structure Coherent (M : G.Ob) : Prop where
  natural (i) : (r.eval i).Natural M
  lift {i j : I} (h : i ≤ j) {C : Type} [Fintype C] [Nonempty C]
      (y : Φ.Link) (T : (p.prog i).Tpl C y.src) :
    (r.eval j).atWord C y ((p.step h).lift T) = (r.eval i).atWord C y T

variable [G.Length]

/-- Portfolio realizes all words and choices of active slots. -/
structure StageLaw (S : Slots Φ) : Prop extends r.Coherent S.M where
  law {C D : Type} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D]
      (a : D ↪ C) (y : Φ.Link) :
    (r.run a y).Law (S.read a y) (S.host C y).full

end Record
end OAI.NumberTheory.BSD.RADCOM.C10.Portfolio
