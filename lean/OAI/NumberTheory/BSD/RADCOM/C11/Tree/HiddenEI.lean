module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Energy Sheet

namespace Chart

variable {C : Sheet} {S : Shell C}

/-- Iterated splitting by tight exact sequences. -/
inductive Tree (c : Chart S ℝ) : S.F → Multiset S.F → Prop
  | empty {A} : S.Ok A → (S.η A).full = ⊥ → Tree c A 0
  | single {A} : S.Ok A → Tree c A {A}
  | split {A B D f g t u} : c.Tight B A f → c.Tight A D g → ShortExact f g →
      Tree c B t → Tree c D u → Tree c A (t + u)
  | isom {A B f t} : c.Isom A B f → Tree c B t → Tree c A t

/-- Unit-weight product degree for leaves. -/
def latProd {b : Blocks} {v : Dims b} (c : Chart S (Form v)) {ι : Type} [Fintype ι]
    (F : ι → S.F) :
    Deg (RProd fun i => (S.η (F i)).Lat) (Form v) :=
  Deg.wprod _ (fun i => c.lat (F i))

end Chart

namespace C11

/-- EI persists along iterated splitting by tight exact sequences.

Untyped choices of carriers, no rehost links required: use `Tree.isom`
along reframings. The SESs are in the scalar chart at the trace test,
equivalently simultaneously at all PSD tests. -/
class HiddenEI : Prop where
  grade {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S : Shell C}
      {b : Blocks} {v : Dims b} {c : Chart S (Form v)}
      {A : S.F} {ι : Type} [Fintype ι] (F : ι → S.F)
      {e : Euler v}
      (law : ∀ X : Form v, 0 ≤ X → (c.map X.dot).Law)
      (good : (c.lat A).EIGood e)
      (tree : (c.map (1 : Form v).dot).Tree A (Finset.univ.val.map F)) :
      (c.latProd F).Ineq e ∧
      ∀ X : Form v, X.PD → (∀ i, ((c.lat (F i)).test X).Small) →
        (c.latProd F).EIGood e

end C11
end OAI.NumberTheory.BSD.RADCOM
