module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-! # Transporting register systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith
open scoped SG

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

abbrev Arith.RowBridge (p : Passage U R S) (A : ∀ i, Row (R i).B) (B : Row S.B) :=
  Bridge p (fun i => (A i).bdl) B.bdl

namespace Arith.RowBridge

variable {p : Passage U R S} {A A' : ∀ i, Row (R i).B} {B B' : Row S.B}
    (q : RowBridge p A B) (q' : RowBridge p A' B')

def Akin (e : ∀ i, (A i).Iso (A' i)) (f : B.Iso B') : Prop :=
  q.mor q' (fun i => (e i).bdlObj.hom) = f.bdlObj.hom

abbrev prod : RowBridge p (fun i => A i * A' i) (B * B') :=
  q.tensor q'

abbrev one (p : Passage U R S) : RowBridge p (fun _ => 1) 1 :=
  p.unit

end Arith.RowBridge

namespace Carry

variable {Γ : SG}

/-- Monoidal register bridges. -/
structure Junction (p : Passage U R S) (F : ∀ i, Regs Γ (R i)) (G : Regs Γ S) where
  row (A) : RowBridge p (fun i => (F i).row A) (G.row A)
  iso {A B} (e : GA A B) :
    (row A).Akin (row B) (fun i => (F i).iso e) (G.iso e)
  unit : (RowBridge.one p).Akin (row _) (fun i => (F i).unitIso) G.unitIso
  mul (A B) :
    ((row A).prod (row B)).Akin (row _) (fun i => (F i).mulIso A B) (G.mulIso A B)

end Carry
end OAI.NumberTheory.Langlands.ArithmeticIntersections
