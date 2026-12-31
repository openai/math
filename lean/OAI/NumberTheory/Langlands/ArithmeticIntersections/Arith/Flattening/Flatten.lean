module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-! # Flattening successive limits -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R : ∀ i, J i → Arith} {T : I → Arith} {S S' : Arith}

structure Flattening (p : ∀ i, Passage (V i) (R i) (T i)) (q : Passage U T S)
    (w : Passage (U.bind V) (fun ij => R ij.1 ij.2) S') (m : Map S S') where
  strong : m.Strong
  bridge {A : ∀ i j, (R i j).Bundle} {B : ∀ i, (T i).Bundle} {C} :
    (∀ i, Bridge (p i) (A i) (B i)) → Bridge q B C →
    Bridge w (fun ij => A ij.1 ij.2) (m.bundle C)
  cut {A : ∀ i j, (R i j).Bundle} {B : ∀ i, (T i).Bundle} {C}
      (b : ∀ i, Bridge (p i) (A i) (B i)) (c : Bridge q B C)
      {X : ∀ i j, (A i j).Cut} {Y : ∀ i, (B i).Cut} {Z} :
    (∀ i, (b i).Cut (X i) (Y i)) → c.Cut Y Z →
      (bridge b c).Cut (fun ij => X ij.1 ij.2) (m.g.sub Z)
  mor {A A' : ∀ i j, (R i j).Bundle} {B B' : ∀ i, (T i).Bundle} {C C'}
      (b : ∀ i, Bridge (p i) (A i) (B i)) (c : Bridge q B C)
      (b' : ∀ i, Bridge (p i) (A' i) (B' i)) (c' : Bridge q B' C')
      (f : ∀ i j, Mor (A i j).obj (A' i j).obj) :
      (bridge b c).mor (bridge b' c') (fun ij => f ij.1 ij.2) =
      m.c.map (c.mor c' (fun i => (b i).mor (b' i) (f i)))
  tensor {A A' : ∀ i j, (R i j).Bundle} {B B' : ∀ i, (T i).Bundle} {C C'}
      (b : ∀ i, Bridge (p i) (A i) (B i)) (c : Bridge q B C)
      (b' : ∀ i, Bridge (p i) (A' i) (B' i)) (c' : Bridge q B' C') :
    bridge (fun i => (b i).tensor (b' i)) (c.tensor c') =
      ((bridge b c).tensor (bridge b' c')).via (m.tc.mul _ _)
  unit : bridge (fun i => (p i).unit) q.unit = w.unit.via m.tc.unit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
