module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow

/-!
# Window limit laws used by hub transfer and aggregation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {v : ∀ i, (R i).Place} {w : S.Place}

structure WindowLaws {p : Passage U R S} (r : PlaceBridge p v w)
    {X Y} (k : Bridge p X Y) (a b : ℝ) : Prop where
  top : r.win k a b (fun _ => ⊤) = ⊤
  bot : r.win k a b (fun _ => ⊥) = ⊥
  inf (s t) : r.win k a b (fun i => s i ⊓ t i) = r.win k a b s ⊓ r.win k a b t
  sup (s t) : r.win k a b (fun i => s i ⊔ t i) = r.win k a b s ⊔ r.win k a b t
  len (s) : Tendsto (fun i => (v i).len (s i).obj) U.f (𝓝 (w.len (r.win k a b s).obj))
  le {s t} : (∀ᶠ i in U.f, s i ≤ t i) → r.win k a b s ≤ r.win k a b t

class WindowAPI : Prop where
  laws {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
    {v w} (r : PlaceBridge p v w) {X Y} (k : Bridge p X Y) (a b : ℝ) : WindowLaws r k a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
