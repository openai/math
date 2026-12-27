module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped Topology

namespace BSD.P2.H

/-- Existence of bundles at the endpoints of increasing or decreasing
sequential chains of isogenies, when the degrees have finite limit.
(This is not about arbitrary ind- or pro-objects.) -/
class ChainComplete (A : Arith) : Prop where
  increasing (X : ℕ → A.C) [∀ n, Bundle (X n)]
      (f : ∀ n, X n ⟶ X (n+1)) (hf : ∀ n, IsIso (A.η.map (f n)))
      {d : ℝ} (h : Tendsto (fun n => deg (X n)) atTop (𝓝 d)) :
    ∃ (Y : A.C), Bundle Y ∧ deg Y = d ∧ ∃ (g : ∀ n, X n ⟶ Y),
      (∀ n, f n ≫ g (n+1) = g n) ∧ (∀ n, IsIso (A.η.map (g n)))
  decreasing (X : ℕ → A.C) [∀ n, Bundle (X n)]
      (f : ∀ n, X (n+1) ⟶ X n) (hf : ∀ n, IsIso (A.η.map (f n)))
      {d : ℝ} (h : Tendsto (fun n => deg (X n)) atTop (𝓝 d)) :
    ∃ (Y : A.C), Bundle Y ∧ deg Y = d ∧ ∃ (g : ∀ n, Y ⟶ X n),
      (∀ n, g (n+1) ≫ f n = g n) ∧ (∀ n, IsIso (A.η.map (g n)))

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
