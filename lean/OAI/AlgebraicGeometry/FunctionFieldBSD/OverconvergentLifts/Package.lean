module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Tail

/-!
# Local syntax of deep tails
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La

class TailPackage : Prop where
  tail {p : ℕ} [Fact p.Prime] (f : Family (Line.win p)) {U : f.A.UVE}
    {m : Crystal.Model p (rGW p) U} (c : Crystal.Package m) :
    ∃ C : ℕ, ∀ n, 0 < n → ∀ j, C*n ≤ j → Syn.Tail c (f.deep c.aBasis j) n j

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
