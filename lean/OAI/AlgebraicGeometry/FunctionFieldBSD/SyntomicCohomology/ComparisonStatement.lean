module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Tail
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.WinCmp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Bi

/-!
# Syntomic comparison (specification)

For sufficiently deep boundaries satisfying explicit tail exactness hypotheses,
the Selmer complex with coefficients A[p^n] is computed on cohomology by a
syntomic window complex of fixed finite length (three terms), compatibly
with Frobenius.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal

class Comparison : Prop where
  compare {p : ℕ} [Fact p.Prime] {A B : AGp (Sp (G p))} {P : AGp.Bi A B}
    (dual : AGp.DualPair A B P) {U : A.UVE} {m : Model p (rGW p) U}
    (c : Package m) :
    ∃ C : ℕ, ∀ n, 0 < n → ∀ j, C*n ≤ j →
      ∀ d : Sel.Condition A, Tail c d n j →
        Index.WinCmp p
          (fun i k => (c.P (.id _) (σGW p) i k).coeff)
          (fun i k => (c.V (.id _) (σGW p) i k).coeff)
          (Sum.elim (fun _ => p) (fun _ => 1))
          n j (d.frame.geo.mf (p^n)) (d.frame.Φ.mf (p^n))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
