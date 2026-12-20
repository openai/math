module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Level
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Spec

/-!
# The bounded exponent property

A purely geometric bound for a fixed Board and fixed compression degree:
the generic order of the gerbe obstruction cannot be arbitrarily large.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

variable {k : Type} [Field k] {d : ℕ}


variable [Fact (ringChar k).Prime] {q : ℕ}

/-- Some bounded nonzero multiple is generically unobstructed. -/
def BoundedExponent (B : Board k d q) : Prop :=
  ∀ A, ∃ R : ℕ, ∀ (L : B.Level) (r : ℕ), 0 < r →
    ∀ G : Fin L.N → B.X.TB (Fin r),
      (∀ i, (G i).Charge (L.g ^ i.val)) →
      Carrier.Compressed B.toPanel A G →
      (∀ m, (B.ι m).gerbMap L.g = 1) →
      ∃ x : ℤ, x ≠ 0 ∧ x.natAbs ≤ R ∧ ¬ L.Bad x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
