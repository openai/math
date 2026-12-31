module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.API
public import OAI.AlgebraicGeometry.Langlands.Betti.Bt
public import OAI.AlgebraicGeometry.Langlands.Betti.KBase

/-!
# Comparison diamond

Additional interface to Hodge consequences of the seal argument.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

/-- Output with positivity properties and reality on line classes. -/
structure Diamond {T : HTheory ℂ ℂ} (F : T.Filtration) (f : Map T Bt.theory) : Prop
    extends Output f F Bt.fil where
  natural : Natural f
  real {X} (hx : SP X) (l : Pic X.left) :
    Bt.cc X 2 (normalized f hx l) = normalized f hx l
  fil {X} (hx : SP X) (l : Pic X.left) :
    normalized f hx l ∈ Bt.fil X 2 1
  fs {X} (hx : CSP X) {n : ℕ}
      (g : X ⟶ proj ℂ n) (hg : ClosedImm g.left) :
    ∃ (ω : Form (An X)) (h : Form.Kaehler ω),
      Form.cls ω ⟨h.mem_grade,h.closed⟩ =
      normalized f hx.toSP (Pic.pull g.left (projO ℂ n))

end OAI.AlgebraicGeometry.Langlands.Betti.Z
