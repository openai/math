module

public import OAI.NumberTheory.Langlands.AG.Fr

/-!
# Base change along the root automorphism
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] {X : Space k}

/-- Base change along `rootTwist`. -/
def G.root (s : Set X.Pt) : G s →ₗ[ℚ] G (ptMap (X.rootProjHom p) ⁻¹' s) :=
  K0.lift _ (fun M => G.cl _ ((QC.baseChange (rootTwist p)).obj M))

variable (k)

class GRootAPI : Prop where
  root_coh (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] {X : Space k}
      {s : Set X.Pt} {M : QC X} (hm : M.CohOn s) :
    ((QC.baseChange (rootTwist p)).obj M).CohOn (ptMap (X.rootProjHom p) ⁻¹' s)
  root_cl (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] {X : Space k} [FTSep X]
      {s : Set X.Pt} {M : QC X} (hm : M.CohOn s) :
    G.root p s (G.cl s M) = G.cl _ ((QC.baseChange (rootTwist p)).obj M)

namespace G
export GRootAPI (root_cl root_coh)
end G

end OAI.NumberTheory.Langlands.AG
