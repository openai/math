module

public import OAI.NumberTheory.Langlands.AG.GAPI
public import OAI.NumberTheory.Langlands.AG.Space
public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange

/-!
# Absolute Frobenius on G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] {X : Space k}

namespace G

/-- Eigenweight. -/
def weight (k : Type) [Field k] (i : ℤ) : ℚ := (ringChar k : ℚ)^i

/-- Property of Frobenius on G. -/
def IsFr {s : Set X.Pt} (φ : G s →ₗ[ℚ] G s) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {M : QC X}, M.CohOn s →
    φ (cl s M) = cl s ((QC.push (X.rootProjHom p)).obj
      ((QC.baseChange (rootTwist p)).obj M))

/-- Absolute Frobenius pushforward, intended for schemes of finite type
over a perfect field in positive characteristic. -/
def fr (s : Set X.Pt) : G s →ₗ[ℚ] G s :=
  Classical.epsilon IsFr

end G

variable (k)

/-- API: Frobenius respects coherent classes and is compatible with
the maps enlarging support. -/
class GFrAPI : Prop where
  isFr {X : Space k} [FTSep X] (s : Set X.Pt) : G.IsFr (G.fr s)
  natural {X : Space k} [FTSep X] {s t : Set X.Pt} (h : s ⊆ t) (x : G s) :
    G.fr t (G.incl s t x) = G.incl s t (G.fr s x)

end OAI.NumberTheory.Langlands.AG
