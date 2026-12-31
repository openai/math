module

public import OAI.NumberTheory.Langlands.AG.Lyn
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Twist

/-!
# Universal point-cycle (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc}

/-- The universal point-cycle operator, compatible across exponents.
A natural map from the negative twist of any torsion sheaf on the line to
the compact degree-two target on the base, epi on a lisse locus. -/
structure PointCycle (π : X ⟶ Y) (h : InvertibleOn X ℓ) where
  act (n : ℕ) {F : Sh etale X} (hF : F.Killed (ℓ^(n+1))) :
    (NegTwist (h.pow (n+1)) F).Hom ((F.image π 2).pull π)
  natural (n : ℕ) {F G : Sh etale X} (hF : F.Killed (ℓ^(n+1))) (hG : G.Killed (ℓ^(n+1)))
    (a : F.Hom G) :
    (act n hG).comp (NegTwist.map (h.pow _) a) =
      ((a.image π 2).pull π).comp (act n hF)
  step (n : ℕ) {F : Sh etale X} (hF : F.Killed (ℓ^(n+1))) :
    (act (n+1) (hF.dvd (pow_dvd_pow ℓ (Nat.le_succ _)))).comp
      (NegTwist.pre (h.pow _) (h.pow _) F (pow_dvd_pow ℓ (Nat.le_succ _))) = act n hF
  onto (n : ℕ) {F : Sh etale X} (hF : F.Killed (ℓ^(n+1)))
    {U : Spc} {u : U ⟶ X} (hu : OpenImm u) (hl : (F.pull u).FinLisse) :
    ((act n hF).pull u).Surjective

class UniversalCycle : Prop where
  get {Y : Spc} [IsScheme Y] {ℓ : ℕ} [Fact ℓ.Prime] (h : InvertibleOn Y ℓ) :
    Nonempty (PointCycle (Lyn.π Y) (h.pull (Lyn.π Y)))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
