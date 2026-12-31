module

public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.Frames
public import OAI.NumberTheory.Langlands.AG.SmoothModel

/-!
# Perfected approximations

An equivariant vector bundle offers *approximations* if for any equivariant
line twist and any n, the space of spanning n-tuples (perfected) has free
action with smooth quotient. Here smooth means perfected QP, with a smooth
pure-dimensional model.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace GD

open Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {X : Space k} {G : GD X}

/-- Free, with a smooth quotient and Zariski-local sections. -/
def Free (G : GD X) : Prop :=
  ∃ (W : Space k) (_ : PerfectLocal p W) (d : ℕ) (q : X ⟶ W),
    SmoothModel p W d ∧ ZarSurj q ∧ IsPullback G.src G.tgt q q

/-- Free and smooth on the perfected space of spanning tuples. -/
def FreeSmooth (M : EQC G) (n : ℕ) : Prop :=
  ∃ (Y : Space k) (_ : Zariski Y) (_ : PerfectLocal p Y)
    (b : Y ⟶ M.val.frames n) (P : G.Action (b ≫ M.val.framesProj n)),
    PerfectEquiv p b ∧ P.Equivariant (M.framesAction n) G.refl b ∧ Free p P.gd

/-- M offers approximations. -/
def Approximate (M : EQC G) : Prop :=
  (∃ r, M.val.HasRank r) ∧
  ∀ (L : ELine G) (n : ℕ), FreeSmooth p (M.tensor L.sheaf) n

def Approximable (G : GD X) : Prop :=
  ∃ M : EQC G, Approximate p M

end GD
end OAI.NumberTheory.Langlands.AG
