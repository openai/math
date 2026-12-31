module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Bridge
public import OAI.NumberTheory.Langlands.WireSys.Discrepancy

/-!
# Preserving named cuts in a lex upgrade

Version of the common-factor argument retaining a family of "seeds".
For use in LAND. No degrees needed here; see also the more sophisticated
arithmetic arguments in `Elim`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

open scoped Ac

variable {C : Ac.{0}} [Tensor C]

/-- A wire system with named seeds. -/
structure Planted (J : C → Type) extends WireSys C where
  seed {X : C} : J X → toWireSys.pred X

variable {J : C → Type}

/-- Balanced diagram transfer: ranks, diamonds, incidences and cylinders. -/
structure Respects (S T : Planted J) : Prop where
  rank {X} (i : J X) : rk (T.seed i) = rk (S.seed i)
  diamond {X} (i j l u : J X)
    (meet : S.seed i ⊓ S.seed j = S.seed l)
    (join : S.seed i ⊔ S.seed j = S.seed u) :
    T.seed i ⊓ T.seed j = T.seed l ∧ T.seed i ⊔ T.seed j = T.seed u
  sends {X Y} (f : Mor X Y) (i : J X) (j : J Y)
    (h : S.map f (S.seed i) ≤ S.seed j) : T.map f (T.seed i) ≤ T.seed j
  cyl {X Y} (i : J X) (j : J (X ⊗ₒ Y)) (h : S.ten.cyl Y (S.seed i) = S.seed j) :
    T.ten.cyl Y (T.seed i) = T.seed j
  lcyl {X Y} (i : J Y) (j : J (X ⊗ₒ Y)) (h : S.ten.lcyl X (S.seed i) = S.seed j) :
    T.ten.lcyl X (T.seed i) = T.seed j

theorem Respects.refl (S : Planted J) : Respects S S where
  rank _ := rfl
  diamond _ _ _ _ := And.intro
  sends _ _ _ := id
  cyl _ _ := id
  lcyl _ _ := id

theorem Respects.trans {S T U : Planted J} (a : Respects S T) (b : Respects T U) :
    Respects S U where
  rank i := (b.rank i).trans (a.rank i)
  diamond _ _ _ _ p q := (a.diamond _ _ _ _ p q).elim (b.diamond _ _ _ _)
  sends f i j h := b.sends f i j (a.sends f i j h)
  cyl i j h := b.cyl i j (a.cyl i j h)
  lcyl i j h := b.lcyl i j (a.lcyl i j h)

/-- Upgrade semistable seeds to an independent system. -/
def UpgradeSeeds : Prop :=
  ∀ (C : Ac.{0}) [Tensor C] (mass : C → ℝ) (marks : Set (Mark C))
    (J : C → Type) (S : Planted J),
    S.toWireSys ∈ trials mass marks →
    (∀ {X} (i : J X), S.Semiflat (S.seed i)) →
    (∀ {X Y} (i : J X) (j : J Y), S.discrepancy (S.seed i) (S.seed j) = 0) →
    ∃ T : Planted J, T.toWireSys ∈ trials mass marks ∧ T.Independent ∧ Respects S T

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
