module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear.Detour
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Song
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI

/-!
# Confidence along hierarchical slots only

Horizontal sensor seam; unlike the final Audience statement, it tests
only on widely spread positive lags, and in a fixed order of spacing.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Compression Filter Audition

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable (f : Festival B P R) (g : Config F) (S : Finset Nat.Primes)

def Preview (m : Micro) (J : Type) [Fintype J] [DecidableEq J] : Prop :=
  ∀ {M : Lab finiteKit} {k : ℝ} {z : Msg g.setup.Main Unit M}, RipeAt m k z →
    ∀ {b : g.setup.Ledger J} {c}, b.OK S → b.Static c →
    ∀ (j : ℝ) (w : PosReal),
    ∃ x : ((T.levelLock S).prod (Option J)).Flag (f.rep.wire (R w M)),
      (bandstand T f g S).airy _ w x ∧
      ∀ d ∈ crowd T f g S, ∀ {t : d.scope.Stop J} {c'} {a},
        b.At t c c' → (∀ i, rep T g (a i) (t.x i)) →
        (∀ u, (b.song t c c' j (arguments u)).Bounded k) →
          d.ear.Hinted m w z (b.song t c c' j ∘ arguments) a x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
