module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.UniformBounds
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorCriterion
import OAI.AlgebraicGeometry.ZilberPink.Period.FormPair

/-!
# Adjoining a Tate coordinate
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

def tate {H : Hall} (j : EmbeddingReturn H) : TangentData Unit :=
  ⟨j.shot (.tate _ _ 1),fun _ => -1,fun _ => -2,0⟩

section

variable (X : SystemData)

abbrev withTate : SystemData := ⟨X.i,X.X.plusTate⟩

def forgetTate : Branch (withTate X) X where
  cut := id
  send := id
  jump := id
  fields := le_rfl
  pos _ := rfl
  here _ h := h
  spec _ := ⟨rfl,rfl,rfl⟩

lemma atTangent_withTate (x j v) :
    (atTangent X x j v).sum (tate j) = atTangent (withTate X) x j v := by
  simp only [atTangent,TangentData.sum,tate]
  congr 1
  · exact (j.shot_sum ..).symm
  · let J : Form X.i Unit := 0
    change _ = (X.X.ω.sum J).atVec (X.X.place x) v
    rw [Form.sum_atVec]
    have z : J.atVec (X.X.place x) v = 0 := by simp [J,Form.atVec]
    rw [z]
end

variable [Tangent.Current]

section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]

abbrev Arm (X Y : InternalSystem) := ★(Branch X Y)

abbrev JumpContext.line {S : Scale} {X : InternalSystem} (g : JumpContext S X) : TangentFamily S Ix.unit :=
  fun p _ => ✧(tate ⬡(g.j p))

def TateRealization (X : InternalSystem) (t : Prop) (d : ℕ) : Prop :=
  ∀ (S : Scale) [Giant S.k] (c : DiscChoices S) (g : JumpContext S X),
    RealizableFamily (gaugeExponent S c) g.low d g.root ∧
    (t → RealizableFamily (gaugeExponent S c) g.low d g.line)

end

lemma tate_realization : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {X : InternalSystem} {t d}, TateRealization X t d →
    RealizableData X ∧ (t → RealizableData ☆(withTate X)) := by
  eventually M =>
  intro _ _ X t d h
  constructor
  · intro _ _; exact ⟨d,fun S _ c g => (h S c g).1⟩
  · intro ht _ _
    refine ⟨d,fun S _ c g => ?_⟩
    obtain ⟨b,e⟩ : ∃ b : Arm ☆(withTate X) X, ☆(b = forgetTate X) := by
      transfer; exact ⟨_,rfl⟩
    obtain ⟨u,cu⟩ := ‡child g b
    have q := h S c u
    have := ‡indexWorld
    have := c.localComparison
    refine (‡pass (‡realizable_sum q.1 (q.2 ht)) ⟨?_,?_⟩).weaken cu.low le_rfl
    · transfer; rfl
    · intro p D
      have hu := cu.move p D
      transfer +merge [hu,e]
      rw [hu.1,hu.2.1,hu.2.2,e]
      exact heq_of_eq (atTangent_withTate X ..)

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
