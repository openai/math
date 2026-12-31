module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData.Access
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lamps
public import OAI.NumberTheory.Langlands.FundamentalCurve.DeletionLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.UnaryRestrict

/-!
# Support property on a finite-prime region
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData
open Shadow Sites

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W} {d : Model k P}
  {E : Nat.Primes → Type} {D : StageData E A d} {R : G.Region}
variable (c : D.circles.Total R)

local notation "s" => D.sc.restrict R
local notation "U" => fun p => Marks.patch (D.complete.umarks (zero _) (D.sc.restrict R))
  (TopologicalSpace.Compacts.mk _ (c.compactFiber p))

theorem escapes (has : ∀ p, ∃ q : R.set, D.circles.over p (A.inc q.val))
    [G.Top] [A.Top] [D.sc.Regular] [Scores.Gates d (s)]
    [Scores.Torch d (s)] [(s).LongView] [(s).Compactifies]
    (g : D.Good) : Escapes (U) := by
  have loc := g.localizes c
  have : Scores.Play (D.scope.models Set.univ (zero _)) (s) :=
    inferInstanceAs (Scores.Play d _)
  have ca : Candle R (U) := by
    intro p
    have f : (Set.univ \ ({p}ᶜ : Retained)).Finite := by simp
    obtain ⟨x,h⟩ := g.door c f
    obtain ⟨t,pos,d⟩ := h.pos p (by simp)
    refine ⟨x,?_,t,pos,fun q => d _⟩
    have eq : (⟨_,c.compactFiber p⟩ : TopologicalSpace.Compacts _) =
        ⟨_, c.compactPart f⟩ := by
      ext q
      change D.circles.over _ _ ↔ q ∈ D.circles.part _ _
      simp [Circles.part]
    dsimp only
    rw [eq]
    unfold Marks.patch Marks.m
    rw [Display.Eqn.patch_on, loc.umarks_on]
    exact h.patch c f g (Set.subset_univ _)
  have all := loc.umarks_chart.reach
  refine ⟨fun p X => ?_, fun I V meet single X t keep => ?_⟩
  · obtain ⟨f⟩ := all X
    obtain ⟨a,e,-⟩ := ca p
    exact ⟨_, by rw [← ((U) p).map f,e,preimage_basicOpen]⟩
  · have ne : (D.Lives R I.val).Nonempty := by
      obtain ⟨p,hp⟩ := (Set.infinite_univ.sdiff I.property).nonempty
      obtain ⟨q,hq⟩ := has p
      exact ⟨q,p,not_not.mp hp.2,hq⟩
    obtain ⟨f⟩ := all X
    rw [← V.map f, mem_preimage]
    have i p hp := keep p hp
    simp_rw [← fun p => ((U) p).map f, mem_preimage] at i
    obtain ⟨_,_,ht,e⟩ := single _ _ i
    exact ignite c ca g ne I.property V meet i ht e

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard Shape Filter

variable {B : Base} [B.R.NeutralTensor]

variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

theorem lamps [T.low.ExtraScores] [T.low.score.Gates B.model]
    [Scores.Torch B.model T.low.score]
    (i : T.IndexStage) (n : ∀ I, Narrow (T.canvas.span.obj ⟨Shape.right I⟩)) :
    Lamps T.canvas.span := by
  have : (T.low.score.restrict T.low.finitePlaces).Tail :=
    Scores.restrict_tail _ T.low.properFinite
  exact ⟨⟨_,i,@StageData.escapes _ _ _ _ _ _ B.model _ T.right T.low.finitePlaces
    T.low.finite_total T.low.finite_has
    (inferInstanceAs T.low.ground.Top) (inferInstanceAs T.low.arena.Top)
    (inferInstanceAs T.low.score.Regular)
    (inferInstanceAs ((T.low.score.restrict T.low.finitePlaces).Gates B.model))
    (inferInstanceAs ((T.low.score.restrict T.low.finitePlaces).Torch B.model))
    (inferInstanceAs (T.low.score.restrict T.low.finitePlaces).LongView)
    (inferInstanceAs (T.low.score.restrict T.low.finitePlaces).Compactifies)
    (Fabric.good (T := T))⟩, n⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
