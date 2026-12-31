module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ruby
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.See
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RubyCage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.EyeLaws.EyeOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic

/-!
# Radix action on observations
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

namespace RubyLaws

variable [R.NeutralTensor] {F : Filter (Profile G)} {r : ℝ}
    (hl : l.RubyLaws F r) {p q : Nat.Primes} {w u v : ℝ}
    {X : R.C} {S : Sb X}

include hl

theorem obs_push (hp : p ∈ t.uses) (hw : 0 < w) (hu : w ≤ u)
    {U} (h : l.source.Obs F w S U) :
    l.source.Obs F u S ((t.radT p w u ▷ₐ X).push U) := by
  have hn := hl.tape.neutral (hw.le.trans hu)
  have hm := hn.obj.tensor h.ambient
  refine ⟨hn, h.ambient, h.neutral.push hm _, fun ε he => ?_⟩
  have kn := h.whole.ker hm (t.radT p w u ▷ₐ X)
  filter_upwards [hl.red hp hw hu, h.owes ε he] with f hr hf
  exact (hf.push _ f.moment_nonneg (h.neutral.inf kn h.whole)).mono (hr.push_cage_le S) le_rfl

theorem obs_pair (hp : p ∈ t.uses) (hq : q ∈ t.uses) (hne : p ≠ q)
    (hw : 0 < w) (hu : w ≤ u) (hv : w ≤ v)
    {U V} (h : l.source.Obs F u S U) (g : l.source.Obs F v S V) :
    l.source.Obs F w S ((t.radT p w u ▷ₐ X).pull U ⊓ (t.radT q w v ▷ₐ X).pull V) := by
  have hn := hl.tape.neutral hw.le
  have hm := hn.obj.tensor h.ambient
  have a := h.neutral.pull h.whole hm (t.radT p w u ▷ₐ X)
  have b := g.neutral.pull g.whole hm (t.radT q w v ▷ₐ X)
  refine ⟨hn, h.ambient, a.inf b hm, fun ε he => ?_⟩
  filter_upwards [hl.pull_cage_pair hp hq hne hw hu hv S,
    h.owes _ (half_pos he), g.owes _ (half_pos he)] with f hr hf gf
  have n := f.moment_nonneg
  have := (hf.pull _ n h.neutral).inf (gf.pull _ n g.neutral) n (a.sup b hm)
  rwa [hr, ← mul_add, add_halves] at this

variable (vis : l.source.Vision F) (hx : NeutralObj X)

include vis hx

theorem push_eye_le (hp : p ∈ t.uses) (hw : 0 < w) (hu : w ≤ u) (S : Sb X) :
    (t.radT p w u ▷ₐ X).push (l.source.eye F w S) ≤ l.source.eye F u S :=
  ((vis.law (hw.trans_le hu)).greatest hx S).2
    (hl.obs_push hp hw hu ((vis.law hw).obs hx S))

theorem pull_eye_pair (hp : p ∈ t.uses) (hq : q ∈ t.uses) (hne : p ≠ q)
    (hw : 0 < w) (hu : w ≤ u) (hv : w ≤ v) (S : Sb X) :
    (t.radT p w u ▷ₐ X).pull (l.source.eye F u S) ⊓
      (t.radT q w v ▷ₐ X).pull (l.source.eye F v S) = l.source.eye F w S :=
  le_antisymm (((vis.law hw).greatest hx S).2 (hl.obs_pair hp hq hne hw hu hv
    ((vis.law (hw.trans_le hu)).obs hx S)
    ((vis.law (hw.trans_le hv)).obs hx S)))
    (le_inf (Mor.push_le_iff.mp (hl.push_eye_le vis hx hp hw hu S))
      (Mor.push_le_iff.mp (hl.push_eye_le vis hx hq hw hv S)))

end RubyLaws
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
