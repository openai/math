module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Project

/-!
# Projection via epimorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {X X' : C} {f : Mor X X'} (hf : f.Epic)

namespace RankProjection

/-- Projection via an epi. -/
def ofEpic (hf : f.Epic) : RankProjection (Sb X) (Sb X') where
  map := f.push
  comap := f.pull
  gc := f.gc
  mc := hf.push_pull
  cm x := by rw [f.pull_push, f.pull_bot]
  rc y := by
    rw [f.pull_bot, Sb.rk_eq, Length.sb_pull, hf.range, inf_top_eq]
    rfl

@[simp] theorem ofEpic_map : (ofEpic hf).map = f.push := rfl

@[simp] theorem ofEpic_comap : (ofEpic hf).comap = f.pull := rfl

end RankProjection

namespace ScorePair

variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D]
    {Y Y' : D} {g : Mor Y Y'}

theorem cut.ofEpic (hf : f.Epic) (hg : g.Epic) {P : ScorePair (Sb X) (Sb Y)}
    (h : P.cut f.ker g.ker) :
    P.cut ((RankProjection.ofEpic hf).comap ⊥) ((RankProjection.ofEpic hg).comap ⊥) := by
  simpa using h

end ScorePair
end OAI.NumberTheory.Langlands.ArithmeticIntersections
