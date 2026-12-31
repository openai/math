module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI

/-!
# Resonance and full Reed synchronization project together
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open RankProjection (ofEpic)

theorem resonate [ResonanceTheory]
    {R : Arith} [Arith.Coherent R] [Arith.Complete R]
    {K : GField} {A : Palette R K} {w : FinPlace K → ℝ}
    {S : AR w} {X X' : S.C} {Y Y' : R.Bundle}
    {P : ScorePair (Sb (S.gen X)) Y.Cut} (h : P.Resonant S X A Y)
    (hS : S.Flat) (hs : ∀ v, (A.spec v).Good)
    (hY : Y.Neutral) (hY' : Y'.Neutral)
    {p : Mor (S.gen X) (S.gen X')} {q : Mor Y.gen Y'.gen}
    (hp : p.Epic) (hq : q.Epic)
    (ip : ∃ f : Mor X X', S.gen.map f = p)
    (iq : ∃ g : Mor Y.obj Y'.obj, g.Epic ∧ Y.map Y' g = q)
    (ker : P.cut p.ker q.ker)
    {F : GField} {D : Reed F (Sb (S.gen X))} {D' : Reed F (Sb (S.gen X'))}
    {E : Reed F Y.Cut} {E' : Reed F Y'.Cut}
    (sync : D.Sync E P)
    {a u b v c t : ℝ}
    (hD : D.Valid a u) (hE : E.Full b v) (hD' : D'.Valid c t)
    {i : Ix} (hi : 0 ≤ i) (step : D.Steps D' i p.push)
    (proj : E' = E.project i q.push) :
    ∃ P' : ScorePair (Sb (S.gen X')) Y'.Cut, P'.ratio = P.ratio ∧
      P'.Resonant S X' A Y' ∧ E'.Full (P'.ratio * c) t ∧ D'.Sync E' P' := by
  rw [proj]
  exact ⟨P.project (ofEpic hp) (ofEpic hq) (ker.ofEpic hp hq), rfl, h.project hS hs hY hY' hp hq ip iq ker,
    sync.project_full hD hE hD' hi (ofEpic hp) (ofEpic hq) step (ker.ofEpic hp hq)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
