module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Local Artin law on emitter colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem emitter_artin {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    {L : ℝ} {t : ETape B.P L} {F} {c : t.Color F}
    (h : c.Clustered (B.pal F)) {p} (hp : p ∈ (B.artin F).retained) :
    c.LocalAt p ((B.artin F).h p) := by
  apply h.unramified p _ ((notMem_ramPrimes F p).mp hp)
  intro v _ e he
  rw [B.artin_h, B.sector_eq_iff.mpr he]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
