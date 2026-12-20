module

public import OAI.NumberTheory.BSD.Prob.Label.UltraDefs
public import OAI.NumberTheory.BSD.C04.RLim.Basic

/-! Rank ultralimits satisfy the hypotheses of weak label limits. -/

public section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]

lemma RLim.cutTransfer (r : RLim U k L M) : CutTransfer r.lim where
  bot := r.lim_bot
  top := r.lim_top
  inf := r.lim_inf
  sup := r.lim_sup

lemma RLim.cutLimit (r : RLim U k L M) : CutLimit U k r.lim :=
  ⟨r.cutTransfer, r.nonneg, r.tendsto_len⟩

end OAI.NumberTheory.BSD
