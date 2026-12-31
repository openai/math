module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.HopBuild
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.IxSubdiv

/-!
# Existence of hops
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader

open Local Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Shader p ι} {g : Gleam p W (tack K)}

public theorem Good.hops (good : S.Good) (vic : g.Vicinal) : S.Hops g := by
  exact Inlay.hops (@Gap.ix_subdiv p _) good vic

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
