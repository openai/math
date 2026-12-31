module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.BlochKato.World.Basic
public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload

/-!
# Scalar affine price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open Analysis.Langlands

open ArithmeticIntersections Packet Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)


open Filter Square Topology

variable {M : Age.Score (C.G n)} [Stabilization]

lemma scalarLaw (h : Tallies M W.stage.slots.number) (i) :
    Motif.ScalarLaw W.stage i := by
  intro f hf hfc
  refine ⟨M.Q f - f.H * f.V, fun Q fr gt => ?_⟩
  have e := (Stabilization.priced W.stage W.full.indisc).tendsto_height fr f.jordan_toProfile
  rw [Age.mass_toProfile hfc hf] at e
  have g := ENNReal.tendsto_ofReal (h f hf hfc _ gt)
  rw [tendsto_nhds_unique e g, ENNReal.toReal_ofReal
    (add_nonneg (mul_nonneg (sub_nonneg.mpr gt.le) (Age.V_nonneg hf)) (M.Q_nonneg _))]
  exact ⟨ENNReal.ofReal_lt_top, by ring⟩

lemma motifLaw [Motif.Pricing] (h : Tallies M W.stage.slots.number) (i) :
    Motif.Law W.stage i :=
  Motif.Pricing.law _ _ W.full.indisc W.full.sat.sat (W.scalarLaw h i)

end OAI.NumberTheory.Langlands.BlochKato.World
