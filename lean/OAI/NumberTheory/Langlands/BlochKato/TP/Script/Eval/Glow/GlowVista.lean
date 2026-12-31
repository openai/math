module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Vista.RollShapes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowGlobal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.StageSea

/-!
# The unary-enabled glow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script Generic
open scoped Ac

attribute [local instance] scriptScalar tensorScalar stageSea

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {χ : Chime T.K d} [SecondCountableTopology T.K]
variable [PriorAPI] [TorsionData] [TorsionLaws] [PencilExtension.{0}] [Phases]

namespace Glow
variable {D : Desire T} (g : Glow D.q χ (Pole.width D.M))

def vista {δ : ℝ} (hδ : 0 < δ) :
    Vista (D.raw g.master) (Safe D δ) (fun l => l.Valid ∧ l.cost χ.weight < δ) g.hue where
  E := g.master.prior (δ • Pole.pin T.K Pin.H)
  inside _ h := g.master.prior_anti (by rw [g.width]; exact D.width_pos.le)
    (Pole.valid_pin_H.smul hδ.le) h.1.valid h.2
  size := by
    change 0 < len _ g.master.space
    have hp : 0 < g.master.w := by rw [g.width]; exact D.width_pos
    rw [← Sb.rk_top, g.master.top_rk hp.le]
    exact hp

variable [HaveManyScalars] [HaveDiffuse] [Framed.FlatProductLaw]
attribute [local instance] openSea

def Silvered : Prop :=
  ∀ {δ : ℝ} (hδ : 0 < δ), (g.vista hδ).Ready

variable [Division.Laws] [PhaseLaws] [UnaryLaws]

lemma gild (r : Generic.Results) (h : g.Silvered) : g.Gilded := by
  have := deckLengths g.master
  intro m δ hδ _ _ _ _ req fit p u hp hu both l hl ε hε
  exact (h hδ).test r m req fit p u hp hu both hl ε hε

end Glow

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
