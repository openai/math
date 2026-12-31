module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Intervals
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArrowDescent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Exact descent, including for codes (`fc:C:cylinder`, `fc:lev:descent`)

Use in horizontal categories, i.e. resolutions of single-level or tower
systems, also tower invariants under subgroups of the fiber group.
They are attained (see `FundamentalCurve.Intervals`), and realization in the ambient base
is cut-exact (resolution validity). No good-resolution properties needed.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac
open WireSys Bundle

variable {R S : Arith} {m : Map R S}

namespace Map.CutExact

variable [ChargeTensorAPI] [S.Ambient] {A B W : R.Bundle}

/-- Reflect rationality through a nonzero spectator. -/
public theorem rational_of_extend (h : m.CutExact) (hw : 0 < W.rank)
    (p : A.Cut) (hp : (A.tensor W).Rational ((tRight W.gen).sub p)) :
    A.Rational p := by
  by_contra hn
  have p0 : (m.bundle A).d (m.g.sub p) = ⊥ := by rw [h, d_eq_bot]; exact hn
  apply d_ne_bot.mpr hp
  rw [← Sb.tensor_top, ← h, ← d_form, ← m.form_bundle,
    ← tensor_form, m.form_tensor, m.form_bundle, m.form_bundle,
    tensor_form]
  have e := m.gT.sub_tensor m.exactG.rightExact p (⊤ : Sb W.gen)
  erw [e, Form.d_reframe_push, d_form, d_tensor_all, p0, AF.sub_top]
  rw [Sb.rk_top]
  have hw' : 0 < len S.G (m.gT W.gen) := by
    change 0 < S.rank (m.g W.gen)
    rwa [m.rank_eq]
  rw [EReal.bot_mul_coe_of_pos hw', EReal.bot_add]

public theorem rat_of_extend (h : m.CutExact) (hw : 0 < W.rank)
    (f : Mor A.gen B.gen)
    (hf : (A.tensor W).Rat (B.tensor W) (f ⊗ₐ aid W.gen)) :
    A.Rat B f := by
  apply h.rational_of_extend hw
  change ((A.tensor W).bip (B.tensor W)).Rational
    ((tRight W.gen).map f).graph at hf
  rw [← d_ne_bot, ← d_form, ← AF.sub_graph, ← bip_form, ← tensor_form, ← tensor_form,
    ← Form.reframe_bipTensor, Form.d_reframe_push] at hf
  rwa [← d_ne_bot, ← d_form, ← tensor_form, ← bip_form]

end Map.CutExact

/-- Unique descent to subobjects/arrows; and rationality retained. -/
public structure ExactCylinder (R : Arith) : Prop where
  cuts {X W : R.G} (hw : 0 < R.rank W) (u : Sb (X ⊗ₒ W))
    (hu : (tSwapRight X W W).hom.push ((tRight W).sub u) = (tRight W).sub u) :
    ∃! v, (tRight W).sub v = u
  arrows {X Y W : R.G} (hw : 0 < R.rank W) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W))
    (hf : f ⊗ₐ aid W ≫ₐ (tSwapRight Y W W).hom =
      (tSwapRight X W W).hom ≫ₐ f ⊗ₐ aid W) :
    ∃! g, g ⊗ₐ aid W = f
  rational {A W : R.Bundle} (hw : 0 < W.rank) (p : A.Cut)
    (hp : (A.tensor W).Rational ((tRight W.gen).sub p)) : A.Rational p
  rat {A B W : R.Bundle} (hw : 0 < W.rank) (f : Mor A.gen B.gen)
    (hf : (A.tensor W).Rat (B.tensor W) (f ⊗ₐ aid W.gen)) : A.Rat B f

public theorem Map.CutExact.cylinder [ChargeTensorAPI] [S.Ambient]
    [(ofCategory R.G).Attained] (h : m.CutExact) : R.ExactCylinder where
  arrows {_ _ W} hw := descend_arrow (W := W) hw
  rational := h.rational_of_extend
  rat := h.rat_of_extend
  cuts {X W} hw u hu := by
    change 0 < len R.G W at hw
    obtain ⟨v, hv⟩ := descend_cut hw u hu
    have hf : (tRight W).Faithful := faithful_tRight (fun hz => hw.ne' ((len R.G).isZero hz))
    exact ⟨v, hv, fun _ hw' => hf.sub_injective (Eq.trans hw' hv.symm)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys

public theorem cylinder [ChargeTensorAPI] [HaveTiltTrick] [WireIntervalAPI]
    (B : Base) [B.Valid] [B.R.NeutralTensor]
    (U : B.R.wires.Sub) [U.sys.Attained] (c : Bool) :
    (U.horiz c).R.ExactCylinder := by
  have : (ofCategory (U.horiz c).R.G).Attained := WireIntervalAPI.attained B U c
  exact Map.CutExact.cylinder (S := B.R) (WireIntervalAPI.valid B U c).cutExact

end OAI.NumberTheory.Langlands.FundamentalCurve
