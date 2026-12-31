module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Jewel
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.Carousel

/-!
# Paying unary demands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script Filter
attribute [local instance] scriptScalar tensorScalar stageSea openSea

variable [Division] [TorsionData] [TorsionLaws] [Phases] [PencilExtension.{0}]
  [HaveManyScalars] [HaveDiffuse] [Framed.FlatProductLaw]

theorem paid
    [Division.Laws] [PhaseLaws] [UnaryLaws]
    [PennantAPI] [SetupPricesAPI] [Jet.SetupAPI] [HaveEdgeGeometry]
    [ParadeAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI] :
    Jewel := by
  intro _ B _ T _ _ _ _ R _ book d _ χ hc D g δ hδ I _ x y safe m _ ε he F J _ S
  obtain ⟨L,_,h⟩ := season D.q D.width_pos
  have H := eventually_all.mpr fun i =>
    g.invoice book hc (safe i).1.1 (safe i).2.1.1 (safe i).2.2.1 m h he
  obtain ⟨s,w,f,n,k,⟨t,r⟩,small⟩ := (H.and (h.gentle.and (h.narrow.and
    ((h.n.eventually (eventually_gt_atTop 0)).and
      ((h.tiny D.width_pos).and (h.t.eventually (gt_mem_nhds zero_lt_one))))))).exists
  obtain ⟨p,mk,cork,c,sharp⟩ := g.carousel (g.prices book.toTariffs) s f n k t (le_of_lt small) r F S
  have eq : len _ p.platen.D = s.t (Pole.width D.M) := g.strip_rk t.le (le_of_lt small)
  exact ⟨_,t.trans_eq eq.symm,eq.le.trans (le_of_lt small),⟨c hδ,fun i =>
    p.focused mk cork (w i)⟩,sharp⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
