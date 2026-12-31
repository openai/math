module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairStable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.StockTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Salvage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.JobsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Routing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel.ClosingTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DuoCost.Cost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.CapsTheorem

/-!
# Issuing kernel prices.

Thin assembly of the pricing proof. Inputs:
tables, pair pricing asymptotics, envelope, ordinary tensor geometry and curvature.
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Probability.Langlands

open scoped Ac NNReal
open Prism PairTest
open Tensor (Format)

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

private lemma projection (pi : PiComposeAPI) (lists : ListedMarket w)
    (sc : (market w).ScoreLaw w.k.good) (cheap : (market w).score.Cheap) :
    Projection w (market w).score.ordinary := by
  have law := sc.law.ordinary_law cheap
  refine ⟨pi law, law, lists, contracts w, ?_, sc.law.ordinary_width, ?_, ?_⟩
  · intro _ _ F q
    rw [sc.law.ordinary_eval]
    exact sc.unscored (allowedQuant _)
  · intro _ _ F q h
    rw [sc.law.ordinary_eval, sc.law.ordinary_eval]
    exact sc.law.translate (F := F) (allowedQuant q) h
  · intro L _ _ W h
    rw [sc.law.ordinary_eval,sc.law.ordinary_width]
    simpa only [Price.quoteRat,one_smul] using sc.law.diag (L := L) W h

variable (row : RowPriceTheorem) (stable : StablePriceTheorem)
include row stable

private lemma calibrate (lists : ListedMarket w)
    (sc : (market w).ScoreLaw w.k.good) (du : HasDuels w.t w.k w.b.obs)
    {X Y : C} (hX : w.k.good X) (hY : w.k.good Y)
    {s u : ℝ} (h : s ≤ u) (c d : ℝ≥0) (f : Mor X Y) :
    (market w).score.cost (.leaf X s c) (.leaf Y u d) f =
      thermal (w.b.obs.base.law (.leaf X c) (.leaf Y d) f) (u-s) := by
  have ha : Allowed w.k.good (.leaf X 0 c) (.leaf Y (u-s) d)
      (Format.triv (X := H × ℝ)) 0 (fun _ : Unit => f) :=
    ⟨fun _ => hX, fun _ => hY, .const 0, fun _ => .forward fun _ _ => sub_nonneg.mpr h⟩
  have tr := sc.law.translate ha s
  have et : (Format.triv (α := Unit)).map (fun x : H × ℝ => (x.1,x.2+s)) =
      Format.triv := by ext; simp
  rw [et,sc.unscored ha] at tr
  change (market w).score.cost (.leaf X (0+s) c) (.leaf Y (u-s+s) d) f = _ at tr
  rw [zero_add, sub_add_cancel] at tr
  exact tr.trans (DuoCost.market_pair c d (u-s) f row stable lists du hX hY (sub_nonneg.mpr h))

variable (geom : KitGeom) (pi : PiComposeAPI) [Tables] [EnvelopeAPI]
include geom pi

private lemma issued (w : World I C H) (du : HasDuels w.t w.k w.b.obs) :
    Issued (stock w.t w.g) w.t w.g w.k w.b (market w) ∧
    Quantitative w.t w.g w.b (market w) := by
  have := Tables.law w
  have caps := uniformCaps routes w.t w.k w.g
  have lists : ListedMarket w := listedMarket caps.capped
  have free := freeCap w
  have raw := market_raw lists (contracts w) (routes w) (Duel.closePorts du (routes w))
    free (discard lists (auditJobs w))
  have sc := raw.score
  have cheap := market_cheap lists free raw sc
  have pr := projection pi lists sc cheap
  refine ⟨⟨stock_cert w caps (auditJobs w), raw, sc, cheap,
    calibrate row stable lists sc du, (fun c _ _ h => pr.cone_width geom c h),
    (fun c _ _ h => pr.opposed geom c h)⟩,
    ⟨pr.curved geom, (fun c _ _ h => pr.rigidity geom c h)⟩⟩

public theorem mkKernelPlusAPI : KernelPlusAPI where
  issue t g := by
    refine ⟨stock t g, stock_certified t g, ?_⟩
    intro C _ _ k b law wire du
    exact ⟨_,issued row stable geom pi ⟨t,k,g,b,law,wire⟩ du⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
