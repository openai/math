module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf.Literacy
public import OAI.NumberTheory.Langlands.EN.Atlas
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-! # Standard shelf from any entropy world at ordinary rates -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf

open EN Arrows

variable {o : OrdFrame} {I : Type} [EmAtlasTheorem] [AtlasTheorem]
    (W : World o.kit I) [GoodWorld W] (hr : RatesOK W.gen o.plan.N) (hp : ∀ v, 0 < W.wt v)

local notation "A" => W.atlas o.plan hr hp

abbrev front := (emScene W.gen o.plan hr).indicators
abbrev back (v : I) := (emScene (W.loc v) o.plan (hr.solar (W.sun v))).windows

def stock : Shelf W (A).ar (AF.id o.plan.rows) where
  face := reading (front W hr).lens
  page v a b := reading ((back W hr v).lens a b)

theorem stock_valid : (stock W hr hp).Valid (A).stationary where
  face := accurate_face (front W hr)
  page v := accurate_page (back W hr v)
  flat := (W.flat_atlas _ hr hp).ar.d_top
  tick w v _ _ _ x := (congrArg Em.state ((back W hr v).readWire_move w _ x)).symm
  change w v := page_change (back W hr v) w
  height w x := by
    change W.height ((front W hr).lens.readWire w x).state = _
    rw [Scene.Lens.state_readWire,WorldLaw.height_push]
    exact (neg_neg _).symm
  sp w v a b x := by
    symm
    unfold stock
    dsimp only [reading]
    rw [Scene.Lens.state_readWire,Scene.Lens.state_readWire,← push_dilate,
      (W.sun v).map_push,← push_warm]
    congr 1
    refine (congrArg Em.state ((A).read_sp (front W hr) (back W hr)
      v (X := w.row) x a b)).trans ?_
    rw [Em.state_shift,← Em.state_dilate]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf
