module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes
public import OAI.NumberTheory.Langlands.Valid

/-!
# The toric return theorem

Statement `fc:component:return:return`, with frame hypotheses as
reformulated here (see also `FrameSource.ComponentFrameSource`).
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Toric OC

class FrameReturn : Prop where
  returns {B : Base} [B.Valid] [B.R.Coherent]
    {scale} (r : Realization scale B)
    {G : Type} [Fintype G] [Nonempty G] {L : ℝ} {Y : Yard B L} {s : Shirt Y G} :
    s.Valid → Pulse s.split s.g →
    ReturnI (axes r) s.ray s.split ∧ ReturnII (axes r) (brackets r) s.ray s.split

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
