module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Point
public import OAI.NumberTheory.Langlands.Valid

/-!
# Sufficient condition for the majority-point criterion

Interface separating the realization (frame-building) side from
the toric return and extraction arguments.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

/-- For each valid sector shirt with the indicated split-prime supply,
there is a point for the majority criterion with at least as many
conjugates as sectors. -/
class FrameSuffices : Prop where
  point {B : Base} [B.Valid] [B.R.Coherent]
    {G : Type} [Fintype G] [Nonempty G] {L : ℝ} {Y : Yard B L}
    {s : Shirt Y G} :
    s.Valid → Pulse s.split s.g → Toric.Point (Nat.card G) s.ray.r s.split

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
