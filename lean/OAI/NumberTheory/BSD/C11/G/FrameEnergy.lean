module
public import OAI.NumberTheory.BSD.C11.G.Scene
public import OAI.NumberTheory.BSD.C11.G.Balanced
public import OAI.NumberTheory.BSD.C11.H.W.Limit
public import OAI.NumberTheory.BSD.C11.C.GrLim.Word
public import OAI.NumberTheory.BSD.C11.C.Lift.TagAPI

/-! # The surface energy inequality from frames -/

public section
namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage MeasureTheory

class FrameEnergy : Prop where
  /-- Given the W data and frames for a whole word whose marks agree
  under graded limit, and a surface score law with one-sided second moments,
  the law is balanced (mean zero, two-sided second moment at A, calibrated
  energy lower bound). -/
  balanced
    {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
    {tr : Transport C B} [tr.Exact] [tr.Monoidal] {hu : tr.Ultra wFilter}
    {R : RawW C} {p : R.Print tr} {a : ℝ} {β : Set.Ioc (0 : ℝ) 1}
    (hp : p.Limit hu a β) (ht : p.IsTag a)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {b : Wiring} {r : ℕ} {flip : Bool}
    (seed : ∀ n, Seed b r ((R.P n).initial.col (.of _ _ J)))
    (s : Scene b r (p.raw.col (.of _ _ J)) flip)
    (mark : ∀ i j, (p.grLimWord J).cut (fun n => (seed n).f.mark i j) = s.f.mark i j)
    {Ω : Type} [MeasurableSpace Ω] {z : Label s.Y.Cut Ω} {f : Ω → Plane}
    (score : s.Scored z f) (size : Sized flip z.mass f) :
    Balanced flip β (r * ∫ t, Plane.penalty β (∑ j, t j).g ∂(p.tagWord J).mass) z.mass f

end OAI.NumberTheory.BSD.C11.G
