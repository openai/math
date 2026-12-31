module

public import OAI.NumberTheory.Langlands.EN.Pixels
public import OAI.MeasureTheory.Langlands.AESubseqContinuous.AEContinuous
import OAI.NumberTheory.Langlands.EN.PixelMap.PixelsReg

/-! # Closed AE relations -/

public section

namespace OAI.NumberTheory.Langlands.EN.PixelMap

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Geo K} {H : Ω → Geo K} (P : PixelMap G μ H)
  {A : Lab K} {X : Type*} [TopologicalSpace X]

theorem aeSubseqContinuous (A) : AESubseqContinuous μ (P.image (A := A)) :=
  fun _ _ h => P.subseq h

theorem aeSubseqContinuous_dist {f g : X → State G A} (hf : Continuous f) (hg : Continuous g) :
    AESubseqContinuous μ (fun x ω => dist (P.image (f x) ω) (P.image (g x) ω)) :=
  ((P.aeSubseqContinuous A |>.precomp hf).prodMk
    (P.aeSubseqContinuous A |>.precomp hg)).map (p := fun _ p => dist p.1 p.2)
      (fun _ => by fun_prop)

theorem isClosed_ae_dist [SequentialSpace X]
    {f g : X → State G A} (hf : Continuous f) (hg : Continuous g)
    {B} {u v : X → State G B} (hu : Continuous u) (hv : Continuous v)
    {p : Ω → ℝ → ℝ → Prop} (hp : ∀ ω, IsClosed {x : ℝ × ℝ | p ω x.1 x.2}) :
    IsClosed {x | ∀ᵐ ω ∂μ, p ω (dist (P.image (f x) ω) (P.image (g x) ω))
      (dist (P.image (u x) ω) (P.image (v x) ω))} :=
  ((P.aeSubseqContinuous_dist hf hg).prodMk
    (P.aeSubseqContinuous_dist hu hv)).isClosed (p := fun ω x => p ω x.1 x.2) hp

end OAI.NumberTheory.Langlands.EN.PixelMap
