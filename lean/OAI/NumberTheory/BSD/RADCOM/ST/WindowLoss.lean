module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Base
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs
import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts
import OAI.NumberTheory.BSD.RADCOM.ST.EvalDefect
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

namespace OAI.NumberTheory.BSD.RADCOM.Rotation
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (R : Rotation (W.evalBase S) G)

public theorem window_le_loss {A B : W.C.Ob} {e : W.C.Arr} (he : e :ₒ A ⟶ B)
    {X Y : W.G.Cut} (x : W.Reg A X) (y : W.Reg B Y)
    (f : Profile G) (n : ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    (van : ∀ p : S, ∀ ω : (W.place p.val).Ev,
      let d := ν * pWeight p.val * f (R.θ n ⟨p, ω⟩)
      0 < d → ω.len.gap (((W.place p.val).redArr d e).map ((W.place p.val).spec d A X))
        ((W.place p.val).spec d B Y) ≤ 0) :
    ν * (∫ z, f z ∂(R.window n)) * gap ((W.η.arr e).map X) Y ≤ W.cutLoss e X Y := by
  have i := f.integrable' (R.window n)
  rw [window, integral_map (R.measurable_θ n).aemeasurable i.aestronglyMeasurable]
  have hs := (W.evalBase S).hasSum_integral ((R.preserve_window n).integrable_comp_of_integrable i)
  let D (p : S) := ν * pWeight p.val * f.height
  have hνp p := mul_nonneg hν (pWeight_pos p).le
  have hD p : 0 ≤ D p := mul_nonneg (hνp _) f.height_nonneg
  refine le_of_tendsto' ((hs.mul_left ν).mul_right _) (fun s => ?_)
  refine le_trans ?_ (Coh.sum_cutDefect_le s (fun p => W.place p.val) D
    (fun _ _ _ _ h => W.coprime (fun q => h (Subtype.ext (Option.some.inj q))))
    (fun p _ => hD p) he x y)
  refine Finset.sum_le_sum (fun p _ => ?_)
  have ip : Integrable (fun ω => f (R.θ n ⟨p, ω⟩)) ((W.evalBase S).μ p) := by
    refine Integrable.of_bound ((W.evalBase S).measurable_iff.mp
      (f.measurable.comp (R.measurable_θ n)) p).aestronglyMeasurable f.height
      (.of_forall (fun ω => ?_))
    exact (Real.norm_of_nonneg (f.nonneg _)).trans_le (f.le_height _)
  have h := (W.place p.val).integral_le_cutDefect he (x.dom _) (y.dom _) (hD p)
    (ip.const_mul (ν * pWeight p.val))
    (fun _ => mul_le_mul_of_nonneg_left (f.le_height _) (hνp _)) (van p)
  rw [integral_const_mul, W.place_weight, div_one, mul_assoc ν] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.Rotation
