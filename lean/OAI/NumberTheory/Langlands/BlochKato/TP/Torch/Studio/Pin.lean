module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Runs.Action
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Lamp

/-!
# Pin kernel formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

open MvPolynomial (C)
open Slate

def filmMul (x : ℕ → Poly μ) : Film μ where
  hom n := AddMonoidHom.mulLeft (x n)

omit [Finite μ] in
lemma im_filmMul (x : ℕ → Poly μ) (X : Word μ U.ultra) :
    (filmMul x).im X = times (↑x) X :=
  SetLike.coe_injective (ground_times x X).symm

lemma lamp_plays (R : Slate g μ) {F : GField} (α : ℕ → 𝓞 F) :
    R.Plays R (lamp R.m α) (filmMul (fun n => C (hue F (α n)))) := by
  classical
  refine .of_forall fun n v => ?_
  refine (scroll_C_mul (R.ix n) (hue F (α n)) v).trans (congrArg (R.pack n) ?_)
  rw [lamp, Matrix.diagonal_map (map_zero (hue F))]
  funext; rw [Matrix.mulVec_diagonal]

namespace Camera

variable (c : Camera g μ) [BookAPI]

lemma pin {q : Pin} (hq : 0 < q) {s : ℝ} (hs : 0 ≤ s)
    (V : (frame g).Width) (hV : c.W.w - V.w = Pin.width (s • q))
    (α : ℕ → 𝓞 c.F) (hα : Given (s • q) α) :
    ofDual ((c.cartridge.pin q).ge s) =
      (c.device.gen.map (First.row c.W V (lamp (axes c.a) α))).ker := by
  have hb : Bound (lamp c.R.m α) (c.W.w - V.w) := by
    rw [hV]
    exact lampBound (fun _ => mul_nonneg hs (hq.le _)) hα _
  refine Eq.trans ?_ (Runs.ker ⟨hb,lamp_plays c.R α⟩ c.device).symm
  rw [im_filmMul]
  exact congrArg (fun X => ofDual (c.still X)) (times_sky_pin _ hq hs hV hα).symm

end Camera

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
