module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.BlendIff

/-!
# Dial interpretation

Compatibility with addition uses the closed-sum characterization:
at cost <t a join inclusion always holds; at cost ≥t the sum level
contains the intersection. Both properties are transported by cut.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Camera

variable (c : Camera g μ)

section
variable [BookAPI] (d e : Dial μ)

lemma still_inf (u v) :
    c.still (c.window d u ⊓ c.window e v) = c.slide d u ⊓ c.slide e v :=
  Slate.cut_inf c.device (Dial.legal_lit omega_free) Dial.lit_le
    (Dial.legal_lit omega_free) Dial.lit_le

lemma still_sup (u v) :
    c.still (c.window d u ⊔ c.window e v) = c.slide d u ⊔ c.slide e v :=
  Slate.cut_sup c.device (Dial.legal_lit omega_free) Dial.lit_le
    (Dial.legal_lit omega_free) Dial.lit_le

lemma score_add : c.filmScore d + c.filmScore e = c.filmScore (d.plus e) := by
  apply Score.ext; funext t
  change Edge.blend (c.slide d) (c.slide e) t = c.slide (d.plus e) t
  apply le_antisymm
  · rw [c.slide_eq (d.plus e)]
    refine le_iInf₂ fun _ h => Edge.blend_le_of h (fun _ _ hab => ?_)
    rw [← still_inf]
    exact c.still_mono (Edge.le_blend _ _ hab.le)
  · refine (Edge.le_blend_iff (c.slide_anti d) (c.slide_anti e)
      (c.slide_high d) (c.slide_high e)).mpr (fun _ _ h => ?_)
    rw [← still_sup]
    exact c.still_mono (Dial.lit_plus_triangle h)

lemma constant (r) : Score.constant r = c.filmScore (.const r) := by
  apply Score.ext; funext t
  rw [Score.ge_constant]
  change _ = c.still (if t ≤ r then c.box else ⊥)
  split
  · exact c.still_box.symm
  · exact c.still_bot.symm

lemma eval : c.cartridge.eval d = c.filmScore d := by
  induction d with
  | const => exact c.constant _
  | site => rfl
  | pin => rfl
  | shift _ _ ih =>
    rw [Cartridge.eval, ih]
    apply Score.ext; funext t
    rw [Score.ge_addConst]; rfl
  | scale r d ih =>
    rw [Cartridge.eval, ih]
    apply Score.ext; funext t
    rcases lt_or_ge 0 r with h|h
    · rw [Score.ge_scale _ h]
      exact (congrArg c.still (Dial.lit_scale h)).symm
    · rw [Score.scale_neg_or_zero _ h,Score.zero_def,c.constant]
      exact (congrArg c.still (congrFun (Dial.lit_scale_nonpos h) t)).symm
  | min _ _ ih ig =>
    rw [Cartridge.eval, ih, ig]
    apply Score.ext; funext t
    exact (c.still_inf ..).symm
  | plus _ _ ih ig =>
    rw [Cartridge.eval, ih, ig, score_add]

lemma ge_eval (t : ℝ) : (c.cartridge.eval d).ge t = c.slide d t := by rw [eval]; rfl

lemma split (t : ℝ) : IsComplemented ((c.cartridge.eval d).ge t) := by
  rw [ge_eval]
  exact Slate.cut_compl c.device (Dial.legal_lit omega_free) Dial.lit_le

end

variable [SceneAPI]

lemma tells : c.cartridge.TellsFor U.ultra c.F c.W.w (c.a ∘ c.e) c.F.d := by
  intro d hd t
  rw [ge_eval, slide_rk, window, Dial.rate_sky omega_free hd]

end Camera

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
