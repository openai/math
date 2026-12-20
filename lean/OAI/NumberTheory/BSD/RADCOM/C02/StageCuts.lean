module
public import OAI.NumberTheory.HeckeWeil.G.Cylinder
public import OAI.NumberTheory.HeckeWeil.G.Height
public import OAI.NumberTheory.HeckeWeil.AR.BTCost
public import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Cut transport on metric stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR Web

variable [RecognitionAPI.{1}] [CutAPI.{1}]

variable {F : Frame} {A B : F} {W : Web F} [Lat W] [AllTight W] [Conic W]

lemma ind_cut_act (g : A ⟶ᵍ B) (x : W A) (t : ℝ) :
    ind (cut (g ▷ᵍ x) t) = g ▷ᵍ ind (cut x t) := by
  refine tendsto_nhds_unique (tendsto_clip_cut _ _) ?_
  simpa [Function.comp_def, clip, act_dil, Lat.act_shift, Lat.act_inf, Lat.act_sup] using
    ((W.act_isometry g).continuous.tendsto _).comp (tendsto_clip_cut x t)

variable [Copies F] [Blocks W]

lemma ind_cut_mix (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) (t : ℝ) :
    ind (cut (mix I g x) t) = mix I g (ind (cut x t)) := by
  refine tendsto_nhds_unique (tendsto_clip_cut _ _) ?_
  simpa [Function.comp_def, clip, mix_dil, Blocks.mix_shift, Blocks.mix_inf, mix_sup] using
    ((isometry_mix I g).continuous.tendsto _).comp (tendsto_clip_cut x t)

lemma ind_cut_stack_const (I : Slots) (x : W A) (t : ℝ) :
    ind (cut (stack I fun _ => x) t) = stack I (fun _ => ind (cut x t)) := by
  rw [Blocks.stack_const, Blocks.stack_const, ind_cut_zero_ten]

lemma Stage.h_ind_cut_zero {P : Type} {ν : P → ℝ} (S : Stage ν)
    {A : S.F} {x : S.X A} (hx : S.h x = 0) (t : ℝ) :
    S.h (ind (cut x t)) = 0 := by
  have h : BTCost (S.h (A := A)) := {
    toConeCost := S.arith.coneCost
    submod := S.h_submod
    shift := ⟨0, by simp [S.h_shift]⟩ }
  have e (y : S.X A) : BTCost.Calibrated S.h y ↔ S.h y = 0 := by
    simp [BTCost.Calibrated, S.arith.hn_zero]
  exact (e _).mp (h.isClosed_calibrated.mem_of_tendsto (tendsto_clip_cut x t)
    (.of_forall fun _ => h.calibrated_clip
      (h.calibrated_shift (h.calibrated_dil ((e _).mpr hx) _) _) _ _))

end OAI.NumberTheory.HeckeWeil.G
