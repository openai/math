module

public import OAI.NumberTheory.HeckeWeil.G.Copies
public import OAI.NumberTheory.BSD.AR
import OAI.NumberTheory.HeckeWeil.G.Cylinder
import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Gates, cylinders and copy operations on cuts

Shorthands for repeatedly taking cuts of scores/indicators. See
`ind_objAct`, `ind_objStack`, `ind_objMix`, `ind_cylR`, `ind_cylL` for
their interpretation. Identities on these operations can therefore be
proved with `ind_inj.mpr` or `ind_inj.mp` and simplifying.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G

open HeckeWeil.AR Filter Web

variable {F : Frame} {W : Web F} [Lat W] [Conic W] [AllTight W]
variable {A B : F}

def objAct (g : A ⟶ᵍ B) (x : Obj (W A)) : Obj (W B) := cut (g ▷ᵍ ind x) 1
/-- Add a spectator on the right. -/
def cylR (x : Obj (W A)) (B : F) : Obj (W (A ▣ B)) := cut (ind x ⊗ᵍ W.o B) 1
/-- Add a spectator on the left. -/
def cylL (A : F) (y : Obj (W B)) : Obj (W (A ▣ B)) := cut (W.o A ⊗ᵍ ind y) 1

theorem ind_cut_act (g : A ⟶ᵍ B) (x : W A) (a : ℝ) :
    ind (cut (g ▷ᵍ x) a) = g ▷ᵍ ind (cut x a) := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  simpa [Function.comp_def, clip, anchor, Lat.act_sup, Lat.act_inf, Lat.act_shift, act_dil]
    using ((W.continuous_act g).tendsto _).comp (tendsto_clip_cut x a)

@[simp] theorem ind_objAct (g : A ⟶ᵍ B) (x : Obj (W A)) :
    ind (objAct g x) = g ▷ᵍ ind x := by rw [objAct, ind_cut_act, cut_ind_one]

theorem cut_act (g : A ⟶ᵍ B) (x : W A) (a : ℝ) :
    cut (g ▷ᵍ x) a = objAct g (cut x a) := ind_inj.mp <| by rw [ind_cut_act, ind_objAct]

@[simp] theorem ind_cylR (x : Obj (W A)) (B : F) :
    ind (cylR x B) = ind x ⊗ᵍ W.o B := by rw [cylR, ind_cut_ten_zero, cut_ind_one]

@[simp] theorem ind_cylL (A : F) (y : Obj (W B)) :
    ind (cylL A y) = W.o A ⊗ᵍ ind y := by rw [cylL, ind_cut_zero_ten, cut_ind_one]

theorem cut_ten_zero (x : W A) (B : F) (a : ℝ) :
    cut (x ⊗ᵍ W.o B) a = cylR (cut x a) B :=
  ind_inj.mp <| by rw [ind_cut_ten_zero, ind_cylR]

theorem cut_zero_ten (A : F) (y : W B) (a : ℝ) :
    cut (W.o A ⊗ᵍ y) a = cylL A (cut y a) :=
  ind_inj.mp <| by rw [ind_cut_zero_ten, ind_cylL]

variable [Copies F] [Blocks W] (I : Slots)
open Blocks

def objStack (x : I → Obj (W A)) : Obj (W (F.copy I ▣ A)) :=
  cut (stack I fun i => ind (x i)) 1

theorem ind_cut_stack (x : I → W A) (a : ℝ) :
    ind (cut (stack I x) a) = stack I (fun i => ind (cut (x i) a)) := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  simpa only [← clip_stack, stack_shift, stack_dil] using
    (tendsto_stack I (x := fun r i => clip (shift (dil r (x i)) (1 - r * a)) 0 1)
      fun i => tendsto_clip_cut (x i) a)

@[simp] theorem ind_objStack (x : I → Obj (W A)) :
    ind (objStack I x) = stack I (fun i => ind (x i)) := by
  simp only [objStack, ind_cut_stack, cut_ind_one]

theorem cut_stack (x : I → W A) (a : ℝ) :
    cut (stack I x) a = objStack I (fun i => cut (x i) a) :=
  ind_inj.mp <| by rw [ind_cut_stack, ind_objStack]

variable (g : I.GLQ)

def objMix (x : Obj (W (F.copy I ▣ A))) : Obj (W (F.copy I ▣ A)) :=
  cut (mix I g (ind x)) 1

theorem ind_cut_mix (x : W (F.copy I ▣ A)) (a : ℝ) :
    ind (cut (mix I g x) a) = mix I g (ind (cut x a)) := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  simpa only [Function.comp_def, ← clip_mix, mix_shift, mix_dil] using
    ((continuous_mix I g).tendsto _).comp (tendsto_clip_cut x a)

@[simp] theorem ind_objMix (x : Obj (W (F.copy I ▣ A))) :
    ind (objMix I g x) = mix I g (ind x) := by rw [objMix, ind_cut_mix, cut_ind_one]

theorem cut_mix (x : W (F.copy I ▣ A)) (a : ℝ) :
    cut (mix I g x) a = objMix I g (cut x a) :=
  ind_inj.mp <| by rw [ind_cut_mix, ind_objMix]

end OAI.NumberTheory.HeckeWeil.G
