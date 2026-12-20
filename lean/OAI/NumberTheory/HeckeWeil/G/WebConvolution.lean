module
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.HeckeWeil.AR.ProductDispl
public import Mathlib.MeasureTheory.Group.Convolution

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

lemma act_call (g : A ⟶ᵍ B) (x y : W A) (t : ℝ) :
    call (g ▷ᵍ x) (g ▷ᵍ y) t = call x y t := by
  simp only [call, gap, ← Lat.act_shift, ← Lat.act_inf, len_act]

lemma act_displ [DisplAPI.{1}] [StrikeAPI] (g : A ⟶ᵍ B) (x y : W A) :
    displ (g ▷ᵍ x) (g ▷ᵍ y) = displ x y :=
  displ_unique (displ_int ..) fun _ => (act_call ..).trans (displ_call ..).symm

variable [AllTight W] [TrivialCenter W] [ProductDisplAPI.{1}]

lemma displ_ten_pair (x x' : W A) (y y' : W B) :
    displ (x ⊗ᵍ y) (x' ⊗ᵍ y') = (displ x x').conv (displ y y') :=
  displ_prod (Lat.rate_one _) (Lat.rate_one _) _
    (fun hx hy => ten_mono hx hy) (fun _ _ _ => Lat.shift_ten ..) ten_shift
    (by intros; rw [dist_sq_ten_dev (center_dev _) (center_dev _)]; ring) ..

end OAI.NumberTheory.HeckeWeil.G
