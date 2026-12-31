module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Limits of moving Kerr parameters

If the final parameters converge, the instantaneous parameters at late times
have the same limit due to the uniform power decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
public section

open Set Filter Topology
namespace Kerr

lemma decay_pos (t : ℝ) : 0 < decay t :=
  Real.rpow_pos_of_pos (by positivity) _

lemma decay_le_one (t : ℝ) : decay t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)

lemma decay_antitoneOn : AntitoneOn decay (Ici 0) := by
  intro t ht s hs h
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  rw [abs_of_nonneg ht, abs_of_nonneg hs]; gcongr

lemma tendsto_decay : Tendsto decay atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.01)).comp
    (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop)

end Kerr
namespace Backdrop
open SmoothBranching
open Kerr

variable {ι : Type*} {l : Filter ι} {d : ι → Backdrop} {k : ℕ} {δ : ℝ}
variable (hd : ∀ᶠ i in l, (d i).Valid k δ) {t : ι → ℝ} (ht : Tendsto t l atTop)
include hd ht

lemma limit_error :
    Tendsto (fun i => (d i).ε * decay (t i)) l (𝓝 0) := by
  have h : Tendsto (fun i => δ * decay (t i)) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((tendsto_decay.comp ht).const_mul δ)
  exact squeeze_zero' (hd.mono fun _ h => (mul_pos h.pos (decay_pos _)).le)
    (hd.mono fun _ h => mul_le_mul_of_nonneg_right h.le (decay_pos _).le) h

lemma limit_env :
    Tendsto (fun i => (d i).m.env (t i)) l (𝓝 0) :=
  squeeze_zero' (hd.mono fun _ h => h.settles.env_nonneg _)
    (hd.mono fun _ h => h.settles.env_le _) (limit_error hd ht)

lemma limit_path {p : V 4} (hp : Tendsto (fun i => (d i).m.final) l (𝓝 p)) :
    Tendsto (fun i => (d i).m.path (t i)) l (𝓝 p) := by
  have h : Tendsto (fun i => (d i).m.path (t i) - (d i).m.final) l (𝓝 0) :=
    squeeze_zero_norm' ((hd.and (ht.eventually (eventually_ge_atTop 0))).mono
      fun _ h => h.1.settles.limit _ h.2) (limit_error hd ht)
  simpa only [zero_add, sub_add_cancel] using h.add hp

end Backdrop

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
