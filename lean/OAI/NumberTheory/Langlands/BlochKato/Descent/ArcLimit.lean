module

public import OAI.NumberTheory.Langlands.BlochKato.Tank
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.BlochKato.Least.Shuttle

/-!
# Two interpolation arcs with weights chosen to balance exactly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open _root_.Filter Topology

theorem short_arc {X : Type*} [MetricSpace X] [CAT0 X]
    (ξ : Tits X) (o : X) {y : ℝ → X}
    (hy : ∀ T, 0 ≤ T → ξ.ray o T = y T)
    {x : ℝ → X} {x'} (hx : Tendsto x atTop (𝓝 x'))
    {w : ℝ → ℝ} {t} (hw : Tendsto w atTop (𝓝 t))
    (pos : ∀ᶠ T in atTop, 0 ≤ w T) :
    Tendsto (fun T => interp (x T) (y T) (w T / T)) atTop (𝓝 (ξ.ray x' t)) := by
  have h := Filter.Tendsto.tits_ray (tendsto_const_nhds (x:=ξ)) hx hw
  refine h.congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun T => w T/T * dist (x T) o) atTop (𝓝 0) by
      simpa using (hw.div_atTop tendsto_id).mul (hx.dist (tendsto_const_nhds (x:=o))))
  filter_upwards [eventually_gt_atTop 0,pos,hw.eventually (gt_mem_nhds (show t < t+1 by linarith)),
    eventually_ge_atTop (t+1)] with T hT p r s
  have e : w T ≤ T := le_trans (le_of_lt r) s
  rw [← hy T hT.le,← ξ.interp_ray_div _ p e]
  refine (dist_interp_interp_le _ _ _ _ (by positivity) ((div_le_one hT).mpr e)).trans ?_
  rw [dist_self,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_left (ξ.ray_dist_le ..) (by positivity)
def arcβ (t T : ℝ) := t / (1+t/T) / T

theorem arc_weights {t T} (h : 0 ≤ t) (l : t < T) :
    t/T ∈ Set.Icc (0 : ℝ) 1 ∧ arcβ t T ∈ Set.Icc (0 : ℝ) 1 ∧
      (1-arcβ t T)*(t/T)=arcβ t T := by
  have p := h.trans_lt l
  rw [arcβ, div_right_comm]
  have a : t/T ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,(div_le_one p).mpr l.le⟩
  generalize t/T = x at *
  have n := a.1
  refine ⟨a,⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

theorem arc_clock (t : ℝ) :
    Tendsto (fun T => t / (1+t/T)) atTop (𝓝 t) := by
  have h := (tendsto_const_nhds (x:=t)).div_atTop tendsto_id
  simpa using! (tendsto_const_nhds (x:=t)).div (h.const_add 1) (by norm_num)

theorem arc_zero (t) : Tendsto (arcβ t) atTop (𝓝 0) :=
  (arc_clock t).div_atTop tendsto_id

open EN Lab

theorem arc_roundtrip {X : Geo finiteKit} {A D : Lab finiteKit}
    (g : Piece A D) {t} (h : 0 ≤ t) (x : State X A) :
    Tendsto (fun T => interp (interp x (readLine X g T) (t/T))
      (readLine X g (-T)) (arcβ t T)) atTop (𝓝 (roundtrip g t x)) := by
  have first : Tendsto (fun T => interp x (readLine X g T) (t/T)) atTop (𝓝 (heat g x t)) :=
    short_arc (readDir X g) 0 (fun _ => readDir_ray X g)
      tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun _ => h)
  exact short_arc (exhaustDir X g) 0 (fun _ => Least.exhaust_ray g)
    first (arc_clock t) (by filter_upwards [eventually_gt_atTop 0] with T p using by positivity)

end Descent
end OAI.NumberTheory.Langlands.BlochKato
