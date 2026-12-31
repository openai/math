module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Crackle
public import OAI.NumberTheory.Langlands.BlochKato.SR.Draught
import OAI.NumberTheory.Langlands.BlochKato.SR.Rays
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Compatibility of horizontal and vertical stars

On compact windows we have full calibration on activated lines.
On a front spot we also have global calibration, which gives
polarity between the hot ends.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Sky
variable (Y : Sky T) (o : Bool) {f : T.Camera} (w : Y.stage.FaceSpot f)

abbrev warp : (Y.roof o w).Trace (Entries n) :=
  fun j => (Y.stage.A j.1).pipe (!o) _ (Y.stage.mark j.1 j.2.2)

lemma roof_swap (t : Probes ((Y.roof o w).reg a)) (x) :
    (Y.roof o w).score (fun i => t (Y.stage.twist i)) x =
    (Y.roof (!o) (Y.stage.flip _ w)).score t x := by
  unfold Kiln.score Watch.J
  unfold limUnder
  rw [show (Y.stage.flip _ w).u.f = map Y.stage.twist w.u.f from rfl,map_map]
  congr 2; funext i
  rw [Function.comp_apply]
  apply congrArg₂ (· - ·)
  all_goals
    exact (T.ray_swap _ o _ zero_lt_one _ _ _).trans (by rw [inv_one,one_smul,one_mul]; rfl)

lemma warp_swap (e : Entries n ↪ a.ι) (s) (x) :
    let w' := Y.stage.flip _ w
    (Y.roof o w).score ((Y.roof o w).fire e (Y.warp o w) s) x =
    (Y.roof (!o) w').score ((Y.roof (!o) w').fire e (Y.weft (!o) w') s) x :=
  Y.roof_swap o w ((Y.roof (!o) _).fire e (Y.weft (!o) _) s) x

namespace Ignited
variable {Y} (h : Y.Ignited) {b : T.R} {l l' : Fin 20}
include h

private lemma buse (j : Join b (T.spotlight o l) a) (w : Y.stage.FaceSpot none)
    {s} (hs : 0 < s) (x y) :
    let k := Y.roof o w
    let d := k.score (k.fire j.right (Y.weft o w) s)
    d x - d y = s * ((Y.star o l).tip j).busemann x y := by
  intro k d
  have u := h.zenith j hs
  refine (h.hot_roof hs u w x y).trans ?_
  change _ = s * (Y.zenith o j.right).busemann x y
  rw [u.buse,←sub_div, mul_div_cancel₀ _ hs.ne']

set_option backward.isDefEq.respectTransparency.types false in
private lemma front_warp (j : Join b (T.spotlight (!o) l) a)
    (w : Y.stage.FaceSpot none) (x) {t} (ht : 0 ≤ t) :
    (Y.roof o w).Stoke j.right (Y.warp o w) t x (((Y.star (!o) l).tip j).ray x t) := by
  have unit : dist ((Y.star (!o) l).tip j) 0 = 1 := h.unit j
  refine ⟨?_,fun s hs => ?_,ht⟩
  · have d := ((Y.star (!o) l).tip j).dist_ray x ht (le_refl 0)
    rw [unit, Tits.ray_zero] at d
    rw [d,T.entries_grain]; simp [sq_abs]
  rw [Y.warp_swap, Y.warp_swap,h.buse _ j _ hs,Tits.busemann_comm,
    Tits.busemann_ray _ _ ht,unit,T.entries_grain]; ring

theorem pair (u : Y.Bright l) (v : Y.Bright l') :
    (Y.star o l).Pair (Y.star (!o) l') := by
  refine Torch.pair_of_polar (u _) (v _) (by cases o <;> rfl) ?_
  intro a b c d j k m n' q x t ht
  obtain ⟨w⟩ := h.front_spot
  let r := Y.roof o w
  have b := (h.roof o w).valid
  let y := ((Y.star (!o) l').tip k).ray x t
  let probe := r.fire n'.right (Y.weft o w) 1
  have z : t*0 ≤ r.score probe y - r.score probe x := by
    refine b.draft (h.front_warp o k w x ht) (by rw [T.entries_grain]; norm_num)
      (fun _ hs => b.fire _ _ hs.le) (b.fire _ _ zero_le_one) (fun s hs => ?_)
    rw [mul_zero]
    refine Kiln.orth_fire ?_ _ _ hs.le zero_le_one
    intro i j
    rw [←q.two j]
    intro e
    cases k.equiv.injective e
  have e := h.buse o n' w zero_lt_one x y
  change r.score probe x - r.score probe y = _ at e
  linarith

theorem weft_act (j : Join b (T.spotlight o l) a) (u : Y.Bright l)
    (x t v) (hv : v ≤ t) :
    (Y.roof o w).Stoke j.right (Y.weft o w) (t-v)
      ((Y.star o l).act j x t) ((Y.star o l).act j x v) := by
  refine ⟨?_,fun s hs => ?_,sub_nonneg.mpr hv⟩
  · rw [(u o).metric,T.entries_grain,dist_self]; ring
  rw [h.roof_calib j u hs,T.entries_grain,mul_one]

theorem warp_act (j : Join b (T.spotlight (!o) l) a) (u : Y.Bright l)
    (x t v) (hv : v ≤ t) :
    (Y.roof o w).Stoke j.right (Y.warp o w) (t-v)
      ((Y.star (!o) l).act j x t) ((Y.star (!o) l).act j x v) := by
  have r := h.weft_act _ (Y.stage.flip _ w) j u x t v hv
  exact ⟨r.metric, fun _ hs => by rw [Y.warp_swap,Y.warp_swap,r.gain _ hs],r.nonneg⟩

lemma warp_leak (j : Join a (T.spotlight (!o) 1) b) {x}
    (mem : x ∈ (side (Y.g.d a) (!o)).dom)
    {s} (hs : 0 < s) {u} {m : ℕ} (mu : 5*(m:ℝ) ≤ u) (t) :
    let g := (Y.roof o w).score ((Y.roof o w).fire j.right (Y.warp o w) s)
    stakeW Y.C m * (t-u +
      (g (Y.g.split j x t) - g (Y.g.split j x u))/s) ≤ 10 * Y.cinder (!o) x := by
  dsimp only
  rw [Y.warp_swap,Y.warp_swap]
  exact h.roof_leak j mem (Y.stage.flip _ w) hs mu t

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
