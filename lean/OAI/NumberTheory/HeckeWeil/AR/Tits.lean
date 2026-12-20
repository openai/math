module

public import OAI.NumberTheory.HeckeWeil.AR.TitsLat
public import OAI.NumberTheory.HeckeWeil.AR.Charge

/-!
# Tits cone API: Busemann functions and isometries
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology

variable {X Y : Type*} [Cat X] [Cat Y]
variable {x : ℝ → X} {a : Tits X}

lemma Heads.pair_fixed (hx : Heads x a) (z : X) :
    Tendsto (fun t => pair (x t) z / t) atTop (𝓝 (rayPair a z)) := by
  apply (tendsto_pair_apply ..).congr_dist
  unfold Heads at hx
  have h := hx.mul_const (AR.size z)
  rw [zero_mul] at h
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_pair_sub_left ..) ht.le

lemma Heads.tendsto_cross (hx : Heads x a) (p z w : X) :
    Tendsto (fun t => cross (x t) p z w / t) atTop (𝓝 (rayPair a z - rayPair a w)) := by
  have h := ((hx.pair_fixed z).sub (hx.pair_fixed w)).add
    ((tendsto_const_nhds (x := pair p w - pair p z)).div_atTop tendsto_id)
  rw [add_zero] at h
  apply h.congr
  intro t
  rw [cross_eq, id_eq]
  ring

lemma Heads.cocycle {f : X → Y} (hf : Isometry f)
    (hx : Heads x a) {e : Tits Y} (he : Heads (fun t => f (x t)) e) (z w : X) :
    rayPair e (f z) - rayPair e (f w) = rayPair a z - rayPair a w := by
  apply tendsto_nhds_unique_of_eventuallyEq (he.tendsto_cross (f 0) ..) (hx.tendsto_cross 0 ..)
  filter_upwards with t
  simp only [OAI.NumberTheory.Transcendence.Schanuel.CAT.cross, hf.dist_eq]

namespace Tits

/-- Map of directions induced by an isometry. -/
def mapIso (f : X → Y) (a : Tits X) : Tits Y :=
  heading (fun t => f (a t))

lemma heads_mapIso {f : X → Y} (hf : Isometry f) (a : Tits X) :
    Heads (fun t => f (a t)) (mapIso f a) :=
  (a.heads.rayed.map hf).heading

lemma isometry_mapIso {f : X → Y} (hf : Isometry f) :
    Isometry (mapIso f) :=
  Isometry.of_dist_eq fun a b => tendsto_nhds_unique_of_eventuallyEq
    ((heads_mapIso hf a).dist (heads_mapIso hf b)) (a.tends b)
      (.of_forall fun _ => by simp only [hf.dist_eq])

end Tits

lemma Heads.map {f : X → Y} (hf : Isometry f) (hx : Heads x a) :
    Heads (fun t => f (x t)) (Tits.mapIso f a) :=
  (Tits.heads_mapIso hf a).of_near (by simp only [hf.dist_eq]; exact hx)

end OAI.NumberTheory.HeckeWeil.AR
