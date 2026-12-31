module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Waiver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI

/-!
# A waived comparison certifies equality
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Patchwork Filter Epoch Cuts
open scoped Ac Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}

variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {D : Type} [Finite D] {L : LabelCat C (Shelf D)} [L.Law]
variable {w : Stand L r}

namespace Stand.Scans

variable {k : w.film.price.Recovery} (g : w.Scans k)
variable (A : Row L.cat) {x y : r.Clip A.lLab.flat} (hx : r.Tame norming x) (hy : r.Tame norming y)
variable (h : Waived x y)

include g hx hy h

lemma waived_val {J} (hJ : 0 < J) :
    (w.slate A x).val (aid _) (w.slate A y) J ≤
      (w.slate A y).val (aid _) (w.slate A y) J := by
  obtain ⟨t,ht,u⟩ := h _ hJ
  unfold Film.Strip.val
  conv_rhs => rw [← add_zero (nlim ..), ← EReal.coe_zero]
  refine (nlim.mono (fun s => scale_pos s) (EventuallyEq.refl ..) ?_).trans_eq
    (nlim.shift scale_pos ht)
  filter_upwards [(g.admissible A hy).good,u] with s hs bill
  have ok := hs.lower.port
  have hp : 0 < height J s := mul_pos (scale_pos _) hJ
  unfold Film.Strip.raw Film.Strip.block
  rw [Projection.map_aid]
  have cost (z : r.Clip A.lLab.flat) (hz : r.Tame norming z) :=
    (r.c s).D.price_single (height J s) (w := r.fence s) hp.le
      (A := (w.mount s).space A) (B := (w.mount s).space A)
      ok ok (hz.clear s).center (hy.clear s).center (rebate z s) (rebate y s) id (aid _)
  erw [cost x hx,cost y hy,Probe.pull_id]
  apply le_trans (add_le_add (add_le_add le_rfl bill) le_rfl)
  rw [← add_assoc,add_assoc _ (↑(_ + t s) : EReal), add_assoc _ _ (↑(t s) : EReal),
    ← EReal.coe_add, ← EReal.coe_add]
  apply le_of_eq
  congr 2
  ring

lemma waived_Q {J} (hJ : 0 < J) :
    w.film.price.Q (w.scan A x) (w.scan A y) J ≤ 1 := by
  have b := expAt.mono hJ (g.waived_val A hx hy h hJ)
  rw [(g.admissible A hy).partner hJ] at b
  have t := ENNReal.toReal_mono (by finiteness) b
  rw [ENNReal.toReal_ofReal A.dim_pos.le] at t
  unfold Charts.Price.Q
  rw [Stand.scan, Stand.scan, w.frame_exact (g.admissible A hx), w.frame_exact (g.admissible A hy)]
  exact (div_le_one A.dim_pos).mpr t

theorem waived : w.point k A x = w.point k A y := by
  suffices dist (w.point k A x) (w.point k A y)^2 / 2 ≤ 0 by
    exact dist_eq_zero.mp (by nlinarith)
  refine le_of_tendsto (k.expansion (w.scan A x) (w.scan A y)) ?_
  have rx := g.rank A hx
  have ry := g.rank A hy
  filter_upwards [eventually_gt_atTop 0] with J hJ
  erw [rx,ry,sub_zero,zero_div,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (g.waived_Q A hx hy h hJ))

end Stand.Scans
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
