module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.TollRow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI

/-!
# Raw surcharge limits recovered distance
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Patchwork Filter Epoch
open scoped Ac Topology

variable {p : ℕ} [Fact p.Prime] {N D : Type} [Finite D] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C] {L : LabelCat C (Shelf D)} [L.Law]
variable {w : Stand L r}

namespace Stand.Scans

variable {k : w.film.price.Recovery} (g : w.Scans k)
variable (A : Row L.cat) {x y : r.Clip A.lLab.flat} (hx : r.Tame norming x) (hy : r.Tame norming y)
variable {d : ℝ} (h : Adder x y d)

include g hx hy h

lemma val_bound {J} (hJ : 0 < J) :
    (w.slate A x).val (aid _) (w.slate A y) J ≤
      (w.slate A x).val (aid _) (w.slate A x) J + ((2*d/J : ℝ) : EReal) := by
  obtain ⟨t,ht,toll⟩ := h
  have e : Tendsto (fun s => t s / height J s / scale s) haze.f (𝓝 (2*d/J)) := by
    refine ((ht.const_mul 2).div_const J).congr fun s => ?_
    dsimp [height,norming]
    have := scale_pos s
    field_simp
  unfold Film.Strip.val
  refine (nlim.mono (fun s => scale_pos s) (EventuallyEq.refl ..) ?_).trans_eq
    (nlim.shift scale_pos e)
  filter_upwards [(g.admissible A hx).good] with s hs
  have ok := hs.lower.port
  have hp : 0 < height J s := mul_pos (scale_pos _) hJ
  unfold Film.Strip.raw Film.Strip.block
  rw [Projection.map_aid]
  have cost (z : r.Clip A.lLab.flat) (hz : r.Tame norming z) :=
    (r.c s).D.price_single (height J s) (w := r.fence s) hp.le
      (A := (w.mount s).space A) (B := (w.mount s).space A)
      ok ok (hx.clear s).center (hz.clear s).center (rebate x s) (rebate z s) id (aid _)
  erw [cost y hy,cost x hx,Probe.pull_id,Probe.pull_id]
  rw [show rebate y s = rebate x s by unfold rebate; rw [(toll s).balanced]]
  rw [add_right_comm _ _ (↑(t s / height J s) : EReal), add_assoc _ _ (↑(t s / height J s) : EReal)]
  exact add_le_add (add_le_add le_rfl ((toll s).shift hp)) le_rfl

lemma Q_surcharge {J} (hJ : 0 < J) :
    w.film.price.Q (w.scan A x) (w.scan A y) J ≤ Real.exp (2*d/J^2) := by
  have ix := g.admissible A hx
  have b := expAt.mono hJ (g.val_bound A hx hy h hJ)
  rw [expAt.add hJ, ix.partner hJ, expAt.coe,div_div,← sq] at b
  have t := ENNReal.toReal_mono (by finiteness) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal A.dim_pos.le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at t
  unfold Charts.Price.Q
  rw [Stand.scan, Stand.scan, w.frame_exact ix, w.frame_exact (g.admissible A hy)]
  exact (div_le_iff₀' A.dim_pos).mpr t

theorem via_toll :
    dist (w.point k A x) (w.point k A y)^2 ≤ 4*d := by
  have inv : Tendsto (fun J : ℝ => (J ^ 2)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_pow_atTop (by decide)).inv_tendsto_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with J hJ
    exact ne_of_gt (by positivity)
  have dv : HasDerivAt (fun u : ℝ => Real.exp (2*d*u)) (2*d) 0 := by
    simpa using ((hasDerivAt_id' 0).const_mul (2*d)).exp
  suffices dist (w.point k A x) (w.point k A y)^2 / 2 ≤ 2*d by linarith
  refine le_of_tendsto_of_tendsto (k.expansion (w.scan A x) (w.scan A y))
    (dv.tendsto_slope.comp inv) ?_
  have rx : rk (k.map (w.scan A x)) = 0 := g.rank A hx
  have ry : rk (k.map (w.scan A y)) = 0 := g.rank A hy
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [rx,ry,sub_zero,zero_div,sub_zero,
    Function.comp_apply,slope_def_field,mul_zero,Real.exp_zero,sub_zero,
    div_inv_eq_mul,← div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (g.Q_surcharge A hx hy h hJ) le_rfl) (sq_nonneg _)

end Stand.Scans
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
