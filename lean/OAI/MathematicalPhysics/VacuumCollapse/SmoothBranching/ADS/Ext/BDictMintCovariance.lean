module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintBoost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Covariance for pen boosts

In PoseChart coordinates, or in fact any Penrose-type boost chart.
Uses the law for a metric homothety and a change of coordinates
(true Euler density and actual divergence; no Rosen approximation).
The scale can be very small; there's no price error term here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Filter Cal EE.Spot

variable [Zoom]

namespace Boost

/-- Chart compatibility as germs at a point in our coordinates. -/
structure Fits (f : K4 → Frame) (x : K4 → K4) (y : K4) : Prop where
  chart : IsChartAt x y
  jac : ∀ᶠ z in hood y, (f z).J = Jac x z
  scale : ∀ᶠ z in hood y, (f z).α = (f y).α
  ne : (f y).α ≠ 0

/-- Metric pull hypothesis (local). -/
def Metric (f : K4 → Frame) (x : K4 → K4) (y : K4)
    (g G : K4 → KM) : Prop :=
  G =ᶠ[hood y] fun z => (f z).metric (g (x z))

variable [Cal.ZoomTheory]

namespace Fits

variable {f x y} (e : Fits f x y)
include e

theorem valid : (f y).Valid :=
  ⟨e.ne, by rw [hood_self e.jac]; exact e.chart.det_ne⟩

theorem j : (f y).j = EE.Spot.jac KC x y := by rw [Frame.j, hood_self e.jac]; rfl

theorem weight_ne : ((f y).α ^ 2 : KC)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ e.valid.α_ne)

variable {Λ : KC} {μ ν : K4 → KC} {g G : K4 → KM}

omit [Cal.ZoomTheory] in
theorem metric_eq (hm : Metric f x y g G) :
    (fun z => ((f y).α ^ 2 : KC)⁻¹ • pull x g z) =ᶠ[hood y] G := by
  filter_upwards [hm, e.jac, e.scale] with z hz hj hs
  rw [hz, Frame.metric_apply, hs, Frame.j, hj]
  rfl

theorem isMetricAt (hg : IsMetricAt g (x y))
    (hm : Metric f x y g G) : IsMetricAt G y :=
  ((hg.pull e.chart).smul (nice_const _) e.weight_ne).congr (e.metric_eq hm)

theorem sign : ∃ σ : KC, ∀ᶠ z in hood y,
    (f z).fee = σ * (EE.Spot.jac KC x z).det := by
  have h : nice (fun z => (Jac x z).det) y := (nice_jac (E := K) e.chart.nice).det
  rcases lt_or_gt_of_ne e.chart.det_ne with hn|hp
  · refine ⟨-1, ?_⟩
    filter_upwards [h.neg.eventually_pos (neg_pos.mpr hn), e.jac] with z hz hj
    rw [det_jac, Frame.fee, hj, abs_of_neg (neg_pos.mp hz), neg_one_mul]
    exact map_neg (algebraMap K KC) _
  · refine ⟨1, ?_⟩
    filter_upwards [h.eventually_pos hp, e.jac] with z hz hj
    rw [det_jac, Frame.fee, hj, abs_of_pos hz, one_mul]
    rfl

end Fits

variable {Λ : KC} {μ ν : K4 → KC} {g G h H : K4 → KM} {y : K4}

theorem density_congr (hg : niceM g y) (he : g =ᶠ[hood y] G) :
    density Λ ν g y = density Λ ν G y := by
  simp only [density, hood_self he, dm_congr hg he, ddm_congr hg he]

theorem linDensity_congr (hg : niceM g y) (he : g =ᶠ[hood y] G)
    (hh : niceM h y) (hek : h =ᶠ[hood y] H) :
    linDensity Λ ν g h y = linDensity Λ ν G H y := by
  simp only [linDensity, hood_self he, dm_congr hg he, ddm_congr hg he,
    hood_self hek, dm_congr hh hek, ddm_congr hh hek]

theorem divDen_metric_congr (hg : niceM g y) (he : g =ᶠ[hood y] G) (t) :
    divDen g t y = divDen G t y := by
  simp only [divDen, christ, hood_self he, dm_congr hg he]

namespace Fits

variable [EE.Theory] {f x} (e : Fits f x y) (hg : IsMetricAt g (x y))
    (hm : Metric f x y g G)
include e hg hm

section
variable (hv : ν y = (f y).volume (μ (x y)))
include hv

theorem pull_density :
    density ((f y).cosmo Λ) ν G y = (f y).charge (density Λ μ g (x y)) := by
  let a := (f y).fee
  let v := fun z => a * μ (x z)
  have hn := (hg.pull e.chart).nice
  have hv' : ν y = (((f y).α ^ 2 : KC)⁻¹)^2 * v y := by
    rw [hv, Frame.volume, inv_pow, ← pow_mul, mul_assoc]
  have hs := density_smul e.weight_ne hn Λ v hv'
  rw [inv_inv] at hs
  rw [← density_congr (hn.smul (nice_const _)) (e.metric_eq hm),
      Frame.cosmo, hs]
  symm
  apply e.valid.charge_eq
  rw [e.j]
  exact e.chart.density_push hg Λ μ a rfl

theorem pull_lin (hh : IsSymmAt h (x y)) (he : Metric f x y h H) :
    linDensity ((f y).cosmo Λ) ν G H y =
      (f y).charge (linDensity Λ μ g h (x y)) := by
  let a := (f y).fee
  let v := fun z => a * μ (x z)
  have hn := (hg.pull e.chart).nice
  have kh := (hh.pull e.chart.nice).nice
  have hv' : ν y = (((f y).α ^ 2 : KC)⁻¹)^2 * v y := by
    rw [hv, Frame.volume, inv_pow, ← pow_mul, mul_assoc]
  have hs := linDensity_smul_metric e.weight_ne hn Λ v kh hv'
  rw [inv_inv] at hs
  rw [← linDensity_congr (hn.smul (nice_const _)) (e.metric_eq hm)
      (kh.smul (nice_const _)) (e.metric_eq he), Frame.cosmo, hs]
  symm
  apply e.valid.charge_eq
  rw [e.j]
  exact e.chart.linDensity_push hg hh Λ μ a rfl
end

/-- Divergence of a contravariant 2-tensor density in the boost. -/
theorem pull_div {t T : K4 → KM} (ht : niceM t (x y))
    (he : T =ᶠ[hood y] fun z => (f z).charge (t (x z))) :
    divDen G T y = (f y).burden (divDen g t (x y)) := by
  have hn := (hg.pull e.chart).nice
  obtain ⟨σ, hs⟩ := e.sign
  have ht' := nice_pullDen e.chart ht
  have eq : (fun z => σ • pullDen x t z) =ᶠ[hood y] T := by
    filter_upwards [he, e.jac, hs] with z hz hj hfee
    rw [hz, Frame.charge_apply, hfee, Frame.j, hj, mul_smul]
    rfl
  rw [← divDen_metric_congr (hn.smul (nice_const _)) (e.metric_eq hm) T,
      divDen_smul_metric e.weight_ne hn,
      ← (divDen_linear _).congr (ht'.smul (nice_const σ)) eq,
      (divDen_linear _).smul σ ht', e.chart.divDen_pull hg ht,
      Frame.burden_apply, e.j, hood_self hs, mul_smul]

end Fits
end Boost

namespace PoseChart

variable {r : Stave.Gear} {b : ℝ} {g} {c : PoseChart}
    (hc : c.Valid g r b)

theorem near_strip {y : K4} (hy : trans y ∈ panel b) :
    NearZ y (strip r b (y 3)) := by
  refine ⟨max (-b/4) (fee r), fun z hz => ?_⟩
  refine ⟨?_, ((high_pi_iff.mp hz) 3).mono (le_max_right ..)⟩
  change High _ _ at hy ⊢
  rw [← sub_add_cancel (trans z) (trans y)]
  exact .add (high_pi_iff.mpr fun i => ((high_pi_iff.mp hz) i.castSucc).mono (le_max_left ..)) hy

theorem Smooth.holAt {A R : Type} [Reps A R] [Arcs A]
    {F : K4 → A} (h : c.Smooth r b F) {y} (hy : y ∈ c.cell b) : HolAt F y := by
  obtain ⟨p,hp⟩ := near_strip (r:=r) hy.1
  exact ⟨p, fun _ ha hm => h.hol hy.2 ha (fun _ ht => hp (hm ht))⟩

include hc

theorem Valid.near_cell {y} (hy : y ∈ c.cell b) : NearZ y (c.cell b) := by
  obtain ⟨p,hp⟩ := near_strip (r:=r) hy.1
  exact ⟨p, hp.trans (hc.strip_sub hy.2)⟩

variable [Cal.ZoomTheory]

theorem Valid.jac_hit {y} (hy : y ∈ c.cell b) : Jac c.hit y = c.jac y := by
  have hn := niceV_zoom.mpr (hc.hit.holAt hy)
  ext i j : 1
  change D j (fun z => c.hit z i) y = _
  rw [← hn.difZ_D, hc.dif_hit hy]
  simp

theorem Valid.fits {y} (hy : y ∈ c.cell b) (hb : c.β ≠ 0) :
    Boost.Fits c.boostFrame c.hit y where
  chart := ⟨niceV_zoom.mpr (hc.hit.holAt hy), by
    rw [hc.jac_hit hy, hc.jac_det]
    exact mul_ne_zero (pow_ne_zero _ hb) (hc.frame_low hy).ne_zero⟩
  jac := (eventually_mem_set.mpr (mem_nhdsZ.mpr (hc.near_cell hy))).mono fun _ h =>
    (hc.jac_hit h).symm
  scale := .of_forall fun _ => rfl
  ne := hb

end PoseChart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
