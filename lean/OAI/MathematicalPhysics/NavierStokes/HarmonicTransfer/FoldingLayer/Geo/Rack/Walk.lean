module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Geo.Rack.Lift

/-!
# Realization in the disk

Take the lift down to the pillow, restore the placement scalings, and use
a density correction to obtain the exact area maps.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Geo.Rack

open Analysis.AsymptoticField Meridian Pricing Long Settings Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

/-!
## From lift to disk

Descend `F` in unit pillow coordinates. There are three chart types:
* away from center cores we descend along the regular projection;
* at inner centers we descend a scaling along the bud chart;
* in a thin layer at the edge the map is exactly identity,
  so we take this extension outside too.

-/

section

variable [Settings]

/-- Step map in unit coordinates. -/
def down (t : 𝓡) (x : Plane) : Plane :=
  if h : rsq x < 1 then pillow.proj (F t (pillow_good.onto h).choose) else x

/-! ## Set-theoretic descent -/

variable {t : 𝓡} {x y : Plane}

lemma down_out (t : 𝓡) (hx : 1 ≤ rsq x) : down t x = x :=
  dite_eq_right hx.not_gt

lemma InCore.small (hx : InCore x) : rad x < pillow.size := by
  ptrop [hx, pillow_good.size_fat, pillow_good.size_pos]

namespace Leg

variable (h : Leg t)
include h

lemma site_F (i) : Site i (F t x) ↔ Site i x := by
  refine ⟨fun hx => ?_, h.F_cov.site⟩
  obtain ⟨p, hp, e⟩ := h.F_cov.site_lift hx
  exact ((F_paid.bij h).1 e ▸ hp)

lemma deck_F : Deck (F t x) ↔ Deck x := by
  rw [← site_none, h.site_F, site_none]

lemma nc_F (hx : ¬ Center x) : ¬ Center (F t x) := by
  intro hc
  obtain ⟨i, hi⟩ := center_site hc
  exact hx ((h.site_F _).mp hi).center

lemma down_proj (hx : ¬ Deck x) :
    down t (pillow.proj x) = pillow.proj (F t x) := by
  have hi := pillow_good.inside hx
  rw [down, dite_eq_left hi]
  obtain ⟨hy, e⟩ := (pillow_good.onto hi).choose_spec
  exact (pillow_good.fiber (h.deck_F.not.mpr hy) (h.deck_F.not.mpr hx)).mpr
    (Or.imp h.F_cov.sub_deck h.F_cov.add_deck ((pillow_good.fiber hy hx).mp e))

/-! ## Core action -/

lemma down_bud (i : Fin 3) (hy : InCore y) :
    down t (pillow.budChart i y) = pillow.budChart i (ratio t • y) := by
  obtain ⟨x, rfl⟩ := bud_onto y
  have hx : InCore x := by ptrop [hy, rad_bud x]
  have hx' : InCore (ratio t • x) := by ptrop [hx, h.ratio_hi]
  have hp : Site (some i) (pin i) := post_site _
  have hn : ¬ Deck (pin i + x) := by
    intro hd
    have he : rad (pin i + x - pin i) < 1 / 4 := by rw [add_sub_cancel_left]; ptrop [hx]
    exact Option.some_ne_none _ (hp.unique_near (site_none.mpr hd) he (by simp)).1
  rw [← pillow_good.bud_chart i hx.small, h.down_proj hn, h.core hp hx, stretchSite,
    pillow_good.chart_bud (h.F_cov.site hp).deck (by simpa using hx'.small),
    add_sub_cancel_left, bud_smul h.ratio_pos]

end Leg

/-- Near (or outside) the rim. -/
def Shallow (x : Plane) : Prop :=
  ∃ d : 𝓡, d ≺ₐ coreSize ^ 2 ∧ 1 - rsq x < d

abbrev thin := (tab 60001)⁻¹

omit [Settings] in
lemma shallow_thin (hx : 1 - rsq x < thin) : Shallow x := ⟨_, by ctrop, hx⟩

lemma shallow_proj (hx : ¬ Deck x) {p} (hp : Deck p) (hd : InCore (x - p)) :
    Shallow (pillow.proj x) := by
  rw [← sub_add_cancel x p, pillow_good.deck _ hp]
  have hn := sub_ne_zero.mpr (show x ≠ p from fun e => hx (e.symm ▸ hp))
  have ht := (pillow_good.depth (by ptrop [hd]) hn).1
  exact ⟨1 - rsq _ + thin, by ptrop [hd, ht], lt_add_of_pos_right _ (by ctrop)⟩

lemma Leg.down_shallow (h : Leg t) (hx : Shallow x) : down t x = x := by
  rcases lt_or_ge (rsq x) 1 with hi | hi
  · obtain ⟨d, hd, hd'⟩ := hx
    obtain ⟨y, hy, rfl⟩ := pillow_good.onto hi
    obtain ⟨p, hp, he⟩ := pillow_good.depth_deck hy
    have hm : InCore (y - p) := by ptrop [he, hd, hd', sub_pos.mpr hi]
    rw [← sub_add_cancel y p, pillow_good.deck _ hp]
    have hn : ¬ Deck (y - p) := fun h => hy (by simpa using h.add hp)
    rw [h.down_proj hn, h.outer_core hm]
  · exact down_out t hi

lemma Shallow.not_deep (hx : Shallow x) : ¬ Deep x := by
  obtain ⟨d, hd, hd'⟩ := hx
  rw [Deep, not_le]
  exact hd'.trans (by ptrop [hd, L_pos, L_le, K_one])

/-! ## Joint regularity -/

/-- Open chart of the disk, on which descent has been carried out. -/
private structure Chart (s : Set (𝓡 × Plane)) : Prop where
  dom : OpenRep s
  reg : RegularOn (Function.uncurry down) s

private lemma Chart.union {s u} (hs : Chart s) (hu : Chart u) : Chart (s ∪ u) :=
  ⟨hs.dom.union hu.dom, hs.reg.union hu.reg hs.dom hu.dom⟩

private lemma chart {s : Set (𝓡 × Plane)} (hs : OpenRep s)
    {f : Plane → Plane} (hf : RegularOn (fun p => f p.2) s)
    (hj : ∀ p ∈ s, jac f p.2 ≠ 0)
    (hg : RegularOn (fun p => down p.1 (f p.2)) s) :
    Chart ((fun p => (p.1, f p.2)) '' s) := by
  have ht := RegularOn.id.fst.prod hf
  have hb (p) (hp : p ∈ s) :=
    bijective_fderiv_fiber (p := fun _ : 𝓡 => f)
      (hf.regAt (hs.isOpen.mem_nhds hp)).diff (bijective_of_jac (hj p hp))
  exact ⟨OpenRep.image_of_reg hs ht hb, ht.descend hg hs hb⟩

private lemma proj_chart :
    Chart ((fun p => (p.1, pillow.proj p.2)) '' (steps ×ˢ {x | ¬ Center x})) := by
  refine chart (Band.good.prod noncenter_open)
    (pillow_good.reg.comp RegularOn.id.snd (fun _ hp => hp.2))
    (fun _ hp => by rw [pillow_good.area hp.2]; exact pillow_good.J_pos.ne') ?_
  exact (pillow_good.reg.comp (F_paid.joint.mono (fun _ hp => ⟨hp.1, trivial⟩))
    (fun _ hp => Leg.nc_F hp.1 hp.2)).congr
      (fun _ hp => Leg.down_proj hp.1 (fun hd => hp.2 hd.center))

private lemma mark_chart (i : Fin 3) :
    ∃ s, Chart s ∧ ∀ t, Leg t → (t, pillow.mark i) ∈ s := by
  have hz : InCore 0 := by ptrop
  obtain ⟨u, uo, uz, ur⟩ := (pillow_good.bud_avr i hz.small).reg
  obtain ⟨r, hp, hr⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (uo.mem_nhds uz) (near_tiny (by ctrop) hz))
  let b := Metric.ball (0 : Plane) r
  let g (p : 𝓡 × Plane) := ratio p.1 • p.2
  let v := steps ×ˢ b
  let s := v ∩ g ⁻¹' b
  have hb : OpenRep b := .ball ..
  have hg : RegularOn g v :=
    (ratio_tempo.comp RegularOn.id.fst (fun _ h => h.1)).smul RegularOn.id.snd
  have hs : OpenRep s := (Band.good.prod hb).inter_preimage hg.ni hb
  refine ⟨_, chart hs (ur.comp RegularOn.id.snd (fun _ h => (hr h.1.2).1))
    (fun _ h => ?_) ?_, ?_⟩
  · rw [pillow_good.bud_area i (InCore.small (hr h.1.2).2)]
    exact (half_pos pillow_good.J_pos).ne'
  · exact (ur.comp (hg.mono inter_subset_left) (fun _ h => (hr h.2).1)).congr
      (fun _ h => Leg.down_bud h.1.1 i (hr h.1.2).2)
  · have bz := Metric.mem_ball_self (x := (0 : Plane)) hp
    refine fun t ht => ⟨(t, 0), ⟨⟨ht, bz⟩, ?_⟩, ?_⟩
    · simpa only [mem_preimage, g, smul_zero] using bz
    · exact Prod.ext rfl (pillow_good.mark_bud i)

private lemma rim_chart : Chart (steps ×ˢ {x | 1 - rsq x < thin}) :=
  ⟨Band.good.prod ((OpenRep.Iio _).preimage ((NearlyInternalOn.const _).sub regular_rsq.ni)),
    RegularOn.id.snd.congr (fun _ h => Leg.down_shallow h.1 (shallow_thin h.2))⟩

lemma down_reg : RegularOn (Function.uncurry down) (steps ×ˢ univ) := by
  choose s hs hm using mark_chart
  have hall : Chart (⋃ i, s i) :=
    ⟨OpenRep.iUnion (fun i => (hs i).dom),
      regularOn_iUnion (fun i => (hs i).dom) (fun i => (hs i).reg)⟩
  apply (rim_chart.union (proj_chart.union hall)).reg.mono
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rcases le_or_gt 1 (rsq x) with hx | hx
  · exact .inl ⟨ht, (sub_nonpos.mpr hx).trans_lt (by ctrop)⟩
  right
  obtain ⟨y, hy, rfl⟩ := pillow_good.onto hx
  by_cases hc : Center y
  · obtain ⟨i, hi⟩ := hc.cases.resolve_left hy
    have e := pillow_good.deck (pin i) hi
    rw [add_sub_cancel] at e
    rw [e]
    exact .inr (mem_iUnion.mpr ⟨i, hm i t ht⟩)
  · exact .inl ⟨(t, y), ⟨ht, hc⟩, rfl⟩

/-! ## Price and Jacobian

Here the chart overlap sizes are explicit; no local choice of
radius enters the price.
-/

omit [Settings] in
lemma OffCore.far (hx : OffCore x) (p) (hp : Center p) :
    coreSize ≼ₐ rad (x - p) := by ptrop [hx p hp]

omit [Settings] in
lemma OffCore.nc (hx : OffCore x) : ¬ Center x := by
  intro h
  exact hx x h (by rw [sub_self]; ptrop)

lemma OffCore.proj_fare (hx : OffCore x) :
    Fare (tab 30000) pillow.proj x := by
  have hj := pillow_good.area hx.nc
  refine ⟨by ctrop, ?_, hj.symm ▸ pillow_good.J_pos, by ctrop [hj, pillow_good.J_fat]⟩
  by_cases hc : Clear x
  · exact (pillow_good.avr hc).vjet.offset.mono_set (coin_le (by ctrop))
  · obtain ⟨p, hp, h⟩ := near_of_not_clear hc
    have hn : x ≠ p := fun e => hx.nc (e.symm ▸ hp)
    exact (pillow_good.osculating hp (by ptrop [h]) hn).offset.mono_set (coin_le (hx.far p hp))

lemma InCore.bud_fare (hx : InCore x) (i) :
    Fare 1 (pillow.budChart i) x := by
  have hj := pillow_good.bud_area i hx.small
  exact ⟨by ctrop, (pillow_good.bud_avr i hx.small).vjet.offset.mono_set (coin_le (by ctrop)),
    hj.symm ▸ half_pos pillow_good.J_pos, by ctrop [hj, pillow_good.J_fat]⟩

namespace Leg

variable (h : Leg t)
include h

omit h in
/-- Descent of the two spatial estimates in a chart. -/
private lemma by_chart {f g : Plane → Plane} {C D}
    (inBill : Fare C f x)
    (outBill : Fare C f (g x))
    (jac_same : jac f (g x) = jac f x)
    (changeBill : Fare D g x)
    (cheap : C ^ 6 * (D * C) ≼ₐ tab 4000000)
    (chart_eq : (fun y => down t (f y)) =ᶠ[𝓝 x] (fun y => f (g y)))
    (jac_change : Deep (f x) → jac g x = ratio t ^ 2) :
    Fare (tab 4000000) (down t) (f x) ∧
      (Deep (f x) → jac (down t) (f x) = ratio t ^ 2) := by
  have bill := (inBill.descend ((outBill.comp changeBill).congr chart_eq)).mono cheap
  refine ⟨bill, fun hd => ?_⟩
  apply mul_right_cancel₀ inBill.pos.ne'
  rw [← jac_comp bill.diff inBill.diff, jac_congr chart_eq,
    jac_comp outBill.diff changeBill.diff, jac_same, jac_change hd, mul_comm]

lemma down_off (hx : OffCore x) :
    Fare (tab 4000000) (down t) (pillow.proj x) ∧
      (Deep (pillow.proj x) → jac (down t) (pillow.proj x) = ratio t ^ 2) := by
  refine by_chart hx.proj_fare (h.offCore hx).proj_fare
    (by rw [pillow_good.area hx.nc, pillow_good.area (h.offCore hx).nc])
    (F_paid.fare h x) (by ctrop) ?_ ?_
  · filter_upwards [eventually_noncenter hx.nc] with y hy
    exact h.down_proj (fun hd => hy hd.center)
  · intro hd
    rw [h.ratio_sq, eq_div_iff h.prev.R_pos.ne', mul_comm]
    exact h.jacF (hd.away (fun hy => hx.nc hy.center))

lemma down_inner (i) (hx : InCore x) :
    Fare (tab 4000000) (down t) (pillow.budChart i x) ∧
      (Deep (pillow.budChart i x) → jac (down t) (pillow.budChart i x) = ratio t ^ 2) := by
  have hy : InCore (ratio t • x) := by ptrop [hx, h.ratio_hi]
  exact by_chart (hx.bud_fare i) (hy.bud_fare i)
    ((pillow_good.bud_area i hy.small).trans (pillow_good.bud_area i hx.small).symm)
    (Fare.scale h.ratio_lo h.ratio_hi x) (by ctrop)
    ((near_tiny (by ctrop) hx).mono (fun _ => h.down_bud i))
    (fun _ => jac_smul ..)

lemma down_price (x) :
    Fare (tab 4000000) (down t) x ∧
      (Deep x → jac (down t) x = ratio t ^ 2) := by
  by_cases hx : Shallow x
  · refine ⟨((Fare.identity x).mono (by ctrop)).congr ?_,
      fun hd => (hx.not_deep hd).elim⟩
    obtain ⟨d, hd, he⟩ := hx
    have hc : ContinuousAt (fun y => 1 - rsq y) x :=
      continuousAt_const.sub regular_rsq.atPoint.diff.continuousAt
    exact (hc.eventually (gt_mem_nhds he)).mono (fun _ hy => h.down_shallow ⟨d, hd, hy⟩)
  have hi : rsq x < 1 :=
    lt_of_not_ge (fun e => hx (shallow_thin ((sub_nonpos.mpr e).trans_lt (by ctrop))))
  obtain ⟨y, hy, rfl⟩ := pillow_good.onto hi
  by_cases ho : OffCore y
  · exact h.down_off ho
  unfold OffCore at ho
  push Not at ho
  obtain ⟨p, hp, hd⟩ := ho
  rcases hp.cases with hp' | ⟨i, hi⟩
  · exact (hx (shallow_proj hy hp' hd)).elim
  · rw [pillow_good.chart_bud hi hd.small]
    exact h.down_inner i (by ptrop [hd, rad_bud (y - p)])

end Leg

lemma down_paid : Paid (tab 4000000) steps down :=
  ⟨down_reg, fun h x => (Leg.down_price h x).1⟩

end

/-!
## The unit-scale vehicle

Return to the scaled disks. Correct the outer error using the map
prescribing density `jac Z`. This density correction is exactly
identity where we need to transport tickets; and on the exterior
it agrees with `Z`. This gives true area preservation and true
exterior fixing in a single operation.

-/

variable [Settings]

/-- Step map, before the outer correction. -/
def Z (t) (x) := rim (t - 1) • down t ((rim t)⁻¹ • x)

/-- Density correction. -/
def H (t) := Density.map (jac (Z t))

private lemma scale_out : Paid 1 steps (fun t x => rim (t - 1) • x) :=
  Paid.scale (rim_tempo.comp prev_tempo leg_prev)
    (fun _ h => ⟨(Leg.prev h).rim_lo, (Leg.prev h).rim_hi⟩)

lemma Node.inv_lo {t} (h : Node t) : 1 ≼ₐ (rim t)⁻¹ := by ctrop [h.rim_hi, h.rim_pos]

lemma Node.inv_hi {t} (h : Node t) : (rim t)⁻¹ ≼ₐ 1 := by ctrop [h.rim_lo]

private lemma scale_in : Paid 1 steps (fun t x => (rim t)⁻¹ • x) :=
  Paid.scale ((rim_tempo.mono leg_node).inv (fun _ h => (Leg.node h).rim_pos.ne'))
    (fun _ h => ⟨(Leg.node h).inv_lo, (Leg.node h).inv_hi⟩)

lemma Z_paid : Paid (tab 4000000) steps Z :=
  (scale_out.chain (down_paid.chain scale_in)).raise (by ctrop)

lemma Z_dye : Dye ((tab 4000000) ^ 2) steps (fun t => jac (Z t)) :=
  Z_paid.dye

/-! ## The density correction where needed -/

variable {t : 𝓡} {x : Plane}

lemma Leg.Z_move (h : Leg t) (hx : Safe t 1 x) :
    Z t (ticket t x) = ticket (t - 1) (G t x) := by
  have hn := (h.node.clear_S hx).not_center
  rw [Z, ticket, ← rim, inv_smul_smul₀ h.node.rim_pos.ne',
    h.down_proj (fun hd => hn hd.center), h.F_move hx]
  rfl

lemma Leg.jacZ (h : Leg t) (hx : Deep ((rim t)⁻¹ • x)) :
    jac (Z t) x = 1 := by
  have d := h.down_price ((rim t)⁻¹ • x)
  have f := Fare.scale h.node.inv_lo h.node.inv_hi x
  have g := Fare.scale h.prev.rim_lo h.prev.rim_hi
  unfold Z
  rw [jac_comp (g _).diff (d.1.comp f).diff, jac_comp d.1.diff f.diff,
    d.2 hx, jac_smul, jac_smul, ratio]
  field_simp [h.node.rim_pos.ne', h.prev.rim_pos.ne']

lemma Leg.H_ticket (h : Leg t) (hx : Safe t 1 x) :
    H t (ticket t x) = ticket t x := by
  rw [H, Density.map_of_const 1, csqrt_one, one_smul]
  intro y hy
  apply h.jacZ
  apply (h.node.deep hx).move
  rw [ticket, rsq_smul] at hy
  rw [rsq_smul, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos h.node.rim_pos)]
  exact hy

lemma Leg.Z_out (h : Leg t) (hx : R t ≤ rsq x) :
    Z t x = (ratio t)⁻¹ • x := by
  have hy : 1 ≤ rsq ((rim t)⁻¹ • x) := by
    rw [rsq_smul, inv_pow, h.node.rim_sq, le_inv_mul_iff₀ h.node.R_pos, mul_one]
    exact hx
  rw [Z, down_out _ hy, smul_smul, ratio, inv_div, div_eq_mul_inv]

lemma Leg.H_out (h : Leg t) (hx : R t ≤ rsq x) :
    H t x = (ratio t)⁻¹ • x := by
  rw [H, Density.map_jac_eq_of_exterior (Z_paid.reg h) (RegularOn.smul (by fun_prop) .id)
    (fun _ hy => h.Z_out (hx.trans hy)),
    Density.map_of_const _ (fun _ _ => jac_smul ..), csqrt_sq_eq_abs,
    abs_of_pos (inv_pos.mpr h.ratio_pos)]

lemma H_paid : Paid (tab 48000000) steps H := by
  refine ⟨Z_dye.program_map, fun {t} (h : Leg t) x => ?_⟩
  rcases le_or_gt (rsq x) (R t) with hx | hx
  · have hx' : Limited x := by ptrop [hx, h.node.R_upper]
    exact ((Z_dye.ink h).map_fare hx').mono (by ctrop)
  · apply ((Fare.scale (a := (ratio t)⁻¹) (by ctrop [h.ratio_hi, h.ratio_pos])
      (by ctrop [h.ratio_lo]) x).mono (by ctrop)).congr
    filter_upwards [regular_rsq.atPoint.diff.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    exact h.H_out hy.le

/-! ## Vehicle verification -/

/-- Vehicle step map: correct the density via `H`. -/
def ride (t) (x) := Z t (undo (H t) x)

lemma ride_paid : Paid (tab rideExponent) steps ride :=
  (Z_paid.chain H_paid.inv).raise (by ctrop)

lemma Leg.ride_H (h : Leg t) (x) : ride t (H t x) = Z t x := by
  rw [ride, H_paid.undo_apply h]

lemma Leg.ride_area (h : Leg t) (x) : jac (ride t) x = 1 := by
  obtain ⟨y, rfl⟩ := (H_paid.bij h).2 x
  apply mul_right_cancel₀ (H_paid.fare h y).pos.ne'
  rw [← jac_comp (ride_paid.diff h _) (H_paid.diff h y), funext (h.ride_H), one_mul]
  exact ((Z_dye.ink h).jac_eq y).symm

lemma Leg.ride_out (h : Leg t) (hx : 1 ≤ rsq x) : ride t x = x := by
  have hy : R t ≤ rsq (ratio t • x) := by
    rw [rsq_smul, h.ratio_sq, div_mul_eq_mul_div, le_div_iff₀ h.prev.R_pos]
    exact mul_le_mul_of_nonneg_left (h.prev.R_upper.trans hx) h.node.R_pos.le
  have e := h.ride_H (ratio t • x)
  rwa [h.H_out hy, h.Z_out hy, inv_smul_smul₀ h.ratio_pos.ne'] at e

lemma Leg.ride_move (h : Leg t) (hx : Safe t 1 x) :
    ride t (ticket t x) = ticket (t - 1) (G t x) := by
  have e := h.ride_H (ticket t x)
  rwa [h.H_ticket hx, h.Z_move hx] at e

end HarmonicTransfer.FoldingLayer.Geo.Rack

end

end OAI.MathematicalPhysics.NavierStokes
