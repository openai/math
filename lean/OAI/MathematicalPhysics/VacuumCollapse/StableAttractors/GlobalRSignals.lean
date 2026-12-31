module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthChron
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas

-- internal

/-!
# Chronological tests and early signals

We transfer signals from the two-cylinder description. An exterior
polygonal chain reaching the horizon must stay on the pre side. Thus away
from slab cutoffs these chronological tests give chronology on the strip,
where we also have the ordinary push-up properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

open Cyl Set Filter Topology

namespace ST

/-- One-way crossing of any temporal level. -/
theorem Le.threshold {S : ST} {p q : S} {f : S → ℝ} {a : ℝ}
    (h : S.Le p q) (hc : ContinuousOn f S.pts)
    (ht : ∀ x ∈ S.pts, f x = a → S.TempoAt f x) (hp : a < f p) :
    a < f q := /-impl-/ by
  obtain ⟨x, hx, hm, rfl, rfl⟩ := h
  refine propagate (P := fun t => a < f (x t)) zero_le_one hp ?_
  intro t it
  have c := (hc.comp hx.cont hm) t it
  change Tendsto (fun s => f (x s)) _ (𝓝 (f (x t))) at c
  rcases lt_trichotomy (f (x t)) a with h | h | h
  · filter_upwards [c.eventually (gt_mem_nhds h)] with _ hs using
      ⟨fun _ g => (hs.not_gt g).elim, fun _ g => (h.not_gt g).elim⟩
  · obtain ⟨u, hu, hm⟩ := hx.test t it f (ht _ (hm it) h)
    have tu := mem_of_mem_nhdsWithin it hu
    filter_upwards [hu] with _ su using
      ⟨fun le g => g.trans_le (hm su tu le), fun le g => g.trans_le (hm tu su le)⟩
  · filter_upwards [c.eventually (lt_mem_nhds h)] with _ hs using
      ⟨fun _ _ => h, fun _ _ => hs⟩

theorem tempoAt_of_time {s : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4}
    {x : X 4} {f : X 4 → ℝ} (hs : (coord s G τ).Regular 1) (hx : x ∈ s)
    (hf : CAt 1 f x) (ht : StableAttractors.IsTime (G x) (τ x) (fun i => pd i f x)) :
    (coord s G τ).TempoAt f x := /-impl-/ by
  refine (tempoAt_coord hs hx hf).mpr fun v hv hn => ?_
  have hp := (hs.oriented x hx).isTime_iff.mp ht v hv hn
  rw [dotProduct_comm] at hp
  rw [fderiv_eq_sum]
  exact hp

end ST

variable {E : EarlySlab} {x y : X 4}

namespace EarlySlab.Regular

variable (h : E.Regular)
include h

theorem strip_gated : E.strip.Gated := /-impl-/ h.strip_panel.gated h.strip_regular

theorem pre_of_le (hxy : E.strip.Le x y) (hy : y ∈ E.domain) :
    x ∈ E.domain := /-impl-/
  mem_domain.mpr (h.strip_panel.inside h.strip_regular hxy (mem_domain.mp hy))

theorem pre_strip_open : RelOpen E.stripSet E.domain := /-impl-/ by
  have e : E.domain = E.stripSet \ E.edge := Set.ext fun _ => mem_domain
  rw [e]
  exact h.strip_panel.offEdge

-- begin internal

private theorem bridge_in : E.pre.OpenPiece E.strip 40 id :=
  ST.openPieceCoordIncl h.strip_thick h.pre_strip_open

private theorem convex : E.strip.CausalConvex (id '' E.pre.pts) := by
  rw [image_id]
  exact fun _ _ _ _ hr _ hqr => h.pre_of_le hqr hr

-- end internal

theorem pre_le_iff : E.pre.Le x y ↔ E.strip.Le x y ∧ y ∈ E.domain := /-impl-/ by
  have e := h.bridge_in.le_convex h.pre_regular.rOne h.strip_regular.rOne h.convex (p := x) (q := y)
  exact ⟨fun l => ⟨(e l.left l.right).mpr l, l.right⟩,
    fun ⟨l, hy⟩ => (e (h.pre_of_le l hy) hy).mp l⟩

theorem pre_lt_iff : E.pre.Lt x y ↔ E.strip.Lt x y ∧ y ∈ E.domain := /-impl-/ by
  have e := h.bridge_in.lt_convex h.pre_regular.rOne h.strip_regular.rOne h.convex (p := x) (q := y)
  exact ⟨fun l => ⟨(e l.left l.right).mpr l, l.right⟩,
    fun ⟨l, hy⟩ => (e (h.pre_of_le (l.le h.strip_regular.rOne) hy) hy).mp l⟩

theorem rad_barrier {s : Set (X 4)} (hs : (ST.coord s E.g orient).Regular 1)
    (sub : s ⊆ zone) (hxy : (ST.coord s E.g orient).Le x y)
    {a : ℝ} (ha : a ∈ Icc 0.45 1) (hy : rad y ≤ a) : rad x ≤ a := /-impl-/ by
  refine le_of_not_gt fun hx => hy.not_gt (hxy.threshold continuous_rad.continuousOn ?_ hx)
  rintro z hz rfl
  exact ST.tempoAt_of_time hs hz (rad_cAt (lt_of_lt_of_le (by norm_num) ha.1))
    ((h.useAt (sub hz)).time_rad ha)

/-- Core contains its causal past in the strip. -/
theorem core_of_le (hxy : E.strip.Le x y) (hy : y ∈ core) :
    x ∈ core := /-impl-/
  ⟨hxy.left.1, h.rad_barrier h.strip_regular.rOne
    (h.strip_sub_through.trans h.through_closed.1) hxy ⟨le_rfl, by norm_num⟩ hy.2⟩

-- begin internal

omit h in
private theorem early_of_lt {a : ℝ} (ha : a < 0.46) : a ∈ early .outer :=
  ha.le.trans (show _ ≤ 0.49 by norm_num)

private theorem from_outer (hr : rad y ≤ 1) (ht : y 0 < 0.46) (hg : 0 ≤ Cyl.gap E.horizon y) :
    rad y ∈ Ioo 0 1.5 ∧ cross .outer y ∈ E.stripSet ∧ 0.5 ≤ rad (cross .outer y) ∧
      E.gap (cross .outer y) = Cyl.gap E.horizon y := by
  have rp : 0 < rad y :=
    lt_of_lt_of_le (lt_trans (by norm_num) (h.null.range y (early_of_lt ht)).1)
      (sub_nonneg.mp hg)
  have r : rad y ∈ Ioo 0 1.5 := ⟨rp, hr.trans_lt (by norm_num)⟩
  let x := cross .outer y
  have e : cross .inner x = y := cross_cross (s := .outer) r
  have et : t x = y 0 := by rw [← time_cross, e]
  have er : rad x = 1.5 - rad y := rad_cross r
  have hx : 0.5 ≤ rad x := er.symm ▸ le_trans (by norm_num) (sub_le_sub_left hr _)
  have rx : rad x ∈ Ioo 0 1.5 := by rw [er]; exact ⟨sub_pos.mpr r.2, sub_lt_self _ rp⟩
  have h0 : 0 ≤ x 0 := (sub_lt_self_iff (rad x) |>.mp
    ((et.trans_lt ht).trans_le (le_trans (by norm_num) hx))).le
  have eg := h.gap_cross rx
  rw [e] at eg
  exact ⟨r, ⟨h0, et.trans_lt ht, hg.trans_eq eg.symm⟩, hx, eg⟩

-- end internal

theorem edge_outer (hy : y 0 < 0.46) (hg : Cyl.gap E.horizon y = 0) :
    cross .outer y ∈ E.edge := /-impl-/ by
  have er : rad y = E.horizon y := sub_eq_zero.mp hg
  have hr := (er.trans_lt (h.null.range y (early_of_lt hy)).2).le
  obtain ⟨-, ⟨h0, ht, -⟩, -, eg⟩ := h.from_outer (hr.trans (by norm_num)) hy hg.ge
  exact ⟨h0, ht, eg.trans hg⟩

theorem edge_cross (hy : y ∈ E.edge) :
    Cyl.gap E.horizon (cross .inner y) = 0 ∧ cross .outer (cross .inner y) = y := /-impl-/ by
  have hz := (h.strip_sub_through (E.edge_sub_strip hy)).1
  have hr : rad y ∈ Ioo 0 1.5 :=
    ⟨lt_trans (by norm_num) (h.gap_null hz hy.2.2).2.1, hz.2.2⟩
  exact ⟨(h.gap_cross hr).symm.trans hy.2.2, cross_cross (s := .inner) hr⟩

end EarlySlab.Regular

namespace EarlySlab

variable {g : GField}

-- begin internal
/- Transport a polygonal chain by F. It suffices to check regularity,
strip membership, and cone mapping on the set of points that could occur
along the chain (clock lower bound + subchain to endpoint). -/

private theorem seg_mem {t : ℝ} (s : Step g x y) (ht : t ∈ Icc 0 1) :
    x + t • (y-x) ∈ tube 1 :=
  (tube_convex 1).add_smul_sub_mem s.start s.stop ht

private theorem seg_tail (s : Step g x y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    x + t • (y-x) = y ∨ Ch g (x + t • (y-x)) y := by
  rcases ht.2.lt_or_eq with h | rfl
  · right
    refine Relation.TransGen.single ⟨seg_mem s ht, s.stop, fun u hu => ?_⟩
    have p := sub_pos.mpr h
    have eq : y - (x + t • (y-x)) = (1-t) • (y-x) := by
      rw [sub_smul, one_smul, sub_add_eq_sub_sub]
    rw [eq, smul_smul, add_assoc, ← add_smul]
    refine (s.time _ ?_).smul p
    exact ⟨add_nonneg ht.1 (mul_nonneg hu.1 p.le),
      add_le_of_le_sub_left (mul_le_of_le_one_left p.le hu.2)⟩
  · exact Or.inl (by rw [one_smul, add_sub_cancel])

private theorem transfer_step {F : X 4 → X 4} (s : Step g x y)
    (hf : ∀ z ∈ tube 1, x 0 ≤ z 0 → (z = y ∨ Ch g z y) →
      CAt 1 F z ∧ F z ∈ E.stripSet ∧ ∀ v, Timelike (g z) dtCov v →
        E.strip.Timelike (F z) ((jac F z).mv v)) :
    E.strip.Lt (F x) (F y) := by
  let w (t : ℝ) := x + t • (y-x)
  let v (t : ℝ) := fderiv ℝ F (w t) (y-x)
  have hle := (Ch.time (g := g) (.single s)).le
  have low (t) (ht : t ∈ Icc (0 : ℝ) 1) : x 0 ≤ w t 0 :=
    le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hle))
  have dw (t) : HasDerivAt w (y-x) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have good (t) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hf (w t) (seg_mem s ht) (low _ ht) (seg_tail s ht)
  have arc : E.strip.Arc (F ∘ w) v (Icc 0 1) := by
    refine ST.arc_coord (fun t ht => (good t ht).2.1) ?_ ?_ ?_
    · intro t ht
      exact (((good t ht).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (dw t)).hasDerivWithinAt
    · intro t ht
      exact ((((good t ht).1.continuousAt_fderiv (by simp)).comp
        (dw t).continuousAt).clm_apply continuousAt_const).continuousWithinAt
    · intro t ht
      unfold v
      rw [← jac_mv]
      exact (good t ht).2.2 _ (s.time t ht)
  simpa [w] using arc.lt zero_lt_one Subset.rfl

private theorem transfer {F : X 4 → X 4} (s : Ch g x y)
    (hf : ∀ z ∈ tube 1, x 0 ≤ z 0 → (z = y ∨ Ch g z y) →
      CAt 1 F z ∧ F z ∈ E.stripSet ∧ ∀ v, Timelike (g z) dtCov v →
        E.strip.Timelike (F z) ((jac F z).mv v)) :
    E.strip.Lt (F x) (F y) := by
  induction s with
  | single s => exact transfer_step s hf
  | tail c s ih =>
    refine (ih ?_).trans (transfer_step s (fun z hz h => hf z hz ((Ch.time c).le.trans h)))
    intro z hz h g
    refine hf z hz h (.inr ?_)
    rcases g with rfl | g
    · exact .single s
    · exact .tail g s

-- end internal

namespace Regular

variable (h : E.Regular)
include h

/-- Inner chain starting late gives chronology in the strip:
everything along the chain is in the strip. -/
theorem lt_of_ch (hx : 2 ≤ x 0) (ch : Ch (E.pair .inner) x y) :
    E.strip.Lt x y := /-impl-/ by
  refine transfer (F := id) ch ?_
  intro z hr h0 _
  change rad z ≤ 1 at hr
  have ht : t z < 0.46 := (sub_le_sub hr (hx.trans h0)).trans_lt (by norm_num)
  have hz : z ∈ E.stripSet := ⟨le_trans (by norm_num) (hx.trans h0), ht,
    (h.gap_pos (ht.le.trans (by norm_num)) (hr.trans (by norm_num))).le⟩
  refine ⟨contDiffAt_id, hz, fun v hv => ?_⟩
  rw [jac_id, Mat.one_mv]
  exact ((h.useAt (h.strip_sub_through hz).1).timelike_inner hr v).mpr hv

-- begin internal

private theorem gap_back (hy : y 0 < 0.46) (hg : Cyl.gap E.horizon y = 0)
    (hc : x = y ∨ Ch (E.pair .outer) x y) : x 0 < 0.46 ∧ 0 ≤ Cyl.gap E.horizon x := by
  rcases hc with rfl | ch
  · exact ⟨hy, hg.ge⟩
  refine ⟨ch.time.trans hy, le_of_not_gt fun hn => ?_⟩
  have h1 : IsHorizon 1 .outer (E.pair .outer) (early .outer) E.horizon :=
    { h.null with reg := fun x hx hr => (h.null.reg x hx hr).lower (by decide) }
  have b := h1.barrier_ch_on (fun p hp ht => (h.good.good _ p ⟨hp, ht⟩).temporal)
    ch (fun _ ht => early_of_lt (ht.2.trans_lt hy))
  simp only [Side.sign, one_mul] at b
  exact (b hn.le).ne hg

-- end internal

/-- Two-part chain from late inner point to early outer horizon point
gives chronology in the strip: also along the outer chain we stay
in the strip because we can't come to the horizon from outside. -/
theorem lt_of_send (hx : 2 ≤ x 0) (hs : Send E.pair x y)
    (hy : y 0 < 0.46) (hg : Cyl.gap E.horizon y = 0) :
    E.strip.Lt x (cross .outer y) := /-impl-/ by
  obtain ⟨z, hz, hfirst, hsecond⟩ := hs
  have e : cross .outer (cross .inner z) = z := cross_cross (s := .inner) (over_rad hz)
  have hzy : E.strip.Lt z (cross .outer y) := by
    rw [← e]
    apply transfer hsecond
    intro w hw _ hc
    obtain ⟨ht, hg⟩ := h.gap_back hy hg hc
    obtain ⟨hr, hw, ge, -⟩ := h.from_outer hw ht hg
    refine ⟨cross_cAt hr.1, hw, fun v hv => ?_⟩
    apply ((h.useAt (h.strip_sub_through hw).1).timelike_outer ge _).mpr
    change Timelike (E.pair _ (cross Side.outer.other _)) _
      ((jac (cross Side.outer.other) _).mv _)
    rw [cross_cross hr, ← Mat.mm_mv, cross_mm hr, Mat.one_mv]
    exact hv
  rcases hfirst with ch | ⟨rfl, _⟩
  · exact (h.lt_of_ch hx ch).trans hzy
  · exact hzy

end Regular
end EarlySlab

namespace CollapsePatch.Embedded

variable {S : ST} {P : CollapsePatch S} {base : Set S}
variable (h : P.Embedded base) (hs : S.Regular 40) (he : P.early.Regular)
include h hs he

theorem lt_of_strip (hxy : P.early.strip.Lt x y) (hy : y ∈ P.domain) :
    S.Lt (P.place x) (P.place y) := /-impl-/
  (h.isoEmb.coneEmb h.regular.rOne hs.rOne).lt h.regular.rOne hs.rOne
    (he.pre_lt_iff.mpr ⟨hxy, hy⟩)

theorem le_of_strip (hxy : P.early.strip.Le x y) (hy : y ∈ P.domain) :
    S.Le (P.place x) (P.place y) := /-impl-/
  (h.isoEmb.coneEmb h.regular.rOne hs.rOne).le h.regular.rOne hs.rOne
    (he.pre_le_iff.mpr ⟨hxy, hy⟩)

end CollapsePatch.Embedded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
