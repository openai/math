module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.API

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.Make.Disk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Stamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap

/-!
# Chamber layers from the cuts

Cf. Ak1, Ak4. Complete the disk to a quiet-leg seam on the past side,
and the fold to a quiet-leg seam on the future side. Each layer now
lies in a single chart. This file verifies their local spacetime
geometry: spacelike graph embeddings, upright signs, vacuum, and
control of the aperture at the side, the seam and the fold.

We use the cylinder metric for both layers. Their geometry here is
reference geometry, for the splicing stage; it calls for no through
evolution estimate for an actual launch. In the crease case, in
particular, this lets us use a simple through stop in E, while in
the closed case we already have a reference null sheet.

Reference data for Σ and the fold, and agreement with cylinder
layers and tangent-station prescriptions. Cf. Za, Ak.

* First the disk-plus-leg data in physical spatial labeling and
  physical orientation. Through the layer these are induced from
  the vacuum spacetime. Across and beyond merger with both seams,
  use the given leg. The overlap lemma uses the slice-geometry
  facts, also taking care of the outward time
  convention on the past side.
* Change marking to launch data. This agrees with the prototype
  on the central disk and brings smooth static data to the
  exterior of an only somewhat larger disk.
* Fold data: for comparison to actual launches we specify these
  on the entire labeling space. On the part of the fold used
  in our future layer we check them — under the fold-specific
  change of labeling — against spacetime. Here the chamber I
  chart handles the rounding region and the E chart the part
  extending through the aperture boundary.
* Assemble the outcomes `Cuts.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.Make

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

open Real World Cyl Door
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt
open Host

section

variable {p : V 4} {y z : V 3}

/-! ## Reading the cylinder in charts -/

/-- In a chart with temporal slices we can read the cylinder metric
and its induced data directly in the usual slice convention.
Here `g` is the physical geometry (possibly reverse). -/
structure Sheet (g : Lor (flat 4)) (F : V 4 → V 4) (p : V 4) : Prop where
  reg : g.Regular 2 X
  mem : F p ∈ X
  cd : ContDiff ℝ ∞ F
  det (q) : (jacmat F q).det ≠ 0
  time : ((g.cone (F p)).pull (jacmat F p)).temporal (Pi.single 0 1)

namespace Sheet
open Cone.Extensions

variable {g : Lor (flat 4)} {F : V 4 → V 4}
variable (h : Sheet g F p)
include h

lemma sliced : Sliced (Coord.pullback F g.mat p) :=
  ((h.reg.good _ h.mem).pull (h.det p)).sliced h.time

lemma cone :
    Cone.ofSlice (Coord.pullback F g.mat p) =
      (g.cone (F p)).pull (jacmat F p) :=
  ((h.reg.good _ h.mem).pull (h.det p)).slice_eq h.time

lemma iso :
    (g.pullback (flat 4) F).LocalIso g ∞ (F ⁻¹' X) X F :=
  Lor.localIso_pullback (h.reg.isOpen.preimage h.cd.continuous) (mapsTo_preimage _ _)
    (((cd_iff_contDiff (flat 4) (flat 4)).mpr h.cd).of_le (by decide)).cdOn
    (fun q _ => h.det q)

lemma near : ∀ᶠ q in 𝓝 p, Sheet g F q := by
  have hx := h.iso.isOpen.mem_nhds h.mem
  have hc := (Lor.goodOn_flat.mp (h.iso.goodOn h.reg.toGoodOn)).2.continuousAt hx
  filter_upwards [hx, hc.tendsto.eventually_temporal tendsto_const_nhds h.time] with q hx ht
  exact { h with mem := hx, time := ht }

lemma local_iso :
    ∃ U, p ∈ U ∧ (Lor.ofSlice (Coord.pullback F g.mat)).LocalIso g 1 U X F := by
  obtain ⟨U, hs, ho, hp⟩ := mem_nhds_iff.mp h.near
  have i := (h.iso.restrict ho (fun _ hq => (hs hq).mem)).of_le
    (by decide : 1 ≤ (∞ : ℕ∞ω))
  exact ⟨U, hp, i.congr_cone (fun _ hq => (hs hq).cone) (fun _ _ => rfl)⟩

lemma vacuum [CurvatureAPI] {k : ℕ}
    (hg : g.Regular k X)
    (hv : ∀ᶠ x in 𝓝 (F p), Coord.ricci g.mat x = 0) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k (Coord.pullback F g.mat) q ∧
      Sliced (Coord.pullback F g.mat q) ∧ Coord.ricci (Coord.pullback F g.mat) q = 0 := by
  have hr := (h.iso.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).regular hg reg_flat
  filter_upwards [h.near, h.cd.continuous.continuousAt.eventually hv] with q hq hv
  refine ⟨(Lor.regular_flat.mp hr).2.2.contDiffAt (hr.isOpen.mem_nhds hq.mem), hq.sliced, ?_⟩
  have he := h.iso.two.ricci h.reg (x := q) hq.mem
  rw [Mfd.ricci_flat, Mfd.ricci_flat, hv, zero_pull] at he
  exact he

omit h in
lemma slice [SecondAPI] [SurfaceAPI] (h : Sheet g F (tx 0 y)) :
    Coord.sliceData (Coord.pullback F g.mat) 0 y = g.induced (F ∘ tx 0) y ∧
      (g.first (flat 3) (F ∘ tx 0) y).PosDef := by
  obtain ⟨_, hm, i⟩ := h.local_iso
  have d : CdAt (flat 3) (flat 4) 2 (tx 0) y :=
    (cd_iff_contDiff (flat 3) (flat 4)).mpr (contDiff_const.tx contDiff_id) y
  have eq := Coord.sliceData_eq_induced h.sliced
  have hp : ((Lor.ofSlice (Coord.pullback F g.mat)).induced (tx 0) y).1.PosDef :=
    eq ▸ h.sliced.sliceMetric_posDef
  have e₁ := i.first_comp (d.of_le (by decide)) hm
  have e₂ := i.dataK_comp (h.reg.of_le (by decide)) d hm hp
  exact ⟨eq.trans (Prod.ext e₁.symm e₂.symm), e₁.symm ▸ hp⟩

omit h in
lemma of_rising (reg : g.Regular 2 X) (mem : F p ∈ X)
    (cd : ContDiff ℝ ∞ F) (det : ∀ q, (jacmat F q).det ≠ 0)
    {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f (F p))
    (ht : Rising (g.cone (F p)) (F p) f)
    (he : f ∘ F = fun u => u 0) :
    Sheet g F p := by
  have hr := (rising_pull (cd.differentiable (by decide) p) (det p) hf zero_lt_one).mpr ht
  rw [Cone.scale_one, he, rising_time] at hr
  exact ⟨reg, mem, cd, det, hr⟩

end Sheet

lemma rising_temporal {c : Cone 4} {f : V 4 → ℝ} :
    Rising c p f ↔ c.temporal (grad f p) := by simp only [Rising, Cone.temporal, grad_dot]

lemma d_offset {f : V 3 → ℝ} (h : ContDiff ℝ ∞ f) :
    Differentiable ℝ (offset f) :=
  (differentiable_apply _).sub ((h.differentiable (by decide)).comp differentiable_id.sp)

lemma order_bound (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

lemma rising_reverse {c : Cone 4} {f : V 4 → ℝ}
    (h : Rising c p f) : Rising c.reverse p (-f) := by
  intro v hv hn
  rw [fderiv_neg, neg_apply, ← map_neg]
  exact h _ ((c.reverse_causal _).mp hv) (neg_ne_zero.mpr hn)

lemma det_left {n : ℕ} {F G : V n → V n}
    (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (he : G ∘ F = id) (q) :
    (jacmat F q).det ≠ 0 := by
  have h := jacmat_comp (hg.differentiable (by decide) _) (hf.differentiable (by decide) q)
  rw [he, jacmat_id] at h
  exact Matrix.det_ne_zero_of_left_inverse h.symm

/-- The floor's temporal sign, and reading off its slice data. -/
structure Print (L : Layer) (g : Lor (flat 4)) (J : V 3 → V 4) (y : V 3) : Prop where
  temporal :
    (Cone.ofSlice (L.g (L.base y))).temporal (grad L.floorTime (L.base y))
  read : L.slice y = g.induced J y
  space : (g.first (flat 3) J y).PosDef

/-- To read the bottom of a layer, straighten its floor. Use the
chart `F` after the straightening shift `e`, so the witness `f`
for spacelikeness in physical coordinates then reads simply as
coordinate zero. -/
lemma Sheet.imprint [SecondAPI] [SurfaceAPI]
    {L : Layer} {g : Lor (flat 4)} {F : V 4 → V 4} {J : V 3 → V 4}
    (h : Sheet g F (L.base y)) (hg : L.g = Coord.pullback F g.mat)
    (hb : ContDiff ℝ ∞ L.b) (hj : F ∘ L.base = J) {f : V 4 → ℝ}
    (hf : Differentiable ℝ f) (ht : Rising (g.cone (J y)) (J y) f)
    (he : f ∘ F = L.floorTime) :
    Print L g J y := by
  subst J
  have ht' : (Cone.ofSlice (L.g (L.base y))).temporal (grad L.floorTime (L.base y)) := by
    have hr := (rising_pull (h.cd.differentiable (by decide) _) (h.det (L.base y))
      (hf _) zero_lt_one).mpr ht
    rw [Cone.scale_one, he] at hr
    rw [hg, h.cone]
    exact rising_temporal.mp hr
  let e (p : V 4) := tx (p 0 + L.b (sp p)) (sp p)
  have de : ContDiff ℝ ∞ e :=
    ((contDiff_apply ℝ ℝ 0).add (hb.comp contDiff_id.sp)).tx contDiff_id.sp
  have dn : ∀ q, (jacmat e q).det ≠ 0 :=
    det_left de (((contDiff_apply ℝ ℝ 0).sub (hb.comp contDiff_id.sp)).tx contDiff_id.sp)
      (by ext1; simp [e])
  have eq : e ∘ tx 0 = L.base := by ext1; simp [Layer.base, e]
  have hm : Sheet g (F ∘ e) (tx 0 y) := by
    refine .of_rising h.reg ?_ (h.cd.comp de) ?_ (hf _) ?_ ?_
    · change F ((e ∘ tx 0) y) ∈ X
      rw [eq]; exact h.mem
    · intro q
      rw [jacmat_comp (h.cd.differentiable (by decide) _) (de.differentiable (by decide) _),
        Matrix.det_mul]
      exact mul_ne_zero (h.det _) (dn _)
    · rw [show (F ∘ e) (tx 0 y) = F (L.base y) from congrArg F (congrFun eq y)]
      exact ht
    · rw [← Function.comp_assoc, he]
      ext1; simp [Layer.floorTime, e]
  have eg : Coord.pullback (F ∘ e) g.mat = Coord.pullback e L.g := by
    rw [hg]
    exact funext fun _ => Coord.pullback_comp (h.cd.differentiable (by decide) _)
      (de.differentiable (by decide) _) _
  rw [← eq, ← Function.comp_assoc]
  have hr := hm.slice
  rw [eg] at hr
  exact ⟨ht', hr.1, hr.2⟩

/-! ## Layers

`m` for minus (past), `p` for plus (future). Both are read in
outward orientation, as for doors. Physical orientation is
associated to the chamber times.
-/

open Portal hiding r h v
open PortalOK (good)
open ShipOK (ready)

variable [Portal]

lemma sp_p (p) : sp (P.plusChart p) = sp p := sp_tx ..
lemma sp_m (p) : sp (P.minusChart p) = sp p := sp_tx ..
lemma q_p (p) : P.plusChart p 0 = P.plus (sp p) + p 0 := rfl
lemma q_m (p) : P.minusChart p 0 = P.minus (sp p) - p 0 := rfl

variable [Ship]

abbrev physical := Lor.ofSlice (met Ship.v.g)
abbrev H := Ship.v.H
abbrev Jm := point (disk P)
abbrev Jp := point (fold P d.R)
abbrev xm := outer d.R
abbrev xp := label d.R

def Lm : Layer where
  D := P.D
  b := P.minus - disk P
  χ := fun _ => 1
  g := P.minusMetric physical.mat

def Lp : Layer where
  D := P.D
  b := fold P d.R - P.plus
  χ p := if sp p = 0 then -1 else -H.gap (down p)
  g := P.plusMetric physical.mat

lemma bm (y) : Lm.b y = P.minus y - disk P y := rfl
lemma bp (y) : Lp.b y = fold P d.R y - P.plus y := rfl

lemma base_m (y) : P.minusChart (Lm.base y) = Jm y := by
  rw [Pattern.minusChart, Layer.sp_base, Layer.base_zero, bm, sub_sub_cancel]
  rfl

lemma base_p (y) : P.plusChart (Lp.base y) = Jp y := by
  rw [Pattern.plusChart, Layer.sp_base, Layer.base_zero, bp, add_sub_cancel]
  rfl

lemma down_base (y) : down (Lp.base y) = toE (Jp y) := by rw [down, base_p]

omit [Ship] in
lemma mem_jm (y) : Jm y ∈ X := domI_subset_X (disk_mem P y)
omit [Ship] in
lemma mem_jp (y) : Jp y ∈ X := fold_ne P d.R y

lemma χ (hp : sp p ≠ 0) : Lp.χ p = -H.gap (down p) :=
  ite_eq_right hp

lemma χ_axis (hp : sp p = 0) : Lp.χ p = -1 :=
  ite_eq_left hp

lemma off_axis (hp : 0 ≤ Lp.χ p) : sp p ≠ 0 :=
  fun he => (neg_lt_zero.mpr zero_lt_one).not_ge ((χ_axis he) ▸ hp)

omit [Ship] in
lemma dom_p (hp : sp p ≠ 0) : P.plusChart p ∈ domI :=
  .inl (by rwa [sp_p])

omit [Ship] in
lemma space_p (hp : sp p ≠ 0) : sp (down p) ≠ 0 :=
  (space_ne (dom_p hp)).mpr (by rwa [sp_p])

lemma off_gap (hp : 0 ≤ Lp.χ p) : H.gap (down p) ≤ 0 :=
  neg_nonneg.mp (hp.trans_eq (χ (off_axis hp)))

lemma under_m (hp : p ∈ Lm.slab) :
    P.minusChart p 0 ∈ Icc (P.minus (sp p)) (disk P (sp p)) := by
  have hl := hp.2.1
  rw [bm] at hl
  rw [q_m]
  exact ⟨by rarith [hp.2.2], by rarith [hl]⟩

lemma under_p (hp : p ∈ Lp.slab) :
    P.plusChart p 0 ∈ Icc (fold P d.R (sp p)) (P.plus (sp p)) := by
  have hl := hp.2.1
  rw [bp] at hl
  rw [q_p]
  exact ⟨by rarith [hl], by rarith [hp.2.2]⟩

variable [Target] [Setup]

section
variable [ECore] [ShipOK]
omit [Portal]

lemma phys_reg : physical.Regular vesselOrder X := by
  have hc : ContDiffOn ℝ vesselOrder (met Ship.v.g) X :=
    fun _ hp => (ready.cd hp).contDiffWithinAt
  exact Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr ⟨fun p hp => (ready.base.good p hp).good,
    hc.continuousOn.cone_ofSlice ready.base.good⟩, isOpen_X, hc⟩

lemma phys₂ : physical.Regular 2 X :=
  phys_reg.of_le (by exact_mod_cast (by unfold vesselOrder; omega : 2 ≤ vesselOrder))

lemma phys_cut : physical.Regular cutOrder X :=
  phys_reg.of_le (by exact_mod_cast
    (by unfold cutOrder vesselOrder; omega : cutOrder ≤ vesselOrder))

lemma phys_vac {p} (hp : p ∈ domI) (hl : rad p ≤ Ship.v.L) (hg : H.gap (toE p) ≤ 0) :
    ∀ᶠ x in 𝓝 p, Coord.ricci physical.mat x = 0 := by
  have hv := ready.vac hg (by rwa [ofE_toE hp])
  rw [ofE_toE hp] at hv
  exact hv

lemma gap_lo {u : V 4} (hu : rad (sp u) < 0.134) : H.gap u < 0 :=
  sub_neg.mpr ((hu.trans (by norm_num)).trans (ready.bound (rad_angle _)).1)

lemma gap_limit {u : V 4} (hu : H.gap u ≤ 0) : rad (sp u) ≤ 0.188 :=
  (sub_nonpos.mp hu).trans (ready.bound (rad_angle _)).2

lemma sheet_i (hp : rad (sp p) ≤ 0.14) : Sheet physical ofI p :=
  have hu := up_τ ready.base (ofI_mem p) (by rwa [x_ofI])
  .of_rising phys₂ (domI_subset_X (ofI_mem _)) contDiff_ofI (jac_place_det .i)
    hu.diff hu.rising (funext τ_ofI)

lemma sheet_e (hp : rim ≤ rad (sp p)) : Sheet physical ofE p :=
  have hu := up_t ready.base (ofE_mem p) (by rwa [r, x, toE_ofE, radClock_nonneg])
  .of_rising phys₂ (domI_subset_X (ofE_mem _)) contDiff_ofE (jac_place_det .e)
    hu.diff hu.rising (by ext1; rw [Function.comp_apply, t, toE_ofE])

end

variable [PortalOK]

lemma high : High P := ⟨good, PortalOK.T_high⟩

lemma BD : P.B < P.D := by rw [Pattern.D]; rarith [good.B_pos]

lemma DR : P.D < d.R := by rarith [PortalOK.common.room, good.D_pos]

lemma reach (hp : p ∈ P.slab) (hs : rad (sp p) ≤ P.D) : rad p ≤ Ship.v.L := by
  rarith [good.slab_rad hp, hs, PortalOK.reach, BD, good.B_pos]

lemma cd_m : ContDiff ℝ ∞ Lm.b :=
  good.cd_minus.sub high.cd_disk

lemma cd_p : ContDiff ℝ ∞ Lp.b :=
  (high.cd_fold d.R).sub good.cd_plus

lemma nonpos_m (y) : Lm.b y ≤ 0 :=
  sub_nonpos.mpr (high.disk_between y).1

lemma nonpos_p (y) : Lp.b y ≤ 0 :=
  sub_nonpos.mpr (high.fold_between d.R y).2

lemma slab_m (hp : p ∈ Lm.slab) : P.minusChart p ∈ P.slab := by
  rw [Pattern.slab, mem_ofPred, sp_m]
  exact ⟨(under_m hp).1, (under_m hp).2.trans (high.disk_between _).2⟩

lemma slab_p (hp : p ∈ Lp.slab) : P.plusChart p ∈ P.slab := by
  rw [Pattern.slab, mem_ofPred, sp_p]
  exact ⟨(high.fold_between _ _).1.trans (under_p hp).1, (under_p hp).2⟩

lemma loc_m (hp : p ∈ Lm.slab) :
    P.minusChart p ∈ domI ∧ rad (x (P.minusChart p)) < 0.134 :=
  high.past_side (by rw [sp_m]; exact (under_m hp).2)

lemma jm_slab (y) : Jm y ∈ P.slab := by
  rw [Jm, Pattern.slab, mem_ofPred, sp_point, point_time]
  exact high.disk_between _

lemma jp_slab (y) : Jp y ∈ P.slab := by
  rw [Jp, Pattern.slab, mem_ofPred, sp_point, point_time]
  exact high.fold_between _ _

lemma cd_jm : ContDiff ℝ ∞ Jm := high.cd_disk.tx contDiff_id
lemma cd_jp : ContDiff ℝ ∞ Jp := (high.cd_fold _).tx contDiff_id

lemma down_cd (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ down p :=
  (contDiffAt_toE (dom_p hp)).comp _ good.cd_plusChart.contDiffAt

lemma mark_m : Marking xm where
  zero := outer_zero _
  cd := cd_outer _
  cd_inv := cd_outer_inv _
  tail := ⟨_, fun _ hz => (end_labels PortalOK.large hz).self_of_nhds.1⟩

lemma mark_p : Marking xp where
  zero := label_zero _
  cd := cd_label _
  cd_inv := cd_label_inv _
  tail := ⟨_, fun _ hz => (end_labels PortalOK.large hz).self_of_nhds.2⟩

lemma zero_m (hy : 2 * P.B ≤ rad y) : Lm.b y = 0 :=
  sub_eq_zero.mpr (high.disk_outer hy).1.symm

lemma zero_p (hy : 2 * P.B ≤ rad y) : Lp.b y = 0 :=
  sub_eq_zero.mpr (high.fold_outer d.R hy)

/-! ## Reading the layers -/

variable [ECore] [ShipOK]

lemma sheet_m (hp : P.minusChart p ∈ P.slab) (hn : P.minusChart p ∈ X) :
    Sheet physical.reverse P.minusChart p := by
  refine .of_rising phys₂.reverse hn good.cd_minusChart
    (det_left good.cd_minusChart good.cd_minusChart (funext P.minusChart_minusChart))
    ((d_offset good.cd_minus).neg _) ?_ ?_
  · exact rising_reverse (rising_temporal.mpr (PortalOK.upright _ hn hp).2)
  · ext1; rw [Function.comp_apply, Pi.neg_apply, offset, sp_m, q_m]; rarith

lemma sheet_p (hp : P.plusChart p ∈ P.slab) (hn : P.plusChart p ∈ X) :
    Sheet physical P.plusChart p := by
  refine .of_rising phys₂ hn good.cd_plusChart
    (det_left good.cd_plusChart good.cd_plusInv (funext P.plusInv_plusChart))
    (d_offset good.cd_plus _) (rising_temporal.mpr (PortalOK.upright _ hn hp).1) ?_
  ext1; rw [Function.comp_apply, offset, sp_p, q_p]; rarith

lemma print_m [SecondAPI] [SurfaceAPI] (y) : Print Lm physical.reverse Jm y := by
  have hs : Sheet physical.reverse P.minusChart (Lm.base y) :=
    sheet_m (by rw [base_m]; exact jm_slab _) (by rw [base_m]; exact mem_jm _)
  refine hs.imprint rfl cd_m (funext base_m) (d_offset high.cd_disk).neg ?_ ?_
  · exact rising_reverse (high.across_disk ready.base PortalOK.upright y)
  · ext1
    rw [Function.comp_apply, Pi.neg_apply, offset, sp_m, q_m, Layer.floorTime, bm]
    rarith

lemma print_p [SecondAPI] [SurfaceAPI] (y) : Print Lp physical Jp y := by
  have hs : Sheet physical P.plusChart (Lp.base y) :=
    sheet_p (by rw [base_p]; exact jp_slab _) (by rw [base_p]; exact mem_jp _)
  refine hs.imprint rfl cd_p (funext base_p) (d_offset (high.cd_fold d.R))
    (high.across_fold ready.base PortalOK.upright d.R y) ?_
  ext1
  rw [Function.comp_apply, offset, sp_p, q_p, Layer.floorTime, bp]
  rarith

lemma vac_m [CurvatureAPI] (hp : p ∈ Lm.U) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ cutOrder Lm.g q ∧ Sliced (Lm.g q) ∧ Coord.ricci Lm.g q = 0 := by
  obtain ⟨hn, hl⟩ := loc_m hp.1
  have hs := slab_m hp.1
  exact (sheet_m hs (domI_subset_X hn)).vacuum phys_cut.reverse
    (phys_vac hn (reach hs (by rw [sp_m]; exact hp.1.1)) (gap_lo hl).le)

lemma upright_p (hp : p ∈ Lp.U) : Sheet physical P.plusChart p :=
  sheet_p (slab_p hp.1) (domI_subset_X (dom_p (off_axis hp.2)))

lemma vac_p [CurvatureAPI] (hp : p ∈ Lp.U) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ cutOrder Lp.g q ∧ Sliced (Lp.g q) ∧ Coord.ricci Lp.g q = 0 :=
  (upright_p hp).vacuum phys_cut
    (phys_vac (dom_p (off_axis hp.2)) (reach (slab_p hp.1) (by rw [sp_p]; exact hp.1.1))
      (off_gap hp.2))

lemma vac_jm (hy : rad y ≤ P.D) : Coord.ricci physical.mat (Jm y) = 0 :=
  (phys_vac (disk_mem P y)
    (reach (jm_slab _) (by rwa [sp_point]))
    (gap_lo (x_small (high.disk_radius y))).le).self_of_nhds

/-! ## Aperture

We only use the aperture on the future side. There it's the inward
gap from the vessel boundary, except on the axis. Even there the
sign is locally constant within a slab neighborhood, though we
don't require continuity. From the plus seam this side provides
an exact collar for the cap wherever used (`meets_p`). On the fold
we come near its zero level only on the high-radius part, which we
identify with the top of E. This gives an explicit formula near
the aperture and verifies the positive radial derivative.
-/

omit [PortalOK] in
lemma gap_cd (hp : sp p ≠ 0) : ContDiffAt ℝ cutOrder H.gap (down p) :=
  (ready.reg.cd_gap (mem_univ _) (space_p hp)).of_le
    (by exact_mod_cast (by unfold cutOrder vesselOrder; omega : cutOrder ≤ vesselOrder))

omit [Target] [Setup] [PortalOK] [ECore] [ShipOK] in
lemma χ_near (hp : sp p ≠ 0) :
    Lp.χ =ᶠ[𝓝 p] (-H.gap) ∘ down :=
  (continuous_sp.continuousAt.eventually (eventually_ne_nhds hp)).mono fun _ => χ

lemma χ_cd (hp : sp p ≠ 0) : ContDiffAt ℝ cutOrder Lp.χ p :=
  ((gap_cd hp).neg.comp _ ((down_cd hp).of_le (order_bound _))).congr_of_eventuallyEq (χ_near hp)

lemma χ_pos (hp : 0 < Lp.χ p) : ∀ᶠ q in 𝓝 p, 0 < Lp.χ q :=
  (χ_cd (off_axis hp.le)).continuousAt.eventually (eventually_gt_nhds hp)

lemma χ_neg (hs : p ∈ Lp.slab) (hp : Lp.χ p < 0) :
    ∀ᶠ q in 𝓝 p, Lp.χ q < 0 := by
  by_cases hn : sp p ≠ 0
  · exact (χ_cd hn).continuousAt.eventually (eventually_lt_nhds hp)
  push Not at hn
  have hy : rad (sp p) < rim * exp (-73) := by
    rw [hn, rad_zero]
    exact mul_pos rim_pos (exp_pos _)
  have ht : exp (-1) < P.plusChart p 0 := by
    apply lt_of_lt_of_le _ (under_p hs).1
    rw [hn, fold_zero]
    exact exp_lt_one_iff.mpr (by rarith)
  have c : Continuous (fun p => P.plusChart p 0) :=
    (continuous_apply _).comp good.cd_plusChart.continuous
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (eventually_le_nhds hy), c.continuousAt.eventually (eventually_ge_nhds ht)] with q hy ht
  by_contra! hq
  have hu := beyond (p := P.plusChart q) (by rw [sp_p]; exact off_axis hq)
    (by rw [sp_p]; exact hy) ht
  exact hu.not_ge ((gap_limit (off_gap hq)).trans (by norm_num))

omit [ECore] [ShipOK] in
lemma meets_m : Lm.Meets cm Km :=
  fun y hy _ => ⟨zero_le_one, PortalOK.matches_m y hy⟩

omit [Target] [Setup] [PortalOK] [ECore] [ShipOK] in
lemma χ_seam (hy : y ≠ 0) :
    Lp.χ (tx 0 y) = -H.gap (toE (tx (P.plus y) y)) := by
  rw [χ (by rwa [sp_tx]), down, Pattern.plus_bottom]

lemma meets_p : Lp.Meets cp Kp := by
  intro y hy hm
  have ha := (PortalOK.future.bottom.mp hm).2
  rw [χ_seam (Pattern.alpha_ne PortalOK.width.2.le ha)]
  exact ⟨neg_nonneg.mpr (PortalOK.under ha), PortalOK.matches_p y ⟨hy, ha⟩⟩

lemma horizon_sign [RoundCase] (y) : Sign (Lp.χ (tx 0 y)) (α y) := by
  by_cases hn : y = 0
  · rw [χ_axis (by rwa [sp_tx])]
    exact Sign.of_neg (by rarith) (lt_of_not_ge fun ha =>
      Pattern.alpha_ne PortalOK.width.2.le ha hn)
  rw [χ_seam hn]
  exact PortalOK.sign hn

abbrev lipH := lip (fun θ => H.r (0, θ))
abbrev mark := Lp.base ∘ xp

omit [PortalOK] in
lemma deep (hp : 0 ≤ Lp.χ (mark z)) : -75 < radClock z := by
  have hn : xp z ≠ 0 := by simpa only [mark, Function.comp_apply, Layer.sp_base] using off_axis hp
  have hh := gap_limit (off_gap hp)
  rw [mark, Function.comp_apply, down_base] at hh
  exact lt_of_not_ge fun hz => (fold_beyond P d.R hz hn).not_ge (hh.trans (by norm_num))

omit [ECore] [ShipOK] in
lemma front (hz : -1 ≤ radClock z) :
    rad (sp (down (mark z))) < 0.134 := by
  rw [mark, Function.comp_apply, down_base]
  exact x_small (high.fold_front d.R hz)

lemma front_χ (hz : -1 ≤ radClock z) : 0 < Lp.χ (mark z) := by
  have hn : sp (mark z) ≠ 0 :=
    (Layer.sp_base ..).trans_ne (label_ne d.R (clock_ne (by rarith [hz])))
  exact (χ hn) ▸ neg_pos.mpr (gap_lo (front hz))

lemma outer_χ (hy : 2 * P.B ≤ rad y) : 0 < Lp.χ (Lp.base y) := by
  obtain ⟨z, rfl⟩ := xp.surjective y
  exact front_χ (by rarith [high.outer_label hy])

section
omit [Target] [Setup] [ECore] [ShipOK] [PortalOK]

lemma down_mark (hz : radClock z ∈ Icc (-75) (-1)) :
    down (mark z) = tx 0 (Panel.invert z) := by
  rw [mark, Function.comp_apply, down_base, Jp, xp, fold_top P d.R ⟨hz.1, by rarith [hz.2]⟩,
    toE_ofE]

lemma χ_mark (hz : radClock z ∈ Icc (-75) (-1)) :
    Lp.χ (mark z) = H.r (0, angle z) - 1 / (64 * rad z) := by
  have hn : sp (mark z) ≠ 0 := (Layer.sp_base ..).trans_ne (label_ne d.R (clock_ne hz.1))
  rw [χ hn, down_mark hz, RadGraph.gap_tx, neg_sub, rad_invert hz.1, angle_invert]

end

lemma mark_sign (z) : Sign (Lp.χ (mark z)) (lipH z) := by
  have h : H.r (0, angle z) ∈ Ioc 0.136 0.188 := ready.bound (rad_angle _)
  have hh : 0 < H.r (0, angle z) := lt_trans (by norm_num) h.1
  rcases lt_or_ge (radClock z) (-75) with hl | hl
  · refine Sign.of_neg (lt_of_not_ge fun hp => (deep hp).asymm hl)
      (lt_of_not_ge fun hz => hl.not_ge (lip_clock ?_ hz))
    exact ⟨(le_trans (by norm_num [rim]) h.1.le), h.2.trans (by norm_num)⟩
  have hr := rad_pos_iff.mpr (clock_ne hl)
  rcases le_total (-1) (radClock z) with hu | hu
  · refine Sign.of_pos (front_χ hu) (sub_pos.mpr ?_)
    have hr' : 3 / 25 ≤ rad z := by
      refine le_trans ?_ ((le_radClock_iff (by rarith)).mp hu)
      rw [radiusAt, rim]
      rarith [add_one_le_exp (-1/100)]
    apply lt_of_lt_of_le _ hr'
    apply (div_lt_iff₀ (mul_pos (by norm_num) hh)).mpr
    linarith only [h.1]
  rw [χ_mark ⟨hl, hu⟩, lipH, lip]
  rw [Sign, sub_pos, sub_pos, sub_neg, sub_neg]
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity),
    lt_div_iff₀ (by positivity), mul_left_comm, mul_comm (H.r _), mul_left_comm]
  exact ⟨.rfl, .rfl⟩

omit [ECore] [ShipOK] in
lemma cd_mark : ContDiff ℝ ∞ mark :=
  (cd_p.tx contDiff_id).comp mark_p.cd

lemma radial_χ (hp : 0 ≤ Lp.χ (mark z)) (hu : radClock z < -1) :
    0 < fderiv ℝ (Lp.χ ∘ mark) z z := by
  have hl := deep hp
  have hr := rad_pos_iff.mpr (clock_ne hl.le)
  have hd : DifferentiableAt ℝ (Lp.χ ∘ mark) z :=
    ((χ_cd (off_axis hp)).differentiableAt (by simp [cutOrder])).comp _
      (cd_mark.differentiable (by simp) z)
  have ray : HasDerivAt (fun s : ℝ => s • z) z 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const z
  have e := hd.hasFDerivAt.comp_hasDerivAt_of_eq _ ray (one_smul ℝ z).symm
  have h := (hasDerivAt_const (1 : ℝ) (H.r (0, angle z))).sub
    ((hasDerivAt_const _ 1).div (((hasDerivAt_id' _).mul_const (rad z)).const_mul 64)
      (by dsimp; positivity))
  rw [e.unique (h.congr_of_eventuallyEq ?_)]
  · rw [zero_mul, one_mul, zero_sub, zero_sub, neg_div, neg_neg]
    positivity
  · have hc : Tendsto (fun s : ℝ => radClock (s • z)) (𝓝 1) (𝓝 (radClock z)) := by
      simpa [Function.comp_def] using
        (continuous_radClock.continuousAt.comp ray.continuousAt).tendsto
    filter_upwards [hc (Icc_mem_nhds hl hu), lt_mem_nhds zero_lt_one] with s hs hs'
    apply (χ_mark hs).trans
    rw [angle_smul hs', rad_smul, abs_of_pos hs']
    rfl

lemma transverse (hz : Lp.χ (mark z) = 0) :
    0 < fderiv ℝ (Lp.χ ∘ mark) z z :=
  radial_χ hz.ge (lt_of_not_ge fun h => (front_χ h).ne' hz)

/-! ## The horizon on this chart -/

section

omit [Target] [Setup] [Portal] [Ship] [PortalOK] [ECore] [ShipOK]

/-- Covector raising to a nonzero future null vector. -/
def Light (c : Cone 4) (w : V 4) : Prop :=
  c.mono (-w) ∧ ¬ c.temporal (-w) ∧ w ≠ 0

lemma Light.pull {c : Cone 4} {w : V 4} {A : Mat 4 4} {k : ℝ}
    (h : Light c w) (hd : A.det ≠ 0) (hk : 0 < k) :
    Light ((c.pull A).scale k) (Aᵀ *ᵥ w) := by
  rw [Light, ← Matrix.mulVec_neg, Cone.scale_mono _ hk, Cone.scale_temporal _ hk,
    Cone.pull_mono _ hd, Cone.pull_temporal _ hd]
  exact ⟨h.1, h.2.1, mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (by simpa)) h.2.2⟩

lemma light_iff {g : Mat 4 4} (hs : Sliced g) {w : V 4} :
    Light (Cone.ofSlice g) w ↔
      let v := g⁻¹ *ᵥ w
      0 < v 0 ∧ bil g v v = 0 := by
  rw [Light, hs.good.mono_neg_iff, hs.good.temporal_neg_iff]
  constructor
  · rintro ⟨h, hn, hw⟩
    have hp := hs.temporal _ h (hs.good.raise_ne_zero hw)
    rw [single_one_dotProduct] at hp
    exact ⟨hp, (hs.causal_iff.mp h).1.antisymm (le_of_not_gt fun he => hn ⟨he, hp⟩)⟩
  · rintro ⟨hp, he⟩
    refine ⟨hs.causal_iff.mpr ⟨he.le, hp.le⟩, fun ht => ht.1.ne he, ?_⟩
    intro hw; simp [hw] at hp

lemma grad_pull {f g : V 4 → ℝ} {F : V 4 → V 4} (he : f =ᶠ[𝓝 p] g ∘ F)
    (hd : DifferentiableAt ℝ g (F p)) (hd' : DifferentiableAt ℝ F p) :
    grad f p = (jacmat F p)ᵀ *ᵥ grad g (F p) := by
  ext i
  rw [← dotProduct_single_one (grad f p) i, grad_dot, he.fderiv_eq, fderiv_comp _ hd hd',
    ContinuousLinearMap.comp_apply, ← jacmat_mulVec, ← grad_dot, ← transpose_mulVec_dot,
    dotProduct_single_one]

end

/-- Positive conformal map to the normalized E chamber. -/
lemma conformal (hs : Sheet physical P.plusChart p) (hn : sp p ≠ 0)
    (hr : 0.112 ≤ rad (sp (down p))) :
    (jacmat down p).det ≠ 0 ∧
    Cone.ofSlice (Lp.g p) =
      ((Cone.ofSlice (ge Ship.v.g (down p))).pull (jacmat down p)).scale
        (exp (2 * down p 0)) := by
  have e : ofE ∘ down =ᶠ[𝓝 p] P.plusChart := by
    filter_upwards [continuous_sp.continuousAt.eventually (eventually_ne_nhds hn)] with q hq
    exact ofE_toE (dom_p hq)
  have e' : ofE (down p) = P.plusChart p := e.eq_of_nhds
  have hd := e.jacmat_eq
  rw [jacmat_comp (contDiff_ofE.differentiable (by decide) _)
    ((down_cd hn).differentiableAt (by decide))] at hd
  have det := hs.det p
  rw [← hd, Matrix.det_mul] at det
  have ha : exp (2 * down p 0) = (exp (-(2 * scaleLog .e (down p))))⁻¹ := by
    rw [Real.exp_neg, inv_inv, scaleLog, Ch.sgn, one_mul]
  rw [ha]
  refine ⟨right_ne_zero_of_mul det, ?_⟩
  rw [← ready.base.ori_e hr, ori_eq, Cone.pull_scale, Cone.scale_scale,
    inv_mul_cancel₀ (exp_pos _).ne', Cone.scale_one, ← Cone.pull_mul, place, hd, e']
  exact hs.cone

lemma horizon [RoundCase] : Lp.Horizon cutOrder α where
  sign := horizon_sign
  sheet hp _ := by
    filter_upwards [(upright_p hp).near, continuous_sp.continuousAt.eventually
      (eventually_ne_nhds (off_axis hp.2))] with q hs hn
    refine ⟨χ_cd hn, fun hz => ?_⟩
    rw [χ hn, neg_eq_zero] at hz
    have hr : 0.112 ≤ rad (sp (down q)) :=
      le_of_not_gt fun he => (gap_lo (he.trans (by norm_num))).ne hz
    obtain ⟨hd, he⟩ := conformal hs hn hr
    suffices Light (Cone.ofSlice (Lp.g q)) (grad Lp.χ q) from (light_iff hs.sliced).mp this
    rw [he, grad_pull (χ_near hn)
      ((gap_cd hn).neg.differentiableAt (by simp [cutOrder]))
      ((down_cd hn).differentiableAt (by decide))]
    exact ((light_iff (ready.base.sliced_e hr)).mpr
      (ready.null RoundCase.branch _ hz)).pull hd (exp_pos _)

/-! ## Expanding chamber geometry for communication arguments

See `Beacon.Bay.Sound`. We exhibit a through margin in this
layer so that in the crease case one can search for the horizon,
rather than presuppose it.
-/

open Beacon

variable {u : V 4}

section
omit [ECore] [ShipOK]

section
omit [Target] [Setup] [PortalOK]

lemma bay_r (p) : bay.r p = rad (sp (down p)) := rfl

omit [Ship] in
lemma bay_angle (hn : sp p ≠ 0) : angle (sp (down p)) = angle (sp p) :=
  (Pattern.angle_toE (dom_p hn)).trans (congrArg angle (sp_p p))

lemma bay_g (hn : sp p ≠ 0) :
    bay.g p = bay.r p - Portal.r (angle (sp p)) :=
  congrArg (bay.r p - Portal.r ·) (bay_angle hn)

lemma seam_r (y) :
    bay.r (tx 0 y) = rad (sp (toE (tx (P.plus y) y))) := by
  rw [bay_r, down, Pattern.plus_bottom]

lemma up (u) : bay.i u = P.plusInv (ofE u) := rfl

lemma down_up (u) : down (bay.i u) = u := by
  rw [down, up, Pattern.plusChart_plusInv, toE_ofE]

lemma up_down (hn : sp p ≠ 0) : bay.i (down p) = p := by
  rw [down, up, ofE_toE (dom_p hn), Pattern.plusInv_plusChart]

end

lemma bay_T : 0 < bay.T :=
  lt_trans (by norm_num) high.time

lemma bay_cd_r (hn : sp p ≠ 0) : ContDiffAt ℝ ∞ bay.r p :=
  (contDiffAt_rad (space_p hn)).comp p (down_cd hn).sp

lemma bay_cd_g (hn : sp p ≠ 0) : ContDiffAt ℝ cutOrder bay.g p :=
  have hle : (cutOrder : ℕ∞ω) ≤ doorOrder := by exact_mod_cast
    (by unfold cutOrder doorOrder; omega : cutOrder ≤ doorOrder)
  have hd := ((PortalOK.cd _ (space_p hn)).of_le hle).comp p
    ((down_cd hn).sp.of_le (order_bound _))
  ((bay_cd_r hn).of_le (order_bound _)).sub hd

lemma precise (hn : y ≠ 0) (hr : 0.135 ≤ bay.r (tx 0 y)) :
    α =ᶠ[𝓝 y] fun w => a / 2 - bay.g (tx 0 w) := by
  have hc : ContinuousAt (fun w => bay.r (tx 0 w)) y :=
    (bay_cd_r (by rwa [sp_tx])).continuousAt.comp (continuousAt_const.tx continuousAt_id)
  filter_upwards [eventually_ne_nhds hn, hc.eventually (eventually_ge_nhds
    (lt_of_lt_of_le (by norm_num : (0.126 : ℝ) < 0.135) hr))] with w hw hr
  rw [seam_r] at hr
  rw [bay_g (by rwa [sp_tx]), seam_r, Portal.α, Pattern.alpha, good.marker_high hw hr, sp_tx]
  rarith

lemma marker_big (hy : 0.001 < P.marker Portal.r y) : a < α y := by
  rw [Portal.α, Pattern.alpha]
  linarith only [hy, PortalOK.width.2]

lemma plateau (hp : p ∈ Lp.U) (hr : 0.135 ≤ bay.r p) :
    rad (sp p) < P.B ∧ 0 < P.Q + p 0 := by
  obtain ⟨ht, hu⟩ := good.plateau (dom_p (off_axis hp.2))
    ((under_p hp.1).2.trans (good.plus_le _))
    (le_trans (by norm_num : (0.126 : ℝ) ≤ 0.135) hr)
  rw [sp_p] at hu
  rw [q_p, good.plus_inner hu.le] at ht
  exact ⟨hu, (exp_pos _).trans_eq ht⟩

lemma plateau_r (hp : p ∈ Lp.U) (hr : 0.135 ≤ bay.r p) :
    bay.r =ᶠ[𝓝 p] fun q => rad (ofDisk ((P.Q + q 0)⁻¹ • sp q)) := by
  have hn := off_axis hp.2
  filter_upwards [continuous_sp.continuousAt.eventually (eventually_ne_nhds hn),
    (continuous_rad.comp continuous_sp).continuousAt.eventually
      (eventually_le_nhds (plateau hp hr).1),
    (bay_cd_r hn).continuousAt.eventually (eventually_ge_nhds
      (lt_of_lt_of_le (by norm_num : (0.126 : ℝ) < 0.135) hr))]
    with q hq hy hr
  rw [bay_r, down, Pattern.toE_space (dom_p hq) hr, q_p, good.plus_inner hy, sp_p]

lemma inward (hp : p ∈ Lp.U) (hr : 0.135 ≤ bay.r p) :
    fderiv ℝ bay.r p (tx 0 (sp p)) < 0 ∧ fderiv ℝ bay.g p (tx 0 (sp p)) < 0 := by
  let u := fun s => tx (p 0) (exp s • sp p)
  have du : HasDerivAt u (tx 0 (sp p)) 0 := by
    simpa using (hasDerivAt_const 0 (p 0)).tx ((hasDerivAt_exp 0).smul_const (sp p))
  have eu : p = u 0 := by simp [u]
  have hu : Tendsto u (𝓝 0) (𝓝 p) := eu ▸ du.continuousAt
  have hn := off_axis hp.2
  have dr : HasDerivAt (bay.r ∘ u) (-bay.r p / 99) 0 := by
    rw [(plateau_r hp hr).self_of_nhds]
    refine (Pattern.radius_deriv (inv_ne_zero (plateau hp hr).2.ne') hn).congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually (plateau_r hp hr)] with s hs
    rw [Function.comp_apply, hs]
    simp [u]
  have dg : HasDerivAt (bay.g ∘ u) (-bay.r p / 99) 0 := by
    refine (dr.sub_const (Portal.r (angle (sp p)))).congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro s
    simp only [Function.comp_apply, u]
    rw [bay_g (by rw [sp_tx]; exact smul_ne_zero (exp_pos _).ne' hn),
      sp_tx, angle_smul (exp_pos _)]
  have hr' := (bay_cd_r hn).differentiableAt (by simp)
  have hg' := (bay_cd_g hn).differentiableAt (by simp [cutOrder])
  rw [(hr'.hasFDerivAt.comp_hasDerivAt_of_eq _ du eu).unique dr,
      (hg'.hasFDerivAt.comp_hasDerivAt_of_eq _ du eu).unique dg]
  constructor <;> linarith only [hr]

end

lemma temporal_high (hp : p ∈ Lp.U) (hr : bay.r p ∈ Icc 0.1874 0.1876) :
    (Cone.ofSlice (Lp.g p)).temporal (grad bay.r p) := by
  have hn := off_axis hp.2
  obtain ⟨hd, he⟩ := conformal (upright_p hp) hn (le_trans (by norm_num) hr.1)
  have ha : DifferentiableAt ℝ (fun u => rad (sp u)) (down p) :=
    ((contDiffAt_rad (space_p hn)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).comp _
      differentiableAt_id.sp
  rw [he, ← rising_temporal]
  exact (rising_pull ((down_cd hn).differentiableAt (by simp)) hd ha (exp_pos _)).mpr
    (ready.base.rad_e_rear ⟨le_trans (by norm_num) hr.1, hr.2.trans (by norm_num)⟩)

lemma early (hp : p ∈ Lp.U) (ht : p 0 < 0) :
    down p ∈ bay.slab ∧ down p 0 < P.T := by
  obtain ⟨hr, h₀, hT⟩ := high.before_seam (p := P.plusChart p) (R := d.R)
    (by rw [sp_p]; exact off_axis hp.2)
    (by rw [sp_p]; exact ⟨(under_p hp.1).1, by rw [q_p]; rarith [ht]⟩)
  exact ⟨⟨⟨h₀, hT.le⟩, hr, gap_limit (off_gap hp.2)⟩, hT⟩

lemma from_high (hp : p ∈ Lp.U) (hr : 0.135 ≤ bay.r p) :
    down p ∈ bay.slab := by
  rcases hp.1.2.2.lt_or_eq with ht | ht
  · exact (early hp ht).1
  obtain ⟨he, hy⟩ := good.plateau (dom_p (off_axis hp.2))
    ((under_p hp.1).2.trans (good.plus_le _))
    (le_trans (by norm_num : (0.126 : ℝ) ≤ 0.135) hr)
  rw [sp_p] at hy
  rw [q_p, ht, good.plus_inner hy.le, add_zero, ← good.exp_T, exp_eq_exp] at he
  exact ⟨⟨bay_T.le.trans he.ge, he.le⟩, le_trans (by norm_num [rim]) hr,
    gap_limit (off_gap hp.2)⟩

omit [ECore] [ShipOK] in
lemma high_clock (hr : 0.135 ≤ bay.r (mark z)) : radClock z < -1 :=
  lt_of_not_ge fun hu => (front hu).not_ge (le_trans (by norm_num) hr)

lemma high_base (hp : Lp.base y ∈ Lp.U) (hr : 0.135 ≤ bay.r (Lp.base y)) :
    down (Lp.base y) 0 = 0 ∧ ∀ᶠ w in 𝓝 y, Lp.b w = Lp.b y := by
  obtain ⟨z, rfl⟩ := xp.surjective y
  have hu := high_clock hr
  have ht := down_mark ⟨(deep hp.2).le, hu.le⟩
  have hy := (plateau hp hr).1
  rw [Layer.sp_base] at hy
  refine ⟨congrFun ht 0, ?_⟩
  filter_upwards [continuous_rad.continuousAt.eventually (eventually_le_nhds hy),
    fold_flat_near P d.R hu] with w hw he
  rw [bp, bp, good.plus_inner hw, good.plus_inner hy.le, he, xp, fold_flat P d.R hu.le]

variable [CreaseCase]

omit [PortalOK] in
lemma stop_χ (hn : sp p ≠ 0) : Lp.χ p = 0.188 - bay.r p := by
  rw [χ hn, H, RadGraph.gap, ready.stop CreaseCase.branch, neg_sub, bay_r, wide]

/-- In the slab, we are in the layer just if over the floor. -/
lemma over (hu : u ∈ bay.slab) :
    (bay.i u ∈ Lp.U ↔ 0 ≤ Lp.floorTime (bay.i u)) ∧
    (bay.i u 0 = 0 → u 0 = P.T) := by
  suffices ∀ p, bay.i u = p →
      (p ∈ Lp.U ↔ 0 ≤ Lp.floorTime p) ∧ (p 0 = 0 → u 0 = P.T) from this _ rfl
  intro p he
  have eq : down p = u := by rw [← he, down_up]
  subst u
  have hd : P.plusChart p ∈ domI := by
    have e := congrArg P.plusChart he
    rw [up, Pattern.plusChart_plusInv] at e
    rw [← e]
    exact ofE_mem _
  obtain ⟨hn, hb, hq, ht⟩ := high.slab_top hd hu.2.1 hu.1.2
  rw [sp_p] at hn hb
  rw [sp_p, q_p] at hq ht
  rw [Layer.floorTime, sub_nonneg]
  refine ⟨⟨fun hp => hp.1.2.1, fun hf => ?_⟩, fun h => ht (by rarith [h])⟩
  refine ⟨⟨(hb.trans BD).le, hf, by rarith [hq]⟩, ?_⟩
  rw [stop_χ hn]
  exact sub_nonneg.mpr hu.2.2

lemma top {w} (hw : rad w ∈ Icc (radiusAt (1 / 20)) 0.188) :
    bay.i (tx 0 w) ∈ Lp.U ∧ bay.i (tx 0 w) = Lp.base (xp (Panel.invert w)) := by
  have he : bay.i (tx 0 w) = Lp.base (xp (Panel.invert w)) := by
    rw [up, ← fold_invert P d.R ⟨hw.1, hw.2.trans (by norm_num)⟩, ← Jp, ← base_p,
      Pattern.plusInv_plusChart]
  have hu : tx 0 w ∈ bay.slab := by
    rw [Bay.slab, mem_ofPred, sp_tx, tx_zero]
    refine ⟨⟨le_rfl, bay_T.le⟩, le_trans ?_ hw.1, hw.2⟩
    rw [← radiusAt_zero]
    exact radiusAt_strictMono.monotone (by norm_num)
  refine ⟨(over hu).1.mpr ?_, he⟩
  rw [he, Layer.floorTime, Layer.sp_base, Layer.base_zero, sub_self]

lemma radial (hp : mark z ∈ Lp.U) (hr : 0.135 ≤ bay.r (mark z)) :
    fderiv ℝ (bay.r ∘ mark) z z < 0 := by
  have eq : bay.r ∘ mark =ᶠ[𝓝 z] fun w => -(Lp.χ ∘ mark) w + 0.188 := by
    filter_upwards [(continuous_sp.comp cd_mark.continuous).continuousAt.eventually
      (eventually_ne_nhds (off_axis hp.2))] with w hw
    rw [Function.comp_apply, Function.comp_apply, stop_χ hw]; ring
  rw [eq.fderiv_eq, fderiv_add_const, fderiv_fun_neg]
  exact neg_lt_zero.mpr (radial_χ hp.2 (high_clock hr))

lemma sound : bay.Sound cutOrder Lp xp α a where
  aperture := ⟨PortalOK.crease, PortalOK.width.2⟩
  time := bay_T
  section_range := PortalOK.inBand
  cdi4 _ := (good.cd_plusInv.comp contDiff_ofE).contDiffAt.of_le (by decide)
  ei _ := Eventually.of_forall down_up
  cde4 hp := (down_cd (off_axis hp.2)).of_le (by decide)
  ie_germ hp := by
    filter_upwards [continuous_sp.continuousAt.eventually
      (eventually_ne_nhds (off_axis hp.2))] with _ hn
    exact up_down hn
  cone_germ hp hu := by
    rename_i p
    have hr : 0.112 < rad (sp (down p)) := lt_of_lt_of_le (by norm_num [rim]) hu.2.1
    have hn := off_axis hp.2
    have c := (continuous_rad.comp continuous_sp).continuousAt.comp
      (down_cd hn).continuousAt
    filter_upwards [(upright_p hp).near,
      continuous_sp.continuousAt.eventually (eventually_ne_nhds hn),
      c (le_mem_nhds hr)] with q hs hn hr
    exact (conformal hs hn hr).2
  floor hu := (over hu).1
  slab_seam hu := (over hu).2
  early := early
  high := from_high
  χ hp hr := by rw [stop_χ (off_axis hp.2)]; exact sub_pos.mpr hr
  ann hp := off_axis hp.2
  cd_r hp := (bay_cd_r (off_axis hp.2)).of_le (order_bound _)
  cd_g hp := bay_cd_g (off_axis hp.2)
  inward := inward
  stop := temporal_high
  precise hp := precise (by simpa using off_axis hp.2)
  low hp hr := marker_big (good.marker_low PortalOK.inBand
    (by simpa using off_axis hp.2) (by rw [← seam_r]; exact hr.le))
  outer hy := marker_big (good.marker_outer PortalOK.inBand (BD.trans hy).le)
  internal := good.D_pos.le
  top := top
  front _ hz := (front hz).trans (by norm_num)
  base := high_base
  radial := radial

end

/-! ## Tools for data -/

open Portal hiding r h v
open PortalOK (good)
open ShipOK (ready)

variable {y z : V 3}

lemma static_cd (m : ℝ) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (Data.schwarzschild m) y := by
  have hr := rad_pos_iff.mpr hy
  exact (((contDiffAt_const.add (contDiffAt_const.div
    (contDiffAt_const.mul (contDiffAt_rad hy)) (by dsimp; positivity))).pow
      4).smul contDiffAt_const).prodMk contDiffAt_const

lemma det_mark {u} (hu : Marking u) (z) : (jacmat u z).det ≠ 0 :=
  det_left hu.cd hu.cd_inv (funext (u.symm_apply_apply)) _

lemma relabel (d : Data) {u} (hu : Marking u) :
    (d.pullback u.symm).pullback u = d := by
  funext z
  rw [← Data.pullback_comp d (hu.cd_inv.differentiable (by simp) _)
    (hu.cd.differentiable (by simp) _),
    show _ ∘ _ = id from funext u.symm_apply_apply, Data.pullback_id]

lemma pull_id (d : Data) {u : V 3 → V 3} (hu : u =ᶠ[𝓝 z] id) :
    d.pullback u z = d z := by rw [Data.pullback_congr_right _ hu, Data.pullback_id]

lemma cd_surface {k : ℕ∞ω} {J : V 3 → V 4} (h : ContDiff ℝ ∞ J) (hk : k ≤ ∞) (y) :
    CdAt (flat 3) (flat 4) k J y :=
  (cd_iff_contDiff (flat 3) (flat 4)).mpr (h.of_le hk) y

/-! ## Launch data -/

variable [Ship] [Portal]

/-- Cauchy data in the physical spatial marking. -/
def central : Data := fun y =>
  if rad y ≤ P.D then physical.induced Jm y else d.minus.flipK y

def start := central.pullback xm

variable [Target] [Setup] [ECore] [PortalOK] [ShipOK]

section

omit [ECore] [ShipOK] in
lemma wide_outer (hy : P.D ≤ rad y) :
    ∀ᶠ x in 𝓝 y, 2 * P.B < rad x ∧ 0.7 * P.D ≤ rad x := by
  have hD : 2 * P.B < P.D := by rw [Pattern.D]; rarith [good.B_pos]
  exact (continuous_rad.continuousAt.eventually (eventually_gt_nhds (hD.trans_le hy))).and
    (continuous_rad.continuousAt.eventually (eventually_ge_nhds
      (by linarith only [hy, good.D_pos])))

variable [SecondAPI] [SurfaceAPI]

lemma space_m (y) : (physical.first (flat 3) Jm y).PosDef :=
  (print_m y).space

lemma reverse_induced :
    physical.reverse.induced Jm = (physical.induced Jm).flipK := by
  funext y
  exact Prod.ext rfl (Lor.reverse_dataK (phys₂.good _ (mem_jm _)) (space_m y))

lemma seam_data (hy : 2 * P.B < rad y) :
    Coord.sliceData (P.minusMetric physical.mat) 0 y = (physical.induced Jm).flipK y := by
  have he : P.minusChart ∘ tx 0 =ᶠ[𝓝 y] Jm := by
    filter_upwards [continuous_rad.continuousAt.eventually (eventually_ge_nhds hy)] with x hx
    rw [Function.comp_apply, Pattern.minus_bottom, Jm, point, (high.disk_outer hx).1]
  have eq : P.minusChart (tx 0 y) = Jm y := he.eq_of_nhds
  have h : Sheet physical.reverse P.minusChart (tx 0 y) :=
    sheet_m (eq ▸ jm_slab _) (eq ▸ mem_jm _)
  rw [← reverse_induced]
  exact h.slice.1.trans (Panel.induced_congr (.refl ..) he)

lemma match_outer (hl : 2 * P.B < rad y) (hy : rad y ≤ P.D) :
    d.minus.flipK =ᶠ[𝓝 y] physical.induced Jm := by
  filter_upwards [PortalOK.minus y hy,
    continuous_rad.continuousAt.eventually (eventually_gt_nhds hl)] with x e hx
  rw [Data.flipK_congr (e.trans (seam_data hx)), Data.flipK_flipK]

lemma central_outer (hy : 2 * P.B < rad y) : central y = d.minus.flipK y := by
  rw [central]
  split
  · exact (match_outer hy (by assumption)).symm.eq_of_nhds
  · rfl

lemma central_inner (hy : rad y ≤ P.D) : central =ᶠ[𝓝 y] physical.induced Jm := by
  rcases hy.lt_or_eq with hl | he
  · exact (continuous_rad.continuousAt.eventually (eventually_le_nhds hl)).mono fun _ hx =>
      ite_eq_left hx
  have hw := wide_outer he.ge
  exact EventuallyEq.trans (hw.mono fun _ hx => central_outer hx.1)
    (match_outer hw.self_of_nhds.1 hy)

lemma central_far (hy : P.D ≤ rad y) : central =ᶠ[𝓝 y] d.minus.flipK :=
  (wide_outer hy).mono fun _ hx => central_outer hx.1

lemma central_plus (hy : P.D ≤ rad y) : central =ᶠ[𝓝 y] d.plus :=
  (central_far hy).trans ((wide_outer hy).mono fun _ hx => (PortalOK.common.join _ hx.2).symm)

lemma cd_central (y) : ContDiffAt ℝ cutOrder central y := by
  rcases le_total (rad y) P.D with hy | hy
  · have h₁ : (cutOrder : ℕ∞ω) + 1 ≤ vesselOrder := by exact_mod_cast
      (by unfold cutOrder vesselOrder; omega : cutOrder + 1 ≤ vesselOrder)
    have h₂ : (cutOrder : ℕ∞ω) + 1 + 1 ≤ ∞ := by exact_mod_cast order_bound (cutOrder + 1 + 1)
    exact ((phys_reg.of_le h₁).contDiffAt_induced (cd_surface cd_jm h₂ _)
      (mem_jm _) (space_m _)).congr_of_eventuallyEq (central_inner hy)
  have hk : (cutOrder : ℕ∞ω) ≤ doorOrder := by exact_mod_cast
    (by unfold cutOrder doorOrder; omega : cutOrder ≤ doorOrder)
  have hd := (PortalOK.cd_minus.of_le hk).contDiffAt (x := y)
  have hf : ContDiffAt ℝ cutOrder d.minus.flipK y := hd.fst.prodMk hd.snd.neg
  exact hf.congr_of_eventuallyEq (central_far hy)

lemma vac_central (y) : central.VacAt y := by
  rcases le_total (rad y) P.D with hy | hy
  · apply Data.VacAt.congr _ (central_inner hy)
    apply phys₂.vacAt_induced (cd_surface cd_jm (by decide) _) (mem_jm _) (space_m _)
    rw [Mfd.ricci_flat]
    exact vac_jm hy
  exact (PortalOK.vac y).flipK.congr (central_far hy)

lemma static_central (hy : d.R / 2 ≤ rad y) : central y = Data.schwarzschild d.m y := by
  rw [(central_far (by rarith [PortalOK.common.room, good.D_pos, hy])).eq_of_nhds]
  rw [Data.flipK_congr (PortalOK.common.static _ hy)]
  exact Prod.ext rfl neg_zero

lemma end_start : start.StaticEnd d.m d.R := by
  intro z hz
  rw [start, pull_id central ((end_labels PortalOK.large hz).mono fun _ hw => hw.1)]
  exact static_central (by rarith [PortalOK.large, hz])

lemma tail_start (hz : 0.25 < rad z) : ContDiffAt ℝ ∞ start z := by
  have hl : d.R / 2 < rad (xm z) := by
    rw [xm, rad_outer]
    exact stretch_big PortalOK.large.le (by linarith only [hz])
  have hn : xm z ≠ 0 := rad_pos_iff.mp (by rarith [PortalOK.large, hl])
  apply Data.contDiffAt_pullback _ (mark_m.cd.contDiffAt.of_le (by decide))
  exact (static_cd d.m hn).congr_of_eventuallyEq
    ((continuous_rad.continuousAt.eventually (eventually_ge_nhds hl)).mono
      fun _ => static_central)

/-- Agreement of the disk data on the leg with either chamber
marking. Here first read the past layer, in reversed orientation. -/
lemma read_m (hy : rad y ≤ P.D) :
    central.flipK =ᶠ[𝓝 y] Lm.slice := by
  filter_upwards [central_inner hy] with w hw
  rw [(print_m _).read, reverse_induced]
  exact Data.flipK_congr hw

lemma end_past : central.flipK.StaticEnd d.m d.R := by
  intro y hy
  rw [Data.flipK_congr (static_central (by rarith [PortalOK.large, hy]))]
  exact Prod.ext rfl neg_zero

lemma fine_m [CurvatureAPI] : Lm.Fine cutOrder d.R d.minus central.flipK where
  small := DR
  nonpos := nonpos_m
  cd := cd_m.of_le (order_bound _)
  outside hy := by
    filter_upwards [wide_outer hy] with x hx
    rw [Data.flipK_congr (central_outer hx.1), Data.flipK_flipK]
    exact ⟨zero_m hx.1.le, rfl, zero_lt_one⟩
  positive _ _ := Eventually.of_forall fun _ => zero_lt_one
  negative _ h := Eventually.of_forall fun _ => h
  vacuum := vac_m
  temporal _ := (print_m _).temporal
  data h := read_m (by simpa only [Layer.sp_base] using! h.1.1)

end

/-! ## Tangent-station seating

On the inner parts the cylinder metric reads exactly as the
chamber metrics at station, with collars. So we read exactly
the expected data too.
-/

variable {u : V 4}

section
omit [Portal] [PortalOK]

omit [Ship] [Target] [Setup] [ECore] [ShipOK] in
lemma core_small (hτ : 0 ≤ Panel.tau u) (ht : Panel.time u ≤ 6)
    (hr : rad (sp u) ≤ 1) : rad (ofI u) < exp 100 := by
  have hp := ofI_mem u
  have ht' : t (ofI u) = Panel.time u := by rw [t, toE, toI_ofI]; rfl
  have h₁ := q_ge hp
  have h₂ := q_le hp
  rw [τ_ofI] at h₁
  rw [ht'] at h₂
  have ha : |ofI u 0| ≤ exp 6 := by
    rw [abs_le]
    change 0 ≤ u 0 at hτ
    exact ⟨(neg_le_neg (exp_le_exp.mpr (by rarith [hτ]))).trans h₁,
      h₂.trans (exp_le_exp.mpr ht)⟩
  have hb : rad (sp (ofI u)) ≤ 1 := by
    rw [sp_ofI, rad_smul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (rad_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hτ))).trans hr
  have ha' : (ofI u 0) ^ 2 ≤ (exp 6) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have hl : rad (ofI u) ≤ exp 6 + 1 := by
    rw [← tx_sp (ofI u), rad_tx, sqrt_le_iff]
    exact ⟨by positivity, by rarith [ha', pow_le_pow_left₀ (rad_nonneg _) hb 2, exp_pos 6]⟩
  apply hl.trans_lt
  rw [show (100 : ℝ) = 94 + 6 by rarith, exp_add]
  rarith [add_one_le_exp 6, add_one_le_exp 94 * exp_pos 6]

lemma at_core (hx : u ∈ X) (hr : rad u ≤ exp 100) :
    met Setup.g u = physical.mat u :=
  congrArg EAlg.mat (ready.core hx hr).symm

variable [BaseStation] [Seated]

lemma agree_i (hτ : 0 ≤ Panel.tau u) (ht : Panel.time u ≤ 6) (hr : rad (sp u) ≤ 1) :
    BaseStation.gi =ᶠ[𝓝 u] Coord.pullback ofI physical.mat := by
  rw [Seated.gi]
  filter_upwards [(continuous_rad.comp contDiff_ofI.continuous).continuousAt.eventually
    (eventually_le_nhds (core_small hτ ht hr))] with v hv
  rw [Coord.pullback, Coord.pullback, at_core (domI_subset_X (ofI_mem _)) hv]

lemma agree_e (hy : rad y ∈ Ico rim 0.20) :
    BaseStation.ge =ᶠ[𝓝 (tx 0 y)] Coord.pullback ofE physical.mat := by
  have hs : rad (ofE (tx 0 y)) < exp 100 := by
    rw [ofE]
    apply core_small
    · rw [Panel.tau, switch_time, sp_tx, tx_zero, sub_zero]
      exact radClock_nonneg.mpr hy.1
    · rw [Panel.time, switch_switch, tx_zero]; rarith
    · rw [sp_switch, sp_tx]; exact hy.2.le.trans (by norm_num)
  have hr : rad (sp (tx 0 y)) ∈ Ioo 0.12 0.20 := by
    rw [sp_tx]
    exact ⟨lt_of_lt_of_le (by norm_num [rim]) hy.1, hy.2⟩
  filter_upwards [(continuous_rad.comp contDiff_ofE.continuous).continuousAt.eventually
    (eventually_le_nhds hs), (continuous_rad.comp continuous_sp).continuousAt
      (Icc_mem_nhds hr.1 hr.2)] with v hv hr
  rw [Seated.ge v hr, Coord.pullback, Coord.pullback,
    at_core (domI_subset_X (ofE_mem _)) hv]

end

section

variable [BaseStation] [Seated]
variable [SecondAPI] [SurfaceAPI]

lemma core_start (hz : rad z ≤ 0.1323) :
    start z = Coord.sliceData BaseStation.gi 0 z := by
  have hm : xm =ᶠ[𝓝 z] id :=
    (continuous_rad.continuousAt.eventually (eventually_le_nhds
      (hz.trans_lt (by norm_num : (0.1323 : ℝ) < 1 / 5)))).mono fun _ => outer_fixed _
  have hd : rad z ≤ P.D :=
    hz.trans ((le_trans (by norm_num) high.big.le).trans (good.Q_lt_B.trans BD).le)
  have he : Jm =ᶠ[𝓝 z] ofI ∘ tx 0 :=
    (open_core (launch_core hz)).mono fun _ => disk_core_point P
  have ht : Panel.time (tx 0 z) ≤ 6 := by
    rw [Panel.time, switch_time, sp_tx, tx_zero, sub_zero]
    exact (launch_core hz).le
  have hr : rad (sp (tx 0 z)) ≤ 0.14 := by rw [sp_tx]; exact hz.trans (by norm_num)
  have eq := agree_i le_rfl ht (hr.trans (by norm_num))
  rw [Coord.sliceData_congr eq, (sheet_i hr).slice.1, ← Panel.induced_congr (.refl ..) he,
    start, pull_id central hm]
  exact (central_inner hd).eq_of_nhds

lemma matches_start [CurvatureAPI] :
    letI : LaunchBase := ⟨start⟩
    Launch.Matches := by
  let : LaunchBase := ⟨start⟩
  refine { cd := ?_, vac := ?_, tail := fun _ => tail_start,
           agree := fun _ h => core_start (le_of_lt h) }
  · have hk : ((Target.r + 11060 : ℕ) : ℕ∞ω) ≤ cutOrder := by exact_mod_cast
      (by unfold cutOrder; omega : Target.r + 11060 ≤ cutOrder)
    apply ContDiff.of_le _ hk
    refine contDiff_iff_contDiffAt.mpr fun z =>
      Data.contDiffAt_pullback (cd_central (xm z)) ?_
    exact mark_m.cd.contDiffAt.of_le (by exact_mod_cast order_bound (cutOrder + 1))
  · intro z
    exact (vac_central (xm z)).pullback
      ((cd_central _).of_le (by exact_mod_cast (by unfold cutOrder; omega : 2 ≤ cutOrder)))
      (Eventually.of_forall fun _ => (vac_central _).toValidAt)
      (mark_m.cd.contDiffAt.of_le (by decide)) (det_mark mark_m _)

end

/-! ## Fold data

Check agreement of the reference fold data with the bottom
of the future layer. We first check pointwise at fold labels
in three zones: leg (`leg_match`, where we use the launch data
again), rounding region (`bent_match`, where we switch to
chamber I coordinates), and top (`top_match`, where we switch
to E coordinates, through the aperture boundary). This gives
germs wherever needed.
-/

variable [BaseStation]

def onMarks :=
  Panel.foldData start BaseStation.gi (Coord.sliceData BaseStation.ge 0)

def onFold := onMarks.pullback xp.symm

section
omit [ECore] [ShipOK]

lemma read_fold : onFold.pullback xp = onMarks :=
  relabel _ mark_p

lemma leg_fold (hz : 1 / 4 < radClock z) : onFold (xp z) = central (xp z) := by
  have he : xp =ᶠ[𝓝 z] xm :=
    (continuous_radClock.continuousAt.eventually (eventually_ge_nhds
      (lt_trans (by rarith : (1 : ℝ) / 20 < 1 / 4) hz))).mono fun _ => label_leg _
  apply (Data.pullback_eq_pullback_iff (det_mark mark_p z)).mp
  rw [read_fold, onMarks, Panel.foldData_leg hz, Data.pullback_congr_right central he, start]

end

variable [SecondAPI] [SurfaceAPI]

lemma far_fold (hy : P.D ≤ rad y) : onFold =ᶠ[𝓝 y] d.plus := by
  refine EventuallyEq.trans ?_ (central_plus hy)
  filter_upwards [wide_outer hy] with w hw
  obtain ⟨z, rfl⟩ := xp.surjective w
  exact leg_fold (lt_trans (by rarith) (high.outer_label hw.1.le))

lemma end_future : onFold.StaticEnd d.m d.R :=
  fun _ hy => (far_fold (DR.le.trans hy)).eq_of_nhds.trans (PortalOK.static_p _ hy)

lemma via_mark (he : onMarks z = physical.induced (Jp ∘ xp) z) :
    onFold (xp z) = physical.induced Jp (xp z) := by
  apply (Data.pullback_eq_pullback_iff (det_mark mark_p z)).mp
  rw [read_fold, he]
  exact Panel.induced_pre (phys₂.of_le (by decide)) (cd_surface cd_jp (by decide) _)
    ((cd_iff_contDiff (flat 3) (flat 3)).mpr (mark_p.cd.of_le (by decide)) _)
    (mem_jp _) (print_p _).space (det_mark mark_p z)

omit [BaseStation] in
lemma space_mark (z) : (physical.first (flat 3) (Jp ∘ xp) z).PosDef := by
  rw [physical.first_precomp (cd_surface cd_jp (by decide) _)
    ((cd_iff_contDiff (flat 3) (flat 3)).mpr (mark_p.cd.of_le (by decide)) _)]
  exact (print_p _).space.pull_of_det_ne (det_mark mark_p _)

omit [ECore] [ShipOK] [SecondAPI] in
lemma leg_match (hz : 1 / 4 < radClock z)
    (hc : central (xp z) = physical.induced Jm (xp z)) :
    onFold (xp z) = physical.induced Jp (xp z) := by
  have eq : Jp =ᶠ[𝓝 (xp z)] Jm := by
    filter_upwards [fold_leg_near P d.R (lt_trans (by rarith) hz)] with w hw
    rw [Jp, Jm, point, point, hw]
  rw [leg_fold hz, hc]
  exact Panel.induced_congr (.refl ..) eq.symm

variable [Seated]

lemma bent_match (hz : radClock z ∈ Icc (-(1 / 4)) (1 / 4)) :
    onFold (xp z) = physical.induced Jp (xp z) := by
  apply via_mark
  rw [onMarks, Panel.foldData_bent hz]
  obtain ⟨hτ, _, hr⟩ := Panel.mark_bounds (z := z)
    ⟨by rarith [hz.1], by rarith [hz.2]⟩
  have ht : Panel.time (Panel.mark z) ≤ 6 := by
    rarith [Panel.radius_eq (Panel.mark z), hτ, hr]
  have hsp : rad (sp (Panel.mark z)) ≤ 0.14 :=
    (Panel.small_clock hr).le.trans (by norm_num)
  have eq := agree_i hτ ht (hsp.trans (by norm_num))
  have e : ofI ∘ Panel.mark =ᶠ[𝓝 z] Jp ∘ xp :=
    (continuous_radClock.continuousAt.eventually (Icc_mem_nhds
      (by rarith [hz.1]) (by rarith [hz.2]))).mono fun _ hw => (fold_mark P d.R hw).symm
  obtain ⟨_, hm, i⟩ := (sheet_i hsp).local_iso
  refine Eq.trans ?_ (Panel.induced_across i (phys₂.of_le (by decide))
    (cd_surface Panel.contDiff_mark (by decide) z) hm e rfl (space_mark z))
  change (Lor.ofSlice BaseStation.gi).induced Panel.mark z = _
  exact Panel.induced_congr (eq.mono fun _ => congrArg Cone.ofSlice) (.refl ..)

lemma top_match (hz : radClock z ∈ Ioo (-75) (-(1 / 4)))
    (hr : rad (x (Jp (xp z))) < 0.20) :
    onFold (xp z) = physical.induced Jp (xp z) := by
  have hc : radClock z ∈ Ioo (-75) 75 := ⟨hz.1, by rarith [hz.2]⟩
  have e : Jp ∘ xp =ᶠ[𝓝 z] (ofE ∘ tx 0) ∘ Panel.invert :=
    (continuous_radClock.continuousAt.eventually
      (Icc_mem_nhds hz.1 (by rarith [hz.2]))).mono fun _ => fold_top P d.R
  have hy : rim ≤ rad (Panel.invert z) := by
    rw [← radClock_nonneg, Panel.radClock_invert (Ioo_subset_Icc_self hc)]
    rarith [hz.2]
  rw [show Jp (xp z) = _ from e.eq_of_nhds, Function.comp_apply,
    Function.comp_apply, x, toE_ofE, sp_tx] at hr
  obtain ⟨eq, hp⟩ := (sheet_e (p := tx 0 (Panel.invert z)) (by rwa [sp_tx])).slice
  apply via_mark
  rw [onMarks, Panel.foldData_top hz.2, Panel.induced_congr (.refl ..) e]
  refine (Data.pullback_congr ((Coord.sliceData_congr (agree_e ⟨hy, hr⟩)).trans eq)).trans ?_
  exact (Panel.induced_pre (phys₂.of_le (by decide))
    (cd_surface (contDiff_ofE.comp (contDiff_const.tx contDiff_id)) (by decide) _)
    ((Panel.cd_invert _).of_le (by decide))
    (domI_subset_X (ofE_mem _)) hp (Panel.det_invert hc)).symm

lemma read_p (hp : Lp.base y ∈ Lp.U) : onFold =ᶠ[𝓝 y] Lp.slice := by
  have hy : rad y ≤ P.D := by simpa only [Layer.sp_base] using! hp.1.1
  have hm : Jp y ∈ domI := by rw [← base_p]; exact dom_p (off_axis hp.2)
  have hr : rad (x (Jp y)) < 0.20 := by
    have h := gap_limit (off_gap hp.2)
    rw [down_base] at h
    exact h.trans_lt (by norm_num)
  have ev : ∀ᶠ w in 𝓝 y, rad (x (Jp w)) < 0.20 :=
    (continuous_rad.continuousAt.comp
      ((cd_x hm).continuousAt.comp cd_jp.continuous.continuousAt)).eventually
        (eventually_lt_nhds hr)
  have cent := central_inner hy
  obtain ⟨z, rfl⟩ := xp.surjective y
  rw [← Homeomorph.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [xp.continuous.continuousAt.eventually ev,
    xp.continuous.continuousAt.eventually cent,
    continuous_radClock.continuousAt.eventually (eventually_gt_nhds (deep hp.2))]
    with w hw hc hl
  rw [(print_p _).read]
  rcases lt_or_ge (1 / 4) (radClock w) with hu | hu
  · exact leg_match hu hc
  rcases lt_or_ge (radClock w) (-(1 / 4)) with hm | hm
  · exact top_match ⟨hl, hm⟩ hw
  exact bent_match ⟨hm, hu⟩

variable [CurvatureAPI]

lemma fine_p : Lp.Fine cutOrder d.R d.plus onFold where
  small := DR
  nonpos := nonpos_p
  cd := cd_p.of_le (order_bound _)
  outside hy := by
    filter_upwards [wide_outer hy, far_fold hy] with x hx he
    exact ⟨zero_p hx.1.le, he, outer_χ hx.1.le⟩
  positive _ := χ_pos
  negative := χ_neg
  vacuum := vac_p
  temporal _ := (print_p _).temporal
  data := read_p

/-! ## Assembly -/

lemma cuts : ∃ (_ : Form) (_ : LaunchBase), FormOK ∧ Launch.Matches := by
  let f : Form := ⟨Lm.b, Lp.b, xm, xp, central.flipK, onFold⟩
  let b : LaunchBase := ⟨start⟩
  refine ⟨f, b, ?_, matches_start⟩
  exact {
    pastX := mark_m
    futureX := mark_p
    past_id := fun _ h => (end_labels PortalOK.large h).mono fun _ hw => hw.1
    future_id := fun _ h => (end_labels PortalOK.large h).mono fun _ hw => hw.2
    past_end := end_past
    future_end := end_future
    launch_end := end_start
    launch := (Data.flipK_pullback ..).symm
    fold := read_fold
    past_fine := fine_m
    future_fine := fine_p
    past_meets := meets_m
    future_meets := meets_p
    sign := mark_sign
    transverse := fun _ => transverse
    horizon := horizon
    sound := sound }

end

public theorem api [SecondAPI] [SurfaceAPI] [CurvatureAPI] : Cuts.API where
  cuts := cuts

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Cuts.Make.api

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.Make
