module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeBasin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Ferry realization context
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Both charts covering the closed slab

An interface for making arguments independent of how the final manifold
is realized. Each chart displays the metric and conformal factor, their
overlap is controlled, and the closure of the footprint in the host lies
under these charts. We also assume the regularity and field equations
in that host.
-/

section
open Kerr

variable {b : Ferry} {z : V 4}

/-- One of the chart metrics with conformal factor. -/
def card (g : Lor (flat 4)) (R : ℝ) : Glue.Tab :=
  ⟨flat 4, g, fun z => x z / R⟩

namespace Foot

variable {X : Glue.Tab}

structure Harbor (r : Foot b X) (d : ℝ) : Prop extends b.Fair d where
  ok : X.Ok 0 40 univ
  reg : X.h.Regular 1 univ
  srcP : b.allP ⊆ r.pp.source
  srcF : b.allF ⊆ r.ff.source
  copyP : (card b.hP b.R).Copy X 40 r.pp
  copyF : (card b.hF b.R).Copy X 40 r.ff
  overlap {z y} : z ∈ r.pp.source → y ∈ r.ff.source →
    (r.pp z = r.ff y ↔ z ∈ strip ∧ b.toF z = y)
  cover {p} : p ∈ closure r.K →
    p ∈ r.pp '' r.pp.source ∨ p ∈ r.ff '' {z ∈ r.ff.source | x z < 0.6}

variable {r : Foot b X} {p : X.N}

lemma pp_mem (hz : z ∈ b.earlyP) : r.pp z ∈ r.S := .inl (mem_image_of_mem _ hz)
lemma ff_mem (hz : z ∈ b.earlyF) : r.ff z ∈ r.S := .inr (mem_image_of_mem _ hz)

lemma ff_mem_K (hz : z ∈ b.allF) : r.ff z ∈ r.K :=
  hz.elim (fun he => .inl (ff_mem he)) (fun hd => .inr (mem_image_of_mem _ hd))

namespace Harbor
variable {d : ℝ} (h : r.Harbor d)
include h

lemma isoP : b.hP.LocalIso X.h 40 r.pp.source r.pp.target r.pp :=
  h.copyP.iso.toLocalIso

lemma isoF : b.hF.LocalIso X.h 40 r.ff.source r.ff.target r.ff :=
  h.copyF.iso.toLocalIso

lemma chartP : IsChart X.N 41 r.pp.symm := ⟨h.copyP.symm.iso.cd, h.isoP.cd⟩
lemma chartF : IsChart X.N 41 r.ff.symm := ⟨h.copyF.symm.iso.cd, h.isoF.cd⟩

lemma omegaP (hz : z ∈ r.pp.source) : X.Ω (r.pp z) = x z / b.R := h.copyP.omega _ hz
lemma omegaF (hz : z ∈ r.ff.source) : X.Ω (r.ff z) = x z / b.R := h.copyF.omega _ hz

lemma srcP' : b.earlyP ⊆ r.pp.source := subset_union_left.trans h.srcP
lemma srcF' : b.earlyF ⊆ r.ff.source := subset_union_left.trans h.srcF
lemma srcD : deck ⊆ r.ff.source := subset_union_right.trans h.srcF

lemma sP (hz : z ∈ r.pp.source) : r.pp z ∈ r.S ↔ z ∈ b.earlyP := by
  refine ⟨?_, pp_mem⟩
  rintro (hp | ⟨y, hy, he⟩)
  · exact (r.pp.injOn.mem_image_iff h.srcP' hz).mp hp
  obtain ⟨hs, rfl⟩ := (h.overlap hz (h.srcF' hy)).mp he.symm
  exact (h.early_iff hs).mp hy

lemma sF (hz : z ∈ r.ff.source) : r.ff z ∈ r.S ↔ z ∈ b.earlyF := by
  refine ⟨?_, ff_mem⟩
  rintro (⟨y, hy, he⟩ | hf)
  · obtain ⟨hs, rfl⟩ := (h.overlap (h.srcP' hy) hz).mp he
    exact h.f_early hy hs
  exact (r.ff.injOn.mem_image_iff h.srcF' hz).mp hf

lemma pp_change (hz : z ∈ b.earlyP) (hs : z ∈ strip) :
    r.pp z = r.ff (b.toF z) :=
  (h.overlap (h.srcP' hz) (h.srcF' (h.f_early hz hs))).mpr ⟨hs, rfl⟩

lemma split (hp : p ∈ r.S) :
    p ∈ r.pp '' b.earlyP ∨ p ∈ r.ff '' {z ∈ b.earlyF | x z = 0} := by
  rcases hp with hp | ⟨z, hz, rfl⟩
  · exact .inl hp
  rcases hz.2 with he | ⟨hs, hy⟩
  · exact .inr ⟨z, ⟨hz, he⟩, rfl⟩
  exact .inl ⟨_, hy, by rw [h.pp_change hy (h.p_strip hs), h.toF_toP hs]⟩

lemma dP (hz : z ∈ r.pp.source) :
    r.pp z ∈ r.D ↔ z ∈ strip ∧ b.toF z ∈ deck := by
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨hs, rfl⟩ := (h.overlap hz (h.srcD hy)).mp he.symm
    exact ⟨hs, hy⟩
  · rintro ⟨hs, hy⟩
    exact ⟨_, hy, ((h.overlap hz (h.srcD hy)).mpr ⟨hs, rfl⟩).symm⟩

lemma dF (hz : z ∈ r.ff.source) : r.ff z ∈ r.D ↔ z ∈ deck :=
  r.ff.injOn.mem_image_iff h.srcD hz

lemma pp_mem_K (hz : z ∈ b.allP) : r.pp z ∈ r.K :=
  hz.elim (fun he => .inl (pp_mem he)) (fun hd => .inr ((h.dP (h.srcP hz)).mpr hd))

lemma map {Y : Glue.Tab} {e : OpenPartialHomeomorph X.N Y.N} (he : X.Patch Y 40 r.K e)
    (hok : Y.Ok 0 40 univ) (hr : Y.h.Regular 1 univ) : (r.map e).Harbor d where
  toFair := h.toFair
  ok := hok
  reg := hr
  srcP := fun _ hz => ⟨h.srcP hz, he.source (h.pp_mem_K hz)⟩
  srcF := fun _ hz => ⟨h.srcF hz, he.source (ff_mem_K hz)⟩
  copyP := h.copyP.trans he.toCopy
  copyF := h.copyF.trans he.toCopy
  overlap hz hy := (e.injOn.eq_iff hz.2 hy.2).trans (h.overlap hz.1 hy.1)
  cover := by
    have hk : (r.map e).K ⊆ e '' r.K := by
      unfold K S D
      rw [image_union, image_union, ← image_comp, ← image_comp, ← image_comp]
      exact Subset.rfl
    intro p hp
    obtain ⟨q, hq, rfl⟩ := closure_minimal hk he.closed hp
    rcases h.cover (subset_closure hq) with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
    · exact .inl ⟨z, ⟨hz, he.source hq⟩, rfl⟩
    · exact .inr ⟨z, ⟨⟨hz.1, he.source hq⟩, hz.2⟩, rfl⟩

end Harbor

lemma chart_closure (e : OpenPartialHomeomorph (V 4) X.N)
    {s : Set (V 4)} {u : Set X.N} (hi : ∀ {y}, y ∈ e.source → (e y ∈ u ↔ y ∈ s))
    (hz : z ∈ e.source) (hc : e z ∈ closure u) : z ∈ closure s := by
  rw [mem_closure_iff_frequently, ← e.map_nhds_eq hz, frequently_map] at hc
  exact mem_closure_iff_frequently.mpr
    ((hc.and_eventually (e.open_source.mem_nhds hz)).mono fun _ hy => (hi hy.2).mp hy.1)

namespace Harbor
variable {d : ℝ} (h : r.Harbor d)
include h

lemma closedS : IsClosed r.S := by
  apply isClosed_of_closure_subset
  intro p hp
  rcases h.cover (closure_mono subset_union_left hp) with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · exact pp_mem (h.closed_earlyP.closure_subset (chart_closure r.pp h.sP hz hp))
  · exact ff_mem (h.closure_earlyF hz.2 (chart_closure r.ff h.sF hz.1 hp))

lemma closedD : IsClosed r.D := by
  apply isClosed_of_closure_subset
  intro p hp
  rcases h.cover (closure_mono subset_union_right hp) with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · exact (h.dP hz).mpr (h.closed_deckP.closure_subset (chart_closure r.pp h.dP hz hp))
  · exact (h.dF hz.1).mpr (closed_deck.closure_subset (chart_closure r.ff h.dF hz.1 hp))

lemma fit : r.Fit where
  chartP := h.chartP
  chartF := h.chartF
  srcP := h.srcP
  srcF := h.srcF
  metricP := fun _ hz => h.isoP.cone _ hz
  metricF := fun _ hz => h.isoF.cone _ hz
  omegaP := h.omegaP
  omegaF := h.omegaF
  overlap := h.overlap
  closedK := h.closedS.union h.closedD

lemma srcM : b.minus ⊆ r.pp.source := h.minus_sub.trans h.srcP'
lemma subM : r.M ⊆ r.S := (image_mono h.minus_sub).trans subset_union_left

lemma mP (hz : z ∈ r.pp.source) : r.pp z ∈ r.M ↔ z ∈ b.minus :=
  r.pp.injOn.mem_image_iff h.srcM hz

lemma not_mF (hz : z ∈ r.ff.source) : r.ff z ∉ r.M := by
  rintro ⟨y, hy, he⟩
  exact ((h.overlap (h.srcM hy) hz).mp he).1.1.ne' hy.2

lemma closedM : IsClosed r.M := by
  apply isClosed_of_closure_subset
  intro p hp
  rcases h.cover (closure_mono (h.subM.trans subset_union_left) hp) with
    ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · exact (h.mP hz).mpr (closed_minus.closure_subset (chart_closure r.pp h.mP hz hp))
  rw [mem_closure_iff_frequently, ← r.ff.map_nhds_eq hz.1, frequently_map] at hp
  obtain ⟨y, hm, hy⟩ := (hp.and_eventually (r.ff.open_source.mem_nhds hz.1)).exists
  exact (h.not_mF hy hm).elim

lemma mP_iff (hz : z ∈ b.earlyP) : r.pp z ∈ r.M ↔ x z = 0 :=
  (h.mP (h.srcP' hz)).trans ⟨fun hm => hm.2, fun hm => ⟨hz.1, hm⟩⟩

lemma omegaS (hp : p ∈ r.S) : 0 ≤ X.Ω p := by
  rcases hp with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · rw [h.omegaP (h.srcP' hz)]
    exact div_nonneg (x_earlyP hz).1 h.length.le
  · rw [h.omegaF (h.srcF' hz)]
    exact div_nonneg (x_earlyF hz).1 h.length.le

lemma omegaM (hp : p ∈ r.M) : X.Ω p = 0 := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [h.omegaP (h.srcM hz), hz.2, zero_div]

lemma m_near (hp : p ∈ r.M) :
    ∀ᶠ q in 𝓝 p, q ∈ r.S → (q ∈ r.M ↔ X.Ω q = 0) := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← r.pp.map_nhds_eq (h.srcM hz), eventually_map]
  filter_upwards [r.pp.open_source.mem_nhds (h.srcM hz)] with y hy he
  rw [h.omegaP hy, div_eq_zero_iff, or_iff_left h.length.ne']
  exact h.mP_iff ((h.sP hy).mp he)

end Harbor

end Foot

end

/-!
## Local regularity from either port

The port criterion goes over to both levels of the metric in an
ambient Tab: unphysical and physical (after scaling). On the latter
level we have the vacuum equations. This file also gives the physical
metric comparison to be used for the curvature bound.
-/

section
open SmoothBranching.Cone.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Kerr

variable {b : Ferry} {z : V 4}

sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {g : Lor (flat 4)} {R : ℝ}

/-- Unit-scale physical metric. -/
def sea (g : Lor (flat 4)) : Lor (flat 4) :=
  ⟨fun z => (g.cone z).scale ((x z ^ 2)⁻¹)⟩

lemma physical_card (hR : 0 < R) (hx : 0 < x z) :
    (card g R).g.cone z = ((sea g).scale (R^2)).cone z := by
  erw [Glue.Tab.g_cone, ite_eq_left (show 0 < (card g R).Ω z from div_pos hx hR)]
  change (g.cone z).scale (((x z / R)^2)⁻¹) =
    ((g.cone z).scale ((x z ^ 2)⁻¹)).scale (R^2)
  rw [Cone.scale_scale, div_pow, inv_div, div_eq_mul_inv]

lemma sea_mat : (sea g).mat = unitMetric g := rfl

lemma sea_vacuum {U : Set (V 4)} (ho : IsOpen U) (hf : ∀ z ∈ U, Fine g z)
    (hx : ∀ z ∈ U, x z ∈ Ioo 0 2) : (sea g).RicciFlat 40 U := by
  let c : V 4 → ℝ := fun z => (x z ^ 2)⁻¹
  have hp z hz : 0 < c z := inv_pos.mpr (sq_pos_of_pos (hx z hz).1)
  have hc z hz : ContDiffAt ℝ 40 c z :=
    ((contDiffAt_x (hx z hz).2).pow 2).inv (sq_pos_of_pos (hx z hz).1).ne'
  rw [Lor.ricciFlat_flat, Lor.regular_flat, Lor.goodOn_flat, sea_mat]
  exact ⟨⟨⟨fun z hz => (hf z hz).good.scale (hp z hz),
    fun z hz => (Filter.Tendsto.cone_scale (hf z hz).cont (hc z hz).continuousAt
      (hf z hz).good (hp z hz)).mono_left nhdsWithin_le_nhds⟩, ho,
      fun z hz => ((hc z hz).smul ((hf z hz).vacuum (hx z hz).1).1).contDiffWithinAt⟩,
    fun z hz => ((hf z hz).vacuum (hx z hz).1).2⟩

structure Live (X : Glue.Tab) (p : X.N) : Prop where
  omega : CdAt X.N line 2 X.Ω p
  regular : ∃ U, p ∈ U ∧ X.h.Regular 1 U
  vacuum : 0 < X.Ω p → ∃ U, p ∈ U ∧ X.g.Einstein 0 40 U

variable {X : Glue.Tab}

lemma live_ok [Lor.PushAPI] (hr : Reg X.N 41) (h : ∀ p, Live X p) :
    X.Ok 0 40 univ ∧ X.h.Regular 1 univ := by
  have hr2 : Reg X.N 2 := hr.of_le (by decide)
  have hg : X.h.Regular 1 univ :=
    Lor.regular_of_locally hr2 isOpen_univ fun p _ => (h p).regular
  refine ⟨⟨by decide, by decide, hr, isOpen_univ, hg.toGoodOn, hg.pushOn,
    fun p _ => (h p).omega, ?_⟩, hg⟩
  have hc : Continuous X.Ω := continuous_iff_continuousAt.mpr fun p => (h p).omega.continuousAt
  rw [X.region_univ]
  exact Lor.einstein_of_locally hr2 (isOpen_Ioi.preimage hc) fun p hp => (h p).vacuum hp

lemma port_live [CurvatureAPI] (hr : Reg X.N 2) (hR : 0 < R)
    {e : OpenPartialHomeomorph (V 4) X.N} (he : (card g R).Copy X 40 e)
    (hz : z ∈ e.source) (hx : x z < 2) (hp : Port g z) : Live X (e z) := by
  obtain ⟨U, hu, ho, hzu⟩ := mem_nhds_iff.mp
    (show ∀ᶠ y in 𝓝 z, Fine g y ∧ y ∈ e.source ∧ x y < 2 from
      hp.and ((e.open_source.eventually_mem hz).and
        (continuous_x.continuousAt.eventually (gt_mem_nhds hx))))
  have hf : ∀ y ∈ U, Fine g y := fun _ hy => (hu hy).1
  have hs : U ⊆ e.source := fun _ hy => (hu hy).2.1
  constructor
  · have ht := e.map_source hz
    have hf : CdAt (flat 4) line 2 (card g R).Ω (e.symm (e z)) := by
      erw [e.left_inv hz, cdAt_iff_contDiffAt]
      exact (contDiffAt_x hx).div_const R
    have hi : CdAt X.N (flat 4) 2 e.symm (e z) :=
      (he.symm.iso.cdAt ht).of_le (by decide)
    exact (hf.comp (M := X.N) (N := flat 4) (P := line) _ hi).congr_of_eventuallyEq
      ((e.open_target.eventually_mem ht).mono fun _ hy => (he.symm.omega _ hy).symm)
  · have hg : g.Regular 1 U := by
      rw [Lor.regular_flat, Lor.goodOn_flat]
      exact ⟨⟨fun _ hy => (hf _ hy).good,
        fun _ hy => (hf _ hy).cont.continuousWithinAt⟩, ho,
        fun _ hy => (hf _ hy).cd.contDiffWithinAt⟩
    exact ⟨e '' U, mem_image_of_mem _ hzu,
      ((he.iso.toLocalIso.restrict ho hs).of_le (by decide)).regular_image hg hr⟩
  · rw [show X.Ω (e z) = x z / R from he.omega z hz]
    rw [lt_div_iff₀ hR, zero_mul]
    intro hx
    let W := U ∩ {y | 0 < x y}
    have hw : IsOpen W := ho.inter (isOpen_Ioi.preimage continuous_x)
    have hsea := sea_vacuum hw (fun _ hy => hf _ hy.1)
      (fun _ hy => ⟨hy.2, (hu hy.1).2.2⟩)
    have hg : (card g R).g.Einstein 0 40 W :=
      ((hsea.scale (sq_pos_of_pos hR)).congr (fun _ hy => physical_card hR hy.2)).einstein
    exact ⟨e '' W, mem_image_of_mem _ ⟨hzu, hx⟩,
      (he.phys.toLocalIso.restrict hw (inter_subset_left.trans hs)).einstein_image
        (by decide) hg hr⟩

end

/-!
## Two lanes

The P lane is separated from the F face, since the seam parameter
is greater than 1 on approaching this face. Both lanes have compact
time truncations, provided we use v in P and t in F.
-/

open Kerr

variable {b : Ferry} {z : V 4}

variable {d : ℝ}

lemma seam_cont (d : ℝ) : Continuous (seam d) :=
  (cont_time.sub continuous_const).mul continuous_x

lemma over_seam (hz : z ∈ b.earlyP) (h : 1 ≤ seam d z) : z ∈ strip := by
  rcases (x_earlyP hz).1.eq_or_lt with he|hp
  · rw [seam, ← he, mul_zero] at h
    exact (one_pos.not_ge h).elim
  exact ⟨hp, (x_earlyP hz).2⟩

namespace Fair

variable (h : b.Fair d)
include h

lemma f_lane (hz : z ∈ b.earlyP) (he : 1 ≤ seam d z) : b.toF z ∈ b.laneF d :=
  ⟨h.f_early hz (over_seam hz he), .inr (by rwa [h.toP_toF (over_seam hz he)])⟩

lemma shallow (hz : z ∈ b.laneF d) : x z < 0.2 := by
  have hd : 10 ≤ d - z 0 := h.large.trans (by linarith only [hz.1.1])
  by_contra! hx
  have hmul : (10:ℝ) * 0.2 ≤ (d - z 0) * x z :=
    mul_le_mul hd hx (by norm_num) ((by norm_num : (0:ℝ) ≤ 10).trans hd)
  norm_num at hmul
  exact (h.widthF hz).not_ge hmul

lemma ch_lane : b.ch ⊆ b.laneP d := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra! he
  have hx := h.shallow (h.f_lane hz.1 he.le)
  rw [h.toF_x (h.ch_strip hz)] at hx
  exact (h.ch_deep hz).not_ge (hx.le.trans (by norm_num))

lemma bottom_lane : b.bottom ⊆ b.laneP d := by
  intro z hz
  have hd : z 0 - d ≤ 0 := sub_nonpos.mpr (hz.1.le.trans
    (h.start.le.trans ((by norm_num : (0:ℝ) ≤ 10).trans h.large)))
  exact ⟨h.bottom_sub hz,
    (mul_nonpos_of_nonpos_of_nonneg hd hz.2.2.1).trans zero_le_one⟩

lemma minus_lane : b.minus ⊆ b.laneP d := by
  intro z hz
  refine ⟨h.minus_sub hz, ?_⟩
  rw [seam, hz.2, mul_zero]
  exact zero_le_one

lemma closed_laneP : IsClosed (b.laneP d) :=
  h.closed_earlyP.inter (isClosed_Iic.preimage (seam_cont d))

lemma closed_laneF : IsClosed (b.laneF d) := by
  apply isClosed_of_closure_subset
  intro z hz
  have hq := mem_closure_iff_frequently.mp hz
  have hx : x z ≤ 0.2 := le_of_tendsto_of_frequently continuous_x.continuousAt
    (hq.mono fun _ hy => (h.shallow hy).le)
  have he := h.closure_earlyF (hx.trans_lt (by norm_num)) (closure_mono
    (show b.laneF d ⊆ b.earlyF from fun _ hy => hy.1) hz)
  rcases he.2 with hx' | ⟨hs, -⟩
  · exact ⟨he, .inl hx'⟩
  exact ⟨he, .inr (ge_of_tendsto_of_frequently
    ((seam_cont d).continuousAt.tendsto.comp (h.toP_cd hs).continuousAt)
    ((hq.and_eventually (open_strip.mem_nhds hs)).mono fun _ hy =>
      hy.1.2.resolve_left hy.2.1.ne'))⟩

lemma sliceP (a : ℝ) : IsCompact {z ∈ b.laneP d | z 0 ≤ a} :=
  compact_of_profile b.v0 a (h.closed_laneP.inter (isClosed_Iic.preimage cont_time))
    (fun _ hz => ⟨⟨hz.1.1.1, hz.2⟩, (x_earlyP hz.1.1).1⟩)

lemma sliceF (a : ℝ) : IsCompact {z ∈ b.laneF d | a ≤ z 0} :=
  compact_of_profile a 0 (h.closed_laneF.inter (isClosed_Ici.preimage cont_time))
    (fun _ hz => ⟨⟨hz.2, hz.1.1.1⟩, (x_earlyF hz.1.1).1⟩)

end Fair

namespace Foot

variable {X : Glue.Tab} {p : X.N}

def portside (r : Foot b X) (d : ℝ) := r.pp '' b.laneP d

lemma port_sub {r : Foot b X} : r.portside d ⊆ r.S := by
  rintro _ ⟨z, hz, rfl⟩
  exact pp_mem hz.1

namespace Harbor
variable {r : Foot b X} (h : r.Harbor d)
include h

lemma srcLeft : b.laneP d ⊆ r.pp.source := fun _ hz => h.srcP' hz.1
lemma srcRight : b.laneF d ⊆ r.ff.source := fun _ hz => h.srcF' hz.1

lemma portP (hz : z ∈ r.pp.source) : r.pp z ∈ r.portside d ↔ z ∈ b.laneP d :=
  r.pp.injOn.mem_image_iff h.srcLeft hz

lemma closedPort : IsClosed (r.portside d) := by
  apply isClosed_of_closure_subset
  intro p hp
  rcases h.split (closure_minimal port_sub h.closedS hp) with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · exact mem_image_of_mem _ (h.closed_laneP.closure_subset
      (chart_closure r.pp h.portP (h.srcP' hz) hp))
  have hs := h.srcF' hz.1
  rw [mem_closure_iff_frequently, ← r.ff.map_nhds_eq hs, frequently_map] at hp
  obtain ⟨y, ⟨u, hu, he⟩, hy, hl⟩ := (hp.and_eventually ((r.ff.open_source.eventually_mem hs).and
    (eventually_nhdsWithin_iff.mp (h.seam_late hz.2)))).exists
  obtain ⟨hs, rfl⟩ := (h.overlap (h.srcLeft hu) hy).mp he
  have hh := hl (h.f_strip hs)
  rw [h.toP_toF hs] at hh
  exact (hh.not_ge hu.2).elim

lemma both_lanes (hp : p ∈ r.S) :
    p ∈ r.portside d ∨ p ∈ r.ff '' b.laneF d := by
  rcases h.split hp with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · rcases le_total (seam d z) 1 with he|he
    · exact .inl ⟨z, ⟨hz, he⟩, rfl⟩
    · exact .inr ⟨_, h.f_lane hz he, (h.pp_change hz (over_seam hz he)).symm⟩
  exact .inr ⟨z, ⟨hz.1, .inl hz.2⟩, rfl⟩

end Harbor

end Foot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
