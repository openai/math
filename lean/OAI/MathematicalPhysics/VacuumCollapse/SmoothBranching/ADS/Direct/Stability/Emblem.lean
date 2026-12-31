module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.VerticalEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryFGTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Lower scenes: recording a port on a threaded patch

ADj2–ADl. For a spanning section in a pane, record a solution germ at
it in coordinates straightening the section. These coordinates need only
work locally in time (but through the wall). We can take a fixed chart
even for the perturbed solutions — simply extrude the section along the
threads of the pane. This will give the `Shoe` for retention of lower
solutions.

Also: persistence of readings on a pane under smooth perturbation,
fixing the marking and defining function.

* `Booted.persists`: recorded port jets stay close.
* `Tremor.center`: physical data at a section, read in core units.
* `Tremor.passes`: stress readings for the waveform tests.

In the latter two we include transfer back and forth between the pane
and a greatest development.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Stability

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

/-! ## Extrusion and its Jacobian -/

def extrude (v : V 3 → V 4) (p : V 4) := v (sp p) + p 0 • tx 1 (0 : V 3)

lemma extrude_base (v : V 3 → V 4) (x : V 3) : extrude v (tx 0 x) = v x := by
  rw [extrude, sp_tx, tx_zero, zero_smul, add_zero]

lemma extrude_comp (v : V 3 → V 4) : extrude v ∘ tx 0 = v := funext (extrude_base v)

lemma extrude_sp (v : V 3 → V 4) (p : V 4) : sp (extrude v p) = sp (v (sp p)) := by
  rw [extrude, sp_add, sp_smul, sp_tx, smul_zero, add_zero]

variable {v : V 3 → V 4}
section
variable (hv : CdNear (flat 3) (flat 4) ∞ v disk)
include hv

lemma extrude_cd : CdNear (flat 4) (flat 4) ∞ (extrude v) sheet := by
  rw [cdNear_iff]
  rintro _ ⟨x, hx, rfl⟩
  filter_upwards [continuous_sp.continuousAt.eventually
    (hv.eventually (show sp (tx 0 x) ∈ disk by rwa [sp_tx]))] with p hp
  have h₁ : CdAt (flat 4) (flat 4) ∞ (v ∘ sp) p := CdAt.comp (M := flat 4) p hp (cd_sp p)
  have h₂ : CdAt (flat 4) (flat 4) ∞ (fun p => p 0 • tx 1 0) p :=
    (cd_eval 0 p).smul cdAt_const
  exact h₁.add h₂

/- As in Boundary.Section (Jacobian for a surface chart). -/

lemma extrude_vertical {x} (hx : x ∈ disk) :
    jac (flat 4) (flat 4) (extrude v) (tx 0 x) *ᵥ tx 1 0 = tx 1 0 := by
  let p := tx 0 x
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let A := fderiv ℝ v (sp p)
  have hd : HasFDerivAt v A (sp p) := by
    have hx' : sp p ∈ disk := (sp_tx 0 x).symm ▸ hx
    exact ((cdAt_flat_iff.mp (hv.cdAt hx')).differentiableAt (by decide)).hasFDerivAt
  have hj : HasFDerivAt (extrude v) (A.comp (spCLM 3) + L.smulRight (tx 1 0)) p :=
    (hd.comp p (spCLM 3).hasFDerivAt).add (L.hasFDerivAt.smul_const _)
  rw [jac_mulVec, hj.fderiv]
  change A (sp (tx 1 0)) + tx 1 (0 : V 3) 0 • tx 1 0 = _
  rw [sp_tx, map_zero, tx_zero, one_smul, zero_add]

lemma extrude_jac {x} (hx : x ∈ disk) :
    jac (flat 4) (flat 4) (extrude v) (tx 0 x) =
      prependCol (tx 1 0) (jac (flat 3) (flat 4) v x) := by
  have he : jac (flat 3) (flat 4) (extrude v ∘ tx 0) x = jac (flat 3) (flat 4) v x :=
    congrArg (fun f => jac (flat 3) (flat 4) f x) (extrude_comp v)
  have cd := (extrude_cd hv).cdAt (mem_image_of_mem (tx 0) hx)
  rw [← extrude_vertical hv hx, ← he,
    jac_comp (M := flat 3) x (cd.of_le (by decide)) (cd_tx 0 x),
    jac_tx, tx_single_zero, Matrix.mulVec_single_one]
  exact (prependCol_mul_sliceIncl_self _).symm

end

lemma compact_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X → Y} (hk : IsCompact K) (hc : ContinuousOn f K) (hi : InjOn f K)
    (x) (hx : x ∈ K) : map f (𝓝[K] x) = 𝓝[f '' K] (f x) := by
  apply le_antisymm
  · exact (hc x hx).tendsto_nhdsWithin_image
  · intro S hs
    obtain ⟨U, ho, hu, h⟩ := mem_nhdsWithin.mp (mem_map.mp hs)
    have hclosed := ((hk.diff ho).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
    refine mem_nhdsWithin.mpr ⟨_, hclosed.isOpen_compl, ?_, ?_⟩
    · rintro ⟨z, ⟨hz, hn⟩, he⟩
      exact hn ((hi hz hx he).symm ▸ hu)
    · rintro _ ⟨hn, z, hz, rfl⟩
      exact h ⟨by_contra fun hz' => hn ⟨z, ⟨hz, hz'⟩, rfl⟩, hz⟩

/-! ## Solution germ and span -/

variable {W : Wall (flat 4)} {U : Set (V 4)}
section
variable (hw : W.Pane ∞ U) (hv : W.Span v) (hm : MapsTo v disk U)
include hw hv hm

lemma extrude_side (p : V 4) (hp : p ∈ sheet) :
    ∀ᶠ q in 𝓝 p, extrude v q ∈ U ↔ q ∈ tube := by
  obtain ⟨x, hx, rfl⟩ := hp
  have hu : ∀ᶠ z in 𝓝 (v x), z ∈ U ↔ z ∈ tube := by
    filter_upwards [eventually_nhdsWithin_iff.mp (hw.tube.mem _ (hm hx))]
      with z hz using ⟨fun h => hw.tube.subset h, hz⟩
  have hf : Tendsto (extrude v) (𝓝 (tx 0 x)) (𝓝 (v x)) := by
    rw [← extrude_base v x]
    exact ((extrude_cd hv.cd).cdAt (mem_image_of_mem _ hx)).continuousAt.tendsto
  have hs := continuous_sp.tendsto (tx 0 x)
  rw [sp_tx] at hs
  have ht := ((hv.cd.cdAt hx).continuousAt.tendsto).comp hs
  filter_upwards [hf.eventually hu, ht.eventually hu, ht.eventually (hw.eventually (hm hx)),
    hs.eventually (hv.align_disk hx)] with q h₁ h₂ h₃ h₄
  calc
    _ ↔ extrude v q ∈ tube := h₁
    _ ↔ v (sp q) ∈ tube := by rw [mem_tube, mem_tube, extrude_sp]
    _ ↔ _ := h₂.symm.trans (h₃.trans (h₄.trans mem_tube.symm))

lemma extrude_det (p : V 4) (hp : p ∈ sheet) :
    (jac (flat 4) (flat 4) (extrude v) p).det ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [extrude_jac hv.cd hx]
  exact (hw.good (hm hx)).prepend_det_ne (hv.spacelike x hx) (hw.time _ (hm hx))

lemma extrude_temporal :
    (W.pullback (flat 4) (extrude v)).h.TemporalOn (fun p : V 4 => p 0) sheet := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨cd_eval 0 _, fun w hw' hn => ?_⟩
  rw [jac_eval]
  have hg := hw.good (hm hx)
  have ht := hw.time _ (hm hx)
  change ((W.h.cone (extrude v _)).pull (jac (flat 4) (flat 4) (extrude v) _)).causal w at hw'
  rw [extrude_base, extrude_jac hv.cd hx, hg.pull_prepend (hv.spacelike x hx) ht] at hw'
  exact (hg.sliced_prepend (hv.spacelike x hx) ht).causal_pos hw' hn

lemma extrude_time : ∀ p ∈ sheet, (W.pullback (flat 4) (extrude v)).h.time p (tx 1 0) := by
  rintro _ ⟨x, hx, rfl⟩
  change ((W.h.cone (extrude v _)).pull (jac (flat 4) (flat 4) (extrude v) _)).time _
  rw [Cone.pull_time, extrude_vertical hv.cd hx, extrude_base]
  exact hw.time _ (hm hx)

lemma extrude_good [CurvatureAPI] :
    ∃ S, sheet ⊆ S ∧ RelOpen S tube ∧
      (W.pullback (flat 4) (extrude v)).Good ∞ S ∧
      (W.pullback (flat 4) (extrude v)).Copy W ∞ sheet (extrude v) := by
  have cd := extrude_cd hv.cd
  have inj : InjOn (extrude v) sheet := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    rw [extrude_base, extrude_base] at he
    rw [hv.injOn hx hy he]
  obtain ⟨e, he, se, ce, ce'⟩ := cd.exists_oph (by decide) (extrude_det hw hv hm) inj
    (compact_map isCompact_sheet cd.continuousOn inj)
  let O := interior {q | extrude v q ∈ U ↔ q ∈ tube} ∩ e.source
  have ho : IsOpen O := isOpen_interior.inter e.open_source
  let S := tube ∩ O
  have hs : sheet ⊆ S := by
    intro p hp
    refine ⟨?_, mem_interior_iff_mem_nhds.mpr (extrude_side hw hv hm p hp), se hp⟩
    obtain ⟨_, hx, rfl⟩ := hp
    exact tx_mem_tube.mpr hx
  have heq : S = extrude v ⁻¹' U ∩ O :=
    Set.ext fun _ => and_congr_left fun h => (interior_subset h.1).symm
  have hrel : RelOpen S (extrude v ⁻¹' U) := by
    rw [heq]
    exact (RelOpen.refl _).inter_open ho
  have sub : S ⊆ e.source := fun _ hx => hx.2.2
  have cdS : CdNear (flat 4) (flat 4) (∞+1) (extrude v) S := by
    rw [← he, show (∞+1:ℕ∞ω) = ∞ by decide]
    exact ⟨_, e.open_source, sub, ce⟩
  have det (p) (hp : p ∈ S) : (jac (flat 4) (flat 4) (extrude v) p).det ≠ 0 := by
    rw [← he]
    have chart : IsChart (flat 4) ∞ e := ⟨ce, ce'⟩
    exact (chart.of_le (by decide)).det_jac_ne (sub hp)
  have basic := hw.toBasic.pullback reg_flat hrel cdS det
  have emb : (W.pullback (flat 4) (extrude v)).Emb W ∞ S U (extrude v) :=
    ⟨hw.pullback_imm reg_flat hrel cdS det, by rw [← he]; exact e.injOn.mono sub⟩
  have good := hw.toGood.transfer basic emb
  exact ⟨_, hs, (RelOpen.refl _).inter_open ho, good, emb.asCopy good.toLocal hw.toLocal hs⟩

end

structure Booted (W : Wall (flat 4)) (v : V 3 → V 4) (f : Shoe) : Prop where
  valid : f.Valid
  foot : f.W = W.pullback (flat 4) (extrude v)
  ring : f.ring = W.rim v
  data : f.W.data (tx 0) = W.data v

def RimGraph (r : sph 2 → cyl) : Prop :=
  ∃ b : sph 2 → ℝ, range r = {q | q.1 = b q.2}

lemma boot [CurvatureAPI] [SurfaceAPI]
    (hw : W.Pane ∞ U) (hv : W.Span v) (hm : MapsTo v disk U)
    (hr : RimGraph (W.rim v)) : ∃ f, Booted W v f := by
  obtain ⟨b, hb⟩ := hr
  obtain ⟨S, sub, rel, good, c⟩ := extrude_good hw hv hm
  let f : Shoe := ⟨W.pullback (flat 4) (extrude v), S, b⟩
  have ring : f.ring = W.rim v :=
    funext fun _ => congrArg W.mark (extrude_base _ _)
  refine ⟨f, ⟨sub, rel, good, extrude_temporal hw hv hm, extrude_time hw hv hm, ?_⟩,
    rfl, ring, ?_⟩
  · rw [ring]
    exact hb
  · obtain ⟨e, he, se, _, _, cinv⟩ := c.exists_oph
    rw [sheet, ← image_comp, extrude_comp] at cinv
    refine (Wall.data_congr ?_).trans (hv.copy_data cinv)
    intro x hx
    have ee : e (tx 0 x) = v x := by rw [he, extrude_base]
    rw [Function.comp_apply, ← ee, e.left_inv (se (mem_image_of_mem _ hx))]

lemma Booted.lower {f : Shoe} (h : Booted W v f)
    {X : Universe} {μ : V 3 → X.M} (mg : X.MG) (span : X.W.Span μ)
    (after : MapsTo μ disk (X.h.chronFuture X.U X.initial))
    (data : X.W.data μ = W.data v)
    (rim : X.W.rim μ = W.rim v) :
    f.Lower X μ := by
  have maps := after.mono_right Lor.chronFuture_subset
  refine ⟨mg, span.cd, maps, span.injOn, span.spacelike, after,
    span.boundary maps, congrFun (rim.trans h.ring.symm), ?_⟩
  intro x hx
  obtain ⟨hh, hk⟩ := Wall.data_eq_iff.mp (data.trans h.data.symm) x hx
  exact congrArg₂ Prod.mk hh hk

/-! ## Persistence of the germ at the level of any finite jet -/

open Ultra

lemma Booted.persists {f : Shoe} (h : Booted W v f)
    (hv : W.Span v) {W' : Hy (Wall (flat 4))} {j : ℕ} {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ x ∈ disk, TendsCAt j uf (fun i => (@W' i).h.mat) W.h.mat (v x)) :
    Ev (W'.mark = W.mark → W'.Ω = W.Ω → ∀ g, Booted W' v g → f.Close g j ε) := by
  let met (A : Wall (flat 4)) := (A.pullback (flat 4) (extrude v)).h.mat
  have hjet : Ev (∀ p ∈ sheet, jnorm j (met W' - met W) p < ε) := by
    apply isCompact_sheet.eventually_all
    rintro _ ⟨x, hx, rfl⟩
    have hp := ht x hx
    rw [← extrude_base v x] at hp
    have cd := (extrude_cd hv.cd).cdAt (mem_image_of_mem _ hx)
    have le : (j : ℕ∞ω) + 1 ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (j : ℕ∞) + 1 ≤ ⊤ from le_top)
    have hmet : TendsCAt j uf (fun i => met (@W' i)) (met W) (tx 0 x) := by
      have hv := hp.coord_pullback (f := fun _ => extrude v)
        ((cdAt_flat_iff.mp cd).of_le le).tendsCAt
      exact hv
    exact (hmet.tendsto_jnorm_sub le_rfl).eventually (gt_mem_nhds hε)
  filter_upwards [hjet] with i hi
  intro mark omega g hg
  constructor
  · rw [hg.ring, h.ring]
    unfold Wall.rim
    rw [mark]
  · rw [hg.foot, h.foot]
    exact hi
  · have e : g.W.Ω = f.W.Ω := by
      rw [hg.foot, h.foot]
      exact congrArg (fun z => z ∘ extrude v) omega
    rw [e, sub_self]
    intro p _
    exact lt_of_le_of_lt (jnorm_le_iff.mpr (fun _ _ => by simp)) hε

/-! ## Reading center data -/

open ADS.Tangent

def lens (r : ℝ) : V 3 → V 3 := stretch (1/5) r 1

def lensData (W : Wall (flat 4)) (v : V 3 → V 4) (r m : ℝ) : Data :=
  ((W.g.data v).pullback (lens r)).scale m⁻¹

variable {r : ℝ} {k : ℕ} {X : Universe} {μ : V 3 → X.M}

lemma can (h : (k : ℝ) + 1 < r) : CanStretch (1/5) r 1 :=
  ⟨by norm_num, by linarith only [h, Nat.cast_nonneg (α := ℝ) k], by norm_num⟩

lemma lens_inside (hr : CanStretch (1/5) r 1) {x} (hx : rad x < r) :
    lens r x ∈ interior disk :=
  mem_interior_disk.mpr ((hr.rad_lt x).mpr hx)

lemma lens_bij (hr : CanStretch (1/5) r 1) :
    BijOn (lens r) {x | rad x ≤ r} disk := by
  have iff (x) : lens r x ∈ disk ↔ rad x ≤ r := mem_disk.trans (hr.rad_le x)
  refine ⟨fun x => (iff x).mpr, hr.injective.injOn, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hr.surjective y
  exact ⟨x, (iff x).mp hy, rfl⟩

lemma section_lens (h : X.W.Span μ) (hr : CanStretch (1/5) r 1) :
    X.W.Section ∞ {x | rad x ≤ r} (μ ∘ lens r) :=
  h.precomp (isCompact_rad_le _) (lens_bij hr).mapsTo (lens_bij hr).injOn
    ⟨_, isOpen_univ, subset_univ _, hr.cd.cdOn⟩ fun x _ => hr.det_ne x

lemma center_valid (h : X.W.Whole X.U μ) {T : ℝ}
    (large : (k : ℝ) + 1 < r) (timing : ∀ θ, |(X.W.rim μ θ).1 - T| < tol k) :
    (relabel X μ r).Valid k T := by
  have hr := can large
  have sl : (relabel X μ r).slice = μ '' disk := by
    change (μ ∘ lens r) '' {x | rad x ≤ r} = _
    rw [image_comp, (lens_bij hr).image_eq]
  have s := section_lens h.span hr
  refine ⟨⟨hr.src_pos, sl.symm ▸ h.cauchy, s.cd, s.injOn, s.spacelike, ?_⟩,
    show (k : ℝ) < r by linarith only [large], ?_⟩
  · intro x hx
    change μ (lens r x) ∈ X.W.face X.U ↔ rad x = r
    rcases (show rad x ≤ r from hx).lt_or_eq with hlt | he
    · exact iff_of_false (fun hp => (h.span.pos (lens_inside hr hlt)).ne' hp.2) hlt.ne
    · have hrad : rad (lens r x) = 1 := (hr.rad_eq x).mpr he
      exact iff_of_true (h.span.boundary h.maps ⟨_, rad_eq_one.mp hrad⟩) he
  · rw [sl]
    rintro _ ⟨x, hx, rfl⟩ hp
    rcases disk_cases hx with hx' | ⟨θ, rfl⟩
    · exact ((h.span.pos hx').ne' hp.2).elim
    · exact timing θ

lemma center_data [Piece.BasicAPI]
    (h : X.W.Whole X.U μ)
    (large : (k : ℝ) + 1 < r)
    {m : ℝ} (hm : 0 < m) (he : X.W.data μ = W.data v)
    {x} (hx : rad x ≤ k) :
    (relabel X μ r).data m =ᶠ[𝓝 x] lensData W v r m := by
  have hr := can large
  have s := section_lens h.span hr
  have hx' : rad x < r := by linarith only [hx, large]
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx')] with y hy
  change rad y < r at hy
  have hd := lens_inside hr hy
  have hi := h.span.maps_interior h.toDirichlet h.maps hd
  change (X.W.g.scale ((m ^ 2)⁻¹)).data (μ ∘ lens r) y = _
  rw [← inv_pow]
  refine (Lor.scale_data (σ := μ ∘ lens r) (h.phys.good _ hi) (s.phys hy.le)
    (inv_pos.mpr hm)).trans ?_
  unfold lensData
  refine Data.scale_congr ?_ _
  exact (data_reparam h.span.toSection (φ := lens r) (interior_subset hd)
    (h.span.pos hd) hr.smooth (hr.det_ne y)).trans
    (Data.pullback_congr (wall_data_eq.mp he hd))

/-! ## Perturbing the pane -/

structure Like (W W' : Wall (flat 4)) (D : Set (V 4)) : Prop where
  pane : W'.Pane ∞ D
  mark : W'.mark = W.mark
  omega : W'.Ω = W.Ω

/-- Smooth perturbation, same marking and defining function. Need ambient
regularity on a fixed neighborhood at finite order, convergence of derivatives
through the compact. -/
structure Tremor (n : ℕ) (W : Wall (flat 4)) (W' : Hy (Wall (flat 4)))
    (D K : Set (V 4)) : Prop where
  pane : W.Pane ∞ D
  sub : K ⊆ D
  like : Ev (Like W W' D)
  halo : ∃ O, K ⊆ O ∧ W.h.Regular n O ∧ Ev (W'.h.Regular n O)
  metric : ∀ p ∈ K, TendsCAt n uf (fun i => (@W' i).h.mat) W.h.mat p

variable {W' : Hy (Wall (flat 4))} {n : ℕ} {D K : Set (V 4)}

lemma Like.rim {A : Wall (flat 4)} (h : Like W A D) (v : V 3 → V 4) : A.rim v = W.rim v := by
  unfold Wall.rim
  rw [h.mark]

lemma Like.dom {A : Wall (flat 4)} (h : Like W A D) (L : Set (V 4)) : A.dom L = W.dom L := by
  unfold Wall.dom Wall.face
  rw [h.mark, h.omega]

namespace Tremor

variable (h : Tremor n W W' D K)
include h

lemma omega {p} (hp : p ∈ D) : TendsCAt ∞ uf (fun i => (@W' i).Ω) W.Ω p := by
  have cd := (cdAt_iff_contDiffAt (flat 4) line).mp (h.pane.cdNear.cdAt hp)
  refine cd.tendsCAt.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually h.like] with z hz using congrFun hz.omega.symm _

lemma phys {p} (hp : p ∈ K) (hi : p ∈ interior D) :
    TendsCAt n uf (fun i => (@W' i).g.mat) W.g.mat p := by
  have le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have ht := (((h.omega (h.sub hp)).of_le le).pow 2).inv (pow_pos (h.pane.pos hi) _).ne'
  have hn := isOpen_interior.eventually_mem hi
  refine (ht.smul (h.metric p hp)).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually h.like, tendsto_snd.eventually hn]
      with z hl hz using congrArg Cone.g (Wall.g_cone (hl.pane.pos hz)).symm
  · exact hn.mono fun _ hz => congrArg Cone.g (Wall.g_cone (h.pane.pos hz)).symm

lemma cone_phys {p} (hp : p ∈ K) (hi : p ∈ interior D) :
    Tendsto (fun z : UIdx × V 4 => (@W' z.1).g.cone z.2) (uf ×ˢ 𝓝 p) (𝓝 (W.g.cone p)) := by
  have ht : W.g.time p (tx 1 0) := W.g_time.symm ▸ h.pane.time p (h.sub hp)
  have hn := isOpen_interior.eventually_mem hi
  refine ((h.pane.phys.good _ hi).tendsto_iff ht).mpr ⟨(h.phys hp hi).tendsto, ?_, ?_⟩
  · filter_upwards [tendsto_fst.eventually h.like, tendsto_snd.eventually hn]
      with z hl hz using hl.pane.phys.good _ hz
  · filter_upwards [tendsto_fst.eventually h.like, tendsto_snd.eventually hn] with z hl hz
    change (@W' z.1).g.time z.2 _
    rw [Wall.g_time]
    exact hl.pane.time _ (interior_subset hz)

lemma lensData_tends [SurfaceAPI] (hv : W.Span v) (hm : MapsTo v disk K)
    (hle : k + 1 ≤ n) (hr : CanStretch (1/5) r 1) {x} (hx : rad x < r) (m : ℝ) :
    TendsCAt k uf (fun i => lensData (@W' i) v r m) (lensData W v r m) x := by
  have hd := lens_inside hr hx
  have hd' := interior_subset hd
  have hp := hm hd'
  have hi := hv.maps_interior h.pane.toDirichlet (hm.mono_right h.sub) hd
  have e : (k : ℕ∞ω) + 1 + 1 ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (k : ℕ∞) + 1 + 1 ≤ ⊤ from le_top)
  have tend : TendsCAt k uf (fun i => (@W' i).g.data v) (W.g.data v) (lens r x) := by
    have cd := cdAt_flat_iff.mp (hv.cd.cdAt hd')
    have cont := h.pane.phys.continuousOn.continuousAt (isOpen_interior.mem_nhds hi)
    have met := (h.phys hp hi).of_le (show (k : ℕ∞ω) + 1 ≤ n by exact_mod_cast hle)
    exact met.induced (G := fun i => (@W' i).g) (F := fun _ => v)
      (cd.of_le e).tendsCAt cont (h.cone_phys hp hi) (h.pane.phys.good _ hi) (hv.phys hd')
  exact Data.tendsCAt_scale (tend.data_pullback (F := fun _ => lens r)
    (hr.smooth.contDiffAt.of_le (le_self_add.trans e)).tendsCAt) tendsto_const_nhds

lemma span [SurfaceAPI] (hv : W.Span v) (hm : MapsTo v disk K) : Ev (W'.Span v) := by
  have space : Ev (∀ x ∈ disk, (W'.h.first (flat 3) v x).PosDef) := by
    obtain ⟨_, sub, g, reg⟩ := h.halo
    have le : (n : ℕ∞ω) + 1 ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (n : ℕ∞) + 1 ≤ ⊤ from le_top)
    apply isCompact_disk.eventually_all
    intro x hx
    have cd := cdAt_flat_iff.mp (hv.cd.cdAt hx)
    have ht := (h.metric _ (hm hx)).first (G := fun i => (@W' i).h)
      (F := fun _ => v) (cd.of_le le).tendsCAt
    apply ht.tendsto.eventually_posDef (hv.spacelike x hx)
    filter_upwards [tendsto_fst.eventually reg,
      tendsto_snd.eventually (cd.continuousAt.eventually (g.isOpen.eventually_mem (sub (hm hx))))]
      with z hz hx
    exact (hz.good _ hx).isSymm.pull _
  filter_upwards [space, h.like] with i hi hw
  have around := hw.pane.toLocal.around.mono ((hm.image_subset).trans h.sub)
  exact ⟨⟨isCompact_disk, around, hv.cd, hi, hv.injOn⟩,
    fun θ => by rw [hw.omega]; exact hv.toFace θ⟩

/-- Perturbative center hit. This implication works for any hosting spacetime
into which we can transfer the span; we just ask for matching data and rim. -/
lemma center [SurfaceAPI] [Piece.BasicAPI] [Wall.FullAPI]
    {E : Experiment} {ts : List E.Test} {R : Scale} {O o : Offset} {c : ℝ}
    (scene : LowerScene E ts R O o k c X μ r)
    (hv : W.Span v) (hm : MapsTo v disk K) (data : W.data v = X.W.data μ)
    (hle : k + 1 ≤ n) :
    Ev (∀ (Y : Universe) (ν : V 3 → Y.M), Y.W.Whole Y.U ν →
        Y.W.data ν = W'.data v → Y.W.rim ν = X.W.rim μ →
        (relabel Y ν r).Hit R E.data k) := by
  have pt := scene.mg.full.whole scene.span
    (scene.maps.mono_right Lor.chronFuture_subset)
  have close := jet_close (fun _ hx => h.lensData_tends hv hm hle (can scene.large)
    (calc
      _ ≤ (k : ℝ) := hx
      _ < r := by linarith only [scene.large]) R.m) (isCompact_rad_le (k : ℝ))
      le_rfl (sub_pos.mpr (tol_strictAnti (Nat.lt_succ_self k)))
  filter_upwards [close] with i hi Y ν wh dat rim
  refine ⟨center_valid wh scene.large (by rw [rim]; exact scene.timing), fun x hx => ?_⟩
  have j := (hi x hx).congr (center_data wh scene.large scene.pos dat hx)
    (center_data pt scene.large scene.pos data.symm hx)
  have c := j.trans (scene.close x hx)
  rwa [sub_add_cancel] at c

end Tremor

/-! ## Reading the waveform -/

lemma Like.param {A : Wall (flat 4)} (h : Like W A D) (L : Set (V 4)) :
    A.param L = W.param L := by
  unfold Wall.param Wall.face
  rw [h.mark, h.omega]

lemma Tremor.stress (h : Tremor n W W' D K)
    (hle : k + 3 ≤ n) {q} (hq : q ∈ W.dom K) :
    StressLimit k uf (fun i => (@W' i).stress D) (W.stress D) q := by
  have hq' := Wall.dom_mono h.sub hq
  have hp : W.param D q ∈ K := by
    obtain ⟨_, hx, rfl⟩ := hq
    rw [h.pane.param_mark (Wall.face_mono h.sub hx)]
    exact hx.1
  have ht : cyl.TendsTensorAt k uf (fun i => (@W' i).stress D) (W.stress D) q := by
    have le : (k : ℕ∞ω) + 1 ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (k : ℕ∞) + 1 ≤ ⊤ from le_top)
    refine Wall.tends_stress h.pane.toGood hq'
      ((h.metric _ hp).of_le (by exact_mod_cast hle)) ((h.omega (h.sub hp)).of_le le) ?_ ?_
    · have cd := (h.pane.isParam.cd q hq').cdAt (h.pane.dom_open.mem_nhds hq')
      refine (cd.of_le le).tendsMCAt.congr ?_ .rfl
      filter_upwards [tendsto_fst.eventually h.like] with z hl
      rw [hl.param]
    · filter_upwards [tendsto_fst.eventually h.like,
        tendsto_snd.eventually (h.pane.dom_open.eventually_mem hq')] with z hl hz
      rwa [hl.dom]
  exact ht q (cyl.mem q)

lemma Tremor.passes [CopyStressAPI] (h : Tremor n W W' D K)
    {E : Experiment} {ts : List E.Test} {R : Scale} {O o : Offset} {c : ℝ}
    (scene : LowerScene E ts R O o k c X μ r)
    {f} (copy : W.Copy X.W ∞ K f) (maps : MapsTo f K X.U)
    (cover : ∀ a ∈ ts, ∀ q ∈ a.K, stamp R.m a.w.pol (o a.w.pol) q ∈ W.dom K)
    (hle : k + 3 ≤ n) :
    Ev (∀ (Y : Universe) (g : V 4 → Y.M), Y.MG →
        W'.Copy Y.W ∞ K g → MapsTo g K Y.U →
        ∀ a ∈ ts, a.Pass (wallTimes Y) Y.stress R.m o k) := by
  have pass (a : E.Test) (ha : a ∈ ts) :
      Ev (a.Pass (W.dom K) (W'.stress D) R.m o k) := by
    have base : a.Pass (W.dom K) (W.stress D) R.m o (k+1) := fun q hq =>
      (scene.passes a ha q hq).congr (scene.fits.smooth _).continuous (cover a ha q hq)
        (CopyStressAPI.stress_germ copy h.pane.toGood scene.mg.toGood h.sub maps
          (by decide) (cover a ha q hq))
    exact stability_pass base ((scene.fits.smooth _).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun q hq => h.stress hle (cover a ha q hq)) (Eventually.of_forall fun _ => cover a ha)
  classical
  have all : Ev (∀ a : {a // a ∈ ts}, a.1.Pass (W.dom K) (W'.stress D) R.m o k) :=
    eventually_all.mpr fun a => pass a.1 a.2
  filter_upwards [all, h.like] with i hi hl Y g mg cp mp a ha q hq
  have hp := hi ⟨a, ha⟩ q hq
  rw [← hl.dom K] at hp
  have hx := cp.dom_image.symm ▸ hp.1
  exact hp.congr (scene.fits.smooth _).continuous
    ⟨Wall.dom_mono mp.image_subset hx, (scene.passes a ha q hq).1.2⟩
    (CopyStressAPI.stress_germ cp hl.pane.toGood mg.toGood h.sub mp (by decide) hp.1).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Stability
