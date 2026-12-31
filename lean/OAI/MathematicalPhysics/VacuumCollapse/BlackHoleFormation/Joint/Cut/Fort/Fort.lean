module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.FortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.AttachChosen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointPreserveWork
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Hessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort.Strip

/-!
# Fortifying the far tile and polishing scri

`Fort.API` gives the interface for using the inherited far strips as
boxes. We build an auxiliary extension of the conformal metric off
its closed tile (Y,spatial coordinates; edges at Y=0 and Y=G).
Its face labels are the inherited angular flow, using log optical time t.

* `Fort.Extension`: mixed regularity via interpolation of tangential
  derivatives; reflection; smooth projection restoring double-null
  gauge. Reflection reproduces polynomials through order two — at
  scri we don't *have* two derivatives but the same recipe works for
  the lower regularity needed there. For projection, reflection keeps
  ∂Y null and its metric dual proportional to dt; adding an explicit
  multiple of dt² restores the other eikonal.
* `Fort.Strip`: apply to inherited far estimates, using strong
  mode. In particular this gives C¹ with ½-Hölder derivative; and
  tangential partials C¹ right through scri, convenient for geodesics.
  For this last step we use that the metric on tangential slices has
  many more controlled derivatives (eight suffice). We also check
  convergence through the joins, only C⁰ near scri but through order
  two even at the gate.
* Here: packaging as boxes (`refBox`, `runBox`) and transplanting
  to an improved extension for the workspace (`refinedWorlds`).
  This last allows the use downstream of conformal-collar results
  which require two-sided regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

section
open SmoothBranching.Far Set Filter
open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.Middle

private theorem rich {k G h g T T' ε C D}
    (H : FarOutput k true h g g G T ε C)
    (hk : 9 ≤ k) (ht : T' ≤ T) (hC : C ≤ D) : Rich G T' g D where
  sky := H.sky.mono (by omega) H.sky.G_pos le_rfl ht hC
  strong := H.strongEst rfl ht
  positive hx hp :=
    let hv := H.vac _ hx.1 ⟨hp, hx.2.1.2⟩ (hx.2.2.trans_le ht)
    ⟨hv.cd.of_le (by exact_mod_cast (show 2 ≤ k + 5 by omega)), hv.dn.self_of_nhds⟩

public theorem refBox [Target] [Deck] [DeckOK] [DeckFar] [Middle.Model.Chosen] :
    FortRef := by
  obtain ⟨T, hT, _, H⟩ := DeckFar.accepts.self
  obtain ⟨_, hy, hr⟩ := Middle.Model.Chosen.ref
  exact makeRef (rich H (by omega) hT le_rfl) hr (DeckOK.geom.pos.trans hy) le_rfl DeckOK.geom.gap

open scoped SmoothBranching.Assembly.Target

public theorem runBox [Run] [LaunchMode] [ModeStrong] [Deck] [DeckOK] [DeckFar]
    [Fars] [FarsOK] : FortRun := by
  have reaches := FarsOK.reaches
  rw [ModeStrong.eq] at reaches
  obtain ⟨C, _, ε, hε, h⟩ := reaches
  obtain ⟨T, hT, D, H⟩ := DeckFar.accepts.self
  have B := DeckOK.geom
  have low := B.low_mid.le.trans (B.mid_hi.le.trans hT)
  refine makeRun (ε := ε) (k := Run.r + 1000) (C := max C D) ?_ B.last_low
  exact
    { high := by omega
      base := rich H (by omega) low (le_max_right ..)
      ev := h.mono fun _ hh => rich hh.2 (by omega) le_rfl (le_max_left ..)
      cd := fun hx hp =>
        (H.vac _ hx.1 ⟨hp, hx.2.1.2⟩ (hx.2.2.trans_le low)).cd.of_le
          (Nat.cast_le.mpr (Nat.le_add_right ..))
      rate := hε
      output := h.mono fun _ hh => ⟨_, hh.2⟩ }

/-!
## Polishing the ambient metric for null infinity

Across the boundary, patch in the fortified far metric via the far
placement chart. This does not change even the conformal cones
on the region-with-boundary.
-/

open SmoothBranching.Cau.Plus

local notation "Met" => (V 4 → Mat 4 4)

private theorem cross {m : Met} {x}
    (dc : ∀ᶠ y in 𝓝 x, 0 < y 0 → ContDiffAt ℝ 2 m y)
    (ht : ∀ i : Fin 3, ContDiffAt ℝ 1 (pd i.succ m) x) :
    Collar.Cross m x := by
  have hc : ContinuousAt (fun y => ∑ i : Fin 3, ‖fderiv ℝ (pd i.succ m) y‖) x :=
    tendsto_finsetSum _ fun i _ => ((ht i).continuousAt_fderiv (by decide)).norm
  obtain ⟨C, hC⟩ := hc.tendsto.isBoundedUnder_le
  refine ⟨C, ?_⟩
  filter_upwards [dc, hC] with y dy hy hp
  have hd := dy hp
  have swap i : pd i (fderiv ℝ m) y = fderiv ℝ (pd i m) y := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [clm_apply_eq_sum _ w, fderiv_apply_eq_sum_pd (pd i m)]
    exact Finset.sum_congr rfl fun j _ => congrArg _ ((pd_comm hd j i).trans (pd_pd_eq hd i j)).symm
  refine ⟨hd, fun v w hv => (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩

  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, hv, zero_smul, zero_add, mul_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  rw [Finset.mul_sum]
  simp_rw [swap]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_smul_le ..).trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm v _) (norm_nonneg _)))

variable {N : Mfd 4}

/- Change both metrics of a collar outside D, with a common cone. -/

open Classical in
private def adjust (a : Collar N) (fill : N → Cone 4) : Collar N :=
  { a with
    g := ⟨fun x => if x ∈ a.D then a.g.cone x else fill x⟩
    h := ⟨fun x => if x ∈ a.D then a.h.cone x else fill x⟩ }

section
variable {a : Collar N} (ga : a.Good) (fill : N → Cone 4)

private theorem gadj : EqOn (adjust a fill).g.cone a.g.cone a.D :=
  fun _ h => ite_eq_left h
private theorem hadj : EqOn (adjust a fill).h.cone a.h.cone a.D :=
  fun _ h => ite_eq_left h

include ga

private theorem good_adjust
    (chart : ∀ x ∈ a.D \ a.P, ∃ e, (adjust a fill).Chart x e) :
    (adjust a fill).Good where
  atlas := ga.atlas
  regular := ga.regular.congr ((gadj fill).mono ga.subset)
  regular_h := ga.regular_h.congr ((hadj fill).mono ga.subset)
  continuous := ga.continuous.congr (hadj fill)
  subset := ga.subset
  cd := ga.cd
  pos := ga.pos
  conformal x hx := by
    have hx' := ga.subset hx
    rw [Lor.mat, Lor.mat, hadj fill hx', gadj fill hx']
    exact ga.conformal x hx
  same := by
    constructor <;> funext x v <;> by_cases hx : x ∈ a.D <;> simp [adjust, Lor.time, Lor.causal, hx]
    · exact Iff.of_eq <| congrFun (congrFun ga.same.time x) v
    · exact Iff.of_eq <| congrFun (congrFun ga.same.causal x) v
  future x hx := by
    change x ∈ a.D \ a.P at hx
    have e : (adjust a fill).normal x = a.normal x := by
      rw [Collar.normal, Lor.mat, hadj fill hx.1]
      rfl
    rw [e]
    simpa only [Light, Lor.IsCausal, Lor.causal, Lor.normSq, Lor.mat,
      hadj fill hx.1] using ga.future x hx
  chart := chart
end

private structure Local (a : Collar N) (x : N) (e : OpenPartialHomeomorph N (V 4)) : Prop where
  chart : a.Chart x e
  cross : Collar.Cross (a.h.inChart e).mat (e x)
  half : ThreeHalf a.h x
  reg : ∃ V, x ∈ V ∧ a.h.Regular 1 V

private theorem polished {a : Collar N} (ga : a.Good)
    {e : OpenPartialHomeomorph N (V 4)} (he : IsChart N 3 e) (fill)
    (h : ∀ x ∈ a.D \ a.P, Local (adjust a fill) x e) :
    Polished (adjust a fill) := by
  have good := good_adjust ga fill fun x hx => ⟨e, (h x hx).chart⟩
  refine
    { toGood := good
      mixed := fun x hx => ⟨e, (h x hx).chart, (h x hx).cross⟩
      chart3 := fun x hx => ⟨e, (h x hx).chart, he⟩
      holder := fun x hx => (h x hx).half
      reg := ?_ }
  let U := {x | ∃ V, x ∈ V ∧ (adjust a fill).h.Regular 1 V}
  refine ⟨U, ?_, Lor.regular_of_locally (ga.atlas.of_le (by decide)) ?_ fun _ => id⟩
  · intro x hx
    by_cases hp : x ∈ a.P
    · exact ⟨_, hp, good.regular_h.of_le (by decide)⟩
    · exact (h x ⟨hx, hp⟩).reg
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨V, hx, hV⟩
    exact mem_of_superset (hV.isOpen.mem_nhds hx) fun _ hy => ⟨_, hy, hV⟩

private theorem of_chart {a : Collar N} {e : OpenPartialHomeomorph N (V 4)}
    (ha : SmoothBranching.Reg N 2) (he : IsChart N 3 e)
    {x} (hx : x ∈ e.source)
    (side : ∀ᶠ z in 𝓝 x, (z ∈ a.D ↔ 0 ≤ e z 0) ∧ (z ∈ a.P ↔ 0 < e z 0))
    (ratio : ∃ f, 0 < f x ∧ CdAt N line 1 f x ∧ ∀ᶠ z in 𝓝 x, a.Ω z = e z 0 * f z)
    {G h} (eq : (a.h.inChart e).cone =ᶠ[𝓝 (e x)] (fort G h).cone)
    (reg : ∀ᶠ z in 𝓝 (e x), Reg G h z) :
    Local a x e := by
  let m : Met := (a.h.inChart e).mat
  have r := reg.self_of_nhds
  have eqm : m =ᶠ[𝓝 (e x)] (fort G h).mat := eq.mono fun _ => congrArg Cone.g
  have strong := r.strong.congr eqm
  have he2 : IsChart N 2 e := he.of_le (by decide)
  refine
    { chart := ⟨hx, he2, side, ratio, strong.cd.contDiffWithinAt, ?_⟩
      half := ⟨e, he, hx, strong.half⟩
      cross := cross ?_ ?_
      reg := ?_ }

  · have hc : ContinuousAt (fun z => √(z 0) * ‖fderiv ℝ m z‖) (e x) :=
      (continuous_apply _).continuousAt.sqrt.mul (strong.cd.continuousAt_fderiv (by decide)).norm
    obtain ⟨C, hC⟩ := hc.tendsto.isBoundedUnder_le
    refine ⟨C, (eventually_map.mp hC).mono fun z hz _ v => ?_⟩
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v)
      (Real.sqrt_nonneg _)).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  · filter_upwards [reg, eqm.eventually_nhds] with z hz eqm hp
    exact (hz.cd hp).congr_of_eventuallyEq eqm
  · exact fun i => (r.tang i).congr_of_eventuallyEq (eqm.pd _)
  · obtain ⟨W, hw, ho, hz⟩ := mem_nhds_iff.mp ((e.open_target.eventually_mem (e.map_source hx)).and
      (reg.and eq))
    have hr : (fort G h).Regular 1 W :=
      Lor.regular_flat.mpr
        ⟨dn_good ho (fun _ => rfl) (fun _ hy => (hw hy).2.1.dn)
          (fun _ hy => (hw hy).2.1.strong.cd.continuousAt),
          ho, fun _ hy => (hw hy).2.1.strong.cd.contDiffWithinAt⟩
    have i := a.h.isoEmb_chart_symm (k := 1) he2
    exact ⟨e.symm '' W, ⟨_, hz, e.left_inv hx⟩, (i.toLocalIso.restrict ho (fun _ hy => (hw hy).1)).regular_image
      (hr.congr (fun _ hy => (hw hy).2.2)) ha⟩

private def fill (G : ℝ) (h : Met) (j : OpenPartialHomeomorph (V 4) N) (z : N) : Cone 4 :=
  ((fort G h).cone (j.symm z)).pull (jac (flat 4) N j (j.symm z))⁻¹

private theorem polish {a : Collar N} (ga : a.Good)
    {G T h C j l} (P : FramePatch h T l j a.g a.h a.Ω a.P a.D)
    (he : IsChart N 3 j.symm) (H : Rich G T h C) :
    Polished (adjust a (fill G h j)) := by
  refine polished ga he _ ?_
  intro x hx
  obtain ⟨q, hq, rfl⟩ := P.image.symm.subset hx
  have hj := P.source hq
  have hs := j.map_source hj
  have iso := P.iso q hq
  let w (z : V 4) := Real.exp (t z) / l
  have pos z : 0 < w z := div_pos (Real.exp_pos _) P.c_pos
  have nh := j.map_nhds_eq hj
  have ratio : ∀ᶠ z in 𝓝 (j q), a.Ω z = j.symm z 0 * w (j.symm z) := by
    rw [← nh, eventually_map]
    filter_upwards [j.open_source.eventually_mem hj, iso] with z hz hi
    rw [j.left_inv hz, hi.2.2.2, y, mul_comm (Real.exp _), mul_div_assoc]
  have side : ∀ᶠ z in 𝓝 (j q),
      (z ∈ a.D ↔ 0 ≤ j.symm z 0) ∧ (z ∈ a.P ↔ 0 < j.symm z 0) := by
    filter_upwards [ratio, P.local_mem _ hx.1] with z e hs
    rwa [e, mul_nonneg_iff_of_pos_right (pos _), mul_pos_iff_of_pos_right (pos _)] at hs

  have hG := H.sky.G_pos
  refine of_chart (G := G) (h := h) (ga.atlas.of_le (by decide)) he hs side
    ⟨w ∘ j.symm, pos _, ?_, ratio⟩ ?_ ?_
  · have cd : CdAt (flat 4) line 1 w (j.symm (j q)) := by
      rw [j.left_inv hj]
      exact (cdAt_iff_contDiffAt (flat 4) line).mpr ((contDiffAt_t hq.1).exp.div_const _)
    exact CdAt.comp _ cd ((he.cdAt hs).of_le (by decide))
  · rw [j.left_inv hj]
    rw [← nh, eventually_map] at side
    filter_upwards [j.open_source.eventually_mem hj, iso, side,
      (isOpen_through G T).eventually_mem (face_subset_through hG hq)] with z hz hi side hmem
    change ((adjust a _).h.cone (j z)).pull (jac (flat 4) N j z) = _
    by_cases hm : j z ∈ a.D
    · have hp := side.1.mp hm
      rw [j.left_inv hz] at hp
      rw [hadj _ hm, hi.2.2.1]
      exact (H.agree ⟨hmem.1, ⟨hp, hmem.2.1.le⟩, hmem.2.2⟩).symm
    · simp only [adjust, ite_eq_right hm, fill, j.left_inv hz, Cone.pull_inv_pull _ hi.2.1]
  · rw [j.left_inv hj]
    exact H.regular (tile_face hG hq)

open SmoothBranching.Glue
variable [CurvatureAPI]

private theorem refined {L : Layout} {k gi ge s c d C} (h : L.Ok k gi ge s c d)
    (H : Rich c.G c.last c.h C) : Refined (L.world c s) (L.sky c) := by
  have ga := (face_of_layout h).1.toGood
  have hp := h.completed.patch
  have chart : IsChart L.Y.N 3 L.roof.far.symm :=
    have hk : (3 : ℕ∞ω) ≤ k + 1 :=
      le_trans (by decide : (3 : ℕ∞ω) ≤ 40) ((by exact_mod_cast h.high : (40 : ℕ∞ω) ≤ k).trans le_self_add)
    ⟨hp.toCopy.symm.iso.cd.of_le hk, hp.iso.cd.of_le hk⟩
  have p := polish ga (h.completed.framePatch H.sky.G_pos) chart H
  exact ⟨_, _, (gadj _).mono ga.subset, hadj _, p⟩

public theorem refinedWorlds [Run] [LaunchMode] [ModeStrong] [Deck] [Mids] [Labels]
    [Fars] [FarsOK] [Trims] [TrimsOK] [Layouts] [Chambers] [Rear] [LayoutsOK] :
    @WinRefined makeWorlds makeSkies := by
  have reaches := FarsOK.reaches
  rw [ModeStrong.eq] at reaches
  obtain ⟨_, _, _, _, ev⟩ := reaches
  let := makeWorlds
  let := makeSkies
  constructor
  filter_upwards [ev, LayoutsOK.ok, TrimsOK.cuts] with n hv h cut
  exact refined h (rich hv.2 (by omega) cut.low.le le_rfl)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Cut.Fort.refBox
  BlackHoleFormation.Joint.Cut.Fort.runBox BlackHoleFormation.Joint.Cut.Fort.refinedWorlds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort
