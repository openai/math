module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingRoom

/-!
# Station clearance

This file addresses ensuring that the frame used for playing chamber data
is anchored to the same source ray as used in the site's geometry. Under a
perturbation that separately supplies a postured site and chamber realization,
we can *identify* the two by checking a localization (open) condition and the
frame alignment (part of successful playing).
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Filter Set SmoothBranching.Bichar Cal SmoothBranching.Geometry
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Identifying a played frame -/

@[expose] public def TipRegion : Set (V 3) :=
  {x | rad x ∈ Ioo 0.095 0.112 ∧ 0 < x 0}

public lemma aligned_transfer [Frame.InstantAPI]
    {g g' : Met} {P : ℝ} {r : Frame.Rates} {a : ℕ} {s : ℝ → Frame.Slot a}
    (h : Frame.Aligned P g r s)
    (hp : Function.Periodic g' (tx P 0))
    (he : ∀ t, g' =ᶠ[𝓝 ((s t).pt t)] g) :
    Frame.Aligned P g' r s := by
  have good (t : ℝ) : Frame.Good g' t (s t) :=
    ⟨(h.good t).ok, (h.good t).reg.congr (he t), (h.good t).cd.congr_of_eventuallyEq (he t)⟩
  refine ⟨h.pos, hp, h.valid, h.periodic, good, fun t => ?_⟩
  rw [Frame.field_conformal ((by decide : 2 ≤ 100).trans h.valid.large) (h.good t) (good t)]
  · exact h.hasDerivAt t
  · exact (he t).mono fun z hz => ⟨1, zero_lt_one, hz.trans (one_smul ℝ _).symm⟩

variable {φ : Farm} {r : ℝ} {f : Shell}

/-- At any tip point the two metrics agree in a neighborhood. -/
public lemma tip_metric {c : ℝ} {u v}
    (hm : Ha.Mantle c f.g u v) (t : ℝ) {x : V 3} (hx : x ∈ TipRegion) :
    f.i =ᶠ[𝓝 (tx t x)] fun z => EAlg.Reduced.decode (u.uncurry z) := by
  have h0 : rad (sp (tx t x)) < 0.133 := by
    rw [sp_tx]
    exact hx.1.2.trans (by norm_num)
  have hc : Continuous fun z : V 4 => rad (sp z) :=
    continuous_rad.comp continuous_sp
  exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun z hz =>
    hm.i z (le_of_lt hz)

variable [SiteCore] [HeaderFace]

/-- The source is in the northern band. -/
public lemma src_tip (hf : Header φ r f) (t : ℝ) : (f.red t).1 ∈ TipRegion := by
  constructor
  · rw [Shell.red, hf.pole.valid.rad_phase]
    exact Ioo_subset_Ioo (by norm_num) (by norm_num) (hf.front.band t _)
  · have h : 0 < f.src t 0 := by
      have h0 :=
        lt_of_le_of_lt ((norm_le_pi_norm (f.src t - Sheet.N) 0).trans (norm_le_rad _))
          (hf.pole.near_src t)
      rw [Real.norm_eq_abs, Pi.sub_apply, Sheet.N, Pi.single_eq_same, abs_lt] at h0
      linarith only [h0.1]
    rw [Shell.red, Sheet.phase_fst, angle_eq (hf.ns.sourcePole.orbit.rad t)]
    exact mul_pos (hf.pole.valid.pos ..) h

/-- Uniqueness by trapping in the northern band. -/
lemma identify [Sheet.PoleAPI] (hf : Header φ r f) {e : Phase} (he : normed e = e)
    (hl : ∀ t, Lives f.i 0 e t)
    (ht : ∀ t, (pRay f.i 0 e t).1 ∈ TipRegion) :
    e = f.red 0 := by
  let q (t : ℝ) := angle (pRay f.i 0 e t).1
  -- Use nontrapping to see we start on a sheet generator
  have hd : f.sheet.defect 0 (normed e) = 0 := by
    apply hf.only
    refine fun t => ⟨hl t, fun s _ => ⟨?_, ?_⟩⟩
    · change rad (sp (tx s (pRay f.i 0 e s).1)) ∈ Icc _ _
      rw [sp_tx]
      exact ⟨rad_nonneg _, (ht s).1.2.le.trans (by norm_num [Sector.R])⟩
    · apply hf.notMem_dirty
      rw [sp_tx]
      exact hf.farm.rho_lt.le.trans ((by norm_num : (0.001 : ℝ) ≤ 0.095).trans (ht s).1.1.le)
  have hstart : e = f.sheet.phase 0 (angle e.1) :=
    (hf.pole.valid.defect_eq_zero _ _).mp (by rwa [he] at hd)
  have hphase (s : ℝ) : pRay f.i 0 e s = f.sheet.phase s (q s) := by
    unfold q
    rw [hstart, hf.pole.valid.invariant, hf.pole.valid.angle_phase]
    rw [Sheet.step, angle_eq (rad_angle _)]
  -- This gives a northern orbit
  have ho : f.sheet.Orbit f.i q := by
    refine ⟨fun s => rad_angle _, fun s t => ?_⟩
    rw [Sheet.step, ← hphase s, (hl s).p_comp (hl t)]
  have hn (t : ℝ) : 0 ≤ q t 0 := by
    have h := (ht t).2
    rw [hphase t, Sheet.phase_fst, angle_eq (ho.rad t)] at h
    exact (pos_of_mul_pos_right h (hf.pole.valid.pos ..).le).le
  have h := hphase 0
  rwa [pRay_self, he, hf.pole.laws.eq_src ho hn] at h

public lemma center [Frame.ReadingAPI] (hf : Header φ r f) {a : ℕ} {P : ℝ}
    {F : ℝ → Frame.Slot a} {k : Frame.Rates} (ha : Frame.Aligned P f.i k F)
    (he : Frame.seam F = f.red 0) (t : ℝ) :
    (F t).X 0 = (f.red t).1 := by
  have h := ha.facts.pRay_eq t
  rw [he, hf.pRay_red] at h
  exact congrArg Prod.fst h

public theorem makeTipAPI [SiteData] [Sheet.PoleAPI] [Frame.InstantAPI] [Frame.ReadingAPI] :
    TipAPI where
  tip {e laser s} hs t := by
    have h := hs.posture.header
    rw [center h hs.aligned hs.seam]
    exact src_tip h t
  make {e laser s} hl hc hp ho hd hm ha ht := by
    have h := ho.header
    have ha' : Frame.Aligned s.P s.site.i s.rates (fun t => (s.slots t).1) :=
      aligned_transfer ha (by rw [hp]; exact h.echo.back _) fun t =>
        tip_metric (f := s.site.shell) hm t (ht t)
    have he : Frame.seam (fun t => (s.slots t).1) = s.site.shell.red 0 := by
      apply identify h (by exact normed_normed _) ha'.facts.red.facts.lives
      intro t
      rw [← ha'.facts.pRay_eq t]
      exact ht t
    refine ⟨hl, hc, hp, ho, hd, hm, he, h.frame_red.facts.unique ?_, ha'⟩
    have hr := ha'.facts.red
    rwa [he, hp] at hr

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.DressingRoom.makeTipAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingRoom
