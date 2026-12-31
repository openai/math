module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Locking the center while stabilizing the other chamber

The east device controls the matrix at identity through stabilization,
and eventually allows us to perturb it. Fixed flat coordinates; no knobs
or records.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Bichar SmoothBranching.Stab Stabilization.Branching.Stab

/-! Keeping equipment inside the protected sheet. -/

section

open Stabilization.Branching.Cal

def Inside (s : Shell) (u : Setup) : Prop :=
  ∀ z ∈ u.locus, s.rev.sheet.gap (Cyl.revT z) < 0

variable [SiteCore] {φ : Farm} {r : ℝ} {s : Shell} {u : Ha.Setup} {k : ℕ∞}
variable {ι : Type} {L : Filter ι} {t : ι → Shell}

/-! Proof: use compactness on a fundamental strip. The gap formula is
continuous away from the axis. Near the axis it needn't be continuous,
but it's uniformly negative by the band in the header hypotheses. -/

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet SmoothBranching.Cyl Stabilization.Branching.Cyl Set
open scoped Topology
variable [HeaderFace] [HeaderWorld] [HeaderStrong]

omit [HeaderWorld] in
private theorem local_inside (hs : Header φ r s) (ht : StrongShell φ L t s)
    {f : V 4 → V 4} (hf : Continuous f) (z : V 4) (hz : s.sheet.gap (f z) < 0) :
    ∀ᶠ p in L ×ˢ 𝓝 z, (t p.1).sheet.gap (f p.2) < 0 := by
  let x := f z
  have ta := (hf.tendsto z).comp (tendsto_snd (f := L))
  have tb := (continuous_sp.tendsto x).comp ta
  have tc := (continuous_rad.tendsto _).comp tb
  by_cases h : sp x = 0
  · filter_upwards [tc.eventually (gt_mem_nhds (by rw [h, rad_zero]; norm_num : rad (sp x) < 0.0995)),
      tendsto_fst.eventually (hs.strong' ht)] with p h' hh
    exact sub_neg.mpr (h'.trans (hh.front.band _ _).1)
  have td := (tendsto_pi_nhds.mp ta 0).prodMk_nhds
    ((contDiffAt_angle (k := 0) h).continuousAt.tendsto.comp tb)
  have te := ((hs.faceConvergence' ht).sheet
    (x 0, angle (sp x)) (rad_angle _)).tendsto.comp (tendsto_fst.prodMk td)
  exact (tc.sub te.fst_nhds).eventually (gt_mem_nhds hz)

section

omit [HeaderWorld]

omit [HeaderStrong] in
theorem gap_shift (hs : Header φ r s) (n : ℤ) (z : V 4) :
    s.sheet.gap (z + tx (n * s.P) 0) = s.sheet.gap z := by
  have e : s.sheet.shift (n * s.P) = s.sheet := by
    simpa only [zsmul_eq_mul] using shift_zsmul hs.setting.periodic.sheet n
  exact (congrFun ((congrArg Sheet.gap e).symm.trans (shift_gap ..)) z).symm

private theorem clearance {f : V 4 → V 4} (hf : Continuous f)
    (sp_f : ∀ z, sp (f z) = sp z)
    (shift_f : ∀ z (n : ℤ), ∃ m : ℤ, f (z + tx (n * s.P) 0) = f z + tx (m * s.P) 0)
    (hs : Header φ r s) (ht : StrongShell φ L t s)
    (per : u.Periodic s.P) (timed : ∃ δ > 0, u.Timed δ)
    (h : ∀ z ∈ u.locus, s.sheet.gap (f z) < 0) :
    ∃ ε > 0, ∀ᶠ i in L, ∀ z ∈ Metric.thickening ε u.locus,
      (t i).sheet.gap (f z) < 0 := by
  let K := u.locus ∩ {z | z 0 ∈ Icc 0 s.P}
  have hc : IsCompact K := by
    refine (((isCompact_Icc (a := 0) (b := s.P)).prod
      (isCompact_rad_le 0.104)).image (txCLE 3).continuous).of_isClosed_subset ?_ ?_
    · obtain ⟨_, _, hp⟩ := timed
      exact hp.isClosed_locus.inter (isClosed_Icc.preimage (continuous_apply _))
    · refine fun z hz => ⟨(z 0, sp z), ⟨hz.2, ?_⟩, (txCLE 3).apply_symm_apply z⟩
      rw [← sp_f]
      exact ((sub_neg.mp (h z hz.1)).trans (hs.front.band _ _).2).le
  have d : ∀ᶠ p in L ×ˢ 𝓝ˢ K, (t p.1).sheet.gap (f p.2) < 0 :=
    hc.mem_prod_nhdsSet_of_forall fun z hz => local_inside hs ht hf z (h z hz.1)
  obtain ⟨a,ha,b,hb,hab⟩ := mem_prod_iff.mp d
  obtain ⟨ε,hε,hb⟩ := (Metric.hasBasis_nhdsSet_thickening hc).mem_iff.mp hb
  refine ⟨ε,hε,?_⟩
  filter_upwards [ha,hs.strong' ht,ht.same_P] with i hi hh he z hz
  obtain ⟨w,hw,hd⟩ := Metric.mem_thickening_iff.mp hz
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ico hs.P_pos (w 0) 0).exists
  obtain ⟨m, hm⟩ := shift_f z n
  rw [← gap_shift hh m, he, ← hm]
  refine hab (a := (_, _)) ⟨hi,hb (Metric.mem_thickening_iff.mpr ⟨_,
    ⟨(per.locus n).mpr hw, ?_⟩, (dist_add_right ..).trans_lt hd⟩)⟩
  rw [zero_add, zsmul_eq_mul] at hn
  exact Ico_subset_Icc_self hn

theorem clearance_i (hs : Header φ r s) (ht : StrongShell φ L t s)
    (right : u.RightI k s.P) (h : ∀ z ∈ u.locus, s.sheet.gap z < 0) :
    ∃ ε > 0, ∀ᶠ i in L, ∀ z ∈ Metric.thickening ε u.locus,
      (t i).sheet.gap z < 0 :=
  clearance continuous_id (fun _ => rfl) (fun _ n => ⟨n,rfl⟩) hs ht right.periodic right.timed h

end

theorem clearance_e (hs : Header φ r s) (ht : StrongShell φ L t s)
    (right : u.RightE k s.P) (h : Inside s u) :
    ∃ ε > 0, ∀ᶠ i in L, ∀ z ∈ Metric.thickening ε u.locus,
      (t i).rev.sheet.gap (revT z) < 0 := by
  refine clearance contDiff_revT.continuous sp_revT ?_
    hs.rev ht.rev right.periodic right.timed h
  intro z n
  exact ⟨-n, by rw [revT_add, revT_tx, Int.cast_neg, neg_mul]⟩

theorem Inside.thick
    (hs : Header φ r s) (hu : u.RightE k s.P) (h : Inside s u)
    (ht : StrongShell φ L t s) :
    ∃ ε > 0, ∀ᶠ i in L, ∀ v, u.Upper v ε → Inside (t i) v := by

  obtain ⟨ε,hε,he⟩ := clearance_e hs ht hu h
  exact ⟨ε,hε,he.mono fun _ hi _ hv z hz => hi z (hv.locus hz)⟩

namespace Inside

theorem persist (header : Header φ r s) (right : u.RightE k s.P) (h : Inside s u)
    (strong : StrongShell φ L t s) : ∀ᶠ i in L, Inside (t i) u := by
  obtain ⟨ε,hε,h'⟩ := h.thick header right strong
  exact h'.mono fun _ h => h _ (.refl hε)

theorem upper (header : Header φ r s) (right : u.RightE k s.P) (h : Inside s u) :
    ∃ ε > 0, ∀ v, u.Upper v ε → Inside s v := by
  simpa using h.thick header right (header.coated.strong_const (l := pure ()))

end Inside

end

local notation "End " d:arg => V d →L[ℝ] V d

opaque readout (d : ℕ) : Σ I : Finset ℕ, End d ≃L[ℝ] (↥I → ℝ) :=
  ⟨Finset.range (Module.finrank ℝ (End d)),
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_pi]; simp)⟩

def rows (d : ℕ) : Finset ℕ := (readout d).1

def flat (d : ℕ) : End d ≃L[ℝ] (rows d → ℝ) := (readout d).2

namespace Config

variable {d : ℕ} (c : Config d) (θ : Turf)

/-- A forward-site invariant. -/
structure Holds (k : ℕ) (s : Cal.Shell) : Prop where
  live : c.Live θ s.P s.e
  neutral : c.mat s.P s.e = 1
  armed : Armed k (c.square s.P s.e)
  inside : Inside s c.prototype

def device (P : ℝ) : EastDevice where
  rows := East.rows d
  keys := ∅
  Live g _ := c.Live θ P g
  val g _ i :=
    if hi : i ∈ East.rows d then flat d (c.mat P g - 1) ⟨i,hi⟩ else 0
  update _ _ := id

def policy (k : ℕ) : Policy where
  Supports s := c.Holds θ k s.shell
  Mount s a _ := a = c.device θ s.P
  Special _ _ _ := True

variable (P : ℝ) (g : Met) (z : Hb.Knob → ℝ)

theorem val (i : rows d) :
    (c.device θ P).val g z i = flat d (c.mat P g - 1) i :=
  dite_eq_left i.2

theorem prescribed (M : End d)
    (h : ∀ i : rows d, (c.device θ P).val g z i = flat d (M - 1) i) :
    c.mat P g = M := by
  apply (sub_left_inj (a := 1)).mp
  refine (flat d).injective (funext fun i => ?_)
  rw [← c.val θ P g z i]
  exact h i

theorem zero :
    (c.device θ P).Zero g z ↔ c.mat P g = 1 := by
  constructor
  · intro h
    exact c.prescribed θ P g z _ fun i =>
      (h _ i.2).trans (by rw [sub_self, map_zero]; rfl)
  · intro h i hi
    rw [show (c.device θ P).val g z i = flat d (c.mat P g - 1) ⟨i,hi⟩ from
      c.val θ P g z ⟨i,hi⟩, h, sub_self, map_zero]
    rfl

theorem dval {h : Met} {L : End d}
    (hd : HasDerivAt (fun t : ℝ => c.mat P (g + t • h)) L 0)
    (dz : Hb.Knob → ℝ) (i : rows d) :
    (c.device θ P).dval g z h dz i = flat d L i := by
  let A : (V d →L[ℝ] V d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (flat d).toContinuousLinearMap
  unfold EastDevice.dval
  simp_rw [c.val]
  exact (A.hasFDerivAt.comp_hasDerivAt 0 (hd.sub_const 1)).deriv

end Config

/-! The moving-plot calculus gives a functioning device. -/

namespace Config
open SmoothBranching.Extensions

variable {d : ℕ} (c : Config d) (θ : Turf) (P : ℝ)

theorem works [MarkerAPI] [Bank.LoadAPI] {n : ℕ} (hn : 600100 ≤ n) :
    (c.device θ P).Works n where
  locality {g g' z z'} hg _ := by
    refine ⟨⟨fun h => Live.congr h hg, fun h => Live.congr h hg.symm⟩, ?_, rfl⟩
    intro i hi
    let a : rows d := ⟨i,hi⟩
    change (c.device θ P).val g z a = (c.device θ P).val g' z' a
    rw [val, val, mat_congr c hg]
  plot {ι l X} _ _ _ {x g gi k ki m} hm h hg _ := by
    change c.Live θ P _ at h
    have ht z hz := (hg z hz).tends.of_le (show 600100 ≤ (n : ℕ∞ω) by exact_mod_cast hn)
    constructor
    · have hzi : TendsCOn 600100 (l ×ˢ 𝓝 x) (fun p => gi p.1 p.2) (g x) eastWindow :=
        fun z hz =>
          ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen <|
            (ht z hz).reindex tendsto_fst
      exact (h.persists hzi).1
    · intro i hi
      let a : rows d := ⟨i,hi⟩
      change TendsCAt m l
        (fun i y => (c.device θ P).val (gi i y) (ki i y) a)
        (fun y => (c.device θ P).val (g y) (k y) a) x
      simp_rw [val]
      let L := (ContinuousLinearMap.proj a).comp (flat d).toContinuousLinearMap
      have post : ContDiffAt ℝ 6 (fun M => L (M - 1)) (c.mat P (g x)) :=
        L.contDiff.comp_contDiffAt _ (contDiffAt_id.sub contDiffAt_const)
      exact ((h.plot ht).andThen post.tendsCAt).of_le (by exact_mod_cast hm)
end Config

/-!
## Preserving the expanding-center mark by policy

The fixed marker satisfies the license through stabilization; in particular
the high-frequency firewall protects its readings.
-/

open SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Cal

class LicenseAPI [SiteCore] : Prop where
  license {d : ℕ} {c : Config d} {e : Env} {k : ℕ}
      (he : e.policy = c.policy e.θ k) (hj : e.design.J = e.θ.J) :
    PolicyLicense e
  fireproof {d : ℕ} {c : Config d} {e : Env} {k : ℕ}
      (he : e.policy = c.policy e.θ k) :
    Fireproof e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
