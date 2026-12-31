module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonRegion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Finite-interval comparison

In particular, metric jet convergence implies weak comparison with identity
correction (`MetCmp.weak`). This file also includes extensions of the
comparison properties to non-normalized inputs.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Set

variable {k j : ℕ∞} {s : Side}

/-! ## Corrections and differentials -/

namespace Corr
open Extensions

lemma act_id (t : ℝ) (z : Phase 3) : act Corr.id (t, z) = dir z := /-impl-/
  Prod.ext rfl (ang_ang z.2)

lemma diff_id (t : ℝ) {z : Phase 3} (hn : z.2 ≠ 0) (δt : ℝ) (v : Phase 3) :
    fderiv ℝ (act Corr.id) (t, z) (δt, v) = fderiv ℝ dir z v := /-impl-/ by
  rw [show act Corr.id = dir ∘ Prod.snd from funext fun _ => act_id ..]
  exact ((diff_dir hn).hasFDerivAt.comp (t, z) hasFDerivAt_snd).fderiv_apply (δt, v)

lemma act_dir (c : Corr) (t : ℝ) (z : Phase 3) :
    act c (t, dir z) = act c (t, z) := /-impl-/ by
  simp only [act, dir_dir]
  rfl

lemma regular_id (k : ℕ∞) : Regular k Corr.id := /-impl-/
  fun _ _ hf _ => ⟨contDiffAt_snd.snd, ne_of_freq_eq hf⟩

lemma periodic_id (L : ℝ) : Periodic Corr.id L := /-impl-/
  fun _ _ => rfl

lemma Periodic.int_mul {c : Corr} {L : ℝ} (hp : Periodic c L) (n : ℤ) :
    Periodic c (n*L) := /-impl-/ by
  intro t z
  have h : Function.Periodic (fun a => c (a, z)) L := fun a => hp a z
  rw [← zsmul_eq_mul]
  exact h.zsmul n t

lemma Periodic.act {L : ℝ} {c : Corr} (hp : Periodic c L) (t : ℝ) (z : Phase 3) :
    act c (t+L, z) = act c (t, z) := /-impl-/ by
  simp only [Corr.act, hp t]

namespace Regular

variable {c : Corr} {z : Phase 3}

lemma of_le (hc : Regular k c) (hj : j ≤ k) : Regular j c := /-impl-/ by
  intro t z hf hx
  obtain ⟨hr, hn⟩ := hc t z hf hx
  exact ⟨hr.lower hj, hn⟩

lemma reg (hc : Regular k c) (t : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    CAt k (act c) (t, z) := /-impl-/ by
  obtain ⟨hr, hn⟩ := hc t (dir z) (freq_dir hz) hx
  have hd : CAt k (fun p : ℝ × Phase 3 => (p.1, dir p.2)) (t, z) :=
    contDiffAt_fst.prodMk (((dir_reg hz).lower le_top).comp (t, z) contDiffAt_snd)
  have ha := (contDiffAt_ang hn).comp (t, dir z) hr
  have h := ha.comp (t, z) hd
  exact contDiffAt_snd.fst.prodMk h

lemma freq_eq (hc : Regular k c) (t : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    freq (act c (t, z)) = 1 := /-impl-/
  len_ang (hc t (dir z) (freq_dir hz) hx).2

section
variable (hc : Regular 1 c)
include hc

lemma diff_fst (t : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0)
    (δt : ℝ) (v : Phase 3) :
    (fderiv ℝ (act c) (t, z) (δt, v)).1 = v.1 := /-impl-/ by
  have hd := (hc.reg t hx hz).diff1.hasFDerivAt.fst
  change HasFDerivAt (fun p : ℝ × Phase 3 => p.2.1) _ _ at hd
  exact DFunLike.congr_fun (hd.unique hasFDerivAt_snd.fst) (δt, v)

lemma diff_tangent (t : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0)
    (δt : ℝ) (v : Phase 3) :
    (act c (t, z)).2 ⬝ᵥ (fderiv ℝ (act c) (t, z) (δt, v)).2 = 0 := /-impl-/ by
  have hd := (hc.reg t hx hz).diff1
  have ne := ne_zero_of_mem_shell (hc.freq_eq t hx hz)
  have h := shell_fderiv_tan hd.snd (by
    refine (hd.snd.continuousAt.eventually_ne ne).mono fun y hy => ?_
    change ang _ ≠ 0 at hy
    exact ang_mem (fun h => hy (by rw [h, ang_zero]))) (δt, v)
  rw [fderiv.snd hd] at h
  exact h

lemma diff_dir (t : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0)
    (δt : ℝ) (v : Phase 3) :
    fderiv ℝ (act c) (t, dir z) (δt, fderiv ℝ dir z v) =
      fderiv ℝ (act c) (t, z) (δt, v) := /-impl-/ by
  have hd := Ray.diff_dir hz
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, z)))
  have hd' := hasFDerivAt_fst.prodMk (hd.hasFDerivAt.comp _ hs)
  have h := (hc.reg (z := dir z) t hx (dir_ne hz)).diff1.hasFDerivAt.comp (t, z) hd'
  simp only [Function.comp_apply] at h
  rw [show act c ∘ _ = act c from funext fun _ => act_dir ..] at h
  exact DFunLike.congr_fun h.fderiv.symm (δt, v)
end

end Regular
end Corr

/-! ## Weak ray comparison -/

/-- Choose anchors at multiples of bounded (possibly varying) periods. -/
lemma cv_anchor (t L : ℋ ℝ) (h : ∃ M : ℝ, Ev (L ∈ Ioc 0 M)) :
    ∃ n : ℋ ℤ, ∃ a, Cv (t-n*L) a := /-impl-/ by
  obtain ⟨M, h⟩ := h
  have he : Ev (∃ n : ℤ, t-n*L ∈ Icc 0 M) := by
    evt [h]
    obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico h.1 t 0
    rw [zero_add, zsmul_eq_mul] at hn
    exact ⟨n, hn.1, hn.2.le.trans h.2⟩
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp he
  obtain ⟨a, _, ha⟩ := exists_cv_mem isCompact_Icc hn
  exact ⟨n, a, ha⟩

variable {g : ℋ GField} {c : ℋ Corr} {B : ℋ ℝ} {g₀ : GField}
    {D : Set (ℝ × Phase 3)}
    {t u : ℋ ℝ} {t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

lemma WeakCmp.mono (h : WeakCmp g c B g₀ D)
    {D' : Set (ℝ × Phase 3)} (hs : D' ⊆ D) :
    WeakCmp g c B g₀ D' := /-impl-/ by
  refine { h with linear := ?_ }
  intro _ _ _ _ _ _ ht hu hz hf hseg hd
  exact h.linear ht hu hz hf hseg (fun a ha => hs (hd a ha))

/-- Allow nonunit actual momenta, with convergence only in direction. -/
lemma RayCmp.segment (h : RayCmp g B g₀)
    (ht : Cv (t-B) t₀) (hu : Cv (u-B) u₀) (hz : Cv (dir z) z₀)
    (hs : Ev (Segment g t u z (tube 1))) :
    Segment g₀ t₀ u₀ z₀ (tube 1) ∧
    Cv (dflow g t u z) (dflow g₀ t₀ u₀ z₀) ∧
    Cv (factor g t u z) (factor g₀ t₀ u₀ z₀) := /-impl-/ by
  have hf : Ev (freq (dir z) = 1) := by
    evt [hs]; exact freq_dir hs.flows.ne_start
  obtain ⟨h₀, hd, hc⟩ := h.ray ht hu hz hf (by evt [hs]; exact hs.to_dir)
  exact ⟨h₀, hd.congr_ev (by evt [hs]; exact hs.flows.dflow_dir),
    hc.congr_ev (by evt [hs]; exact hs.flows.factor_dir)⟩

/-- For converging full momenta, compare the full flows too. -/
lemma RayCmp.segment_full (h : RayCmp g B g₀)
    (ht : Cv (t-B) t₀) (hu : Cv (u-B) u₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment g t u z (tube 1))) :
    Segment g₀ t₀ u₀ z₀ (tube 1) ∧
    Cv (flow g 0 t u z) (flow g₀ 0 t₀ u₀ z₀) ∧
    Cv (dflow g t u z) (dflow g₀ t₀ u₀ z₀) ∧
    Cv (factor g t u z) (factor g₀ t₀ u₀ z₀) := /-impl-/ by
  obtain ⟨h₀, hd, hc⟩ := h.segment ht hu (hz.post (dir_reg hn).continuousAt) hs
  have hs₀ := h₀.to_dil (freq_pos.mpr hn)
  rw [dil_dir] at hs₀
  rw [hs₀.flows.dflow_dir] at hd
  rw [hs₀.flows.factor_dir] at hc
  refine ⟨hs₀, ?_, hd, hc⟩
  rw [hs₀.flows.flow_eq_dil]
  have hq := hc.mul (hz.post (freq_reg hn).continuousAt)
  exact (Cv.post (hq.prodMk_nhds hd) (dil_reg _ _).continuousAt).congr_ev
    (by evt [hs]; exact hs.flows.flow_eq_dil.symm)

-- begin internal

private lemma vertical_cv (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    {v : ℋ (X 3)} {v₀ : X 3} (hv : Cv v v₀) :
    Cv (fderiv ℝ dir z (0, v)) (fderiv ℝ dir z₀ (0, v₀)) :=
  ((CvJet.fixed (dir_reg hn) hz).fderiv_cv le_top).clm_apply (cv_const.prodMk_nhds hv)

-- end internal

namespace WeakCmp
variable (h : WeakCmp g c B g₀ D)
include h

lemma cv_act (ht : Cv (t-B) t₀) (hz : Cv (dir z) z₀)
    (hx : Ev (z.1 ∈ ball 1)) (hn : Ev (z.2 ≠ 0)) :
    Cv (Corr.act c (t, z)) z₀ := /-impl-/
  (h.corr ht hz (by evt [hn]; exact freq_dir hn) hx).1.congr_ev
    (by evt []; exact Corr.act_dir ..)

variable (hc : Ev (Corr.Regular 1 c))
include hc

lemma cv_vert (ht : Cv (t-B) t₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    (hx : Ev (z.1 ∈ ball 1))
    {v : ℋ (X 3)} {v₀ : X 3} (hv : Cv v v₀) :
    Cv (fderiv ℝ (Corr.act c) (t, z) (0, 0, v)) (fderiv ℝ dir z₀ (0, v₀)) := /-impl-/ by
  have he : Ev (z.2 ≠ 0) := hz.snd_nhds.eventually (eventually_ne_nhds hn)
  have hw := vertical_cv hz hn hv
  have hq := (h.corr ht (hz.post (dir_reg hn).continuousAt)
    (by evt [he]; exact freq_dir he) hx).2 hw.snd_nhds
  have hf (x : Phase 3) (p : X 3) (hn : x.2 ≠ 0) :
      ((0 : X 3), (fderiv ℝ dir x (0, p)).2) = fderiv ℝ dir x (0, p) :=
    Prod.ext (fderiv_dir_fst hn (0, p)).symm rfl
  rw [hf _ _ hn, fderiv_dir_dir hn] at hq
  refine hq.congr_ev ?_
  evt [hc, hx, he]
  rw [hf _ _ he, hc.diff_dir t hx he]

-- begin internal

omit hc in
/-- No vertical tangent vector gets killed: pass to a limit of vectors
fixed by `D dir` and use that correction is close to identity in vertical
differential. -/
private lemma vertical (ht : Cv (t-B) t₀) :
    Ev (∀ z : Phase 3, z.1 ∈ ball 1 → freq z = 1 → ∀ v ∈ shell 3,
      fderiv ℝ dir z (0, v) = (0, v) →
      fderiv ℝ (Corr.act c) (t, z) (0, 0, v) ≠ 0) := by
  simp only [ne_eq, Not, Ev.forall_iff, Ev.imp_iff]
  intro z hx hf v hv he hk
  obtain ⟨z₀, hz₀, hz⟩ := exists_cv_mem ((ball_compact 1).prod (isCompact_shell 3))
    (x := z) (hx.and hf)
  obtain ⟨v₀, hv₀, hv⟩ := exists_cv_mem (isCompact_shell 3) hv
  have hw := (h.corr ht hz hf hx).2 hv
  have hi := vertical_cv hz (ne_of_freq_eq hz₀.2) hv
  have eq := tendsto_nhds_unique (hi.congr_ev he) (cv_const.prodMk_nhds hv)
  rw [eq] at hw
  have eq := tendsto_nhds_unique (hw.congr_ev hk) cv_const
  exact (ne_zero_of_mem_shell hv₀ (congrArg Prod.snd eq)).elim

-- end internal

/-- Correction is infinitesimally nonsingular on direction space. -/
lemma differential_kernel (ht : Cv (t-B) t₀) :
    Ev (∀ z : Phase 3, z.1 ∈ ball 1 → z.2 ≠ 0 →
      ∀ v : Phase 3, fderiv ℝ (Corr.act c) (t, z) (0, v) = 0 ↔ fderiv ℝ dir z v = 0) := /-impl-/ by
  have hh := h.vertical ht
  evt [hh, hc]
  intro z hx hn v
  rw [← hc.diff_dir t hx hn]
  set w := fderiv ℝ dir z v
  constructor
  · intro he
    have hx' : (dir z).1 ∈ ball 1 := hx
    have h1 : w.1 = 0 := by
      rw [← hc.diff_fst t hx' (dir_ne hn) 0, he]
      rfl
    refine Prod.ext h1 ?_
    by_contra h2
    let a := (len w.2)⁻¹
    have hw : ((0 : X 3), ang w.2) = a • w :=
      Prod.ext (by rw [Prod.smul_fst, h1, smul_zero]) rfl
    apply hh (dir z) hx' (freq_dir hn) (ang w.2) (ang_mem h2)
    · rw [hw, map_smul, fderiv_dir_dir hn]
    · rw [hw, show (0, a • w) = a • ((0 : ℝ), w) from Prod.ext (smul_zero a).symm rfl,
        map_smul, he, smul_zero]
  · intro he
    rw [he, Prod.mk_zero_zero, map_zero]

section
variable (ht : Cv (t-B) t₀) (hu : Cv (u-B) u₀) (hz : Cv (dir z) z₀)
    (hs : Ev (Segment g t u z (tube 1)))
    (hD : ∀ a ∈ uIcc t₀ u₀, (a, dflow g₀ t₀ a z₀) ∈ D)
    {v : ℋ (Phase 3)} {v₀ : Phase 3}
include ht hu hz hs hD

/-- Linear comparison for nonnormalized momenta. Note `z₀` is the limit
of the **direction**, not full momentum. -/
lemma linear_dir {δt δu : ℋ ℝ} {δt₀ δu₀ : ℝ}
    (hδt : Cv δt δt₀) (hδu : Cv δu δu₀)
    (hv : Cv (fderiv ℝ (Corr.act c) (t, z) (δt, v)) v₀) :
    Cv (fderiv ℝ (Corr.act c) (u, dflow g t u z) (δu, dflowVar g t u z δt δu v))
      (dflowVar g₀ t₀ u₀ z₀ δt₀ δu₀ v₀) := /-impl-/ by
  have hw : Cv (fderiv ℝ (Corr.act c) (t, dir z) (δt, fderiv ℝ dir z v)) v₀ := by
    refine hv.congr_ev ?_
    evt [hc, hs]
    exact (hc.diff_dir t hs.start hs.flows.ne_start δt v).symm
  refine (h.linear ht hu hz (by evt [hs]; exact freq_dir hs.flows.ne_start)
    (by evt [hs]; exact hs.to_dir) hD hδt hδu hw).congr_ev ?_
  evt [hs]
  rw [hs.flows.dflow_dir, hs.flows.dflowVar_dir]

lemma linear_fixed (hv : Cv (fderiv ℝ (Corr.act c) (t, z) (0, v)) v₀) :
    Cv (fderiv ℝ (Corr.act c) (u, dflow g t u z) (0, fderiv ℝ (dflow g t u) z v))
      (fderiv ℝ (dflow g₀ t₀ u₀) z₀ v₀) := /-impl-/ by
  rw [← (h.segment ht hu hz hs).1.flows.dflowVar_fixed]
  refine (h.linear_dir hc ht hu hz hs hD cv_const cv_const hv).congr_ev ?_
  evt [hs]
  rw [hs.flows.dflowVar_fixed]

lemma linear_fixed_full (hv : Cv (fderiv ℝ (Corr.act c) (t, z) (0, v)) v₀) :
    Cv (fderiv ℝ (Corr.act c) (u, flow g 0 t u z) (0, fderiv ℝ (flow g 0 t u) z v))
      (fderiv ℝ (dflow g₀ t₀ u₀) z₀ v₀) := /-impl-/ by
  refine (h.linear_fixed hc ht hu hz hs hD hv).congr_ev ?_
  evt [hc, hs]
  rw [hs.flows.ddflow]
  exact hc.diff_dir u hs.mem hs.flows.ne_flow _ _
end
end WeakCmp

lemma Freezes.of_le {n m : ℕ} (f : Freezes n s g c) (hl : m ≤ n) : Freezes m s g c := /-impl-/ by
  refine { f with freeze := ?_ }
  intro a
  obtain ⟨b, h, g₀, h₀, ha, w⟩ := f.freeze a
  exact ⟨b, h, g₀, h₀, ha.of_le hl, w⟩

lemma Freezes.differential_kernel {n : ℕ} (f : Freezes n s g c) :
    Ev (∀ t : ℝ, ∀ z : Phase 3, z.1 ∈ ball 1 → z.2 ≠ 0 →
      ∀ v : Phase 3, fderiv ℝ (Corr.act c) (t, z) (0, v) = 0 ↔ fderiv ℝ dir z v = 0) := /-impl-/ by
  apply Ev.forall_iff.mpr
  intro t
  obtain ⟨_, ⟨_, ht⟩, _, _, _, h⟩ := f.freeze t
  exact h.differential_kernel (f.regular.mono fun h => h.of_le (by decide)) ht

/-! ## Metric comparison ⇒ weak ray comparison -/

lemma MetCmp.of_le (m : MetCmp k g B g₀) (hl : j ≤ k) : MetCmp j g B g₀ := /-impl-/ by
  intro _ _ _ _ ht hx he
  exact (m ht hx he).lower hl

lemma MetCmp.shift (m : MetCmp k g B g₀) {B' : ℋ ℝ} (hp : Ev (Periodic g (B'-B))) :
    MetCmp k g B' g₀ := /-impl-/ by
  intro t t₀ x x₀ ht hx he
  have ht' : Cv (t-(B'-B)-B) t₀ := ht.congr_ev (by evt []; abel)
  refine CvJet.roll_period ?_ hp
  simp only [← X.cons_sub, sub_zero]
  exact m ht' hx he

/-- Metric derivative comparison gives high comparison of the flows on
every segment (including at the rim). `_hg` for API compatibility;
actually only segment regularity is needed in the actual geometry, see
`segment_region`. -/
theorem MetCmp.segment (m : MetCmp (k+1) g B g₀)
    (_hg : Ev (GoodSide 2 s g)) (hg₀ : GoodSide 2 s g₀)
    (ht : Cv (t-B) t₀) (hu : Cv (u-B) u₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment g t u z (tube 1))) :
    Segment g₀ t₀ u₀ z₀ (tube 1) ∧
    CvJet k (fun p => flow g 0 p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => flow g₀ 0 p.1 p.2.1 p.2.2) (t₀, u₀, z₀) ∧
    CvJet k (fun p => dflow g p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => dflow g₀ p.1 p.2.1 p.2.2) (t₀, u₀, z₀) ∧
    CvJet k (fun p => factor g p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => factor g₀ p.1 p.2.1 p.2.2) (t₀, u₀, z₀) := /-impl-/ by
  refine segment_region (tube 1) (by evt []; exact subset_rfl) ?_ hg₀ ht hu hz hn hs
  intro x y h he
  have ht : Cv (x 0 - B) (y 0) := h.post (continuous_apply 0).continuousAt
  have hx : Cv (X.tail x) (X.tail y) := by
    simpa only [X.tail_sub, X.tail_cons, sub_zero] using h.post X.continuous_tail.continuousAt
  simpa only [X.cons_tail] using m ht hx he

-- begin internal

private lemma freq_cv (hz : Cv z z₀) (hf : Ev (freq z = 1)) : freq z₀ = 1 :=
  Cv.mem_closed hz.snd_nhds (isCompact_shell 3).isClosed hf

-- end internal

theorem MetCmp.ray (m : MetCmp 1 g B g₀)
    (hg : Ev (GoodSide 2 s g)) (hg₀ : GoodSide 2 s g₀) :
    RayCmp g B g₀ := /-impl-/ by
  refine ⟨fun ht hx he => (m ht hx he).val, ?_⟩
  intro _ _ _ _ z z₀ ht hu hz hf hs
  obtain ⟨h₀, _, hd, hq⟩ := MetCmp.segment (k := 0) m hg hg₀ ht hu hz
    (ne_of_freq_eq (freq_cv hz hf)) hs
  exact ⟨h₀, hd.val, hq.val⟩

/-- Strong comparison implies weak comparison, without corrections. -/
theorem MetCmp.weak (m : MetCmp 2 g B g₀)
    (hg : Ev (GoodSide 2 s g)) (hg₀ : GoodSide 2 s g₀) :
    WeakCmp g Corr.id B g₀ univ := /-impl-/ by
  refine ⟨MetCmp.ray (m.of_le (by decide)) hg hg₀, ?_, ?_⟩
  · intro t t₀ z z₀ _ hz hf _
    refine ⟨hz.congr_ev (by evt [hf]; rw [Corr.act_id, dir_of_freq hf]), ?_⟩
    intro v v₀ hv
    refine (vertical_cv hz (ne_of_freq_eq (freq_cv hz hf)) hv).congr_ev ?_
    evt [hf]
    rw [Corr.diff_id t (ne_of_freq_eq hf)]
  · intro t u t₀ u₀ z z₀ ht hu hz hf hs _ δt δu δt₀ δu₀ v v₀ hat hau hv
    obtain ⟨_, _, hd, _⟩ := MetCmp.segment (k := 1) m hg hg₀ ht hu hz
      (ne_of_freq_eq (freq_cv hz hf)) hs
    change Cv _ (fderiv ℝ (fun p => dflow g₀ p.1 p.2.1 p.2.2) (t₀, u₀, z₀) (δt₀, δu₀, v₀))
    refine ((hd.fderiv_cv le_rfl).clm_apply
      (hat.prodMk_nhds (hau.prodMk_nhds hv))).congr_ev ?_
    evt [hf, hs]
    rw [Corr.diff_id t hs.flows.ne_start, Corr.diff_id u hs.flows.ne_dflow,
      fderiv_dir_of_tangent hs.flows.freq_dflow (hs.flows.dflowVar_tangent ..)]
    have h := hs.flows.dflowVar_dir δt δu v
    rw [dir_of_freq hf] at h
    exact h

/-- Bounded-period actual geometry: all windows freeze at the same model if
comparison at the origin. -/
theorem MetCmp.freezes (m : MetCmp 2 g 0 g₀) (hg : Ev (GoodSide 10 s g))
    (hp : ∃ M : ℝ, Ev (∃ L ∈ Ioc 0 M, Periodic g L))
    {n : ℕ} {h₀ : Horizon} (ha : IsAttractor n s g₀ h₀) :
    Freezes n s g Corr.id := /-impl-/ by
  obtain ⟨M, he⟩ := hp
  obtain ⟨L, hL⟩ := Ev.exists_iff.mp he
  refine ⟨hg, (by evt []; exact Corr.regular_id _), ?_⟩
  intro t
  obtain ⟨N, ht⟩ := cv_anchor t L ⟨M, hL.mono fun h => h.1⟩
  have m' : MetCmp 2 g (N*L) g₀ := m.shift (by
    evt [hL]; rw [sub_zero]; exact hL.2.int_mul N)
  refine ⟨N*L, ht, g₀, h₀, ha, ?_⟩
  exact (m'.weak (hg.mono fun h => h.of_le (by decide))
    (ha.good.of_le (by decide))).mono (subset_univ _)

/-! ## Horizon comparison -/

variable {h : ℋ Horizon} {h₀ : Horizon} {θ : ℋ (X 3)} {θ₀ : X 3}

lemma HorCmp.of_le (w : HorCmp k h B h₀) (hl : j ≤ k) : HorCmp j h B h₀ := /-impl-/ by
  intro _ _ _ _ ht hx he
  exact (w ht hx he).lower hl

variable {x : ℋ (X 4)} {x₀ : X 4}

lemma gapJet (hx : Cv (X.tail x) (X.tail x₀)) (hn : 0 < rad x₀) (hh : CvJet k h x h₀ x₀) :
    CvJet k (gap h) x (gap h₀) x₀ := /-impl-/ by
  have c : Cv (x - (x-x₀)) x₀ := by simp only [sub_sub_cancel]; exact cv_const
  have j := (CvJet.sub_id (k := k) c).clm (X.tailL 3)
  have off : Cv (X.tail x - X.tail x₀) 0 := by
    simpa only [sub_self] using hx.sub (cv_const (a := X.tail x₀))
  have t : CvJet k X.tail x X.tail x₀ := by
    simpa only [X.tailL_apply, X.tail_sub, sub_add_cancel, add_zero] using j.add (CvJet.const off)
  exact (t.smooth (contDiffAt_len (rad_pos.mp hn))).sub hh

lemma normalJet_of_gap (s : Side) (hg : CvJet (k+1) (gap h) x (gap h₀) x₀) :
    CvJet k (normal s h) x (normal s h₀) x₀ := /-impl-/ by
  unfold normal
  exact (CvJet.const cv_const).smul (CvJet.pi fun i => hg.pd i le_rfl)

lemma HorCmp.normalJet (w : HorCmp (k+1) h B h₀) (s : Side)
    (ht : Cv (t-B) t₀) (ha : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    CvJet k (normal s h) (X.cons t θ) (normal s h₀) (X.cons t₀ θ₀) := /-impl-/
  normalJet_of_gap s (gapJet ha (rad_pos.mpr hn) (w ht ha hn))

/-- Full lift comparison from height comparison (lose a derivative). -/
lemma HorCmp.lift (w : HorCmp (k+1) h B h₀)
    (hh₀ : IsHorizon 1 s g₀ univ h₀)
    (ht : Cv (t-B) t₀) (ha : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    CvJet k
      (fun p => horLift s h p.1 p.2) (t, θ)
      (fun p => horLift s h₀ p.1 p.2) (t₀, θ₀) := /-impl-/ by
  have hc : Cv ((t, θ) - (B, (0 : X 3))) (t₀, θ₀) :=
    Cv.congr_ev (ht.prodMk_nhds ha) (by evt []; rw [Prod.mk_sub_mk, sub_zero])
  have ht' := (CvJet.sub_id (k := k) hc).fst
  have ha' : CvJet k Prod.snd (t, θ) Prod.snd (t₀, θ₀) := by
    simpa only [Prod.snd_sub, sub_zero] using (CvJet.sub_id (k := k) hc).snd
  have cons {y : ℋ (ℝ × X 3 → X 3)} {y₀}
      (hy : CvJet k y (t, θ) y₀ (t₀, θ₀)) :
      CvJet k (fun p => X.cons p.1 (y p) - X.cons B 0) (t, θ)
        (fun p => X.cons p.1 (y₀ p)) (t₀, θ₀) := by
    simp only [← X.cons_sub, sub_zero]
    exact (ht'.prodMk hy).smooth X.contDiff_cons.contDiffAt
  have hp : CvJet k (Function.uncurry (horPos h)) (t, θ)
      (Function.uncurry (horPos h₀)) (t₀, θ₀) := by
    have hj := ((w ht ha hn).lower (by simp : k ≤ k+1)).comp_shift
      (f := fun p : ℝ × X 3 => X.cons p.1 p.2)
      (f₀ := fun p => X.cons p.1 p.2) (cons ha')
    exact hj.smul (ha'.smooth (contDiffAt_ang hn))
  have hne := hh₀.pos_ne (mem_univ t₀) hn
  have hn' := (HorCmp.normalJet w s ht hp.val hne).comp_shift
    (x := (t, θ)) (x₀ := (t₀, θ₀)) (cons hp)
  exact hp.prodMk ((hn'.smooth X.contDiff_tail.contDiffAt).smooth
    (contDiffAt_ang (hh₀.normal_ne le_rfl (mem_univ _) (rad_pos.mpr hne))))

lemma HorTrace.liftCv (w : HorTrace s g h c B g₀ h₀)
    (hh₀ : IsHorizon 1 s g₀ univ h₀)
    (ht : Cv (t-B) t₀) (ha : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    Cv (horLift s h t θ) (horLift s h₀ t₀ θ₀) := /-impl-/
  (HorCmp.lift (k := 0) w.pos hh₀ ht ha hn).val

lemma HorTrace.flow_diff (w : HorTrace s g h c B g₀ h₀)
    (ht : Cv (t-B) t₀) (hu : Cv (u-B) u₀)
    (ha : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    Cv (fderiv ℝ (horFlow s g h t u) θ) (fderiv ℝ (horFlow s g₀ h₀ t₀ u₀) θ₀) := /-impl-/
  (w.flow ht hu ha hn).right.right.fderiv_cv le_rfl

/-- Uniqueness identifies with the canonical choice. -/
lemma eq_theHorizon {g : GField} {h : Horizon}
    (hg : GoodSide 2 s g) (hh : IsHorizon 10 s g univ h) (ha : Attracts s g h) :
    h = theHorizon s g := /-impl-/ by
  have h' : IsHorizon 10 s g univ (theHorizon s g) ∧ _ :=
    Classical.epsilon_spec (p := fun h => IsHorizon 10 s g univ h ∧ Attracts s g h)
      ⟨h, hh, ha⟩
  exact h'.2.unique (h'.1.of_le (by decide)) hg (hh.of_le (by decide))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
