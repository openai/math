module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveBox
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxLemmas
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr

/-! # Density in AP boxes

On a good box (in particular, positive depth), the interior is dense.
Sufficiently regular functions agreeing on the box have the same derivatives there,
including at corners.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

public section

open SmoothBranching

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Box} {p : Pt} {n : ℕ}

lemma eqJet_frequently {s t : D → E} {x : D}
    (cs : ContDiffAt ℝ n s x) (ct : ContDiffAt ℝ n t x)
    (he : ∃ᶠ y in 𝓝 x, s =ᶠ[𝓝 y] t) : EqJet n s t x where
  left := cs
  right := ct
  eq i hi := tendsto_nhds_unique_of_frequently_eq
    (cs.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hi))
    (ct.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hi))
    (he.mono fun _ e => (e.iteratedFDeriv ℝ i).self_of_nhds)

namespace Box.Good

private lemma interior_mem (h : B.Good) (hv : p.v ∈ Ioo B.lo B.hi)
    (hw : p.w ∈ Ioo (B.bot p.v) (B.top p.v)) (hu : p.u ≠ 0) :
    ∀ᶠ q in 𝓝 p, q ∈ B.set := by
  have hv' := Ioo_subset_Icc_self hv
  have v : ContinuousAt Pt.v p := continuousAt_fst.fst
  have w : ContinuousAt Pt.w p := continuousAt_fst.snd
  have u : ContinuousAt Pt.u p := continuousAt_snd
  filter_upwards [v (Icc_mem_nhds hv.1 hv.2),
    ((h.tidy.cont_bot hv').comp v).eventually_lt w hw.1,
    w.eventually_lt ((h.tidy.cont_top hv').comp v) hw.2, u.eventually_ne hu]
    with q hv hl hr hu
  exact ⟨hv, ⟨hl.le, hr.le⟩, hu⟩

/-- Every point of the box can be approached through its interior. -/
lemma dense_interior (h : B.Good) (hp : p ∈ B.set) :
    ∃ᶠ q in 𝓝 p, ∀ᶠ z in 𝓝 q, z ∈ B.set := by
  have fw : ∃ᶠ w in 𝓝 p.w, w ∈ Ioo (B.bot p.v) (B.top p.v) := by
    rw [← mem_closure_iff_frequently, closure_Ioo (h.depth _ hp.1).ne]
    exact hp.2.1
  have fv : ∃ᶠ v in 𝓝 p.v, v ∈ Ioo B.lo B.hi := by
    rw [← mem_closure_iff_frequently, closure_Ioo h.time.ne]
    exact hp.1
  intro hn
  have tw : Tendsto (fun w => ((p.v, w), p.u)) (𝓝 p.w) (𝓝 p) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
  obtain ⟨w, hw, hn⟩ := (fw.and_eventually (tw.eventually hn.eventually_nhds)).exists
  have tv : Tendsto (fun v => ((v, w), p.u)) (𝓝 p.v) (𝓝 ((p.v, w), p.u)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  have ew : ∀ᶠ v in 𝓝 p.v, w ∈ Ioo (B.bot v) (B.top v) :=
    ((h.tidy.cont_bot hp.1).eventually (gt_mem_nhds hw.1)).and
      ((h.tidy.cont_top hp.1).eventually (lt_mem_nhds hw.2))
  obtain ⟨v, hv, hw, hn⟩ := (fv.and_eventually (ew.and (tv.eventually hn))).exists
  exact hn (interior_mem h hv hw hp.2.2)

variable {s t : Pt → E}

lemma eqJet_box (h : B.Good) (hp : p ∈ B.set)
    (cs : ContDiffAt ℝ n s p) (ct : ContDiffAt ℝ n t p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ B.set → s q = t q) :
    EqJet n s t p :=
  eqJet_frequently cs ct (((h.dense_interior hp).and_eventually he.eventually_nhds).mono
    fun _ hy => hy.1.mp hy.2)

lemma fd_box (h : B.Good) (hp : p ∈ B.set)
    (cs : ContDiffAt ℝ 1 s p) (ct : ContDiffAt ℝ 1 t p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ B.set → s q = t q) :
    fderiv ℝ s p = fderiv ℝ t p :=
  (h.eqJet_box (n := 1) hp cs ct he).fderiv.value

end Box.Good

variable {e : ℝ} {l : Pt → ℝ} {s t : Pt → State}

lemma Box.Good.full_box (h : B.Good) (hp : p ∈ B.set) (dl : DifferentiableAt ℝ l p)
    (cs : ContDiffAt ℝ 1 s p) (ct : ContDiffAt ℝ 1 t p) (full : FullAt e l s p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ B.set → s q = t q) :
    FullAt e l t p := by
  have jet : EqJet 1 s t p := h.eqJet_box hp cs ct he
  exact full.congr_fderiv (cs.differentiableAt one_ne_zero) (ct.differentiableAt one_ne_zero)
    dl dl jet.value jet.fderiv.value rfl rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
