module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Nested exhaustion by boxes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

def floor (w : Wing) (A : ℝ) : ℝ := Real.log (w.start A)

def grow (w : Wing) (A r : ℝ) : Box :=
  ⟨w.floor A, w.floor A + 11*r,
    match w with | .past => 7/5 | .future => Real.exp (-r)⟩

variable {w : Wing} {A r : ℝ}

theorem grow_ok (hr : 1 ≤ r) : (w.grow A r).Ok w := by
  cases w
  · exact ⟨by norm_num [grow], fun _ => le_rfl, nofun, by simp [grow, offset]; linarith⟩
  · exact ⟨Real.exp_pos _, nofun, fun _ => Real.exp_lt_one_iff.mpr (by linarith),
      by simp only [grow, offset, Real.log_exp]; linarith⟩

theorem grows {s : ℝ} (hr : 1 ≤ r) (hs : r ≤ s) {p : Pt}
    (h : (w.grow A r).Within w p) : (w.grow A s).Within w p := by
  obtain ⟨hx, ⟨ht,hb⟩, hq⟩ := h
  refine ⟨?_, ⟨ht,hb.trans ?_⟩, hq⟩
  · cases w
    · exact hx
    · have hxs : Real.exp (-s) ≤ Real.exp (-r) := by gcongr
      have hxr : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simp only [grow, base] at hx ⊢
      rw [uIcc_of_ge hxr] at hx
      rw [uIcc_of_ge (hxs.trans hxr)]
      exact ⟨hxs.trans hx.1,hx.2⟩
  · simp only [Box.right, grow]
    gcongr

theorem covers (ha : 0 < A) {p : Pt} (pD : w.domain A p) :
    ∃ s, 1 ≤ s ∧ ∀ᶠ q in 𝓝 p, w.domain A q → (w.grow A s).Within w q := by
  have small : ∀ᶠ s in atTop, w = .future → Real.exp (-s) < p.x := by
    cases w
    · exact .of_forall fun _ => nofun
    · exact (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds pD.2.1.1)).mono
        fun _ h _ => h
  obtain ⟨s,hs,ht,hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_gt_atTop (p.t - w.floor A)).and small)).exists
  refine ⟨s,hs, ?_⟩
  have et : ∀ᶠ q in 𝓝 p, q.t ≤ w.floor A + s :=
    continuousAt_fst.fst.eventually (ge_mem_nhds (by linarith : p.t < w.floor A + s))
  have ex : ∀ᶠ q in 𝓝 p, w = .future → Real.exp (-s) ≤ q.x := by
    cases w
    · exact .of_forall fun _ => nofun
    · exact (continuousAt_fst.snd.eventually (le_mem_nhds (hsmall rfl))).mono fun _ h _ => h
  filter_upwards [et,ex] with q ht hx
  rw [domain_iff ha]
  rintro ⟨hqt,hqx,hqq⟩
  refine ⟨?_, ⟨hqt,ht.trans ?_⟩, hqq⟩
  · cases w
    · rw [uIcc_of_le (by norm_num [grow, base])]
      exact hqx
    · simp only [grow, base]
      rw [uIcc_of_ge ((hx rfl).trans hqx.2)]
      exact ⟨hx rfl,hqx.2⟩
  · cases w
    · simp only [Box.right, grow, offset]; linarith
    · have h := Real.log_le_log (Real.exp_pos _) (hx rfl)
      rw [Real.log_exp] at h
      simp only [Box.right, grow, offset]
      linarith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
