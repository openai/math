module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm

-- internal

/-!
# Pointwise to Sobolev with a fixed container
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Set MeasureTheory
open scoped Real

variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {B : Set (X d)}

/-- Classical derivative bounds give Sobolev control at the same order,
with constant depending on a containing set. -/
theorem hOn_jet {s : Set (X d)} {f : X d → E} {r : ℝ}
    (hb : IsCompact B) (hs : s ⊆ B) (hr : 0 ≤ r)
    (hf : ∀ x ∈ s, CAt n f x ∧ ∀ w : List (Fin d), w.length ≤ n → ‖pds w f x‖ ≤ r) :
    HOn n f s ∧ hNorm n f s ≤ √(hWords d n).card * √(volume.real B) * r := /-impl-/ by
  have fin := hb.measure_lt_top (μ := volume)
  have hi := interior_subset.trans hs
  obtain ⟨hm, le⟩ := hNorm_jet (fun x hx => (hf x (interior_subset hx)).1)
    ((measure_mono hi).trans_lt fin).ne (fun w hw x hx => (hf x (interior_subset hx)).2 w hw) hr
  refine ⟨⟨hm, fun x hx => (hf x hx).1.continuousAt.continuousWithinAt⟩, le.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (measureReal_mono hi fin.ne)) (Real.sqrt_nonneg _)) hr

/-- Symbol bounds (through order n with unit derivative cost) at all points
give Sobolev control, with the same size. -/
theorem hOn_sym {G : Gauge} {s : ℋ (Set (X d))} {f : ℋ (X d → E)} {v : ℋ ℝ}
    (hb : IsCompact B) (hs : Ev (s ⊆ B))
    (hf : ∀ x : ℋ (X d), Ev (x ∈ s) → G.Sym n f x 1 v) :
    Ev (HOn n f s) ∧ G.Dom (hNorm n f s) v := /-impl-/ by
  obtain ⟨M, hM, hu⟩ := Gauge.uniform_one hf
  obtain ⟨h, le⟩ := Ev.and_iff.mp ((hs.and hu).mono fun h =>
    hOn_jet hb h.1 (abs_nonneg M) (fun x hx =>
      ⟨(h.2 x hx).1, fun w hw => ((h.2 x hx).2 w hw).trans (le_abs_self _)⟩))
  refine ⟨h, .trans (.of_const (C := √(hWords d n).card * √(volume.real B)) ?_) hM⟩
  exact le.mono fun h => by rw [Real.norm_of_nonneg (hNorm_nonneg ..)]; exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
