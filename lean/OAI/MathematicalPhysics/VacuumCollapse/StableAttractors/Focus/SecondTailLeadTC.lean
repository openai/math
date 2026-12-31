module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPulseBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Band.SecondTailKeys
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusPlotAPI

/-!
# The leading coefficient packet

Compare a packet given directly on the tones with a plot of the form

    emission monomial • (column applied to emitted data)

under an arbitrary real-linear readout per key. Regrouping emitted keys
as tones at the desired tick works because the column series is even.
Used by `Flare` (for a priori error estimates at leading amplitude).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

lemma Tick.less_le (t e : Tick) : t.less e ≤ t :=
  ⟨Nat.sub_le .., inf_le_left⟩

namespace Band
open ER Veil Wedge
open scoped Accelerate FastAdditive

variable {c : Source.Config} {j : Job c}

/-- Apply a pair of columns; compare `Source.col` (algebraic). -/
def applyColumn : (Fin 2 → Ten ℝ) →L[ℝ] X 2 →L[ℝ] Ten ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Fintype.bilinearCombination ℝ ℝ)).toContinuousLinearMap

theorem applyColumn_eq (v : Fin 2 → Ten ℝ) (x : X 2) :
    applyColumn v x = ∑ i, x i • v i := rfl

variable (P : ℤ → ℂ →L[ℝ] ℝ)

/-- Data emitted at keys of `e`. -/
def jitterVec (e : Tick) (u : Harp j) (i : j.Id) (x : Pt) : X 2 :=
  fun k => ∑ r ∈ keys e, P r (u i r ((j.beam i).dec x) k)

-- begin internal

/-- Regroup keys: if e emits into t via a column with nonzero
contribution at a key, that key must be present at t. -/
private lemma switch {E : Type} [AddCommMonoid E] {e t : Tick} (he : e ≤ t)
    {f : ℤ → E} {g : Tone → E}
    (ho : Odd (t.less e).n → ∀ r, f r = 0)
    (h : ∀ a : Tone, a.tick = t → (if a.k ∈ keys e then f a.k else 0) = g a) :
    ∑ r ∈ keys e, f r = ∑ a ∈ t.tones, g a := by
  rw [← sum_keys _ (fun r => if r ∈ keys e then f r else 0) h, ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun _ hr => (Finset.mem_filter.mp hr).2) (fun r hr hb => ho ?_ r)
  rw [Finset.mem_filter, and_iff_left hr, mem_keys] at hb
  rw [mem_keys] at hr
  unfold Tone.Admits at hb hr
  have hn := he.1
  simp only [Nat.odd_iff, Tick.less]
  omega

private lemma read_blend (P : ℂ →L[ℝ] ℝ) (v f) :
    ContinuousLinearMap.piMap (fun _ => P) (blend v f) =
      applyColumn v (fun k => P (f k)) := by
  rw [applyColumn_eq, blend, map_sum]
  refine Finset.sum_congr rfl fun k _ => funext fun l => ?_
  change P (f k * v k l) = _ * _
  rw [mul_comm (f k), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

-- end internal

/-- The packet matching identity. Only one column coefficient is needed. -/
theorem lead_tc (e t : Tick) (u : Harp j) (b : Logbook c) (i : j.Id) (n : ℤ) (x : Pt)
    {v : ℝ × ℝ → Fin 2 → Ten ℝ}
    (hv : ColumnTC j b (t.less e) n (x 0) v) :
    plotCoeff t (fun p => e.mono p • applyColumn (v p) (jitterVec P e u i x)) =
      ∑ a ∈ t.tones,
        ContinuousLinearMap.piMap (fun _ => P a.k) (j.lead e u b a i n x) := /-impl-/ by
  let L := applyColumn.flip (jitterVec P e u i x)
  have hc : CAt ⊤ (fun p => L (v p)) 0 := L.contDiff.contDiffAt.comp _ hv.reg
  change plotCoeff t (fun p => e.mono p • L (v p)) = _
  rw [plotCoeff_mono_smul t e hc]
  split
  case isFalse he =>
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Job.lead, Tick.mem_tones.mp ha, he, false_and, ↓reduceIte, map_zero]
  next he =>
    rw [plotCoeff_clm _ _ hv.reg, hv.tc, ContinuousLinearMap.flip_apply]
    unfold jitterVec
    rw [← Finset.sum_fn, map_sum]
    refine switch he (fun h r => by rw [hv.odd h, map_zero]; rfl) ?_
    rintro a rfl
    simp only [mem_keys, Job.lead, he, true_and]
    split
    · exact (read_blend ..).symm
    · rw [map_zero]

end Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
