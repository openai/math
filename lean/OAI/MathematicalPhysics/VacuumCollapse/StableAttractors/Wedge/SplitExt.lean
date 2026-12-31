module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Repair

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailFlat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI

-- internal

/-!
# Extension of slow fields

Use with past-moderate weights: a fixed size, a StepEnv or SoftEnv,
etc. No strict positivity required of the weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {G : Gauge} {S : ℋ Slow} {k : ℕ∞} {w : ℋ (ℝ → ℝ)} {n : ℝ}
variable {f B : ℋ (X 4 → E)}

namespace Split
variable (hf : Split G S k n w f) (hs : GoodSlow G S)
variable (hw : ∀ t u : ℋ ℝ, Ev (t-u ∈ Icc 0 1) → G.Dom (w u) (w t))
include hf hs hw

-- begin internal

omit hs hw [CompleteSpace E] in
private theorem cont : Ev (ContinuousOn f S.wedge) := by
  obtain ⟨_, hf⟩ := hf
  exact Ev.forall_iff.mpr fun x ↦ Ev.imp_iff.mpr fun hx ↦
    ((hf x).uc hx).continuous.mono (·.continuousWithinAt)

private theorem general {s : ℋ (Set (X 4))} {j : ℕ∞}
    (hd : Tail.GoodRepair G s) (hsub : Ev (s ⊆ S.wedge))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ interior s) →
      G.Sym (j+1) f x (fun _ ↦ S.R) (w (x 0))) (x : ℋ (X 4)) :
    G.Sym j (Tail.extend s f) x (fun _ ↦ S.R) (w (x 0)) := by
  have hR : G.Dom (1 : ℋ ℝ) S.R :=
    .of_le (hs.one_le.mono fun h ↦ by rw [norm_one]; exact h.trans (le_abs_self _))
  refine Tail.sym_extend_past (I := univ) hd hR
    ?_ (fun t u _ ↦ hw t u) ?_ ?_ x (.all trivial)
  · exact .all ⟨isOpen_univ, fun _ _ _ _ ↦ trivial⟩
  · evt [hf.cont, hsub] with hf hsub
    exact hf.mono fun _ hz ↦ hsub hz.1
  · exact fun y hy ↦ h y (hy.mono (·.1))

-- end internal

/-- Canonical regular part extended from below. -/
theorem sym_core (x : ℋ (X 4)) :
    G.Sym ⊤ (Tail.extend S.core f) x (fun _ ↦ S.R) (w (x 0)) := /-impl-/ by
  refine hf.general hs hw hs.toTidy.core ?_ ?_ x
  · exact hs.sound.mono (·.core_subset_wedge)
  · obtain ⟨_, hf⟩ := hf
    intro y hy
    refine ((hf y).ordinary ?_).lower le_top
    evt [hs.sound, hs.active, hy] with s e hy
    exact ⟨s.core_subset_wedge (interior_subset hy), by rw [e]; exact s.interior_core_not_strip hy⟩

theorem canonical :
    Splits G S k n (fun t ↦ w t * S.R ^ ⌈n⌉₊) f (Tail.extend S.core f) := /-impl-/ by
  apply hf.replace hs (fun y _ ↦ hf.sym_core hs hw y)
  evt [hs.under, hs.toTidy.core.1] with e h
  rw [e]
  exact fun _ hz ↦ (h.eqOn f hz.2).symm

/-- Full extension with high regularity through axis. -/
theorem sym_extend {j : ℕ} (hj : (j:ℝ) + 1 ≤ n) (x : ℋ (X 4)) :
    G.Sym j (Tail.extend S.wedge f) x (fun _ ↦ S.R) (w (x 0)) := /-impl-/ by
  refine hf.general hs hw hs.toTidy.wedge (.all fun h ↦ h) ?_ x
  intro y hy
  have hp : Ev (y ∈ S.wedge ∩ S.punct) := by
    evt [hs.sound, hy] with s hy
    exact ⟨interior_subset hy, s.interior_punct_wedge hy⟩
  rw [← Nat.cast_succ]
  exact hf.sym_punct_low hs hp (by simpa using hj)

end Split

/-- Replace ambient extension, upgrading ambient smoothness at no change to size. -/
theorem Splits.extend (hf : Splits G S k n w f B) (hs : GoodSlow G S)
    (hw : ∀ t u : ℋ ℝ, Ev (t-u ∈ Icc 0 1) → G.Dom (w u) (w t))
    {j : ℕ} (hj : (j:ℝ) + 1 ≤ n) :
    Splits G S j n w (Tail.extend S.wedge f) B := /-impl-/ by
  have hc (x : ℋ (X 4)) := (hf.split.sym_extend hs hw hj x).uc
  have he : Ev (EqOn f (Tail.extend S.wedge f) S.wedge) :=
    hs.toTidy.wedge.1.mono fun h ↦ (h.eqOn f).symm
  have hp (x : ℋ (X 4)) (hx : Ev (x ∈ S.wedge ∩ S.punct)) :
      UCAt ⊤ (Tail.extend S.wedge f) x := by
    intro i hi
    evt [hs.toTidy.wedge.1, hf.split.cont, (hf x).smooth hx i hi] with h hc hf
    exact h.extend_ck (fun _ ↦ hf.ckAt _) (hc.mono fun _ hz ↦ interior_subset hz.1)
  have hwk := (hf.lower bot_le).congr hs he (fun x _ ↦ (hc x).lower bot_le) hp
  exact fun x ↦ { hwk x with uc := fun _ ↦ hc x }

theorem Split.extend (hf : Split G S k n w f) (hs : GoodSlow G S)
    (hw : ∀ t u : ℋ ℝ, Ev (t-u ∈ Icc 0 1) → G.Dom (w u) (w t))
    {j : ℕ} (hj : (j:ℝ) + 1 ≤ n) :
    Split G S j n w (Tail.extend S.wedge f) := /-impl-/ by
  obtain ⟨_, hf⟩ := hf
  exact (hf.extend hs hw hj).split

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
