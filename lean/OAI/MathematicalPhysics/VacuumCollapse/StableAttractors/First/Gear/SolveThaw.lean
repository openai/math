module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

-- internal

/-!
# Fixed-period compactness

High balls of individual fields are compact in the pointwise topology,
with strong convergence at lower levels: gear notation for Rellich.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d k : ℕ} {s t : ℝ}

lemma field_bd {f : X d → E} {r : ℝ} :
    Bd k s f r ↔ f 0 = 0 ∧ DSS.Bd k s f r :=
  and_assoc

protected lemma isCompact_bd (hk : 0 < k) (hs : (d : ℝ) / 2 < s) (r : ℝ) :
    IsCompact {f : X d → E | Bd k s f r} := /-impl-/ by
  simp only [field_bd]
  exact DSS.isCompact_bd hk hs r

lemma thaw_cv (hk : 0 < k) (hs : (d : ℝ) / 2 < s) (l : t < s)
    {f : ℋ (X d → E)} (h : O k s f 1) :
    ∃ a, Has k s a ∧ o k t (f - a) 1 ∧ Cv f a := /-impl-/ by
  obtain ⟨r, _, b⟩ := h
  obtain ⟨a, ha, z⟩ := exists_cv_mem (x := f) (Gear.isCompact_bd hk hs (r * 1)) b
  refine ⟨a, ha.1, tiny_of_norm (b.mono fun g => (g.has.sub ha.1).lower l.le) ?_, z⟩
  exact DSS.tendsto_of_pointwise (r := r * 1) hk hs l (b.mono fun g => (field_bd.mp g).2)
    (fun y _ => tendsto_pi_nhds.mp z y)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
