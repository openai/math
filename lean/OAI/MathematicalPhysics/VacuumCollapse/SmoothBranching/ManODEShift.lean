module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Translating the time variable in ODEs

The identities about `flow` need no existence hypotheses because
`Lives` itself respects the translation. In particular the default
extension by identity respects periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma odeC_sol_shift {v : ℝ × E → E} {a s t : ℝ} {γ : ℝ → E}
    (h : (odeC v).Sol γ (uIcc (a + s) (a + t))) :
    (odeC (fun q => v (a + q.1, q.2))).Sol (fun r => γ (a + r)) (uIcc s t) := by
  intro r hr
  have hm : Monotone (a + ·) := fun _ _ h => add_le_add_right h _
  obtain ⟨hcd, hd⟩ := h _ (hm.mapsTo_uIcc hr)
  change ContDiffAt ℝ 1 v (a + r, γ (a + r)) at hcd
  constructor
  · have hc : ContDiffAt ℝ 1 (fun q => (a + q.1, q.2)) (r, γ (a + r)) :=
      (contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd
    exact ContDiffAt.comp (r, γ (a + r)) (f := fun q => (a + q.1, q.2)) hcd hc
  · have hd' := hd.scomp r ((hasDerivAt_id' r).const_add a).hasDerivWithinAt hm.mapsTo_uIcc
    rwa [one_smul] at hd'

/-- Equivalence of existence across a time translation. -/
public lemma odeC_lives_shift (v : ℝ × E → E) (a s : ℝ) (x : E) (t : ℝ) :
    (odeC (fun q => v (a + q.1, q.2))).Lives s x t ↔ (odeC v).Lives (a + s) x (a + t) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [← neg_add_cancel_left a s, ← neg_add_cancel_left a t] at hγ
    refine ⟨fun r => γ (-a + r), ?_, congrArg γ (neg_add_cancel_left ..)⟩
    simpa only [add_neg_cancel_left] using odeC_sol_shift hγ
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, odeC_sol_shift hγ, rfl⟩

variable {v : ℝ × E → E} {T : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma shift_eq (hv : ∀ t x, v (t + T, x) = v (t, x)) :
    (fun q => v (T + q.1, q.2)) = v := by
  funext q
  rw [add_comm, hv]

public lemma odeC_lives_periodic (hv : ∀ t x, v (t + T, x) = v (t, x))
    (s : ℝ) (x : E) (t : ℝ) :
    (odeC v).Lives (s + T) x (t + T) ↔ (odeC v).Lives s x t := by
  rw [add_comm s, add_comm t, ← odeC_lives_shift, shift_eq hv]

variable [CompleteSpace E]

public lemma odeC_flow_shift (v : ℝ × E → E) (a s : ℝ) (x : E) (t : ℝ) :
    (odeC (fun q => v (a + q.1, q.2))).flow s x t = (odeC v).flow (a + s) x (a + t) := by
  by_cases h : (odeC v).Lives (a + s) x (a + t)
  · obtain ⟨γ, hγ, rfl, e⟩ := h.exists_sol
    exact ((odeC_good _).eq_of_sol isPreconnected_uIcc (odeC_sol_shift hγ)
      left_mem_uIcc right_mem_uIcc).trans e
  · rw [Evolution.flow, Evolution.flow, dite_eq_right h, dite_eq_right (mt (odeC_lives_shift ..).mp h)]

public lemma odeC_flow_periodic (hv : ∀ t x, v (t + T, x) = v (t, x))
    (s : ℝ) (x : E) (t : ℝ) :
    (odeC v).flow (s + T) x (t + T) = (odeC v).flow s x t := by
  rw [add_comm s, add_comm t, ← odeC_flow_shift, shift_eq hv]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
