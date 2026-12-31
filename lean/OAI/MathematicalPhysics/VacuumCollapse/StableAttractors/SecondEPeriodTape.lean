module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# Jet convergence versus uniform convergence of tapes

To get a uniform ε-error bound on tapes from `CvJet`, normalize points
by common echoes. Converse doesn't require periodicity; test tapes at
converging points and use regularity.

Used in particular to compare station topologies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Set

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

namespace Cyl

variable {L ε : ℝ}

theorem uniform_time_tape {f : ℋ (ℝ → F)} {g : ℝ → F}
    (hl : 0 < L) (he : 0 < ε)
    (hp : Function.Periodic g L) (hq : Ev (Function.Periodic f L))
    (h : ∀ (t : ℋ ℝ) u, Cv t u → CvJet n f t g u) :
    Ev (∀ t, dist (tape n g t) (tape n f t) ≤ ε) := /-impl-/ by
  apply Ev.forall_iff.mpr
  intro t
  obtain ⟨_, _, cv⟩ := slip_time_cv hl t
  have j := h _ _ cv
  exact (CvJet.of_slip_time (.all hp) (.fixed j.reg cv)).tape_dist_le (.of_slip_time hq j) he

theorem PeriodCompact.uniform_tape {D : Set (X 4)} {f : ℋ (X 4 → F)} {g : X 4 → F}
    (s : PeriodCompact L D) (he : 0 < ε)
    (hp : Periodic g L) (hq : Ev (Periodic f L))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → ∀ y ∈ D, Cv x y → CvJet n f x g y) :
    Ev (∀ x ∈ D, dist (tape n g x) (tape n f x) ≤ ε) := /-impl-/ by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  obtain ⟨_, hm, _, hy, cv⟩ := s.slip_cv hx
  have j := h _ (hm.mono fun a => a.1) _ hy.1 cv
  exact (CvJet.of_slip (.all hp) (.fixed j.reg cv)).tape_dist_le (.of_slip hq j) he

end Cyl

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]

theorem CvJet.of_tape_dist {f : E → F} {g : ℋ (E → F)} {D : Set E}
    (hd : IsClosed D) (hf : COn n f D) (hg : Ev (COn n g D))
    (hn : ∀ ε > 0, Ev (∀ x ∈ D, dist (tape n f x) (tape n g x) ≤ ε))
    {x : ℋ E} {y : E} (hx : Cv x y) (he : Ev (x ∈ D)) :
    CvJet n g x f y := /-impl-/ by
  have a := hf y (hx.mem_closed hd he)
  have ct : Cv (tape n g x) (tape n f y) :=
    ((CvJet.fixed a hx).tape_lim_of_le le_rfl).congr_uniformity
      (Metric.uniformity_basis_dist_le.tendsto_right_iff.mpr fun ε hε => by
        evt [he, hn ε hε] with he h
        exact h _ he)
  exact ⟨.of_ev (by evt [he, hg]; exact hg _ he), a,
    fun w hw => tendsto_pi_nhds.mp ct ⟨w, by exact_mod_cast hw⟩⟩

theorem tape_dist_le_iff {f g : E → F} {x y : E} {ε : ℝ} (he : 0 ≤ ε) :
    dist (tape n f x) (tape n g y) ≤ ε ↔
      ∀ w : List ι, w.length ≤ n → dist (pds w f x) (pds w g y) ≤ ε := by
  rw [dist_pi_le_iff he]
  exact ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
