module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RobustSingular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHFDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionAsCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Uniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Admissibility for robust propagation

Application of the criteria in Uniform to the hypotheses for robust convergence
(cf. [V], L2). This lets us invoke the wave evolution theory at level one
for both the reference and the singular equation; for a sufficiently regular
reference we also have `Ready` (for high-frequency transport).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open Wave Wave.HF Set

variable {ι : Type} [Fintype ι] {K : Scale} {I : ℋ (Set ℝ)}
variable {a : ℋ (LinearEq ι)} {L : LinearEq ι}

theorem Reference.ready {k : ℕ} (h : Reference k L) (hk : 25 ≤ k) (D : Set ℝ) :
    Ready L D := /-impl-/
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, h.smooth.lower (by exact_mod_cast hk),
    fun t _ => h.per t, fun x _ => h.good x⟩

theorem Reference.valid {k : ℕ} (h : Reference k L) (hk : 5 ≤ k) (s t : ℝ) :
    L.Valid .raw (Set.uIcc s t) 1 := /-impl-/ by
  -- Work on a slightly bigger interval in case `s = t`.
  let x := min s t - 1
  have hx : x < s := (sub_lt_self _ one_pos).trans_le (min_le_left ..)
  have ht : x < t := (sub_lt_self _ one_pos).trans_le (min_le_right ..)
  have hv : L.Valid .raw (Icc x (max s t)) 1 :=
    LinearEq.valid_of_COn ordConnected_Icc isCompact_Icc
      ⟨x, ⟨le_rfl, hx.le.trans (le_max_left ..)⟩, s, ⟨hx.le, le_max_left ..⟩, hx.ne⟩
      hk (fun y _ => h.smooth y trivial) (fun u _ => h.per u)
      (fun y _ => h.good y) (by norm_num) (by simp)
  exact hv.uIcc ⟨hx.le, le_max_left ..⟩ ⟨ht.le, le_max_right ..⟩

namespace Singular
variable (h : Singular K I a L)
include h

/-- A singular family on a window has moderate low admissibility costs
(in particular coercivity, principal time derivative and spatial Sobolev control). -/
theorem low : ∃ M : ℋ ℝ, K.Modt M ∧ Ev (a.Low I M) := /-impl-/ by
  obtain ⟨r, hr, ht⟩ := Construction.ticket_modt (D := slab I) h.cost.poly
  obtain ⟨M, hm, f⟩ := Construction.fare ι le_rfl hr
  have hs := Construction.safe h.window h.ref h.cost.per h.contrast
  exact ⟨M, hm, (f ht h.cost.smooth h.cost.per h.cost.symm hs).2.1⟩

theorem valid : Ev (a.Valid .raw I 1) := /-impl-/ by
  obtain ⟨_, -, hl⟩ := h.low
  evt [hl, h.window.interval, h.window.compact] with hl hi hc
  exact (hl.bounds hi hc .raw (by norm_num) (by norm_num)).valid

end Singular

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
