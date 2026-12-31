module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Statement
public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements

/-!
# The bench of a pressure feedback experiment

Hold the viscosity fixed. Vary the launch data and incoming flow together
and differentiate the resulting vorticity at the unperturbed data.
Under the size hypothesis, the observation interval lies within the
run interval. Vorticity fields that agree throughout the run therefore
give the same readings.
-/

open OAI.Analysis.VectorCalculus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Experiment.Bench

@[expose] public noncomputable section

open Set

variable {d : ℕ}

section

variable (B : Bench d)

/-- Regularity of the baseline flow with zero input. -/
def Reference : Prop :=
  Chamber.MildRegular 2 B.L (fun _ => B.ν) B.H 0 B.t₀ B.omega B.E

/-- The first variation of vorticity at fixed viscosity. Perturb the launch data
in direction `f` and the incoming flow in direction `g`. The quadratic term
lets us use the persistence theorem with the same first and second variations
of the launch data. Its derivative at zero vanishes. -/
def response (f : VF) (g : ℝ → Input d) : ℝ → VF :=
  fun t x => deriv
    (fun r : ℝ => B.run (B.omega + r • f + (r ^ 2 / 2) • f) (r • g) t x)
    0

end

/-! ## Time geometry -/

variable {B : Bench d} {M : ℝ}

abbrev child (B : Bench d) := Icc 0 B.E

instance (B : Bench d) : CompactSpace B.obs := isCompact_iff_compactSpace.mp isCompact_Icc
instance (B : Bench d) : CompactSpace B.times := isCompact_iff_compactSpace.mp isCompact_Icc

theorem continuous_down (B : Bench d) : Continuous B.down :=
  continuous_const.add (continuous_id.div_const _)

namespace Size

variable (h : B.Size M)
include h

theorem L : 0 < B.L :=
  (mul_pos (by norm_num) h.radius).trans_le h.box.1

theorem r : 0 < B.r :=
  (inv_pos.mpr (h.L.trans_le h.box.2)).trans_le h.aperture.1

lemma clock : IV.Age.Clock.Good B.n := h.n_ge

theorem E : 1 ≤ B.E := h.clock.one_lt_last.le

theorem E₀ : 0 ≤ B.E := zero_le_one.trans h.E

theorem span : B.t₀ ≤ B.E :=
  h.early.le.trans h.E

theorem observe : B.obs ⊆ B.times :=
  Icc_subset_Icc_left h.early.le

theorem maps : MapsTo B.down B.child B.obs := by
  simpa only [IV.Age.Clock.dn_zero, h.clock.dn_last] using!
    (h.clock.dn_strict.monotone.mapsTo_Icc (a := 0) (b := IV.Age.Clock.last B.n))

theorem maps' : MapsTo B.down B.child B.times := h.maps.mono_right h.observe

lemma unit : Icc 0 1 ⊆ B.child := Icc_subset_Icc_right h.E

end Size

/-! ## Changing histories outside the span -/

section
variable {ε δ N : ℝ}

variable {w w' : ℝ → VF}

lemma inside_congr (h : B.Size N) (he : EqOn w w' B.times) (c) :
    EqOn (B.inside c w) (B.inside c w') B.child :=
  fun _ hs => by rw [inside, inside, he (h.maps' hs)]

lemma outside_congr (h : B.Size N) (he : EqOn w w' B.times) :
    EqOn (B.outside w) (B.outside w') B.obs :=
  fun _ ht => by rw [outside, outside, he (h.observe ht)]

lemma Leak.mono (hw : B.Leak w ε) (le : ε ≤ δ) : B.Leak w δ :=
  fun t ht y hy => (hw t ht y hy).trans le

lemma Leak.congr (hw : B.Leak w ε) (h : B.Size N) (he : EqOn w' w B.times) :
    B.Leak w' ε :=
  fun _ ht _ hy => by rw [he (h.observe ht)]; exact hw _ ht _ hy

end

end

end OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Experiment.Bench
