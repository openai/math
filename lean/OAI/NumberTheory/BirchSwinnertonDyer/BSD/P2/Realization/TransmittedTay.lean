module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JetsTransmitter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GlobalAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.LiftImpl

/-!
# Taylor rectangular extensions
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory
open SharedCat Log Box
open P3 Marker

variable (R : Realization) [R.World] (x : ℝ) (u : Ori) (t : Qbar) (s : ℝ)

structure TaylorSignal {d : Pole} (T : R.Transmitter x d) : Prop where
  unary : T.unary.motion = (R.ops x).tay u t s
  -- Integral labels: output zero iff input belongs to the jet.
  kernel {D E} (h : Owes x d D E) {V : R.sat.C} (z : (R.labels D ℤ : R.sat.RAb) V) :
    (R.readLabel (T.app D E h)).app EW.Z z = 0 ↔
      ((R.markerJet D x u t s).up.group R.q.up ℤ).part ((R.labels D ℤ).arrow z)
  -- Input − output belongs to the jet at target.
  residual {D E} (h : Owes x d D E) {V : R.sat.C} (z : (R.labels D ℤ : R.sat.RAb) V) :
    ((R.markerJet E x u t s).up.group R.q.up ℤ).part
      ((R.labels D ℤ).arrow z -
        (R.labels E ℤ).arrow ((R.readLabel (T.app D E h)).app EW.Z z))

theorem exists_taylorSignal :
    ∃ T : R.Transmitter x (u.tiny t), R.TaylorSignal x u t s T := by
  exact (by
    obtain ⟨T,h⟩ := LiftImpl.signal (GlobalImpl.tiny_split R x u t s)
    have e (D) : R.jobField D x {(u.index t,s)} = R.markerJet D x u t s := by
      rw [jobField, Finset.inf_singleton]
      exact inf_eq_right.mpr (R.jetAt_le_rect ..)
    refine ⟨T, ?_, ?_, ?_⟩
    · rw [ops_eq]
      exact h.unary.unique (GlobalImpl.tay_factors R x u t s)
    · intro D E l V z; rw [← e]; exact h.kernel l z
    · intro D E l V z; rw [← e]; exact h.residual l z)

def transmitTay : R.Transmitter x (u.tiny t) :=
  (R.exists_taylorSignal x u t s).choose

theorem transmitTay_spec : R.TaylorSignal x u t s (R.transmitTay x u t s) :=
  (R.exists_taylorSignal x u t s).choose_spec

variable {R x u t s}

theorem TaylorSignal.relax {d e} {T : R.Transmitter x d}
    (h : R.TaylorSignal x u t s T) (l : d ≤ e) : R.TaylorSignal x u t s (T.relax l) where
  unary := by rw [Transmitter.unary_relax, Sat.relax_motion, h.unary]
  kernel a := h.kernel (a.of_le l)
  residual a := h.residual (a.of_le l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
