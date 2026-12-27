module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.LiftImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlobalImpl

/-! Integral frequency splitting. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P3.Marker

theorem freq_split (R : Realization) [R.World] (D : R.Rect) (x : ℝ) (u : Ori) (s : ℝ)
    {U} {z : R.q.up.W ℤ U} (hz : (R.labels D ℤ).part z) :
    ∃ y, ((R.markerJet D x u.flip 0 (u.aperture-s)).up.group R.q.up ℤ).part y ∧
      ((R.markerJet D x u 0 s).up.group R.q.up ℤ).part (z-y) := by
  exact (by
    obtain ⟨T,h⟩ := LiftImpl.signal (GlobalImpl.tiny_split R x u 0 s)
    obtain ⟨z,rfl⟩ := (Subobject.part_apply ..).mp hz
    have e (v : Ori) (t) : R.jobField D x {(v.index 0,t)} = R.markerJet D x v 0 t := by
      rw [jobField, Finset.inf_singleton]
      exact inf_eq_right.mpr (R.jetAt_le_rect ..)
    have p : Owes x (u.tiny 0) D D := ⟨by simp, fun _ _ => le_rfl⟩
    rw [← e, ← e]
    exact ⟨_, h.hit p z, h.residual p z⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
