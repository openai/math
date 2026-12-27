module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Equality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.GenericAlphabet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Ear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark.Stamp

/-!
# Calibration and prices on saturation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Skylark Patterns Site
open P3.Spec Probe _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

variable {S : Type} [SemilatticeInf S] [OrderBot S]
variable (D : (Pattern.kit S).RealDim)

/-- Reader fields on the saturated pattern site. -/
abbrev ear : Ear S where
  P := _
  L := gAlphabet (fields D).up.quiet
  hear s := signal ((fields D).up.alg s)

theorem echoes {v : S → ℝ} (hd : Law v D.δ) : (ear D).Echoes v D.δ := by
  have h : (fields D).up.Calibrated v := hd.calibrated.up
  refine ⟨rfl, fun s t => (signal_intersect ..).mpr (h.inf s t),
    fun s Z _ _ => (signal_info ..).trans ((h.width s).info_eq Z), ?_, ?_⟩
  · intro s
    let p := (fields D).up.alg s
    let q := (fields D).up.quiet
    refine ⟨forget₂ Laurent.Ab _ ⋙ p.groupCoeff q,
      Functor.whiskerLeft _ (p.groupIncl q), inferInstance, inferInstance, fun M => ?_⟩
    exact ⟨inferInstanceAs (Mono (p.group q M).arrow), (p.group q M).image_arrow⟩
  · intro U
    constructor
    · obtain ⟨x, _, hx, e⟩ := universal_up D U
      exact ⟨_, x, hx, e.symm⟩
    · rintro a ⟨T, x, hx, rfl⟩
      rw [← gain_eq, ← Fields.gain_up]
      exact (fields D).up.price_le_gain (x := x) hx

theorem stamped_ear : (ear D).Stamped D.δ := stamped D

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
