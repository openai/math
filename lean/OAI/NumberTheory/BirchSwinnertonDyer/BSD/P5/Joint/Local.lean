module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CrisCompatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.LocalY

/-! # Local multiplicity endpoint

The opening-increment formula, including arbitrary complex idempotents
on geometric primary coefficients. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open MeasureTheory P4 OpenPort Relative Common
open scoped TensorProduct

variable (B : Basin) {S : Finset Nat.Primes} {p : Nat.Primes}
  (hs : Guarded S) (hp : p ∉ S)
  {i : Precision.Index} {φ φ' : ℂ → ℝ}
include hp

theorem geo_increment {Y : GS ℚ} [Y.IsSplitSemiAV]
    (hy : Entry S Y.primary)
    {σ : ℝ} (he : Y.EulerCompatible σ) (hc : Y.CrisCompatible p)
    {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b)
    (ha : Plots i (entryProj (analytic B S hs) hy b) φ)
    (ha' : Plots i (entryProj (analytic B (insert p S)
      (hs.subset (Finset.subset_insert ..))) (hy.subset (Finset.subset_insert ..)) b) φ') :
    φ' =ᵐ[volume] fun z => φ z + 2 * Real.log ‖(Y.projEuler b).D p z‖ := by
    have H := geo_incrementY (i := i) (φ := φ) (φ' := φ') (Invariant.Datum.trivial B)
      hs hp hy he hc hb
    rw [Invariant.Datum.trivial_degree, mul_one] at H
    unfold analytic at ha ha'
    rw [← Invariant.analyticY_trivial] at ha ha'
    exact H ha ha'

open Polynomial in
theorem circle_increment
    (hy : Entry S Primary.tate.gauss)
    (hodd : p.val ≠ 2)
    (E : Euler Nat.Primes)
    (he : E p = X - C ((ZMod.χ₄ p.val : ℂ) / p.val))
    (ha : Plots i (𝟙 ((analytic B S hs).obj ⟨_,hy⟩)) φ)
    (ha' : Plots i (𝟙 ((analytic B (insert p S)
      (hs.subset (Finset.subset_insert ..))).obj ⟨_,hy.subset (Finset.subset_insert ..)⟩)) φ') :
    φ' =ᵐ[volume] fun z => φ z + 2 * Real.log ‖E.D p z‖ := by
    have H := circle_incrementY (i := i) (φ := φ) (φ' := φ') (Invariant.Datum.trivial B)
      hs hp hy hodd E he
    rw [Invariant.Datum.trivial_degree, mul_one] at H
    unfold analytic at ha ha'
    rw [← Invariant.analyticY_trivial] at ha ha'
    exact H ha ha'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
