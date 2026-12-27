module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CrisCompatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import Mathlib.Analysis.Analytic.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Applications

/-! # Local multiplicity endpoint on invariant subquotients

Length and opening-increment formulas, including arbitrary complex
idempotents on geometric coefficients.  -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open MeasureTheory P4 Relative Common Germ SharedCat Limits Invariant Delta
open scoped TensorProduct

variable {B : Basin} (d : Datum B) {S : Finset Nat.Primes} {p : Nat.Primes}
  (hs : Guarded S) (hp : p ∉ S)
  {i : Precision.Index} {φ φ' : ℂ → ℝ}
include hp

theorem geo_incrementY {Y : GS ℚ} [Y.IsSplitSemiAV]
    (hy : Entry S Y.primary)
    {σ : ℝ} (he : Y.EulerCompatible σ) (hc : Y.CrisCompatible p)
    {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b)
    (ha : Plots i (entryProj (analyticY d S hs) hy b) φ)
    (ha' : Plots i (entryProj (analyticY d (insert p S)
      (hs.subset (Finset.subset_insert ..))) (hy.subset (Finset.subset_insert ..)) b) φ') :
    φ' =ᵐ[volume] fun z => φ z + 2 * d.degree * Real.log ‖(Y.projEuler b).D p z‖ := by
  let := padicComplex p
  obtain ⟨_,t,-⟩ := Geo.fits hc
  rw [← Geo.weft_eq] at ha ha'
  exact (Geo.tallies he hc hb).increment d hs hp hy t ha ha'

open Polynomial in
theorem circle_incrementY
    (hy : Entry S Primary.tate.gauss)
    (hodd : p.val ≠ 2)
    (E : Euler Nat.Primes)
    (he : E p = X - C ((ZMod.χ₄ p.val : ℂ) / p.val))
    (ha : Plots i (𝟙 ((analyticY d S hs).obj ⟨_,hy⟩)) φ)
    (ha' : Plots i (𝟙 ((analyticY d (insert p S)
      (hs.subset (Finset.subset_insert ..))).obj ⟨_,hy.subset (Finset.subset_insert ..)⟩)) φ') :
    φ' =ᵐ[volume] fun z => φ z + 2 * d.degree * Real.log ‖E.D p z‖ := by
  let := padicComplex p
  obtain ⟨_,t,-⟩ := Circ.fits p
  refine (Circ.tallies hodd E he).increment (i := i) d hs hp hy t ?_ ?_
  · rw [map_one]; exact ha
  · rw [map_one]; exact ha'

theorem geo_lengthY {Y : GS ℚ} [Y.IsSplitSemiAV]
    (hy : Entry S Y.primary)
    {σ : ℝ} (he : Y.EulerCompatible σ) (hc : Y.CrisCompatible p)
    {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b)
    (i : Precision.Index) (D : Disk) :
    erk (diskMap i D (entryProj (localPair d S hs p hp) hy b) 2) =
      ENNReal.ofReal (2 * d.degree *
        ∑ᶠ z ∈ D.set, (analyticOrderNatAt ((Y.projEuler b).D p) z : ℝ)) := by
  let := padicComplex p
  obtain ⟨_,t,-⟩ := Geo.fits hc
  rw [← Geo.weft_eq]
  exact (Geo.tallies he hc hb).mass d hs hp hy t i D

theorem geo_vanishY {Y : GS ℚ} [Y.IsSplitSemiAV]
    (hy : Entry S Y.primary)
    {σ : ℝ} (he : Y.EulerCompatible σ) (hc : Y.CrisCompatible p)
    (i : Precision.Index) (D : Disk) :
    IsZero (diskObj i D ((localPair d S hs p hp).obj ⟨_, hy⟩) 2) ↔
      d.degree = 0 ∨ ∀ z ∈ D.set, Y.euler.D p z ≠ 0 := by
  let := padicComplex p
  obtain ⟨_,t,-⟩ := Geo.fits hc
  rw [← he.proj_one]
  exact (Geo.tallies he hc .one).vanish d hs hp hy t i D

open Polynomial in
theorem circle_lengthY
    (hy : Entry S Primary.tate.gauss)
    (hodd : p.val ≠ 2)
    (E : Euler Nat.Primes)
    (he : E p = X - C ((ZMod.χ₄ p.val : ℂ) / p.val))
    (i : Precision.Index) (D : Disk) :
    elen (diskObj i D ((localPair d S hs p hp).obj ⟨_, hy⟩) 2) =
      ENNReal.ofReal (2 * d.degree *
        ∑ᶠ z ∈ D.set, (analyticOrderNatAt (E.D p) z : ℝ)) := by
  let := padicComplex p
  obtain ⟨_,t,-⟩ := Circ.fits p
  exact (Circ.tallies hodd E he).length d hs hp hy t i D

open Polynomial in
theorem circle_vanishY
    (hy : Entry S Primary.tate.gauss)
    (hodd : p.val ≠ 2)
    (E : Euler Nat.Primes)
    (he : E p = X - C ((ZMod.χ₄ p.val : ℂ) / p.val))
    (i : Precision.Index) (D : Disk) :
    IsZero (diskObj i D ((localPair d S hs p hp).obj ⟨_, hy⟩) 2) ↔
      d.degree = 0 ∨ ∀ z ∈ D.set, E.D p z ≠ 0 := by
  let := padicComplex p
  obtain ⟨_,t,-⟩ := Circ.fits p
  exact (Circ.tallies hodd E he).vanish d hs hp hy t i D

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
