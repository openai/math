module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PolarisCompass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scalar

/-!
# Archimedean comparison and Lie charts in a pool

Switch to cCol/cRow, the coordinates with the sector scalar structure.
On simple beads this just invokes the CM scalar identification.
We also deduce these results on pools.

In particular:

* Any complex equation of the F⁰ gives a row killing F, thus a row on J.
* A complex Betti column lands in F if and only if it belongs to the F⁰.
* For any chart, J splits into coordinates,
  reading exactly the chosen coordinates on complex Betti columns.

All these coordinates are jointly tame and supported — see
Complex and Pack.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Pack

variable {C : Context} (B : Bead C) (P : Pool C) (V : Primary)

namespace Bead

lemma toCol (x : V.obj.ι → ℂ) : B.graphCol V x = B.cCol V x := by
  simp only [graphCol, cCol, graph_eq]

lemma toRow (r : V.obj.ι → ℂ) : B.graphRow V r = B.cRow V r := by
  simp only [graphRow, cRow, graph_eq]

end Bead

namespace Pool

section Equations

variable {r : V.obj.ι → ℂ} (hr : ∀ x ∈ V.obj.archFil, r ⬝ᵥ x = 0)
include hr

lemma arch_zero :
    (P.incF V).real ≫ P.cRow V r = 0 := by
  refine ((P.has_incF V).real.comp (P.has_cRow V r)).eq_of_eq ((armedReal C).sep P) .zero (fun n => ?_)
  rw [← Bead.toRow]
  exact (P.trial n).graphBound V r hr

lemma arch_through :
    (P.projJ V).real ≫ (P.incJ V).real ≫ P.cRow V r = P.cRow V r := by
  refine ((P.has_projJ V).real.comp ((P.has_incJ V).real.comp (P.has_cRow V r))).eq_of_eq
    ((armedReal C).sep P) (P.has_cRow V r) (fun n => ?_)
  rw [← Bead.toRow]
  exact ((P.trial n).graphBound V).through hr

lemma arch_read (x : V.obj.ι → ℂ) :
    (P.cCol V x ≫ (P.projJ V).real) ≫ ((P.incJ V).real ≫ P.cRow V r) = P.cMass (r ⬝ᵥ x) := by
  rw [Category.assoc, P.arch_through V hr, cCol_cRow]

end Equations

lemma cMass_nonzero {z : ℂ} (h : z ≠ 0) : P.cMass z ≠ 0 := by
  intro hz
  exact Bead.real_unit_active C (by
    rw [← P.cMass_one, ← mul_inv_cancel₀ h, ← P.cMass_mul, hz, Limits.zero_comp])

lemma arch_mem (x : V.obj.ι → ℂ) :
    x ∈ V.obj.archFil ↔ P.cCol V x ≫ (P.projJ V).real = 0 := by
  constructor
  · intro h
    refine ((P.has_cCol V x).comp (P.has_projJ V).real).eq_of_eq ((armedReal C).sep P) .zero (fun n => ?_)
    rw [← Bead.toCol]; exact (P.trial n).graphBlue V h
  · intro h
    obtain ⟨_, q, _, c⟩ := V.exists_archChart V.obj.archFil
    refine (c.mem x).mpr (funext fun i => ?_)
    change q i ⬝ᵥ x = 0
    by_contra hz
    exact P.cMass_nonzero hz (by rw [← P.arch_read V (fun _ => c.annihilates i), h, Limits.zero_comp])

section Chart

variable {ι : Type} [DecidableEq ι]
    {q : Matrix ι V.obj.ι ℂ} {u : Matrix V.obj.ι ι ℂ}
    (c : V.ArchChart V.obj.archFil q u)

include c

lemma arch_diagonal (i j : ι) :
    (P.cCol V (u.col i) ≫ (P.projJ V).real) ≫ ((P.incJ V).real ≫ P.cRow V (q j))
      = if i = j then 𝟙 _ else 0 := by
  rw [P.arch_read V (fun _ => c.annihilates j), c.dot]
  by_cases e : i = j
  · rw [ite_eq_left e.symm, ite_eq_left e, P.cMass_one]
  rw [ite_eq_right (Ne.symm e), ite_eq_right e, P.cMass_zero]

lemma arch_total [Fintype ι] :
    ∑ i, ((P.incJ V).real ≫ P.cRow V (q i)) ≫ (P.cCol V (u.col i) ≫ (P.projJ V).real)
      = 𝟙 _ := by
  refine (Patch.Has.sum Finset.univ (fun i _ =>
    ((P.has_incJ V).real.comp (P.has_cRow V (q i))).comp
      ((P.has_cCol V (u.col i)).comp (P.has_projJ V).real))).eq_of_eq
      ((armedReal C).sep P) (.id _) (fun n => ?_)
  simp only [← Bead.toRow, ← Bead.toCol]
  exact ((P.trial n).graphBound V).total (V.forecast_in C).rank c

end Chart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
