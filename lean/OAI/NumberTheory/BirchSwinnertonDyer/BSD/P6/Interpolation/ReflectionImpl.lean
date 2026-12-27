module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open P4 Relative Fold P3 Paired Jensen
open _root_.CategoryTheory CategoryTheory P3 Vol Ban Depth
open scoped ComplexConjugate

variable {P : Probe} [P.Saturated]

variable (Q : Pair (EntCat (Ban ℝ P)) ℤ)

abbrev cx := Q.map (EntCat.complexify P)

lemma pivot_reflection (h : Strict Ban.rank (cx Q))
    (s : Speed) (i : ℤ) (z : ℂ) :
    let f := (realize (cx Q) s).blocks.p i
    ld f (conj z) = ld f z := by
  have he := h.acts s .p i
  have hlink := Mirror.realized _ _ (Mirror.complexify (Q.blocks.p i)) he he z
  exact (hlink.det (((h.sector s).nuc i).pivot_eval z)).symm

lemma potential_reflection (h : Strict Ban.rank (cx Q)) (z : ℂ) :
    potential (cx Q) (conj z) = potential (cx Q) z := by
  simp only [potential,pot,pivots,pivot_reflection Q h]

open OpenPort

lemma reflection_aux (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)
    (Y : Primary) (hy : Entry S Y) (z : ℂ) :
    sectionPotential B S hs Y hy (conj z) = sectionPotential B S hs Y hy z := by
  let U : Entries S := ⟨Y,hy⟩
  let T := ((shortFleet B S hs).pair U).map (PMCat.entire _)
  have e : (analytic B S hs).obj U = cx T := by
    rw [analytic,analyticAdd_eq]
    rfl
  have h := (analytic_ready B S hs).strict U
  rw [e] at h
  rw [sectionPotential_eq_def,e,potential_reflection T h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
