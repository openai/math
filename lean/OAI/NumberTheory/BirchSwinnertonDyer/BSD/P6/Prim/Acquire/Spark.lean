module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire.Clamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.CM
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Endo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
import Mathlib.LinearAlgebra.Span.TensorProduct

/-!
# Reading complex multiplication on periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire

open Common
open Nat (Primes)

open CategoryTheory Module
open scoped ComplexConjugate
structure Spark (E : EC ℚ) where
  v : E.LieOver ℂ
  ne : v ≠ 0
  stable : (Complex.conjAe.restrictScalars ℚ) • v = v
  period : E.expOver ℂ v = 0

variable {E : EC ℚ} (r : Spark E)

lemma spark (E : EC ℚ) : Nonempty (Spark E) := by
  have : Nontrivial E.realLattice := nontrivial_of_finrank_pos
    (R:=ℤ) (by rw [GS.finrank_realLattice_av,E.dim_eq_one]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : E.realLattice)
  refine ⟨(E.realToBetti v).val, ?_, E.conj_lieExtend_real _, (E.realToBetti v).prop⟩
  intro h
  exact hv (E.realToBetti_injective (by rw [map_zero]; exact Subtype.ext h))

namespace Spark

def grid : Submodule ℤ ℂ :=
  E.betti.comap ((LinearMap.toSpanSingleton ℂ _ r.v).restrictScalars ℤ)

lemma mem_grid {x : ℂ} : x ∈ r.grid ↔ E.expOver ℂ (x • r.v) = 0 := .rfl

lemma scale (x : E.LieOver ℂ) : ∃ a : ℂ, a • r.v = x := by
  apply Submodule.mem_span_singleton.mp
  rw [(finrank_eq_one_iff_of_nonzero (K:=ℂ) _ r.ne).mp _]
  · trivial
  rw [GS.finrank_lieOver,GS.finrank_lie,E.dim_eq_one]

private def spin : ℂ ≃ₗ[ℂ] E.LieOver ℂ :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ r.v)
    ⟨fun _ _ h => smul_left_injective ℂ r.ne h, r.scale⟩

open scoped Analytic

private theorem discrete : DiscreteTopology r.grid := by
  let e := (r.spin.restrictScalars ℝ).toContinuousLinearEquiv
  change DiscreteTopology (ZLattice.comap ℝ E.betti e.toLinearMap)
  infer_instance

attribute [local instance] discrete

private theorem lattice : IsZLattice ℝ r.grid := by
  let e := (r.spin.restrictScalars ℝ).toContinuousLinearEquiv
  change IsZLattice ℝ (ZLattice.comap ℝ E.betti e.toLinearMap)
  infer_instance

attribute [local instance] lattice

private lemma imag : ∃ x ∈ hull r.grid, x.im ≠ 0 := by
  by_contra! h
  have hk : Complex.I ∈ LinearMap.ker Complex.imLm := by
    have le : Submodule.span ℝ (r.grid : Set ℂ) ≤ LinearMap.ker Complex.imLm :=
      Submodule.span_le.mpr (fun _ hx => h _ (mem_hull hx))
    exact le (by rw [IsZLattice.span_top]; trivial)
  exact (show (1:ℝ) ≠ 0 from one_ne_zero) hk

private lemma rank : finrank ℚ (hull r.grid) = 2 := by
  unfold hull
  rw [Submodule.finrank_span_eq_finrank,ZLattice.rank ℝ,Complex.finrank_real_complex]

lemma sounding (h : CM E) : Sounding r.grid where
  one := r.mem_grid.mpr (by rw [one_smul]; exact r.period)
  stable := by
    intro x hx
    have := (E.conj_mem_betti _).mpr (show x • r.v ∈ E.betti from hx)
    rw [GS.smul_smul_lie,r.stable] at this
    exact this
  fg := Module.Finite.iff_fg.mp inferInstance
  rank := r.rank
  imag := r.imag
  scale := by
    unfold CM at h
    push Not at h
    obtain ⟨f,hf⟩ := h
    let g := f.mapOver qbarComplex
    obtain ⟨c,hc⟩ := r.scale (g.lie r.v)
    have hgc : g.lie = c • LinearMap.id := by
      apply LinearMap.ext; intro x
      obtain ⟨a,rfl⟩ := r.scale x
      rw [map_smul,←hc,smul_comm]; rfl
    refine ⟨c, ?_, ?_⟩
    · rintro n rfl
      apply hf n
      apply ends_ext qbarComplex
      change GS.NatHom.lie f = GS.NatHom.lie (n • 𝟙 _)
      erw [GS.zsmul_lie, GS.id_lie]
      rw [← Int.cast_smul_eq_zsmul Qa]
      apply (map_lie_scalar f qbarComplex _).mp
      rw [map_intCast]; exact hgc
    · intro x hx
      rw [mem_grid] at *
      rw [mul_smul]
      have : E.expOver ℂ (g.lie (x • r.v)) = 0 := by
        exact (g.app_exp _).symm.trans
          ((congrArg (g.app (.id ℂ)) hx).trans (map_zero _))
      rwa [hgc] at this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire.Spark
