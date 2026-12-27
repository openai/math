module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.MetricSpace.Perfect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields

/-!
# Identifying coefficient fields with ℂ
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Cardinal

/-- Abstract comparison compatible with the chosen prolongations. -/
structure Warp (p : Nat.Primes) where
  iso : AlgebraicClosure ℚ_[p] ≃+* ℂ
  compat (x : AlgebraicClosure ℚ) : iso ((ratPlace p).prolong x) = qbarComplex x

namespace Warp

variable {p : Nat.Primes}

def base (j : Warp p) : ℚ_[p] →+* ℂ :=
  j.iso.toRingHom.comp (algebraMap _ _)

theorem mk_padic (p : Nat.Primes) : #ℚ_[p] = 𝔠 := by
  apply le_antisymm
  · obtain ⟨i⟩ := Plate.padic_emb p
    exact (mk_le_of_injective i.injective).trans mk_complex.le
  · have h : Perfect (Set.univ : Set ℚ_[p]) := by
      exact ⟨isClosed_univ, fun x _ => by simpa [AccPt] using (inferInstance : (nhdsWithin x {x}ᶜ).NeBot)⟩
    obtain ⟨f,_,_,hf⟩ := h.exists_nat_bool_injection Set.univ_nonempty
    simpa [mk_arrow] using mk_le_of_injective hf

instance (p : Nat.Primes) : Nonempty (Warp p) := by
  have eq : #(AlgebraicClosure ℚ_[p]) = 𝔠 := by
    apply le_antisymm
    · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
        (max_le (mk_padic p).le aleph0_lt_continuum.le)
    · rw [← mk_padic p]
      exact mk_le_of_injective (algebraMap _ _).injective
  obtain ⟨j⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (eq.symm ▸ aleph0_lt_continuum) (Cardinal.eq.mp (eq.trans mk_complex.symm))
  have := Plate.countable_Qbar
  obtain ⟨σ,h⟩ := Plate.complex_conjugate_embeddings
    (j.toRingHom.comp (ratPlace p).prolong.toRingHom) qbarComplex.toRingHom
    (RingHom.injective _) (RingHom.injective _)
  exact ⟨j.trans σ,h⟩

end Warp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
