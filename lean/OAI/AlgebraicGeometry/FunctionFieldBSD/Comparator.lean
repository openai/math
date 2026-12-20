module

-- Both modules prove stability of monomorphisms under cobase change.
-- Keep the same import order as Mathlib so the exported proofs agree.
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.Monomorphisms
public import OAI.AlgebraicGeometry.FunctionFieldBSD
public import Mathlib.Analysis.CStarAlgebra.Classes
import all OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors
import all OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FinishSurfaceProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.TateSurface

namespace OAI.ArithmeticGeometry.FunctionField

open CategoryTheory _root_.AlgebraicGeometry Filter MonoidalCategory MonObj
open scoped Topology

public theorem Comparator.birch_swinnerton_dyer :
    ∃ (P : Picard) (T : AllPrimes), ∀ B : Curve, ∃ _ : B.Good,
      letI : B.Generic := B.canonical
      ∃ (_ : B.Completions) (d : B.Degrees P),
        (∀ v : B.Place, v.Setup) ∧
        ∀ A : AV B.K, ∃ (R : Restrictions A) (V : ∀ M : Neron A, VolumeData M),
          Finite (Sha A R) ∧
          Module.Finite ℤ A.points ∧
          Finite A.tor ∧
          (∃ D F, Dual P A D F) ∧
          (∀ D F, Dual P A D F →
            A.rank = D.rank ∧
            (∃! h, NT d A D F h) ∧
            (∀ h, NT d A D F h → ∃! reg, Regulator A D h reg)) ∧
          Nonempty (Neron A) ∧
          (∃! pol, LocalPolynomials T A pol) ∧
          (∀ pol, LocalPolynomials T A pol → ∃ num den, Continuation pol num den) ∧
          ∀ D F, Dual P A D F →
          ∀ h, NT d A D F h →
          ∀ reg, Regulator A D h reg →
          ∀ pol, LocalPolynomials T A pol →
          ∀ num den, Continuation pol num den →
          ∀ M : Neron A,
            let f := L B num den
            let c : ℂ := formula A R D reg M (V M)
            Meromorphic f ∧
            meromorphicOrderAt f 1 = A.rank ∧
            c ≠ 0 ∧ Tendsto (fun s => f s / (s - 1)^A.rank) (𝓝[≠] 1) (𝓝 c) := by
  obtain ⟨P, T, h⟩ := OAI.ArithmeticGeometry.FunctionField.birch_swinnerton_dyer
  refine ⟨P, T, fun B => ?_⟩
  obtain ⟨good, base⟩ := h B
  refine ⟨good, ?_⟩
  let : B.Generic := B.canonical
  obtain ⟨completions, d, setup, all⟩ := base
  refine ⟨completions, d, setup, fun A => ?_⟩
  obtain ⟨R, V, r⟩ := all A
  exact ⟨R, V, r.sha, r.mw, r.torsion, r.dual, r.heights, r.neron,
    r.polynomials, r.rational, r.leading⟩

public theorem Comparator.tate_divisors_surface :
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleQ f Ω T h) =
      {x | T.pullQ (galMap f (geometric k Ω)) x = x} :=
  OAI.ArithmeticGeometry.FunctionField.tate_divisors_surface

open OAI.AlgebraicGeometry.FunctionFieldBSD
open StatementComparison StatementComparison.TateForDivisors

public theorem Comparator.tate_divisors_surface_integral :
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleZ f Ω T h) =
      {x | T.pullZ (galMap f (geometric k Ω)) x = x} := by
  refine ⟨picard, fun ℓ _ => ⟨kummer ℓ, ?_⟩⟩
  intro k _ _ X f _ p d Ω _ _ _ h
  have := isProjective p
  have := IsProjective.isProper f
  let Y := bundle f
  let c := toGeo Y Ω
  have s := @Mu.conclusion_surface Mu.SurfaceStrong.functionBSD Mu.HOne.functionBSD
    HS.functionBSD.{0} Mu.Descent.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    k Ω _ _ _ _ _ Y _ _ d _ c ℓ _ h
  refine crit _ (fun g => (kummer ℓ).pullZ (Mu.galMap c g))
    (fun S => Mu.cycleZ ℓ c h S) (fun _ _ => rfl)
    (s.cycleZ {Mu.geometric k Ω} (Set.mem_singleton _)) _ ?_ ?_
  · intro v hv
    have e : galMap f (geometric k Ω) = Mu.galMap c (geometric k Ω) := gal Y _
    rw [e]
    exact hv _
  · intro v hv g hg
    obtain rfl := Set.mem_singleton_iff.mp hg
    rw [← gal]
    exact hv

end OAI.ArithmeticGeometry.FunctionField
