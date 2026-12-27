module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Handoff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.Parallel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.AV

/-!
# The smooth proper terms in the comparison
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open CategoryTheory AlgebraicGeometry Filter
open BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace

theorem oneCount_impl : OneCount := by
  intro K _ _ _ X f _ _ v
  obtain ⟨n,hn⟩ := count_constant f v
  exact ⟨n, fun Y g hs hp h k _ _ e S h' s =>
    hn k S h' ⟨Y,g,hs,hp,h,e,s⟩⟩

attribute [local instance] Complete.proper Complete.geom smooth_z

theorem picStep_impl : PicStep := by
  intro K _ _ _ Z A a ℓ _ V W ha h hv hw
  obtain ⟨_,_,_⟩ := ha
  exact hv.unique (h.transport hw)

private theorem expands_of_print
    {K : Type} [Field K] [NumberField K] [Places K]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} [Smooth f] [IsProper f]
    {δ extra} (d : ℕ)
    (h : ∀ V, Reps f ℓ V →
      (∀ᶠ v : FPlace K in cofinite, Printed V v d (δ v.toPrime)) ∧ extra (V 2)) :
    Expands (standard K) ℓ f δ extra := by
  obtain ⟨V,R⟩ := exists_reps f ℓ
  refine ⟨fun i => ⟨V i, R i⟩, fun H1 H2 h₁ h₂ => ⟨pure_of_computes h₂, ?_⟩⟩
  let W (i : ℕ) := if i = 1 then H1 else if i = 2 then H2 else V i
  have hw : Reps f ℓ W := by
    intro i
    unfold W
    split_ifs <;> subst_vars
    · exact h₁
    · exact h₂
    · exact R i
  obtain ⟨P,E⟩ := h W hw
  refine ⟨?_, E⟩
  have e1 : W 1 = H1 := by rfl
  have e2 : W 2 = H2 := by rfl
  rw [← e1, ← e2]
  exact print_error (δ := fun v => δ v.toPrime) P

theorem traceStep_impl (K : Type) [Field K] [NumberField K] [Places K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : TraceStep (standard K) ℓ := by
  constructor
  · intro d Z
    refine expands_of_print d fun V R => ⟨base_print Z R, ?_⟩
    rintro rfl
    exact (base_print Z R).mono fun v P => P.curve
  · intro A a ha
    obtain ⟨_,_,_⟩ := id ha
    exact expands_of_print A.dim fun V R =>
      ⟨(av_print ha R).mono fun v h => h.1, (av_print ha R).mono fun v h => h.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
