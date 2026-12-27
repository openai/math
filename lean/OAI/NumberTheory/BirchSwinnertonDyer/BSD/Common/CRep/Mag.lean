module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagFlow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MagImpl

/-!
# Relative cohomology: amplitude and sizes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep
open Function

variable {S : Finset Nat.Primes}

section
variable {A : Type} [CommRing A] (M : CRep A (GalS ℚ S))

structure PrFinite : Prop where
  finite (i) : Finite (M.plusH i)
  pr : Finite M.Pr
  amp (i) : i ≠ 1 → i ≠ 2 → Subsingleton (M.plusH i)
  card : Nat.card M.Pr = Nat.card M * Nat.card (M.plusH 2)

theorem prFinite [Finite M] [DiscreteTopology M] (adm : Admissible S M) :
    M.PrFinite := by
  exact ⟨M.finite_plusH adm, M.finite_pr adm, M.plus_amp adm, M.plus_euler adm⟩

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
local notation "r" => Ref.canon ℚ

/-- Away from one exceptional finite place, any finite-place H²
data come from an archimedean-relative class. -/
lemma exists_plus_away [DiscreteTopology M] (h : Admissible S M)
    (p : S) (y : ∀ q : S, (M.loc r (SPlace.rat q q.prop)).H 2) :
    ∃ d : M.plusH 2, ∀ q : S, q ≠ p →
      homologyMap (M.locAt r (SPlace.rat q q.prop)) 2
        (homologyMap (mappingFiber.π M.toLeft) 2 d) = y q := by
  exact M.exists_plus_away_impl h p y

end

variable {p : Nat.Primes} (M : CRep ℤ_[p] (GalS ℚ S))
  [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M]

open Module hiding Finite
local notation "R" => ℤ_[p]

structure PrRank : Prop where
  fg (i) : Module.Finite R (M.plusH i)
  pr : Module.Finite R M.Pr
  amp (i) : i ≠ 1 → i ≠ 2 → Subsingleton (M.plusH i)
  rank : finrank R M.Pr = finrank R M + finrank R (M.plusH 2)
  ok : M.PrOK ↔ Finite (M.plusH 2)
  finite_mod (n) : Finite (M.modPow n).Pr
  gap (n) : M.gapPr n = alog p (ModPow p n (M.plusH 2))
  count (n) : alog p (M.modPow n).Pr = n * finrank R M + M.gapPr n
  criterion {n} : M.gapPr n < n ↔ M.PrOK ∧ M.shortfall < n
  small {n} : M.gapPr n < n → M.gapPr n = M.shortfall

theorem prRank [Module.Free R M] (hp : p ∈ S) : M.PrRank := by
  exact ⟨M.fg_plus hp, M.fg_pr hp, M.window_plus hp, M.rank_pr hp,
    M.ok_pr hp, M.finite_pr_mod hp, M.gap_pr hp, M.count_pr hp,
    M.criterion_pr hp, M.small_pr hp⟩


end BSD.Common.CRep

namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory

variable {A : Type} [CommRing A] {S : Finset Nat.Primes}
  {M N : CRep A (GalS ℚ S)}

def prCongr (e : M ≅ N) : M.Pr ≃ₗ[A] N.Pr :=
  .ofLinearMap e.hom.pr e.inv.pr
    (LinearMap.ext fun z => Subtype.ext (funext fun g =>
      congrArg (fun f => f (z.val g)) e.inv_hom_id))
    (LinearMap.ext fun z => Subtype.ext (funext fun g =>
      congrArg (fun f => f (z.val g)) e.hom_inv_id))

lemma prCongr_apply (e : M ≅ N) (z : M.Pr) (g) : (prCongr e z).val g = e.hom (z.val g) := rfl

variable {p : Nat.Primes}
  {X Y : CRep ℤ_[p] (GalS ℚ S)}
  [Module.Finite ℤ_[p] X] [IsModuleTopology ℤ_[p] X]
  [Module.Finite ℤ_[p] Y] [IsModuleTopology ℤ_[p] Y]

lemma gapPr_congr (rk : Module.finrank ℤ_[p] X = Module.finrank ℤ_[p] Y)
    {n} (e : X.modPow n ≅ Y.modPow n) :
    X.gapPr n = Y.gapPr n := by
  rw [gapPr,gapPr,rk]
  unfold alog
  rw [Nat.card_congr (prCongr e).toEquiv]

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
