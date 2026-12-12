module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TranslateBasis
import all OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.GapCertificate
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.GapCertificate
import all OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitSeparation

/-!
# Adding explicit bounds to Seeds

Adapting/extracting the proofs of Seeds (`byCards`, `seeds`), in
particular relying on finite results there;
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open ArithmeticOrbits.InsertionMatch OAI.NumberTheory.Transcendence.IteratedPeriods OrbitBounds
open OAI.NumberTheory.Transcendence.PeriodRelations.Orbit (spanCap)

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "O" => ℤ_[2]

lemma cuttings {Γ : Subgroup (GL I O)} {v} {a b}
    (h : Separated (OrbitBounds.orbit Γ v) a b)
    (l : b * Fintype.card I < a + b) :
    DyadicSpan (fun g : Γ => g.val.val *ᵥ v)
      (spanCap (Fintype.card I) (2^a) + (2^(a+b))^Fintype.card I) := by
  obtain ⟨S,u,m,r⟩ := exists_summand_of_separated h l
  refine ⟨S,(2^(a+b))^S.s.card, ⟨by positivity,fun t => m _ ⟨t,rfl⟩,fun _ z => ?_⟩,
    le_trans (Nat.pow_le_pow_right (by positivity) S.s.card_le_univ) (Nat.le_add_left ..),
    u.mono (Nat.le_add_right ..)⟩
  have y := scaled_mem_orbitSpan (fun _ => m _) r z
  push_cast at y ⊢
  exact y

@[expose] public def yieldBound (n c u : ℕ) :=
  spanCap n (u^(c*n)) + (u^(c*n+c))^n

variable {G : Type*} [Group G] (ρ : G →* GL I O)

public theorem outlook {c r T} (hc : 1 ≤ c) (hr : 1 ≤ r) (ht : horizon I c ≤ T) :
    DyadicSpan (fun g (p : I × I) => (ρ g).val p.1 p.2)
      (yieldBound (Fintype.card (I × I)) c (2^r)) ∨
    ∃ A : Card ρ.range, r ≤ A.r ∧ Win c T A := by
  let a := c * Fintype.card (I × I)
  by_cases e : Separated (OrbitBounds.orbit (ρ.range.map board) dot) (a*r) (c*r)
  · left
    rw [yieldBound, ←pow_mul, mul_comm r, ←pow_mul (2 : ℕ) r, mul_comm r, add_mul]
    refine sod_via (cuttings e ?_) ?_
    · rw [mul_right_comm]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hc hr)
    ext
    constructor
    · rintro ⟨⟨_,_,⟨t,rfl⟩,rfl⟩,rfl⟩
      exact ⟨t⁻¹,funext fun ⟨i,j⟩ => by simp only [map_inv]; exact (dualTensorRep_on_identity ..).symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨⟨_,_,⟨t⁻¹,rfl⟩,rfl⟩,funext fun ⟨i,j⟩ => ?_⟩
      change ((board (ρ t⁻¹)).val *ᵥ dot) (i,j) = _
      rw [dualTensorRep_on_identity, map_inv, inv_inv]
  · right
    obtain ⟨_,ge,_,v⟩ := exists_orbitCodePair_of_not_separated hr (by omega : 0 < a+c) e
    obtain ⟨A,eq,w⟩ := exists_matrixCode hc ht v
    exact ⟨A,ge.trans_eq eq.symm,w⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
