module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Layer
public import OAI.NumberTheory.EllipticRank.Inv.Lock.ClaimBatch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bank

/-- Budget readiness radius shrinking by factor F⁵ per layer. -/
theorem build_aux (W : Bank E) (n : ℕ) (C : P.Cabinet) (height : C.Height n)
    (u : ℕ) (big : P.s.T^300 ≤ u)
    (low : u * (P.s.F^5)^n ≤ P.s.R^20) :
    ∃ μ, ∃ x : State W, Tower C μ x u ∧ x.pot + u ≤ (P.s.R : ℝ)^20 := by
  induction n generalizing u C with
  | zero =>
    obtain ⟨x,h⟩ := W.begin
    exact ⟨_,x,Tower.zero height x (by pay [big]),by pay [h,low]⟩
  | succ n ih =>
    rw [pow_succ' _ n, ← mul_assoc] at low
    obtain ⟨μ,x,t,p⟩ := ih (C.trim n) (C.height_trim n) (u * P.s.F^5) (by pay [big]) low
    obtain ⟨z,b,ν,t'⟩ := t.layer height (by pay [p]) u big (by pay)
    exact ⟨ν,z,t',by pay [p,b.pot]⟩

/-- Tower up to any cabinet (J layers). -/
theorem build (W : Bank E) (C : P.Cabinet) :
    ∃ μ, ∃ x : State W, Tower C μ x ((P.s.F : ℝ)^5) ∧ x.pot ≤ (P.s.R : ℝ)^20 := by
  have e : (P.s.F^5)^P.s.J = P.s.R^5 := by
    rw [← pow_mul,mul_comm, pow_mul]
    rfl

  obtain ⟨μ,x,t,p⟩ := W.build_aux _ C C.height_J (P.s.F^5) (by pay) (by rw [e]; pay)
  rw [Nat.cast_pow] at t
  exact ⟨μ,x,t,by pay [p]⟩

/-- Finish with one more stabilization, then nearly minimize in radius-zero ball. -/
theorem stabilize (W : Bank E) (C : P.Cabinet) (scores : Finset P.QueryBlock)
    (card : scores.card ≤ P.s.T^10) (probe : ∀ A ∈ scores, C.Probe A) :
    ∃ μ, ∃ x : State W, Tower C μ x ((P.s.T : ℝ)^300) ∧
      x.pot ≤ (P.s.R : ℝ)^30 ∧
      (∀ A ∈ scores, Calm μ x ((P.s.T : ℝ)^300) A) ∧
      ∀ z : State W, x.w.Gap 0 z.w → x.pot ≤ z.pot + 1 := by
  obtain ⟨μ,u,t,p⟩ := W.build C
  obtain ⟨v,b,c⟩ := t.stabilize scores card probe
  obtain ⟨x,h,m⟩ := v.mini
  exact ⟨μ,x,
    ⟨by pay,fun g => (t.below (((b.trans h).trans g).mono (by pay))).mono le_rfl (by pay)⟩,
    by pay [p,b.pot,h.pot], fun A a => (c A a).sub h (by pay), m⟩

end Bank

end OAI.NumberTheory.EllipticRank.Inv.Palette
