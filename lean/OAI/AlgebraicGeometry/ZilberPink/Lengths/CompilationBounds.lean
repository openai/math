module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Factorization
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.MeshBounds
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Fast
import all OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Compilation

/-!
# Absolute compilation multipliers

Use HasSeedFactorization (the archival approach, spectator dilution by binary
averaging) `reprise`, now prescribing the rounds, and reuse the
later approach's final stencil compilation step.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit PeriodBounds VolumeComparison EvaluationScale Stencil

namespace Screen
open Nonstandard

@[fun_prop] theorem tower_ok :
    Budgeted fun p : ℕ × ℕ => towerCost p.1 p.2 :=
  Budgeted.recursion (f := towerCost)
    (by simp only [towerCost]; fun_prop [HasSeedFactorization.initialCost, heat])
    (fun p => larger (p.2.2 + p.2.2 + 3))
    (by fun_prop [larger])
    (by intros; rw [towerCost])

@[fun_prop] theorem duet_ok : Budgeted pairFactorCost := by fun_prop [pairFactorCost]

@[fun_prop] theorem refrain_ok :
    Budgeted fun p : ℕ × ℕ => refrain p.1 p.2 :=
  Budgeted.recursion (f := refrain)
    (by simp only [refrain]; fun_prop)
    (fun p => larger p.2.2)
    (by fun_prop [larger])
    (by intros; rw [refrain])

def rounds (n : ℕ) (ε : ℝ) := ⌈3 * pairFactorCost n / (ε/2)⌉₊

def depth (n : ℕ) (ε : ℝ) := refrain n (rounds n ε) + 1

-- BlockFormula.tollRate
def tolls (n : ℕ) (ε : ℝ) : ℕ :=
  let D := depth n ε
  tariff n D + tariff D D + tariff D D

def bound (n : ℕ) (ε : ℝ) : ℕ :=
  depth n ε + volume (depth n ε) (tolls n ε) (ε/2)

@[fun_prop] theorem depth_ok : Budgeted fun p : ℕ × ℝ => depth p.1 p.2 := by
  fun_prop (disch := positivity) [depth, rounds]

@[fun_prop] theorem bound_ok : Budgeted fun p : ℕ × ℝ => bound p.1 p.2 := by
  fun_prop (disch := positivity) [bound, tolls, tariff, heat]

private theorem enough (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    (3/4:ℝ) ^ rounds n ε * pairFactorCost n ≤ ε/2 := by
  let r := rounds n ε
  have hr : 3 * (pairFactorCost n:ℝ) ≤ r * (ε/2) := (div_le_iff₀ (half_pos he)).mp (Nat.le_ceil _)
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/3 by norm_num) r
  rw [show (3/4:ℝ) = (1+1/3)⁻¹ by norm_num, inv_pow, inv_mul_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (half_pos he).le)
  linarith

theorem compiled [OperatorBounds] (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ m : Maker n ε, m.M = bound n ε := by
  let D := depth n ε
  obtain ⟨_,h⟩ := resources D (Nat.cast_nonneg (tolls n ε)) (half_pos he)
  refine ⟨⟨_, _, h.pos, h.le.trans (Nat.le_add_left _ D), ?_⟩, rfl⟩
  intro ι X G d x hx
  obtain ⟨A, b, div, st, both⟩ := reprise hx (rounds n ε)
  refine ⟨A,b,fun i => ?_⟩
  obtain ⟨s,tab,cost⟩ := both i
  have depth : s.expand.depth ≤ D := by rw [EvaluationDiagram.depth_expand]; exact Nat.succ_le_succ tab.depth
  have add : refrain n (rounds n ε) ≤ D := Nat.le_succ _
  obtain ⟨p, -, recpt⟩ := BlockFormula.compile (x := x i) (n := n) h div (st.stage.mono add)
    depth (tab.mono add).expand (by
      intro _ C trial τ
      obtain ⟨_,g⟩ := cost
      obtain ⟨y,m,sings⟩ := g C trial τ
      rw [EvaluationDiagram.read_expand, sings, dist_pack_left]
      exact m.bound.trans (mul_le_mul_of_nonneg_right (enough n he) d.hR.le))
  exact ⟨p, recpt⟩

end Screen
end OAI.AlgebraicGeometry.ZilberPink.Lengths
