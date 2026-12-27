module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Decode
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Choosing geometry and errors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set FP
open Complex (I)

namespace Band

/-- Through log-time Z. -/
structure Margin (c : Band) (s : Scene) (W Z : ℝ) : Prop where
  h100 : (100:ℝ) ≤ c.h
  k1 : 1 ≤ s.k
  β0 : 0 ≤ s.β
  fuel : c.b ≤ c.fuel * s.k ^ 2
  db : c.d ≤ c.b
  y : |(c.y:ℝ) - s.Y| ≤ 1
  edge : (c.b:ℝ) + 1 ≤ s.R
  left : c.d ≤ s.D
  height : c.b ≤ exp s.L
  bulk : Lens.bulk s.M * s.L ≤ (c.d:ℝ)*c.h
  late : W ≤ 0 ∨ exp (3*c.h) ≤ c.core
  core : (c.core:ℝ) ^ (c.offset + 4*c.g) ≤ exp Z
  high : W ≤ exp Z
  sparse : s.k * exp (5*c.h + Z) ≤ c.b
  error : s.β * Z * exp (5*c.h + 3*Z/2) ≤ c.b

namespace Margin

variable {c : Band} {s : Scene} {W Z : ℝ} (m : Margin c s W Z)
include m

theorem h1 : 1 ≤ c.h := by
  exact_mod_cast (show (1:ℝ) ≤ c.h by linarith [m.h100])

theorem k0 : 0 ≤ s.k := zero_le_one.trans m.k1

theorem rich : 4*10^9 ≤ exp (c.h:ℝ) := by
  grw [← m.h100]
  rw [show (100:ℝ) = (100:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
  grw [← exp_one_gt_two]
  norm_num

theorem clock {p j : ℕ} (hw : c.Wanted W p j) :
    exp (3*c.h) ≤ (p:ℝ)^j ∧ (p:ℝ)^j ≤ exp Z := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hw.1.two_le
  have p1 : (1:ℝ) ≤ p := by linarith
  rcases hw.2.2 with ⟨hp,hl,hu⟩ | ⟨hp,h⟩
  · have le : (p:ℝ) ≤ c.core := by exact_mod_cast hp
    constructor
    · grw [← hl, ← p2]
      rw [offset,mul_comm (3:ℝ), exp_nat_mul, pow_mul]
      gcongr
      rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
      grw [exp_one_lt_three]
      norm_num
    · apply le_trans _ m.core
      grw [hu.le, le]
  · refine ⟨?_,h.trans m.high⟩
    have wp : 0 < W := lt_of_lt_of_le (by positivity) h
    exact ((m.late.resolve_left (not_le.mpr wp)).trans (Nat.cast_le.mpr hp.le)).trans
      (le_self_pow₀ p1 hw.2.1.ne')

theorem ready : c.Ready s W := by
  refine ⟨m.h1,m.k0,m.β0,m.fuel,m.db,fun p j hw => ?_⟩
  let l := c.focus p j
  obtain ⟨ln,un⟩ : exp (3*c.h) ≤ (l.n:ℝ) ∧ (l.n:ℝ) ≤ exp Z := by
    simpa only [l,focus,Nat.cast_pow] using m.clock hw
  have et : exp l.t = l.n := exp_log ((exp_pos _).trans_le ln)
  have lt : 3*c.h ≤ l.t := exp_le_exp.mp (by rwa [et])
  have ut : l.t ≤ Z := exp_le_exp.mp (by rwa [et])
  have lo : c.h ≤ l.lo := by
    change (c.h:ℝ) ≤ l.t - c.h - 1
    linarith [m.h100]
  have ew : l.w = l.t + (c.h:ℝ) + 1 := rfl
  have n : (l.N:ℝ) = l.n * 3 ^ (c.h+1) := by simp [l,focus,cutoff]
  have un' : (l.N:ℝ) ≤ exp (Z + 3*c.h) := by
    rw [n, exp_add]
    refine mul_le_mul un ?_ (by positivity) (exp_pos _).le
    have e : 3 ≤ exp 2 := add_one_le_exp _ |>.trans' (by norm_num)
    grw [e, ← exp_nat_mul]
    apply exp_le_exp.mpr; push_cast; linarith [m.h100]
  have sparse : 2^19 * s.k * (l.N:ℝ) ≤ c.b := by
    have := m.k0
    refine le_trans ?_ m.sparse
    rw [mul_comm _ s.k, mul_assoc]
    gcongr 1
    grw [un', show (2:ℝ)^19 ≤ exp (c.h:ℝ) by linarith [m.rich], ← exp_add]
    apply exp_le_exp.mpr; linarith
  change l.Sharp s j
  refine ⟨hw.1, hw.2.1, rfl, m.h1, (show (1:ℝ) ≤ c.h by exact_mod_cast m.h1).trans lo,
    m.y,(add_le_add le_rfl m.y).trans m.edge,m.left,m.height,
    m.bulk.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m.db) (by positivity)),
    m.bulk.trans ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_right lo (by positivity))),
    ?_,?_,m.k0,sparse,?_⟩
  · rw [ew,n, add_assoc, exp_add, et,
      show (c.h:ℝ)+1 = ((c.h+1:ℕ):ℝ)*1 by simp, exp_nat_mul]
    grw [exp_one_lt_three]
  · exact (mul_le_mul_of_nonneg_right (by linarith [m.k1] : (2:ℝ)^14 ≤ 2^19 * s.k)
      (by positivity)).trans sparse
  · refine le_trans ?_ m.error
    have up : l.w ≤ 2*Z := by linarith [m.h100]
    have := m.β0
    have zp : 0 ≤ Z := by linarith [m.h100]
    calc
      _ ≤ 2*10^9 * s.β * (2*Z) * exp (l.t + l.w/2) := by gcongr
      _ = s.β * Z * (4*10^9 * exp (l.t + l.w/2)) := by ring
      _ ≤ _ := by
        gcongr 1
        grw [m.rich, ← exp_add]
        apply exp_le_exp.mpr; linarith [m.h100]

end Margin
end Band

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
