module
public import OAI.NumberTheory.EllipticRank.Particle.Scatter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

theorem widths (k H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H) :
    let d := g.R * (g.n*k)
    g.docketWidth d H ≤ k*(H*g.R^20) ∧
    1 + g.R*(g.rowWidth d H*g.R) ≤ k*(H*g.R^20) := by
  intro d
  have two := g.ok.two
  have nr : g.n ≤ g.R := g.ok.many
  have r : 1 ≤ g.R := by omega
  have add {a b c : ℕ} (h : a ≤ c) (h' : b ≤ c) : a+b ≤ g.R*c :=
    (Nat.add_le_add h h').trans (by rw [← two_mul]; gcongr)
  have hd : d ≤ g.R^3*k := by
    unfold d
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [show g.R^3 = g.R*g.R^2 by ring]
    gcongr
    exact nr.trans (le_self_pow₀ r (by decide))
  have hc : g.n*g.R^2 ≤ g.R^3*k :=
    calc
      _ ≤ g.R*g.R^2 := by gcongr
      _ = g.R^3 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ hk
  have v : g.vertexWidth d H ≤ g.R^7*(k*H) :=
    calc
      _ ≤ (g.R*(g.R^2*(g.R*(g.R^3*k))))*H :=
        Nat.mul_le_mul_right _ (add (Nat.mul_le_mul_left _ (add hd hc)) (by apply Nat.succ_le_of_lt; positivity))
      _ = _ := by ring

  have row : g.rowWidth d H ≤ g.R^17*(k*H) := by
    unfold rowWidth
    rw [show g.R^17*(k*H) = g.R*(g.R*(g.R^15*(k*H))) by ring]
    refine add (add (hd.trans ?_) ?_) (by apply Nat.succ_le_of_lt; positivity)
    · gcongr
      · decide
      · exact Nat.le_mul_of_pos_right _ hH
    · rw [show g.R^15*(k*H) = g.R*(g.R^6*g.R*(g.R^7*(k*H))) by ring]
      gcongr
  rw [show k*(H*g.R^20) = g.R*(g.R^19*(k*H)) by ring]
  constructor
  · unfold docketWidth
    apply add
    · rw [show g.R^19*(k*H) = g.R^12*(g.R^7*(k*H)) by ring]
      gcongr
      decide
    · rw [show g.R^19*(k*H) = g.R^2*(g.R^17*(k*H)) by ring]
      exact Nat.mul_le_mul (le_self_pow₀ r (by decide)) row
  · refine add (by apply Nat.succ_le_of_lt; positivity) ?_
    rw [show g.R^19*(k*H) = g.R*(g.R^17*(k*H)*g.R) by ring]
    gcongr
