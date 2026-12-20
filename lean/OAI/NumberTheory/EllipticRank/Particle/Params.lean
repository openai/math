module
public import OAI.NumberTheory.EllipticRank.Particle.Schedule
public import OAI.NumberTheory.EllipticRank.Particle.Tickets
public import OAI.NumberTheory.RankCircuits.NSA.ShelfQueue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open Oracle ShelfModel

def size : ℕˢ := horizonN ^ capacity

def dial : Hy Clock :=
  ★[n := size, p := precision](schedule p n)

theorem size_bound {α : Type} {s : Hy (Finset α)} (h : Fits s) :
    ★[n := size](s.card ≤ n) := by
  obtain ⟨k,h⟩ := h
  rw [abs_of_pos horizon_inf.1,max_eq_right (by trop), abs_one,mul_one] at h
  have g := capacity_large k
  have p := horizonN_gt 1
  unfold horizonH at h
  unfold size
  standardize with h g p
  rw [abs_of_nonneg (by positivity)] at h
  exact le_trans (by exact_mod_cast h) (Nat.pow_le_pow_right (by omega) g)

theorem horizon : horizonN ≤ size := by
  have g := capacity_large 1
  unfold size
  standardize with g
  exact Nat.le_self_pow (by omega) _

theorem window :
    ★[c := dial](c.OK) ∧
    ★[c := dial,k := capacity,n := size,w := width]((c.span (k+k):ℝ)*n ≤ w) := by
  have g := capacity_large 1
  have e := (capacity_small fun k =>
    ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000*(k:ℝ)))))⌉₊).trans
    (show idx ≤ horizonN from by unfold horizonN; standardize; exact le_max_left ..)
  unfold dial size width precision horizonH
  standardize with g e
  exact scheduled g _ e
