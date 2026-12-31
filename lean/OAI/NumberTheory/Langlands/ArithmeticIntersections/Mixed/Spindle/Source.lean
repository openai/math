module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# One-prime arrows on a spindle
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

variable {s : Spindle R} {r u v w : ℝ}

noncomputable def radT (s : Spindle R) (p : Nat.Primes) (u w : ℝ) :
    Mor (s.X w).obj (s.X u).obj :=
  s.rad w u (Finsupp.single p (w-u))

theorem hop (p : Nat.Primes) (hu : 0 ≤ u) (le : u ≤ w) :
    Hop w u (Finsupp.single p (w-u)) :=
  ⟨Finsupp.single_nonneg.mpr (sub_nonneg.mpr le), hu, by rw [Finsupp.degree_single]; ring⟩

variable (h : s.toShaft.Valid r)
include h

theorem radT_self (p) (hu : 0 ≤ u) : s.radT p u u = aid _ := by
  rw [radT, sub_self, Finsupp.single_zero, h.id hu]

theorem radT_trans (p) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) :
    s.radT p v w ≫ₐ s.radT p u v = s.radT p u w := by
  unfold radT
  rw [h.comp (hop _ (hu.trans huv) hvw) (hop _ hu huv), ← Finsupp.single_add,
    sub_add_sub_cancel]

theorem radT_comm (p q) {v'} (hu : 0 ≤ u) (huv : u ≤ v) (huv' : u ≤ v')
    (eq : v-u = w-v') :
    s.radT q v w ≫ₐ s.radT p u v = s.radT p v' w ≫ₐ s.radT q u v' := by
  have hv : v ≤ w := by linarith
  have hv' : v' ≤ w := by linarith
  have eq' : w-v = v'-u := by linarith
  unfold radT
  rw [h.comp (hop _ (hu.trans huv) hv) (hop _ hu huv),
    h.comp (hop _ (hu.trans huv') hv') (hop _ hu huv'), eq, eq', add_comm]

theorem radT_ker (p) (hu : 0 ≤ u) (le : u ≤ w) :
    ((s.X w).map (s.X u) (s.radT p u w)).ker =
      (s.node w).L (Finsupp.single p (w-u)) :=
  (h.link (hop p hu le)).ker

omit h in
private theorem inf_L {n : Node R} (h : n.Valid r w) (i j : Ix)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (e : i ⊔ j = i + j) (hd : i.degree + j.degree = w) :
    n.L i ⊓ n.L j = ⊥ := by
  have hi' : i.degree ≤ w := by rw [← hd]; exact le_add_of_nonneg_right (Ix.degree_nonneg hj)
  have hj' : j.degree ≤ w := by rw [← hd]; exact le_add_of_nonneg_left (Ix.degree_nonneg hi)
  have hm : R.rank (n.L i ⊔ n.L j).obj + R.rank (n.L i ⊓ n.L j).obj =
      R.rank (n.L i).obj + R.rank (n.L j).obj := (len R.G).modular _ _
  rw [← h.sup hi hj, e, h.rank_L (add_nonneg hi hj), h.rank_L hi, h.rank_L hj,
    map_add, hd, min_self, min_eq_right hi', min_eq_right hj', ← mul_add, hd] at hm
  exact (len_faithful R.G).sb_eq_zero.mp (add_left_cancel (hm.trans (add_zero _).symm))

theorem radT_twoPrime {p q} (hne : p ≠ q) (hu : 0 ≤ u) (hv : 0 ≤ v) (eq : u + v = w) :
    (bip.lift (s.radT p u w) (s.radT q v w)).IsIso := by
  have huw : u ≤ w := by linarith
  have hvw : v ≤ w := by linarith
  have hw := hu.trans huw
  have hi := (hop p hu huw).nn
  have hj := (hop q hv hvw).nn
  have rank (x : ℝ) (hx : 0 ≤ x) : R.rk (s.X x).obj = r * x :=
    (s.X x).rank_eq_rk.symm.trans (h.node hx).rank
  have deg (x : ℝ) (hx : 0 ≤ x) : R.deg (s.X x).obj = 0 := (h.node hx).neutral.deg
  apply R.isIso_of_deg
  · apply ((s.X w).monic_map_iff ((s.X u).bip (s.X v)) _).mp
    rw [Bundle.map_lift, Mor.monic_iff_ker, bip.ker_lift, radT_ker h p hu huw, radT_ker h q hv hvw]
    refine inf_L (h.node hw) _ _ hi hj ?_ (by simp only [Finsupp.degree_single]; linarith)
    ext l
    rw [Finsupp.sup_apply, Finsupp.add_apply]
    by_cases e : l = p
    · rw [Finsupp.single_eq_of_ne (show l ≠ q from e.symm ▸ hne), add_zero]
      exact sup_eq_left.mpr (hi l)
    · rw [Finsupp.single_eq_of_ne e, zero_add]
      exact sup_eq_right.mpr (hj l)
  · rw [R.rk_bip, rank _ hw, rank _ hu, rank _ hv, ← mul_add, eq]
  · rw [R.deg_bip, deg _ hw, deg _ hu, deg _ hv, add_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
