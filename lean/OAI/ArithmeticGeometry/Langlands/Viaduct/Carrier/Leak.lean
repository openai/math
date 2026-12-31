module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Freight
import OAI.Combinatorics.Langlands.GapSup

/-!
# Leakage bound on carton tolls
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open Combinatorics.Langlands NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


def leak (P : PrimePlaces R) (w : Window) (r s : T.Cut) : ℝ :=
  ∑ p ∈ w.s, gap (down P p (w.d p) r) (down P p (w.d p) s)

lemma leak_nn (P : PrimePlaces R) (w : Window) (r s : T.Cut) : 0 ≤ leak P w r s :=
  Finset.sum_nonneg (fun _ _ => gap_nonneg ..)

variable {P : PrimePlaces R} (hv : P.Valid) (w : Window)
include hv

lemma toll_swap {r : T.Cut} (s : T.Cut) {y : V.Cut}
    (z : (V.tensor T).Cut) {j : (V.tensor T).Cut} (h : j ≤ crate y r) :
    toll P w z (crate y s) ≤ toll P w z j + V.rank * leak P w r s := by
  rw [toll, toll, leak, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [shut, shut]
  apply (gap_triangle _ _ _).trans
  apply add_le_add le_rfl
  apply (gap_sup₂ ..).trans
  rw [gap_self, zero_add]
  apply (gap_mono_left (down_mono hv p h) _).trans
  beta_reduce
  rw [down_crate hv, down_crate hv]
  apply (gap_sup₂ ..).trans
  rw [gap_self, zero_add, down_gap_north _ hv]

lemma shut_le {d : ℝ} (hd : 0 ≤ d) (p : Nat.Primes)
    {x y : V.Cut} (h : y ≤ x) : shut P p d x y = d * slack x := by
  rw [shut, sup_eq_left.mpr (down_mono hv _ h), gap_eq, top_sup_eq,
    ← down_top hv, down_rank hv _ hd, rank_top, down_rank hv _ hd, slack, mul_sub]

lemma toll_roof {r s : T.Cut} {j z : (V.tensor T).Cut}
    (h : j ≤ north V r) (hz : north V s ≤ z) :
    w.mass * slack z ≤ toll P w z j + V.rank * leak P w r s := by
  rw [← bot_crate] at h hz
  refine le_trans ?_ (toll_swap hv w s z h)
  rw [Window.mass, Finset.sum_mul]
  exact Finset.sum_le_sum (fun p _ => (shut_le hv (w.pos p).le _ hz).ge)

lemma shut_eq {d : ℝ} (hd : 0 ≤ d) (p : Nat.Primes) (x y : V.Cut) :
    shut P p d x y = d * (slack x - rk y) + meetLen P p d x y := by
  change _ = _ + rk (down P p d x ⊓ down P p d y)
  rw [shut, gap_eq, top_sup_eq, ← down_top hv, down_rank hv _ hd, rank_top, slack]
  have h := rk_sup_add_rk_inf (down P p d x) (down P p d y)
  rw [down_rank hv _ hd, down_rank hv _ hd] at h
  linarith

lemma toll_eq (x y : V.Cut) :
    toll P w x y = w.mass * (slack x - rk y) + w.read P x y := by
  rw [Window.mass, Finset.sum_mul, Window.read, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => shut_eq hv (w.pos p).le p x y)

lemma toll_payload {r s : T.Cut} (hs : Paid s) (x : V.Cut) {y : V.Cut}
    {j : (V.tensor T).Cut} (h : j ≤ crate y r) :
    slack s * toll P w x y ≤ toll P w (crate x s) j + V.rank * leak P w r s := by
  refine le_trans ?_ (toll_swap hv w s _ h)
  rw [toll, Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => shut_crate hv _ _ x y hs)

/-- Overlap counts after spectator tensoring. -/
lemma read_east (x y : V.Cut) (T : R.Bundle) :
    w.read P (east T x) (east T y) = T.rank * w.read P x y := by
  have h : toll P w (east T x) (east T y) = T.rank * toll P w x y := by
    simp [toll, shut_east hv, Finset.mul_sum]
  rw [toll_eq hv, toll_eq hv, slack, slack, width, east_rank, east_rank] at h
  linarith

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
