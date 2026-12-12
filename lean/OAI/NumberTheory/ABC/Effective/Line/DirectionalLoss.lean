module

public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# Directional vanishing budgets

Track `ABC.Vanishing.WithLoss` simultaneously in all directions.
Loss is additive under products. Raising the nominal degree by `2 * r`
can be paid for with additional loss `r`. Differentiation costs the
weight of the invariant derivative (the seed stability argument).
-/

public section
namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Count ABC.Vanishing MvPolynomial

variable {p s : ℕ}

theorem xWt_nonneg (j : Fin 2 × Fin s) : 0 ≤ xWt p j :=
  ite_nonneg (wt_nonneg _ _) le_rfl

variable [NeZero s]

theorem xBase_nonneg (j : Fin 2 × Fin s) : 0 ≤ xBase j :=
  ite_nonneg zero_le_one le_rfl

namespace Loss
variable [Fact p.Prime] {R ι : Type} [CommRing R] {ε D D' L L' : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)} {f g : WP (Fin 2) s R}

theorem mono (hf : Loss p ε D L c f) (h : L ≤ L') : Loss p ε D L' c f := by
  intro i
  refine ⟨(hf i).1.mono (by gcongr), fun e he hep => ?_⟩
  exact ((hf i).2 e he hep).mono (by gcongr)

theorem zero : Loss p ε D L c 0 := by simp [Loss, WithLoss]

theorem add (hf : Loss p ε D L c f) (hg : Loss p ε D L c g) : Loss p ε D L c (f + g) := by
  intro i
  rw [map_add]
  refine ⟨(hf i).1.add (hg i).1, fun e he hep => ?_⟩
  rw [map_add]
  exact ((hf i).2 e he hep).add ((hg i).2 e he hep)

theorem mul (hf : Loss p ε D L c f) (hg : Loss p ε D' L' c g) :
    Loss p ε (D + D') (L + L') c (f * g) := by
  intro i
  rw [map_mul]
  constructor
  · rw [mul_add, add_sub_add_comm]
    exact (hf i).1.mul (hg i).1
  · intro e he hep
    rw [map_mul, mul_add, mul_add, add_sub_add_comm]
    exact ((hf i).2 e he hep).mul ((hg i).2 e he hep)

theorem any : Loss p ε 0 0 c f := by
  intro i
  constructor
  · rw [mul_zero, sub_self]
    exact Low.any xWt_nonneg
  · intro e _ _
    rw [mul_zero, mul_zero, sub_self]
    exact Low.any xBase_nonneg

theorem mul_left (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (g * f) := by simpa only [zero_add] using mul (any (f := g)) hf

theorem mul_right (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (f * g) :=
  mul_comm g f ▸ hf.mul_left g

theorem list_prod_of_le {l : List (WP (Fin 2) s R)} {n : ℕ}
    (h : ∀ f ∈ l, Loss p ε D L c f) (hn : n ≤ l.length) :
    Loss p ε (n * D) (n * L) c l.prod := by
  induction n generalizing l with
  | zero => simpa only [Nat.cast_zero, zero_mul] using
      (any (ε := ε) (c := c) (f := l.prod))
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons f l =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, Nat.cast_succ, add_comm _ 1, add_mul, one_mul, add_mul, one_mul]
      exact mul h.1 (ih h.2 (Nat.le_of_succ_le_succ hn))

theorem raise (hf : Loss p ε D L c f) (hε : 0 ≤ ε) {r : ℝ} (hr : 0 ≤ r) :
    Loss p ε (D + 2 * r) (L + r) c f := by
  intro i
  refine ⟨(hf i).1.mono (by linarith only [mul_nonneg hε hr]), fun e he hep => ?_⟩
  have hs : 1 ≤ (s : ℝ) := Nat.one_le_cast.mpr (NeZero.pos s)
  have h : e * r ≤ (e : ℝ) * s * r :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs) hr
  exact ((hf i).2 e he hep).mono (by
    linarith only [hr, h, show 0 ≤ ε * e * r by positivity])

protected theorem invDeriv [CharP R p] (hf : Loss p ε D L c f)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    (m : Fin 2 × Fin s →₀ ℕ) :
    Loss p ε D (L + Finsupp.weight (wt p) m) c (invDeriv p m f) := by
  have eq : extract 1 (wx (p := p)) m f = invDeriv p m f := by
    simp only [extract, map_one, one_mul]; rfl
  rw [← eq]
  exact fun i => loss_pull_extract (hc i) (hf i) (wt_nonneg p) 1 (fun _ => WLow.wx) m

end Loss
end OAI.NumberTheory.ABC.Effective.Line
