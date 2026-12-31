module

public import OAI.Geometry.Langlands.EF.Currency.Catalog
public import OAI.Geometry.Langlands.EF.Currency.Spokes
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
Settle spoke block bills against the composed price allowance.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template Spokes Classical

variable {k Z : ℕ} {p : Plan k Z} {c : Catalog p} {h : Span p}

private def rate {C : Type} (R : ℝ) (x y : Columns k C) : ℝ :=
  R * dist (coord x.2) (coord y.2) + (if x.1 = y.1 then 0 else 1)

private lemma split_rate {C E : Type} [Finite E]
    (R : ℝ) (q : E → Bool → Columns k C) (w : E → ℕ) :
    length q w (rate R) =
      R * length q w (fun x y => dist (coord x.2) (coord y.2)) + crossing q w := by
  simp only [length, crossing, FS.mul_sum, Nat.cast_finsum, ← FS.sum_add]
  refine finsum_congr fun e => ?_
  unfold rate
  split <;> push_cast <;> ring

private lemma placed {h : ℕ} (R : ℝ) (i : Fin h) (x y : Arc k) :
    rate R (place i x) (place i y) ≤ fee R x y := by
  refine le_trans ?_ (le_max_right ..)
  refine add_le_add (le_refl _) ?_
  split
  · split <;> norm_num
  · rename_i hn
    rw [ite_eq_right (fun e => hn (congrArg (column i) e))]

namespace Event

variable (e : Event c h) (n : ℕ)

private lemma combined :
    length (p.wires h.val) (e.size n) (rate p.R) ≤
      h.val * p.first.charge (scale n e.1.widths) +
        (p.redeem h e.1).charge (scale n e.2.widths) := by
  rw [length, FS.sum_sum_type, FS.sum_sum_type]
  apply add_le_add
  · refine (add_le_add ?_ (show _ ≤ (0:ℝ) from ?_)).trans (add_zero _).le
    · rw [FS.sum_prod_type]
      have dup (x : ℝ) : h.val * x = ∑ᶠ _ : Fin h.val, x := by
        rw [FS.sum_const, Nat.card_fin, nsmul_eq_mul]
      rw [dup]
      refine FS.sum_le fun i => FS.sum_le fun a => ?_
      exact mul_le_mul_of_nonneg_left (placed p.R i a.1 a.2) (Nat.cast_nonneg _)
    · simp [Plan.wires, Joint.ends, rate]
  · rw [FS.sum_sum_type, finsum_of_isEmpty, zero_add]
    refine FS.sum_le fun a => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact le_max_right 1 (rate p.R a.1 a.2)

/-- Spoke blocks. -/
def dues (v : ℕ) := blocks (p.wires h.val) (e.size n) v

/-- Spatial wire cost. -/
def distance :=
  length (p.wires h.val) (e.size n) (fun x y => dist (coord x.2) (coord y.2))

end Event

namespace Plan

def delta (p : Plan k Z) := 1/2 / p.R

lemma delta_pos : 0 < p.delta := div_pos (by norm_num) p.R_pos

private lemma to_bill (target : p.Target) {n v M : ℕ} (hv : n * p.D ≤ v)
    (cover : p.bill 1 ≤ M/2) (h : Span p) :
    n * p.bill h.val ≤
      v * (h.val * (p.allowanceBase + 1/2) + (if h.val = 1 then (M:ℝ) else 0)/2) := by
  have nn : 0 ≤ p.allowanceBase + 1/2 := by
    have := p.R_pos
    unfold allowanceBase
    positivity
  rcases h.property with e|e
  · rw [e, ite_eq_right (Ne.symm p.H_gt.ne), zero_div, add_zero]
    rw [Target, mul_assoc] at target
    refine (mul_le_mul_of_nonneg_left target (Nat.cast_nonneg n)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity)
  · rw [e, ite_eq_left rfl, Nat.cast_one, one_mul]
    exact mul_le_mul_of_nonneg
      (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ p.D_pos).trans hv))
      (cover.trans (le_add_of_nonneg_left nn)) (Nat.cast_nonneg _) (by positivity)

end Plan

private lemma settle {d R δ crossing v h G extra debt J : ℝ} (hr : 0 < R)
    (hd : R * δ = 1/2) (hv : 0 ≤ v) (hh : 1 ≤ h)
    (a : R*d + crossing ≤ v * (h * (G * R + 1/2) + extra/2) + R * debt)
    (b : J*v ≤ 2*crossing + (h+1)*v) :
    d ≤ G*h*v + δ*(3*h + extra - J)*v + debt := by
  apply le_of_mul_le_mul_left _ hr
  linear_combination a + b/2 + v/2 * hh - (3*h + extra - J)*v * hd

lemma Year.settlement {P n v d vol M : ℕ}
    (y : Year c (p.R / P) n v d vol)
    (target : p.Target) (hv : n*p.D ≤ v) (cover : p.bill 1 ≤ M/2)
    (e : Event c h) (s : Knob d h.val) {u}
    (nn : (y.gates e s).value u ≠ 0) :
    e.distance n ≤
      4 * (k : ℝ) * p.A * h.val * v +
        p.delta * (3 * (h.val : ℝ) + (if h.val = 1 then (M : ℝ) else 0)
          - (∑ i, e.dues n v i : ℕ)) * v +
        s.level / P := by
  have rδ : p.R * p.delta = 1/2 := mul_div_cancel₀ _ p.R_pos.ne'
  have a := (e.combined n).trans (y.fees e s nn)
  rw [split_rate, div_mul_eq_mul_div, mul_div_assoc] at a
  refine settle p.R_pos rδ (Nat.cast_nonneg _) (by exact_mod_cast h.pos)
    (a.trans (add_le_add_left (Plan.to_bill target hv cover h) _)) ?_
  have blocks := block_sum (v := v) (p.wires h.val) (e.size n)
  rw [finsum_eq_sum_of_fintype, Nat.card_fin] at blocks
  exact_mod_cast blocks

end OAI.Geometry.Langlands.EF.Currency
