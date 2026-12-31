module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Leaf
import Mathlib.Tactic.Linarith

/-!
# Path cost estimate with a penalty for spoke work
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

def mass (w : Obar.Pair) := w.1 + w.2

def rate (len bonus load debt : ℕ) : ℝ :=
  4 * (c.k : ℝ) * c.p.A * len * c.v +
    c.p.δ * (3 * (len : ℝ) + bonus - load) * c.v + (debt : ℝ) / c.P

variable (σ : c.Perm) (τ : c.Tokens)

def len (z) := if c.live τ z then c.h z.1 else 0

def bonus (z) := if c.live τ z then (if c.h z.1 = 1 then c.p.M else 0) else 0

def prefixDebt (z) :=
  if c.live τ z then ∑ᶠ i, mass (tokOffset (c.arcTokens σ τ z i)) else 0

def bill (z) (j) :=
  c.rate (c.len τ z) (c.bonus τ z) (c.work (f := z.1) j)
    (c.prefixDebt σ τ z + mass (jobOffset j))

lemma bill_live (z) (j) (h : c.live τ z = true) :
    c.bill σ τ z j = cost c.P (c.arcTokens σ τ z) j := by
  unfold bill cost rate len bonus prefixDebt work mass
  rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ←add_assoc (∑ _, _) (jobOffset j).1 (jobOffset j).2]
  split <;> simp

lemma bill_idle (z) (h : ¬ c.live τ z = true) :
    c.bill σ τ z 0 = 0 := by
  simp [bill, rate, len, bonus, prefixDebt, work, mass, count, jobOffset, h]

lemma len_sum : (∑ᶠ z, c.len τ z) = c.m := by
  simpa [FS.sum_const, len, c.card_addr] using
    c.sum_arcs (Equiv.refl _) τ (fun _ => 1 : c.Addr → ℕ)

lemma bonus_sum : (∑ᶠ z, c.bonus τ z) ≤ c.m := by
  rw [FS.sum_prod_type]
  have bd (f : c.Fam) : (∑ᶠ r, c.bonus τ (f,r)) ≤ c.p.H * c.p.M := by
    by_cases h : c.h f = 1
    · have hs := c.sparse τ f h
      unfold bonus
      simp only [ite_eq_left h]
      let := Fintype.ofFinite c.Addr
      simpa [finsum_eq_sum_of_fintype, ← Finset.sum_filter, size, Nat.card_eq_fintype_card,
        Fintype.card_subtype] using Nat.mul_le_mul_right c.p.M hs
    · simp [bonus, h]
  refine (FS.sum_le bd).trans ?_
  refine le_trans (b := c.mon ⟨200,2,0,0,0⟩) (by tile_grade) ?_
  simpa [mon, m] using c.space.le

variable (J : c.Jobs)

lemma debt_sum :
    (∑ᶠ z, (c.prefixDebt σ τ z + mass (jobOffset (J z)))) =
      Obar.mass (c.label τ J).weight := by
  have hp : (∑ᶠ z, c.prefixDebt σ τ z) = ∑ᶠ a, mass (tokOffset (τ a)) :=
    c.sum_arcs σ τ (fun a => mass (tokOffset (τ a)))
  rw [FS.sum_add, hp, weight_label]
  simp only [Obar.mass, tokSum, jobSum, FS.fst_sum, FS.snd_sum, mass, FS.sum_add]

lemma rate_sum (l b w d : c.Key → ℕ) :
    (∑ᶠ z, c.rate (l z) (b z) (w z) (d z)) =
      c.rate (∑ᶠ z, l z) (∑ᶠ z, b z) (∑ᶠ z, w z) (∑ᶠ z, d z) := by
  let := Fintype.ofFinite c.Key
  simp only [finsum_eq_sum_of_fintype, rate, Nat.cast_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib]

abbrev bitsCost := c.mon ⟨200,1,0,0,1⟩

def allowance (i : c.Lbl) : ℝ :=
  (c.tile c.V).cost c.u c.P i - 2 * c.k * c.bitsCost

lemma fits : 2 * (c.k : ℝ) * c.bitsCost ≤ c.p.δ * c.m * c.v := by
  simp only [bitsCost, mon, pow_zero, mul_one, pow_one, v, Nat.cast_mul]
  calc
    _ = (2 * (c.k : ℝ) * ((c.D ^ 200 : ℕ) : ℝ)) * (c.m * (c.u : ℝ)) := by ring
    _ ≤ (c.p.δ * c.V) * (c.m * (c.u : ℝ)) := by gcongr 1; exact c.covers
    _ = _ := by ring

lemma bill_sum :
    (∑ᶠ z, c.bill σ τ z (J z)) ≤ c.allowance (c.label τ J) := by
  unfold bill allowance
  rw [rate_sum, len_sum, debt_sum]
  apply le_sub_iff_add_le.mpr
  have hδ := c.p.δ_pos
  calc
    _ ≤ c.rate c.m c.m (∑ᶠ z, c.work (J z)) (Obar.mass (c.label τ J).weight) +
        c.p.δ * c.m * c.v := by
      refine add_le_add ?_ c.fits
      unfold rate
      gcongr
      exact c.bonus_sum τ
    _ = _ := by
      unfold rate Param.cost
      rw [score_label]
      simp only [Param.cap, Fixed.tile, score, m, v, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_add, Nat.cast_pow]
      ring

end OAI.Geometry.Langlands.EF.Tile.Setup
