module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Cauchy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Lens
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators

/-!
# Leakage estimate

Abstract arithmetic for Arch-ID.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Lens

open ArithmeticIntersections Arith
open scoped Ac Finset

variable {R : Arith} {T : R.Bundle} {X : T.Cut}

abbrev arb (X : T.Cut) : R.Bundle := Bundle.of (T.sat X).obj

set_option backward.isDefEq.respectTransparency.types false in
private lemma row_total {ι : Type} [Fintype ι] {q N : ℕ} (card : Fintype.card ι = N * q)
    (g : ι → ℝ) (t : ℝ) (h : ∀ s : Finset ι, #s = q → t ≤ ∑ i ∈ s, g i) :
    N * t ≤ ∑ i, g i := by
  let e : Fin N × Fin q ≃ ι := Fintype.equivOfCardEq (by simpa using card.symm)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  have row (n : Fin N) : t ≤ ∑ i : Fin q, g (e (n,i)) := by
    let p : Fin q ↪ ι := ⟨fun i => e (n,i),fun _ _ eq => (Prod.mk.inj (e.injective eq)).2⟩
    simpa [p] using h (Finset.univ.map p) (by simp)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun n _ => row n)


private lemma arith {N d z v m q k b y g D w B : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hz : 0 < z) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hk : k ≤ B*z)
    (row : N * (y - q*(b*m)) ≤ g)
    (deg : D ≤ N*q*(w*m))
    (mat : d*(z*g) ≤ v*(d*(k*m) + z*D)) :
    y ≤ (q*b + v*B/N + v*q*w/d) * m := by
  suffices y - q*(b*m) ≤ (v*B/N + v*q*w/d) * m by linarith only [this]
  apply le_of_mul_le_mul_left _ hN
  refine row.trans ?_
  apply le_of_mul_le_mul_left _ hz
  apply le_of_mul_le_mul_left _ hd
  refine mat.trans ?_
  calc
    _ ≤ v*(d*(B*z*m) + z*(N*q*(w*m))) := by gcongr
    _ = _ := by field_simp


/-- Row spreading plus Cauchy suppression. -/
theorem leak [R.NeutralTensor] (l : Lens T)
    {ι : Type} [Fintype ι] {q N : ℕ} (hq : 0 < q) (hN : 0 < N)
    (card : Fintype.card ι = N * q)
    {v u : R.Place} {pole : ι → ι → R.Twist} {s d w b B : ℝ}
    (c : Cauchy v s u d pole) (hs : 0 ≤ s) (hd : 0 < d)
    (hz : 0 < c.Z.rank) (hk : c.W.rank ≤ B*c.Z.rank)
    (hx : T.Clear X) {W V : ι → T.Cut}
    (hW : ∀ i, T.Clear (W i)) (hV : ∀ i, T.Clear (V i))
    {P : T.Cut} (hP : T.Clear P)
    (hx' : ∀ i, X ≤ W i ⊔ V i)
    (span : ∀ j (t : Finset ι), j ∉ t → #t < q → P ≤ W j ⊔ t.inf W)
    (lower : v.weight * s * l.S.rank - b * l.S.rank ≤ rk (l.beam v s P))
    (upper : ∀ i, gap (W i) l.K ≤ (1 - (q : ℝ)⁻¹) * l.S.rank)
    (deg : l.S.deg ≤ w*l.S.rank)
    (van : ∀ j i, j ≠ i → (arb (V i)).Budget (l.Q (W j))
      ((arb (V i)).map (l.Q (W j)) (l.hit (V i) ≫ₐ l.q (W j))) (-pole j i)) :
    rk (l.beam v s X) ≤ (q*b + v.weight*s*B/N +
      v.weight*s*q*w/(u.weight*d)) * l.S.rank := by
  have mat := c.bound (A := fun i => arb (V i)) (B := fun j => l.Q (W j)) (S := l.S)
    hs hd.le (fun i => Generated.mk (l.neutral_tail (hV i))) (fun j => l.generated_Q _)
    (fun i => l.hit (V i)) (fun j => l.q (W j)) van
  refine arith (by positivity) (mul_pos u.weight_pos hd) hz
    (mul_nonneg v.weight_pos.le hs) (by rw [l.S.rank_eq_rk]; exact R.rk_nonneg _) hk ?_ ?_ mat
  · apply row_total card
    intro t ht
    exact sub_le_iff_le_add'.mpr (l.row_bound v hs hx hW hV hP hx' hq span lower upper t ht)
  · simpa [card] using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (l.deg_Q (hW j)).trans deg)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Lens
