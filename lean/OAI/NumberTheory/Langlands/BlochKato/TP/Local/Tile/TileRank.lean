module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank

/-!
# Frequency fractions for rank via tiles

Multiplying a commuting operator with a reading takes the corresponding
fraction of its rank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile

variable {A : Type} [Zero A] [One A]
  {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]

local notation "D" => Module.End E.R V

variable {p q : ℕ → Nib A → Module.End E.R V}

theorem rk_e (T : Tile) (hp : PenRel p) (g : D) (hc : ∀ n, Commute g (p T.x n))
    (h : E.length V ≠ ⊤) :
    T.count * E.rk (g * T.e p : D) = E.rk g := by
  have hs (i) : Commute g (T.send p i) := .mul_right (hc _) (hc _)
  have hmask (i) : Commute g (T.clip p i) := .sub_right (hc _) (hc _)
  have aux (i : ℕ) (hi : i < T.count) :
      E.rk (g * T.e p : D) = E.rk (g * T.clip p i : D) := by
    apply le_antisymm
    · have hr : Commute g (T.recv p i) := .mul_right (hc _) (hmask i)
      rw [← T.recv_send hp hi, ← T.clip_send hp hi, ← mul_assoc g, hr.eq, mul_assoc, ← mul_assoc g]
      exact E.rk_factor _ _ _ h
    · rw [← T.send_recv hp hi, ← T.e_recv hp i, ← mul_assoc g, (hs i).eq, mul_assoc, ← mul_assoc g]
      exact E.rk_factor _ _ _ h
  rw [E.rk_masks _ g _ (T.clip p) (T.sum_clip hp)
    (fun _ _ _ _ hij => T.clip_orthog hp hij) (fun i _ => (hmask i).eq) h]
  rw [← Finset.card_range T.count, ← nsmul_eq_mul, ← Finset.sum_const, Finset.card_range]
  exact Finset.sum_congr rfl fun i hi => aux i (Finset.mem_range.mp hi)

theorem rk_read (T : Tile) (hp : PenRel p) (g : D) (hc : ∀ n, Commute g (p T.x n)) (a : A)
    (h : E.length V ≠ ⊤) :
    T.count * E.rk (g * p T.x (.read a T.w) : D) = E.rk g := by
  have le (a b) : E.rk (g * p T.x (.read a T.w) : D) ≤ E.rk (g * p T.x (.read b T.w) : D) := by
    rw [← hp.cross _ b a _, ← mul_assoc]
    exact E.rk_mul_le_left _ _ h
  rw [le_antisymm (le a 0) (le 0 a)]
  exact T.rk_e hp g hc h

theorem rk_pair (T : Tile) (hp : PenRel p) (hq : PenRel q)
    (comm : ∀ n n', Commute (p T.x n) (q T.x n'))
    (g : D) (hcx : ∀ n, Commute g (p T.x n)) (hcy : ∀ n, Commute g (q T.x n))
    (a b : A) (h : E.length V ≠ ⊤) :
    (T.count : ℝ)^2 * E.rk (g * (p T.x (.read a T.w) * q T.x (.read b T.w)) : D) = E.rk g := by
  rw [sq, mul_assoc, ← mul_assoc g,
    T.rk_read hq _ (fun _ => .mul_left (hcy _) (comm _ _)) _ h, T.rk_read hp g hcx a h]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile
