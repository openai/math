module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Sieve
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp

/-!
The Sharp laws, recentered on a length lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]

open Rectangular (duet)

structure Price (c : Catalog (Profile K) (Pole K)) (t : Weight) (W : Box (Pole K) → L) :
    Prop extends Rect t W where
  pull {i j d F q} (ne : i ≠ j) (g : c.Good F) (nn : 0 ≤ q) :
      W d ⊓ sieve W i j (c.Test F) (d + duet i j q) = sieve W i j (c.Test F) d
  lower {i j d F μ ν z r} (ne : i ≠ j)
      (g : c.Good F) (rate : c.Rate F μ ν z r)
      (wi : μ < (t.atBox d).w i) (wj : ν < (t.atBox d).w j) :
      (((t.atBox d).w i - μ) * ((t.atBox d).w j - ν) - z) *
          (t.atBox d).coeff {i,j} ≤
        rk (sieve W i j (c.Test F) d)
  upper {i j d F μ ν z r} (ne : i ≠ j)
      (g : c.Good F) (rate : c.Rate F μ ν z r) :
      rk (sieve W i j (c.Test F) d) ≤
        max ((t.atBox d).w i - μ) 0 * max ((t.atBox d).w j - ν) 0 *
          (t.atBox d).coeff {i,j}
  high {i j d F μ ν z r} (ne : i ≠ j)
      (g : c.Good F) (rate : c.Rate F μ ν z r)
      (wi : r < (t.atBox d).w i) (wj : r < (t.atBox d).w j) :
      rk (sieve W i j (c.Test F) d) =
        (((t.atBox d).w i - μ) * ((t.atBox d).w j - ν) - z) *
          (t.atBox d).coeff {i,j}
  guard {i j d A B C r} (ne : i ≠ j)
      (g : c.Guard A B C r) (ga : c.Good A.1) (gb : c.Good B.1) (gc : c.Good C.1)
      (wi : r < (t.atBox d).w i) (wj : r < (t.atBox d).w j) :
      sieve W i j (c.Test C.1) (d - duet i j C.2) ≤
        sieve W i j (c.Test A.1) (d - duet i j A.2) ⊔ sieve W i j (c.Test B.1) (d - duet i j B.2)

variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}
variable {c : Catalog (Profile K) (Pole K)}

omit [OrderBot L] [Valley L] in
theorem Price.shift (h : Price c t W) (B : Box (Pole K)) :
    Price c (t.atBox B) (fun C => W (B+C)) where
  toRect := h.toRect.shift B
  pull ne g nn := by rw [sieve_add, sieve_add, ← add_assoc]; exact h.pull ne g nn
  lower ne g rate := by rw [sieve_add, ← Weight.atBox_add]; exact h.lower ne g rate
  upper ne g rate := by rw [sieve_add, ← Weight.atBox_add]; exact h.upper ne g rate
  high ne g rate := by rw [sieve_add, ← Weight.atBox_add]; exact h.high ne g rate
  guard ne g ga gb gc := by
    simp only [sieve_add, ← add_sub_assoc, ← Weight.atBox_add]
    exact h.guard ne g ga gb gc

variable {M : Type*} [ConditionallyCompleteLattice M] [Ranked M] [OrderBot M] [Valley M]

variable {V : Box (Pole K) → M}

omit [Valley L] [Valley M] [OrderBot L] [OrderBot M] in
theorem Twin.eq_iff {ι} {u : ι → L} {v : ι → M} (h : Twin u v)
    {x y x' y'} (mx : Match u v x x') (my : Match u v y y') :
    x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, h.le_iff mx my, h.le_iff my mx]

theorem Price.twin (h : Price c t W) (tw : Twin W V) : Price c t V where
  meet B C := (tw.eq_iff ((Match.atom B).inf (.atom C)) (.atom _)).mp (h.meet B C)
  len B := (tw.rk_eq (.atom B)).symm.trans (h.len B)
  pull ne g nn := (tw.eq_iff ((Match.atom _).inf match_sieve) match_sieve).mp (h.pull ne g nn)
  lower ne g rate := by rw [← tw.rk_eq match_sieve]; exact h.lower ne g rate
  upper ne g rate := by rw [← tw.rk_eq match_sieve]; exact h.upper ne g rate
  high ne g rate := by rw [← tw.rk_eq match_sieve]; exact h.high ne g rate
  guard ne g ga gb gc := by
    rw [← tw.le_iff match_sieve (match_sieve.sup match_sieve)]
    exact h.guard ne g ga gb gc

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
