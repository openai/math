module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Base

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

variable [M : World] [Arith M] [BandRules M]
variable {e : ★ Engine} {b : Base e}

structure Segment (d : ℕ) (A B : b.Orb Unit) : Prop where
  le : A ≤ B
  len : tally B = tally A + 1
  lo : Focused d A
  hi : Focused d B

structure Cross (d : ℕ) (A B : b.Orb Unit) : Prop where
  seen {K : Band} : K.Holds (r e) (d+8) → 1 ≤ gap (band K A) (band K B)

/-- Disk transversality, to be proven separately. -/
def Base.Forks (b : Base e) :=
  ∀ (d : ℕ) (p q u v : ℤ),
    Segment d (b.N p q) (b.N (p+1) q) →
    Segment d (b.N u v) (b.N u (v+1)) →
    ((b.N p q = b.N u v → Cross d (b.N (p+1) q) (b.N u (v+1))) ∧
      (b.N (p+1) q = b.N u (v+1) → Cross d (b.N p q) (b.N u v)))

variable {d : ℕ} {A B C D : b.Orb Unit}

theorem Cross.full (seen : Cross d B C) (cheap : gap B C ≤ 1) : gap B C = 1 := by
  obtain ⟨K,_,h⟩ := Band.exists_holds b.huge ((Limited.natCast d).add (Limited.ofNat 8))
  exact le_antisymm cheap ((seen.seen h).trans (gap_band ..))

theorem Cross.leaving (seen : Cross d B C)
    (f : Segment d A B) (g : Segment d A C) :
    B ⊓ C = A ∧ tally (B ⊔ C) = tally C + 1 ∧
      Focused (d+8) (B ⊔ C) := by
  have eq := seen.full ((gap_anti_right g.le B).trans
    (by rw [gap_of_le f.le,f.len]; exact (by ring_nf : tally A + 1 - tally A = 1).le))
  have bot : A = B ⊓ C :=
    eq_of_ht_le (le_inf f.le g.le) (by rw [ht_inf,f.len,eq,add_sub_cancel_right])
  have top : tally (B ⊔ C) = tally C + 1 := by rw [ht_sup,eq,add_comm]
  refine ⟨bot.symm,top,fun K h => ?_⟩
  have res : Resolved K C (B ⊔ C) := by
    refine ⟨le_sup_right,?_⟩
    change tally (band K (B ⊔ C)) - tally (band K C) = _
    rw [← gap_of_le (band_mono K le_sup_right), ← gap_of_le le_sup_right]
    refine le_antisymm (gap_band ..) ?_
    rw [gap_sup_left_eq le_rfl,eq]
    exact (seen.seen h).trans (gap_mono_left (band_mono K le_sup_left) _)
  exact res.sharp ⟨le_rfl,res.le⟩ ⟨res.le,le_rfl⟩
    (g.hi (h.mono (le_add_of_nonneg_right (by norm_num))))

theorem Cross.arriving (seen : Cross d C B)
    (f : Segment d C D) (g : Segment d B D) :
    B ⊔ C = D ∧ tally (B ⊓ C) = tally C - 1 ∧
      Focused (d+8) (B ⊓ C) := by
  have eq := seen.full ((gap_mono_left f.le B).trans
    (by rw [gap_of_le g.le,g.len]; exact (by ring_nf : tally B + 1 - tally B = 1).le))
  have top : B ⊔ C = D :=
    eq_of_ht_le (sup_le g.le f.le) (by rw [g.len,sup_comm,ht_sup,eq,add_comm])
  refine ⟨top,by rw [inf_comm,ht_inf,eq],fun K h => ?_⟩
  have res : Resolved K (B ⊓ C) C := by
    refine ⟨inf_le_right,?_⟩
    change tally (band K C) - tally (band K (B ⊓ C)) = _
    rw [← gap_of_le (band_mono K inf_le_right), ← gap_of_le inf_le_right]
    refine le_antisymm (gap_band ..) ?_
    rw [gap_inf_right_eq le_rfl,eq]
    exact (seen.seen h).trans (gap_anti_right (band_mono K inf_le_left) _)
  exact res.sharp ⟨res.le,le_rfl⟩ ⟨le_rfl,res.le⟩
    (f.lo (h.mono (le_add_of_nonneg_right (by norm_num))))

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
