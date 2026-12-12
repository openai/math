module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Radius

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Clip Tuning

private def cap := sandwich.choose
private def extra := ⌈Theta.intensity.choose⌉₊

theorem bracket : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e),
    b.V ≤ b.N 1 0 ∧ conj b.V ≤ b.N 0 1 ∧ tally b.V + tally (b.N 1 0) ≤ 2 := by
  eventually M =>
  intro _ e b
  let err := 16 * (r e / ((b.n:★ ℝ)+1)) + cap
  obtain ⟨x,hx,lo,lo',hi,sum⟩ :
      ∃ x : ShortPad e, x.Viable ∧
       (flare e).D (b.S 1 0) ≤ err ∧
       (shade e).D (b.S 0 1) ≤ err ∧
       (b.S 1 0).D x ≤ err ∧
       x.length + (flare e).length ≤ unit e + unit e + extra + cap := by
    have c := b.cert
    transfer +zeta [c]
    obtain ⟨p,m,rfl⟩ := c
    obtain ⟨s,i,j⟩ := sandwich.choose_spec e _ _ (beaconOK _ true) (ready_good (m.ready 1))
    obtain ⟨_,k,_⟩ := sandwich.choose_spec e _ _ (beaconOK _ false) (ready_good (m.ready 0))
    refine ⟨_, rightOK _ (beaconOK _ true), ?_⟩
    simp only [wave, Int.cast_one, Int.cast_zero, Nat.cast_ofNat]
    rw [tile_mid _ (show (1:ℤ)+0=1 by decide), tile_mid _ (show (0:ℤ)+1=1 by decide)]
    refine ⟨i.trans (add_le_add ?_ le_rfl),k.trans (add_le_add ?_ le_rfl),
      j.trans (add_le_add ?_ le_rfl),s.trans (add_le_add ?_ le_rfl)⟩
    · exact le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) m.high
    · exact le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) m.low
    · exact le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) m.high
    · exact (Theta.intensity.choose_spec.choose_spec e).1.trans
        (add_le_add (by rw [rig_width]; exact le_of_eq (by ring)) (Nat.le_ceil _))
  obtain ⟨X,s⟩ := b.sound_for Unit hx
  have h := ‡heart b
  have tiny : Tiny (err / r e) := by
    unfold err
    rw [add_div,mul_div_assoc,div_right_comm, div_self b.huge.ne_zero]
    exact ((Limited.ofNat _).mul_tiny
      (Limited.one.div_huge (b.large.add_limited Limited.one))).add
        ((Limited.natCast _).div_huge b.huge)
  refine ⟨b.le_of_cost h.flare_sound (b.rep ..) lo tiny,
    b.le_of_cost h.shade_sound (b.rep ..) lo' tiny,?_⟩
  rw [add_comm]
  refine (add_le_add (ht_mono (b.le_of_cost (b.rep ..) s hi tiny)) le_rfl).trans ?_
  rw [s.ht,h.flare_sound.ht, ← map_add]
  unfold unit at sum
  apply (zoom_mono b.uh.nonneg sum).trans
  rw [map_add,map_add,map_add,zoom_self b.uh.ne_zero,
    zoom_small b.uh (Limited.natCast _), zoom_small b.uh (Limited.natCast _)]
  norm_num

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
