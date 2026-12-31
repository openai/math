module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid

/-!
# Pairing in books

For each wave, we pair it with its bond mate, ordering the two.
Here are some facts about this operation and the corresponding
swap coefficients.

See ADS (jbelt, jfabric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Det

variable [Zoom] [Request] [Design] [Forecast]

namespace Book

variable (b : Book) (s : Stage)

theorem pair_cases (i) :
    b.pair s i = (i, b.bond i) ∨ b.pair s i = (b.bond i, i) := by
  simp only [pair]; split
  · left; rfl
  · right; rfl

variable {b s}

namespace Structural

variable (S : b.Structural s) (i : b.Wave)
include S

theorem bond_pair_fst : b.bond (b.pair s i).1 = (b.pair s i).2 := by
  rcases b.pair_cases s i with a | a <;> rw [a]
  exact S.bond_bond i

theorem bond_pair_snd : b.bond (b.pair s i).2 = (b.pair s i).1 := by
  rw [← S.bond_pair_fst i, S.bond_bond]

theorem weight_pair_fst : b.weight (b.pair s i).1 = b.weight i := by
  rcases b.pair_cases s i with a | a <;> rw [a]
  exact S.weight_bond i

theorem weight_pair_snd : b.weight (b.pair s i).2 = b.weight i := by
  rw [← S.bond_pair_fst i, S.weight_bond, S.weight_pair_fst]

end Structural

namespace Pairs

variable {t : ℝ} (P : b.Pairs s t) (S : b.Structural s)
include P

theorem ne (i) : (b.reed s i).q ≠ (b.reed s (b.bond i)).q := by
  have e := (P i).lt.ne
  rw [coupon] at e
  rcases b.pair_cases s i with a | a <;> rw [a] at e
  · exact e
  · exact e.symm

include S

theorem pair_bond (i) : b.pair s (b.bond i) = b.pair s i := by
  rcases lt_or_gt_of_ne (P.ne i) with h | h <;>
    simp [pair, S.bond_bond, h, not_lt.mpr h.le]

theorem coupon_bond (i) : b.coupon s (b.bond i) = b.coupon s i := by
  rw [coupon, coupon, P.pair_bond S i]

theorem hand_bond (n) (i) : b.hand s n (b.bond i) = b.hand s n i := by
  rw [hand, hand, P.pair_bond S i]

variable (r : Lifts (b.reed s))
include r

theorem lifts_pair : Lifts (b.pair s) := by
  have g : Lifts (fun i => (b.reed s i).q) := r.fst.snd
  have h := S.lifts_bond.post g
  refine .glue₂ (.lt g h) (.lt h g) (fun i _ => lt_or_gt_of_ne (P.ne i)) ?_ ?_
  · exact (LiftsOn.id.pair (S.lifts_bond.restrict _)).congr
      (fun _ hx => (ite_eq_left hx.2).symm)
  · exact ((S.lifts_bond.restrict _).pair .id).congr
      (fun _ hx => (ite_eq_right (not_lt.mpr hx.2.le)).symm)

theorem lifts_coupon : Lifts (b.coupon s) :=
  ((P.lifts_pair S r).fst.post r).pair ((P.lifts_pair S r).snd.post r)

theorem lifts_hand {n} (hn : Lifts n) : Lifts (b.hand s n) := by
  have a := (P.lifts_pair S r).fst.post hn
  have z := (P.lifts_pair S r).snd.post hn
  exact .pair
    (a.fst.neg.pair (a.snd.fst.neg.pair (a.snd.snd.fst.pair a.snd.snd.snd.neg)))
    (z.pair ((z.fst.sub a.fst).pair (.pair (.const (-1 : K)) (z.snd.snd.sub a.snd.snd))))

end Pairs

end Book

namespace InBook.Respects

variable {a b : Book} {e : InBook a b} (h : e.Respects) (s : Stage)
include h

private theorem reed_aux (i : a.Wave) : b.reed s (e.wave i) = a.reed s i := by
  simp only [Book.reed, Book.note, Book.lab, h.freq, h.voice]

theorem pair (i : a.Wave) :
    b.pair s (e.wave i) = (e.wave (a.pair s i).1, e.wave (a.pair s i).2) := by
  simp only [Book.pair, h.bond, h.reed_aux]
  split <;> rfl

theorem coupon (i : a.Wave) : b.coupon s (e.wave i) = a.coupon s i := by
  simp only [Book.coupon, h.pair, h.reed_aux]

theorem restrict_pairs {t : ℝ} (p : b.Pairs s t) : a.Pairs s t := by
  intro i
  have g := p (e.wave i)
  rwa [h.coupon, h.weight] at g

theorem hand {n : a.Wave → Note} {m : b.Wave → Note} (f : ∀ i, m (e.wave i) = n i)
    (i : a.Wave) : b.hand s m (e.wave i) = a.hand s n i := by
  simp only [Book.hand, h.pair, f]

end InBook.Respects

/-! ## Basic active coupon estimates -/

namespace Det

theorem range_pole (s : Stage) (w : Weight) : Bond.Range s (s.pole w) := by
  unfold Params.pole Bond.Range
  split <;> eprice [s.weight_pos]

end Det

namespace Book

/-- The active pole estimate records a comparison for the complex
formula `Hand.m`. We infer a corresponding estimate, then
two-sided price control, for the actual swap entries. -/
structure SwapReady (b : Book) (s : Stage) (G : Rest) (n : b.Wave → Note)
    (i : b.Wave) : Prop where
  tuned : s.Tuned (b.hand s n i).d
  gap : ExactPrice (s.pole (b.weight i)) (s.Λ (b.hand s n i).d)
  denom : ExactPrice (s.pole (b.weight i)) ((s.keys G).d (b.hand s n i).d * s.τ)
  complex : Price (-(s.ny (s.v 230.453)))
    ((b.hand s n i).m (s.keys G) - (b.coupon s i).m₀ s)
  price : Price (-s.pole (b.weight i) - s.ny (s.v 230.115)) (b.swap s G n i)
  low : Low (-s.pole (b.weight i) + s.ny (s.v 230.115)) (b.swap s G n i)

variable {b : Book} {s : Stage} {G : Rest} {n : b.Wave → Note}

theorem SwapReady.approx {i} (h : b.SwapReady s G n i) :
    Price (-(s.ny (s.v 230.453))) (b.swap s G n i - (b.coupon s i).m₀ s) := by
  simpa only [swap, KC.sub_re, KC.ofK_re] using h.complex.re

theorem Pairs.active [BondTheory] {t} (P : b.Pairs s t) (hs : s.Valid)
    (true_scale : Bond.TrueScale s t) (hg : s.Timber G)
    (fresh : ∀ i, Fresh s (n i)) (reed : ∀ i, s.frame.reed (n i) = b.reed s i)
    (i) : b.SwapReady s G n i := by
  have h := BondTheory.coupons hs true_scale (range_pole s (b.weight i))
  have a := h.active G _ _ hg (fresh (b.pair s i).1) (fresh (b.pair s i).2)
  rw [reed, reed] at a
  obtain ⟨g, l, d, z⟩ := a (P i)
  obtain ⟨p, q⟩ := h.m₀_price _ (P i)
  have zr := z.re
  rw [KC.sub_re, KC.ofK_re] at zr
  refine ⟨g, l, d, z, price_carry p (zr.mono ?_), low_carry q (zr.high ?_)⟩
  all_goals
    unfold Params.pole
    split <;> eprice [s.weight_pos]

end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
