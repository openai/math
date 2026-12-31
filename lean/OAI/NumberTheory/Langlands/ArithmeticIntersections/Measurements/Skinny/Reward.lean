module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Requests
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Sampling
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Brass

/-!
# The horizontal comparison using skinny support

To use: take a reward as usual (or a demand with visibility).
Require skinny versions of the dilated plays tracking the originals.
Then skinny Support also pays the reward (or meets the demand).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open PF PF.Wide PF.Skin Entropy Entropy.Thin
set_option autoImplicit false
open Entropy.Horiz Arith
open scoped PrimeCentral

variable [VerticalSystem]
    {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {N : Type} [Nontrivial N] {X : Roster B N}
    {S : Station X}
    {I : Type} {r : I → Request}
    {a : Apt N} {E : Finset Nat.Primes}

def Tracked (G : Net S.samples) (d : Horiz.Input S a r) :=
  ∃ P Q, G.Tracks P (S.play d.x) ∧ G.Tracks Q (S.play d.y)

variable {G : Net S.samples} (e : G.Echo)
include e

section

variable [TestAPI] [Finite I] (hr : ∀ i, (r i).Valid E)
variable (d : Horiz.Input S a r) {P Q : ℝ → G.samples.Pack d.L}

omit [TestAPI] in
theorem linked_enhanced (x : G.Tracks P (S.play d.x)) :
    G.Linked (P 1 * extensions G.samples a d.requests 1) d.enhanced :=
  (x.2 1 zero_le_one).mul (linked_extensions e a d.requests 1)

theorem stats (x : G.Tracks P (S.play d.x)) :
    d.b.price G.samples (P 1 * extensions G.samples a d.requests 1) = d.stats :=
  batch_price e _ (linked_enhanced e d x)

theorem admits (x : G.Tracks P (S.play d.x))
    {fee : ℝ} (h : d.Admits E fee) :
    ∃ Δ, Tolerates G.samples a d.requests (d.b.grow G.samples P) Δ ∧
      d.b.Menu G.samples (P 1 * extensions G.samples a d.requests 1) E Δ fee := by
  obtain ⟨Δ, t, k⟩ := h
  exact ⟨Δ, reflect_tolerates e a _ (Q := d.left)
    (fun z hz => linked_grow e d.b (x.2 z hz.le)) t,
    reflect_menu e d.b (linked_enhanced e d x) k⟩

include hr

theorem linked_supporting (x : G.Tracks P (S.play d.x)) {z : ℝ} (hz : 0 ≤ z) :
    G.Linked (Thin.read G.samples a d.requests (d.b.grow G.samples P) z) (d.supporting z) :=
  linked_read e a _ hr (linked_grow e d.b (x.2 z hz))

theorem linked_measured (y : G.Tracks Q (S.play d.y)) :
    G.Linked (Thin.read G.samples a d.requests (d.b.grow G.samples Q) 1) d.measured :=
  linked_read e a _ hr (linked_grow e d.b (y.2 1 zero_le_one))

end

variable [SaveAPI] [Finite I] (hr : ∀ i, (r i).Valid E)
variable {M : PF.Market S.samples} [(G.market M).Law] (hm : Licensed S M)
variable {Y : ∀ i, (r i).idx → Ridge.Report} (u : Support G.samples a (G.market M) E r Y)

include hr hm u

theorem Reward.bound (q : Reward S a E r) (d : Tracked G q.d) :
    q.Bound Y := by
  let := Fintype.ofFinite I
  have := q.live
  obtain ⟨P, Q, x, y⟩ := d
  have H := hm.compatible _ _
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, q.s.mem⟩))
    q.valid.supporting q.valid.measured q.valid.restrict
  obtain ⟨Δ, t, k⟩ := admits e _ x q.budget
  refine invoice (e.widen hm.widen) u _ _ (x.compatible y (Nat.cast_nonneg _) H)
    q.valid.sensors t k q.s.bounds ?_ q.s.mem q.s.pos q.s.mass q.s.bounded ?_
  · intro p hp i
    rw [(linked_measured e hr q.d y p i).price]
    exact q.prices.2 p hp i
  · intro i hi
    rw [(linked_supporting e hr q.d x q.s.pos.le _ i).price]
    exact q.prices.1 i hi

theorem Demand.bound (v : Visibility S a E r) (q : Demand S a E r) (d : Tracked G q.d) :
    q.Bound Y := by
  obtain ⟨w, hw, k⟩ := map_demand' v q
  exact (k Y).mp (Reward.bound e hr hm u w (hw.symm ▸ d))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
