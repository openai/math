module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PriceFuse
import OAI.NumberTheory.Langlands.PricePeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.CrossBill
import OAI.NumberTheory.Langlands.ResonanceBridge
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
import OAI.NumberTheory.Langlands.RatAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic
import OAI.NumberTheory.Langlands.PrimeBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Index conditions via relay

Index cuts have zero cost; away disjointness and the increment rule
transfer sectorwise using respectively strip disjointness and period
identities. Then group to the bottom field.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} [LengthComplete R.G] {v : R.Place}
  (s : Specialization v) [s.Good]
  {Y : R.Bundle} {x y : Y.Cut} {a b d : ℝ}

private lemma includeStrip (hab : a ≤ b) (hd : b - a ≤ d)
    (h : (s.prism Y).strip 0 d x ≤ (s.prism Y).strip 0 d y) :
    s.sp a b Y x ≤ s.sp a b Y y := by
  have e := shift_mono h (le_refl a)
  rw [Prism.shift_strip, Prism.shift_strip, zero_add] at e
  rw [← v.grow_le_grow a b Y]
  change s.strip a b Y x ≤ s.strip a b Y y
  rw [← s.strip_prism Y hab, ← s.strip_prism Y hab,
    ← Prism.strip_subinterval _ le_rfl hab (sub_le_iff_le_add.mp hd),
    ← Prism.strip_subinterval _ le_rfl hab (sub_le_iff_le_add.mp hd) y]
  exact sup_le_sup (inf_le_inf e le_rfl) le_rfl

private lemma disjointStrip (hab : a ≤ b)
    (h : (s.prism Y).strip 0 (b-a) x ⊓ (s.prism Y).strip 0 (b-a) y = 0) :
    s.sp a b Y x ⊓ s.sp a b Y y = ⊥ := by
  have e := congrArg (shift · a) h
  simp only [shift_inf, Prism.shift_strip, zero_add, sub_add_cancel] at e
  rw [s.strip_prism Y hab, s.strip_prism Y hab] at e
  apply le_bot_iff.mp
  rw [← v.grow_le_grow a b Y, grow_inf, grow_bot, min_eq_left hab]
  exact e.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Relay

open First Mixed

variable {o : OrdFrame} {T : PlaceTower}
  {R : Arith} [R.Coherent] [R.Complete]
  {n : ℕ} {F : GField} {m : o.Axes} {W : o.Width} {Y : R.Bundle}
  {M : Machine o T} {A : Palette R (T.K n)}

section
variable {E : Reed F Y.Cut} {P : ScorePair (M.Slab F m W) Y.Cut} (h : Relay E P A)
include h

theorem index_cut {i : Ix} (hi : 0 ≤ i) : P.cut (M.index F m W i) (E.index i) :=
  h.sync.index h.valid h.full.toValid hi

theorem index_clear {i : Ix} (hi : 0 ≤ i) : Y.Clear (E.index i) := by
  rw [Arith.Bundle.Clear, (h.resonant.costs (h.index_cut hi)).2]
  change _ * M.d _ (M.index ..) = _
  rw [M.d_index, mul_zero]

theorem sector_away [Win.RoomAPI] (hf : M.Full) (hc : F ≤ T.K n)
    (v : FinPlace (T.K n)) [(A.spec v).Good]
    {i : Ix} (hi : 0 ≤ i) (he : i v.p = 0)
    {f : Profile F.G} (hs : f.Step) (hw : i.degree + f.mass ≤ W.w)
    {a b : ℝ} (hab : a ≤ b) :
    A.sp v a b Y (E.index i) ⊓ A.sp v a b Y (E.slot f) = ⊥ := by
  rw [add_comm] at hw
  rw [inf_comm]
  let Q := (M.ar n).rooms (M.shift n) v (tape F m W)
  apply (A.spec v).disjointStrip hab
  apply ((h.resonant.prism_bills v Q).strip_disjoint_iff (h.cut hs) (h.index_cut hi)).mp
    _ (b-a) (sub_nonneg.mpr hab)
  intro t ht
  rw [Q.prism_strip, Q.prism_strip, ← Q.lift_inf]
  have e := hf.away (m := m) hc ⟨v,rfl⟩ hs hi hw he 0 t
  change Q.lift (M.sp n v (M.slot F m W f) 0 t ⊓ M.sp n v (M.index F m W i) 0 t) = _
  dsimp only at e
  rw [e, Q.lift_bot, shift_zero]

end

theorem sector_increment [Win.RoomAPI]
    {E : Reed (T.K n) Y.Cut} {P : ScorePair (M.Slab (T.K n) m W) Y.Cut} (h : Relay E P A)
    (v : FinPlace (T.K n)) [(A.spec v).Good]
    {x u t a b : ℝ} (hu : 0 ≤ u) (ht : u < t) (hw : t ≤ W.w)
    (hab : a ≤ b) (hd : b - a ≤ (t-u) * Real.exp x) :
    A.sp v a b Y (E.slot (period (T.K n) u v.p x)) ≤
    A.sp v a b Y (E.index (Finsupp.single v.p t)) := by
  let Q := (M.ar n).rooms (M.shift n) v (tape (T.K n) m W)
  have e := h.medium.hasPeriod n m W v Q x _ h.mp h.wp
    (mul_pos h.wp (Real.exp_pos x)) le_rfl
  dsimp only at e
  rw [mul_div_cancel_left₀ _ h.wp.ne'] at e
  apply (A.spec v).includeStrip hab hd
  apply (h.full.toValid.period_iff _ (Real.exp_pos x) v.p x).mp _ _ _ hu ht hw
  exact ((h.resonant.prism_bills v Q).send_eq_send_iff
    ((h.sync.ramp (step_period ..)).scale _) ((h.sync.weight _ _).scale _)).mp e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Relay

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open First Mixed

private lemma box_le {F K : GField} (hi : F ≤ K)
    (c : Box 0.54) (p : Nat.Primes) :
    refineSlot hi c.profile ≤ period K (c.age * logPrime p) p c.band.lo := by
  intro z
  rw [refineSlot_apply, Box.profile, Box.bar, period, Profile.slab,
    mul_div_cancel_right₀ _ (logPrime_pos p).ne']
  have bound : (0.54 : ℝ) ≤ logPrime p :=
    ((by norm_num : (0.54 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le).trans
      (log_two_le_logPrime p)
  by_cases h : (z.1, GField.res hi z.2) ∈ TimeGroup.rect c.band.lo c.band.hi Set.univ
  · have hc : z ∈ TimeGroup.rect c.band.lo (c.band.lo + logPrime p) Set.univ :=
      ⟨⟨h.1.1,h.1.2.trans (sub_le_iff_le_add'.mp (c.band.short.trans bound))⟩, trivial⟩
    rw [Profile.bar_mem _ _ h, Profile.bar_mem _ _ hc]
  rw [Profile.bar_notMem _ _ h]
  exact Profile.nonneg ..

private lemma below_p {K : GField} {v : FinPlace K} {p : Nat.Primes}
    (h : v.restrict (GField.incl bot_le) = botPrime p) : v.p = p := by
  rw [← v.p_restrict (GField.incl bot_le), h, p_botPrime]

open Arith

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {n : ℕ} {m : o.Axes} {W : o.Width} {B : Base} [B.Regular] [B.R.Full] {x : Hub B.R}
  {P : ScorePair (M.Slab (T.K n) m W) x.X.Cut}
  [Win.RoomAPI] [HaveCanSpec] [HaveGroupingKit]

set_option backward.isDefEq.respectTransparency.types false in
theorem Relay.works (h : Relay (x.reed (T.K n)) P (B.pal (T.K n)))
    (hc : x.Covers (T.K n)) (hf : M.Full)
    (ha : ∀ F, F ≤ T.K n → IsActive (B.pal F) x.X (P.ratio * m.r (T.K n)) W.w (x.slot F)) :
    x.Works B.pal (Set.Iic (T.K n)) (P.ratio * m.r (T.K n)) W.w ∧
    x.Away (B.pal ⊥).P (Set.Iic (T.K n)) W.w := by
  have hg := standardGood (B := B) (T.K n)
  have hpal := pal_group (B := B) (bot_le (a := T.K n))
  refine ⟨⟨⟨h.full.toValid.r_pos.le, h.wp.le, h.neutral, h.slots.rank, h.index_clear,
    h.full.index_rank, h.full.index_sup⟩, fun hf => ha _ hf, fun _ hK h => hc.refine h hK, ?_⟩, ⟨?_⟩⟩
  · intro p c t a b ht hw hab hd
    rw [← hc bot_le]
    apply (hpal (botPrime p)).sp_le
    rintro ⟨v, hv⟩
    have he := below_p hv
    subst p
    have := hg.spec v
    have hu := mul_nonneg c.pos.le (logPrime_pos v.p).le
    refine le_trans ?_ (h.sector_increment v hu ht hw hab (x := c.band.lo) hd)
    apply ((B.pal (T.K n)).spec v).sp_mono
    exact sup_eq_right.mp ((h.full.slot_sup ..).symm.trans
      (congrArg (x.slot (T.K n)) (sup_eq_right.mpr (box_le bot_le c v.p))))
  · intro p i hi he F hF f hs hw a b hab
    rw [← hc hF]
    apply (hpal (botPrime p)).sp_disjoint
    rintro ⟨v,hv⟩
    have := hg.spec v
    have he' := below_p hv
    subst p
    have hs' : (refineSlot hF f).Step := hs.step.map (fun x g => x (GField.res hF g))
    exact h.sector_away hf le_rfl v hi he hs' (by rwa [refineSlot_mass]) hab

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
