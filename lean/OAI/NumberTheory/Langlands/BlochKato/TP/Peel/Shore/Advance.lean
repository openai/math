module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Lunch

/-!
# AV Peel: one peeling step, and iteration

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Real

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  [Group K] [GalCompact K] [BorelSpace K] in
lemma scale_le {F : Profile K} {b : ℝ≥0} (hb : (b:ℝ) ≤ 1) : b • F ≤ F := by
  intro x
  rw [Profile.smul_apply]
  exact mul_le_of_le_one_left (Profile.nonneg_apply _ _) hb

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma coin_mono (q) {u v} (h : u ≤ v) : coin K q u ≤ coin K q v := by
  have e := coin_nonneg (K := K) (v := q) (sub_nonneg.mpr h)
  rwa [coin, sub_smul, map_sub, sub_nonneg] at e

variable {s : Shore K} {p q : Stage K} {C : ℝ} {g : s.Rig C} {h : ℝ}
  {x y z v : s.A} {P : s.A → s.A → Prop}

namespace Safe

variable (g) in
/-- After packing an approximation to y, itself cheaper in fee,
the packed section actually descends in fee to give the next approximation. -/
private lemma descent (a : s.Safe p C h) (d : s.Safe q C h) (n : Next p C h q)
    (ps : s.Service p.toPort g.pack P)
    (hy : y ∈ s.W q.f 0) (ag : z-y ∈ s.J p.f h p.F) (pv : P z v) :
    v ∈ s.W q.f 0 ∧ v-y ∈ s.J q.f h q.F := by
  have len : p.f-q.f ≤ p.ℓ := by linarith only [a.long, d.fee, a.nn]
  have low : -q.f ≤ h := by linarith only [d.fee, a.nn]
  have hz : z ∈ s.J p.f (-q.f) p.F :=
    (sub_add_cancel z y) ▸ add_mem (J_shrink g.lit low ag) (W_le_J (by simpa using hy))

  have w := ps.read pv ((p.f-q.f)/p.ℓ)
    (div_nonneg (sub_nonneg.mpr n.lower) a.length.le)
    ((div_le_one a.length).mpr len) 0 (zero_mem _)
  rw [div_mul_cancel₀ _ a.length.ne', sub_sub_cancel, sub_zero, sub_zero,
    show p.f - q.f - p.f = -q.f by abel] at w
  refine ⟨w hz, ?_⟩
  rw [← J_pull g.lit d.gentle (by linarith only [low] : -h ≤ q.f) n.lower]
  refine ⟨sub_mem (w hz) hy, ?_⟩
  obtain ⟨b, e, k⟩ := n.slack
  have nn := div_nonneg (add_nonneg a.fee a.nn) a.length.le
  have le : q.F ≤ p.F := e ▸ scale_le (by linarith only [k, nn])
  have t := ps.track pv (NNReal.mk _ nn) b (NNReal.coe_lt_coe.mp k)
  rw [NNReal.coe_mk, div_mul_cancel₀ _ a.length.ne', ← e,
    show p.f + h - p.f = h by abel] at t
  rw [show v-y = (z-y)-(z-v) by abel]
  exact sub_mem (J_anti g.lit d.gentle a.gentle le ag) t

/-- Single peeling step. -/
theorem advance (a : s.Safe p C h) (d : s.Safe q C h) (n : Next p C h q)
    (hy : y ∈ s.W q.f 0) (b : Batch p g x) (k : s.Carry p h (y-x)) :
    s.Carry q h y := by
  obtain ⟨_, ps⟩ := g.reliable g.toWarm _ a.toFit
  apply Point.Force.spend (a.lunch b k ps)
  rintro m ⟨z, v, ag, pv, f⟩
  obtain ⟨hv, hnext⟩ := a.descent g d n ps (act_mem m hy) ag pv
  rw [← sub_sub_cancel p.f q.f] at hv
  have nn := sub_nonneg.mpr n.lower
  have small := a.place.prefix_x g.lit nn ⟨ps.output pv, hv⟩
  have hi := high_sub (a := ink K (p.f-q.f)) (i := s.x) a.high (by
    rw [ink_width, a.x]; linarith only [a.long, a.nn, d.fee])
  have ha := (ink_nonneg (K := K) _).mpr nn
  have e := a.take g hi (sub_le_self _ (Finsupp.single_nonneg.mpr ha))
    ha (sub_add_cancel _ _) small f
  have out := e.mono g hi
    (le_trans (by unfold Toll.out; linarith only [a.loss g]) n.radius)
    (show _ ≤ q.c - p.c from by
      have := n.cost; unfold Toll.total at this; linarith only [this, a.pay])
  apply out.force.imp
  intro u hu
  have pl := a.place.sub_x (Stamp.ink (p.f-q.f))
  rw [sub_sub_cancel] at pl
  exact ⟨_, ⟨_, pl, hi, hu⟩, by rw [mul_smul, ← smul_sub]; exact act_mem u hnext⟩

variable {t : ℕ →₀ Pole K}

variable (g) in
/-- Final geometry. When y itself occupies the skinny bay, the pack agrees
on x prefix, so can reclaim y. First via unary read patch on x to restore
that axis, then via unary restriction at y's axis. -/
private lemma arrive (a : s.Safe p C h) (d : s.Dock p h t)
    (ps : s.Service p.toPort g.pack P)
    (hy : y ∈ s.X t) (ag : z-y ∈ s.J p.f h p.F) (pv : P z v)
    (w : s.Holds p.t (p.r + C*p.tick + 2) (p.pay + p.many*p.pay) v) :
    s.Holds t (p.out C) (p.total-p.c) y := by
  have hl : h ≤ p.ℓ := by linarith only [a.long, d.free]
  have nn := div_nonneg a.nn a.length.le
  obtain ⟨u, cut, e⟩ := d.cut
  let t' := p.t - Finsupp.single s.x (coin K p.q (p.ℓ-h))
  have small : t ≤ s.bay p.toPort (h/p.ℓ) := by
    rw [e, bay, sub_mul, one_mul, div_mul_cancel₀ _ a.length.ne']
    exact sub_le_sub le_rfl (Finsupp.single_le_single.mpr (coin_mono _ cut))
  have nx := coin_nonneg (K := K) (v := p.q) (sub_nonneg.mpr hl)
  have ny := coin_nonneg (K := K) (v := p.q) ((mul_nonneg nn a.moment.le).trans cut)
  have s' : t ≤ t' := e ▸ sub_le_self _ (Finsupp.single_nonneg.mpr ny)
  have s'' : t' ≤ p.t := sub_le_self _ (Finsupp.single_nonneg.mpr nx)

  have hz := ps.read pv _ nn ((div_le_one a.length).mpr hl) y (g.mono small hy)
  rw [div_mul_cancel₀ _ a.length.ne', show h-p.f=h by rw [d.free, sub_zero]] at hz
  have diff := a.place.prefix_x g.lit a.nn
    ⟨sub_mem (g.mono (s'.trans s'') hy) (ps.output pv),
      by rw [← neg_sub v y]; exact neg_mem (hz ag)⟩
  have hi := high_mono d.high s'
  have off : Off sky (coin K p.q (p.ℓ-h)) := .of nx (Stamp.foreign a.spare _)
  have mark : Pole.width (ink K h) = s.width t' s.x := by
    rw [ink_width, width_sub, a.x, coin_width, sub_sub_cancel]
  have w' := a.read g hi s'' (sub_add_cancel _ _)
    ((inf_comm _ (ink K h)).trans (off.coin_inf a.nn)) mark (g.mono s' hy) w diff
  have w'' := a.take g d.high (s'.trans s'') (i := s.y) ny
    (by rw [e, sub_add_cancel]) hy w'
  exact w''.mono g d.high (by unfold Toll.out; linarith only)
    (by unfold Toll.total; linarith only)

theorem finish (a : s.Safe p C h) (d : s.Dock p h t)
    (hy : y ∈ s.X t) (b : Batch p g x) (k : s.Carry p h (y-x)) :
    s.Holds t (p.out C) p.total y := by
  obtain ⟨_, ps⟩ := g.reliable g.toWarm _ a.toFit
  refine ⟨a.out g, (a.lunch b k ps).spend ?_⟩
  rintro m ⟨z, v, ag, pv, w⟩
  simpa only [mul_smul] using (a.arrive g d ps (act_mem m hy) ag pv w).force

end Safe

open Finset

/-- Peel blocks downward from N to 0. -/
theorem peel {t} (N : ℕ) (p : ℕ → Stage K)
    (safe : ∀ i ≤ N, s.Safe (p i) C h)
    (step : ∀ i < N, Next (p (i+1)) C h (p i))
    (endAt : s.Dock (p 0) h t) (hy : y ∈ s.X t) (yw : y ∈ s.W 0 0)
    (x : ℕ → s.A)
    (b : ∀ i ≤ N, Batch (p i) g (x i))
    (k : s.Carry (p N) h (y - ∑ i ∈ range (N+1), x i)) :
    s.Holds t ((p 0).out C) (p 0).total y := by
  induction N with
  | zero => exact (safe 0 le_rfl).finish endAt hy (b 0 le_rfl) (by simpa using k)
  | succ N ih =>
    have fee (i) (hi : i ≤ N) : (p i).f ≤ (p N).f := by
      induction hi using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi r => exact (step i (by omega)).lower.trans r
    apply ih (fun i l => safe i (by omega)) (fun i l => step i (by omega))
      (fun i l => b i (by omega))
    have d := safe N (by omega)
    refine (safe _ le_rfl).advance d (step _ (by omega)) ?_ (b _ le_rfl) ?_
    · refine sub_mem (W_grow g.lit d.fee le_rfl yw) (sum_mem fun i hi => ?_)
      rw [mem_range] at hi
      exact W_grow g.lit (fee i (by omega)) le_rfl (b i (by omega)).loc
    · rwa [sum_range_succ, ← sub_sub] at k

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
