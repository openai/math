module

public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Prefix cutting in ranked lattices

A `Flow` drops the first d units: a semigroup of sup-preserving gap
contractions with rank-nullity. We can thus recover the part of x
supported on those first d units (`front`), without requiring existence
of an entire prefix object.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry

variable {α β : Type*}
  [Lattice α] [OrderBot α] [Ranked α] [Lattice β] [OrderBot β] [Ranked β]

structure Sends (f : α → β) : Prop where
  bot : f ⊥ = ⊥
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  gap_le (x y) : gap (f x) (f y) ≤ gap x y

variable {f : α → β}

lemma Sends.mono (h : Sends f) : Monotone f :=
  fun _ _ xy => gap_nonpos.mp ((h.gap_le ..).trans (gap_nonpos.mpr xy))

lemma Sends.delta (h : Sends f) {x y} (xy : x ≤ y) :
    rk (f y) - rk (f x) ≤ rk y - rk x := by
  simpa only [gap, inf_eq_right.mpr xy, inf_eq_right.mpr (h.mono xy)] using h.gap_le y x

lemma Sends.rdist_le (h : Sends f) (x y) : rdist (f x) (f y) ≤ rdist x y :=
  add_le_add (h.gap_le ..) (h.gap_le ..)

open Filter

lemma Sends.le_lub [RankCC α] (h : Sends f) {s : Set α} {x y} (hx : IsLUB s x)
    (hy : ∀ z ∈ s, f z ≤ y) : f x ≤ y := by
  classical
  let := Ranked.metricSpace α
  let := Ranked.metricSpace β
  let := RankMetric.orderClosedTopology β
  let := RankMetric.supConvergenceClass α
  have lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b => by
    simpa using show dist (f a) (f b) ≤ dist a b from h.rdist_le ..
  let g (F : Finset s) : α := F.sup Subtype.val
  have mono : Monotone g := fun _ _ e => Finset.sup_mono e
  have lub : IsLUB (Set.range g) x := by
    constructor
    · rintro _ ⟨F,rfl⟩
      exact Finset.sup_le fun i _ => hx.1 i.property
    · intro z hz
      refine hx.2 fun a ha => hz ?_
      exact ⟨{⟨a,ha⟩}, by simp [g]⟩
  refine le_of_tendsto ((lip.continuous.tendsto _).comp (tendsto_atTop_isLUB mono lub))
    (Eventually.of_forall fun F => ?_)
  change f (F.sup Subtype.val) ≤ y
  induction F using Finset.induction_on with
  | empty => simp [h.bot]
  | insert a F _ ih => rw [Finset.sup_insert,h.sup]; exact sup_le (hy a a.property) ih

class Flow (α : Type*) [Lattice α] [OrderBot α] [Ranked α] extends RankCC α where
  rk_bot : rk (⊥ : α) = 0
  skip : ℝ → α → α
  skip_zero : ∀ x, skip 0 x = x
  sends {d} : 0 ≤ d → Sends (skip d)
  skip_skip {d e} : 0 ≤ d → 0 ≤ e → ∀ x, skip e (skip d x) = skip (d+e) x
  exists_killed {d} : 0 ≤ d → ∀ x, ∃ y ≤ x, skip d y = ⊥ ∧ rk y = rk x - rk (skip d x)

export Flow (rk_bot skip skip_zero sends skip_skip)

variable [Flow α] {d e : ℝ} {x y : α}

lemma rk_ge (x : α) : 0 ≤ rk x := (rk_bot (α := α)).symm.trans_le (rk_mono bot_le)

lemma eq_bot (h : rk x ≤ 0) : x = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (h.trans_eq rk_bot.symm)).symm

def front (d : ℝ) (x : α) : α :=
  if hd : 0 ≤ d then (Flow.exists_killed hd x).choose else ⊥

private lemma spec (hd : 0 ≤ d) (x : α) :
    front d x ≤ x ∧ skip d (front d x) = ⊥ ∧ rk (front d x) = rk x - rk (skip d x) := by
  rw [front, dite_eq_left hd]
  exact (Flow.exists_killed hd x).choose_spec

lemma front_le (hd : 0 ≤ d) (x : α) : front d x ≤ x := (spec hd x).1
lemma skip_front_self (hd : 0 ≤ d) (x : α) : skip d (front d x) = ⊥ := (spec hd x).2.1
lemma rk_front (hd : 0 ≤ d) (x : α) : rk (front d x) = rk x - rk (skip d x) := (spec hd x).2.2

lemma killed_of_le (hd : 0 ≤ d) (le : x ≤ y) (h : skip d y = ⊥) : skip d x = ⊥ :=
  bot_unique (((sends hd).mono le).trans_eq h)

lemma le_front (hd : 0 ≤ d) (h : x ≤ y) (k : skip d x = ⊥) : x ≤ front d y := by
  have b := (sends hd).delta (sup_le (front_le hd y) h)
  rw [(sends hd).sup, skip_front_self hd, k, sup_idem, rk_bot] at b
  refine sup_eq_left.mp (eq_of_le_of_rk_ge le_sup_left ?_).symm
  linarith [rk_front hd y]

lemma killed_mono (hd : 0 ≤ d) (de : d ≤ e) (k : skip d x = ⊥) : skip e x = ⊥ := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le de
  rw [← skip_skip hd ha,k,(sends ha).bot]

lemma front_mono (hd : 0 ≤ d) (de : d ≤ e) (le : x ≤ y) : front d x ≤ front e y :=
  le_front (hd.trans de) ((front_le hd x).trans le)
    (killed_mono hd de (skip_front_self hd x))

lemma front_front (hd : 0 ≤ d) (de : d ≤ e) (x : α) : front d (front e x) = front d x :=
  le_antisymm (front_mono hd le_rfl (front_le (hd.trans de) x))
    (le_front hd (front_mono hd de le_rfl) (skip_front_self hd x))

lemma skip_front (hd : 0 ≤ d) (he : 0 ≤ e) (x : α) :
    skip d (front (d+e) x) = front e (skip d x) := by
  have u := add_nonneg hd he
  apply eq_of_le_of_rk_ge
  · apply le_front he ((sends hd).mono (front_le u x))
    rw [skip_skip hd he, skip_front_self u]
  rw [rk_front he, skip_skip hd he]
  have b := rk_front hd (front (d+e) x)
  rw [front_front hd (le_add_of_nonneg_right he), rk_front hd, rk_front u] at b
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry
