module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag.Split

/-!
# Lowering triangular levels

A lowering map moves each cap into the cap at level reduced by s. It
therefore loses at least rate · D · age · s on long rectangles. And
the excess loss bounds any failure of surjectivity on caps, even at
low levels.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry

variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Flow α]
variable {β : Type*} [Lattice β] [OrderBot β] [Ranked β] [Flow β]

structure Commutes (f : α → β) : Prop extends Sends f where
  skip_map {d} : 0 ≤ d → ∀ x, skip d (f x) = f (skip d x)

namespace Flag

variable {E F G : Flag α} {E' F' G' : Flag β} {a d D s : ℝ} {f : α → β}

lemma sameArea (pos : 0 < D) (rate : E.rate = E'.rate) (a0 : 0 ≤ a) (v) :
    rk (E.cap D a v) = rk (E'.cap D a v) := by
  rcases le_total 0 v with v0|v0
  · rw [E.rank_cap pos a0 v0,E'.rank_cap pos a0 v0,rate]
  · rw [E.cap_nonpos pos _ v0,E'.cap_nonpos pos _ v0,rk_bot,rk_bot]

structure Lowers (E : Flag α) (f : α → β) (D s : ℝ) (E' : Flag β) : Prop where
  map : Commutes f
  pos : 0 < D
  step : 0 ≤ s
  rate : E.rate = E'.rate
  into : E.Into f E'
  tri (v) : f (E.tri D v) ≤ E'.tri D (v-s)

/-- Maximal cap defect ≤err (at a given age). -/
def Accurate (E : Flag α) (f : α → β) (D s a err : ℝ) : Prop :=
  ∀ v, rk (E.cap D a (v-s)) - rk (f (E.cap D a v)) ≤ err

lemma Split.lowers (h : E.Split F G) (h' : E'.Split F' G') (l : E.Lowers f D s E')
    (rt : F.rate = F'.rate) (into : F.Into f F') : F.Lowers f D s F' :=
  ⟨l.map,l.pos,l.step,rt,into,fun v =>
    h.lower h' l.map.toSends into l.pos (l.tri v)⟩

namespace Lowers
variable (l : E.Lowers f D s E')
include l

lemma cap (a0 : 0 ≤ a) (v) : f (E.cap D a v) ≤ E'.cap D a (v-s) :=
  Into.lower_cap l.map.toSends l.into l.pos (l.tri v) a0

lemma cap_le (a0 : 0 ≤ a) (v) : rk (f (E.cap D a v)) ≤ rk (E.cap D a (v-s)) :=
  (rk_mono (l.cap a0 v)).trans_eq (sameArea l.pos l.rate.symm a0 _)

/-- Cap loss ≤ rectangle loss. -/
lemma loss_le (a0 : 0 ≤ a) {v} (v0 : 0 ≤ v) (len : D*v ≤ d) :
    rk (E.cap D a v) - rk (f (E.cap D a v)) ≤
    rk (E.rect a d) - rk (f (E.rect a d)) := by
  have t := mul_nonneg l.pos.le v0
  have inc := (E.at_cap l.pos a0 v).bound (t.trans len)
    (killed_mono t len (E.killed_cap l.pos a v0))
  linarith [l.map.toSends.delta inc]

lemma le_loss (a0 : 0 ≤ a) (len : D*(a+s) ≤ d) :
    E.rate * D * a * s ≤ rk (E.rect a d) - rk (f (E.rect a d)) := by
  rw [← E.rank_drop l.pos a0 l.step le_rfl]
  exact (sub_le_sub_left (l.cap_le a0 (a+s)) _).trans
    (l.loss_le a0 (add_nonneg a0 l.step) len)

/-- Defect increases with the level. -/
lemma defect_mono (a0 : 0 ≤ a) {v u : ℝ} (vu : v ≤ u) :
    rk (E.cap D a (v-s)) - rk (f (E.cap D a v)) ≤
    rk (E.cap D a (u-s)) - rk (f (E.cap D a u)) := by
  have ds := sub_nonneg.mpr vu
  have de := mul_nonneg l.pos.le ds
  have h := (sends de).delta (l.cap a0 u)
  rw [E'.skip_cap l.pos _ _ ds, l.map.skip_map de,
      E.skip_cap l.pos _ _ ds, sub_sub_cancel, show u-s-(u-v) = v-s by ring] at h
  rw [sameArea l.pos l.rate a0 (v-s), sameArea l.pos l.rate a0 (u-s)]
  exact h

lemma accurate (a0 : 0 ≤ a) {err T}
    (bound : ∀ d, T ≤ d → rk (E.rect a d) - rk (f (E.rect a d)) ≤
      E.rate * D * a * s + err) : E.Accurate f D s a err := by
  intro v
  let u := max v (a+s)
  refine (l.defect_mono a0 (le_max_left v (a+s))).trans ?_
  have high : a+s ≤ u := le_max_right ..
  have area := E.rank_drop l.pos a0 l.step high
  have fee := (l.loss_le a0 ((add_nonneg a0 l.step).trans high)
    (le_max_left (D*u) T)).trans (bound _ (le_max_right ..))
  linarith

end Lowers

lemma Split.accurate (h : E.Split F G) (l : G.Lowers f D s G')
    (a0 : 0 ≤ a) {err} (acc : E.Accurate f D s a err) :
    F.Accurate f D s a err := by
  intro v
  specialize acc v
  rw [h.cap l.pos _ _, h.rank (F.home_cap l.pos ..) (G.home_cap l.pos ..),
      h.cap l.pos _ _, l.map.sup] at acc
  let x := f (F.cap D a v)
  let y := f (G.cap D a v)
  linarith [rk_sup_add_rk_inf x y, rk_ge (x ⊓ y), l.cap_le a0 v]

end Flag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry
