module

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reflection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.Sailed.SailSky

/-!
# Using recorded arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open _root_.Filter Measurements Lantern Arith
open scoped SG _root_.Topology

variable [HaveSun] {U : UFrame ℕ} {B : Base} {T : PlaceTower}
    {d : Console U B} {p : Nat.Primes}

namespace Console

variable {s t : Stock U} {e : (B.prime p).Eval}

lemma Channel.square (h : d.Channel T e)
    {x y : Gleam p s} {a b}
    (hx : d.shows e x a) (hy : d.shows e y b) {m : ℝ}
    (ht : Tendsto (fun j => dist (x j) (y j)^2) (d.f e) (𝓝 m)) :
    dist a b ^ 2 = m := by
  have := h.ne
  exact tendsto_nhds_unique ((h.length hx hy).pow 2) ht

lemma Channel.eq (h : d.Channel T e)
    {x y : Gleam p s} {a b}
    (hx : d.shows e x a) (hy : d.shows e y b)
    (ht : ∀ᶠ j in d.f e, x j = y j) :
    a = b := by
  have k : dist a b ^ 2 = 0 :=
    h.square hx hy (tendsto_const_nhds.congr' (ht.mono fun j hj => by simp [hj]))
  simpa using k

/-- All channels over p. -/
def Live (d : Console U B) (T : PlaceTower) (p : Nat.Primes) : Prop :=
  ∀ e : (B.prime p).Eval, d.Channel T e

namespace Live

variable (h : d.Live T p)
include h

lemma square
    {x y : Gleam p s} {a b}
    (hx : d.Recorded x a) (hy : d.Recorded y b) {m : ℝ}
    (ht : Tendsto (fun j => dist (x j) (y j)^2) (sky U p) (𝓝 m)) :
    dist a b ^ 2 = m :=

  square_at_eval a b fun e => (h e).square (hx.seen e) (hy.seen e)
    (ht.mono_left (h e).sky)

lemma eq
    {x y : Gleam p s} {a b}
    (hx : d.Recorded x a) (hy : d.Recorded y b)
    (ht : ∀ᶠ j in sky U p, x j = y j) : a = b :=
  eq_at_eval fun e => (h e).eq (hx.seen e) (hy.seen e) ((h e).sky ht)

lemma congr
    {x : Gleam p s} {a}
    (hx : d.Recorded x a) {y : Gleam p s} (ht : ∀ᶠ j in sky U p, x j = y j) :
    d.Recorded y a :=
  ⟨hx.good, fun e => (h e).congr (hx.seen e) ((h e).sky ht)⟩

lemma base (s : Stock U) : d.Recorded (Gleam.base p s) 0 where
  good := (B.prime p).sections.good_zero _
  seen e := by rw [(B.prime p).sections.rep_zero_exact]; exact (h e).base _

lemma couple
    {x : Gleam p s} {y : Gleam p t} {a b}
    (hx : d.Recorded x a) (hy : d.Recorded y b) :
    d.Recorded (s := s ⋄₉ t)
      (fun j => j.couple (x j) (y j))
      ((B.prime p).system.act (d.rig.mulIso _ _) ((B.prime p).system.mul a b)) where
  good := (hx.good.mul hy.good).act _
  seen e := by
    rw [(hx.good.mul hy.good).rep_act, hx.good.rep_mul hy.good]
    exact (h e).couple (hx.seen e) (hy.seen e)


lemma wire
    {x : Gleam p s} {a}
    (hx : d.Recorded x a) {g : GA s t} {y : Gleam p t}
    (hw : ∀ᶠ j in sky U p, ∃ g', Stack.Shows j.n g g' ∧ j.wire g' (x j) = y j) :
    d.Recorded y ((B.prime p).system.act (d.rig.iso g) a) where
  good := hx.good.act _
  seen e := by rw [hx.good.rep_act]; exact (h e).wire (hx.seen e) _ _ ((h e).sky hw)

end Live

/-- Convenient hypotheses for using Valid. -/
structure Broadcasting [Full B.R] [VerticalSystem] (d : Console U B)
    (E : Finset Nat.Primes) (T : PlaceTower) (sch : Story.Schedule) :
    Prop extends d.Valid E T sch where
  nonempty : E.Nonempty
  reflect (p : Nat.Primes) : Reflects (B.prime p)

namespace Broadcasting

variable [Full B.R] [VerticalSystem] {E : Finset Nat.Primes} {sch : Story.Schedule} (h : d.Broadcasting E T sch)
include h

lemma live (hp : p ∈ E) : d.Live T p := h.channel hp

lemma unique {g : Grant s} {x y}
    (hx : d.Projected E g x) (hy : d.Projected E g y) : x = y := by
  obtain ⟨p,hp⟩ := h.nonempty
  exact (h.reflect p).reflect (d.rig.neutral s) fun t ht =>
    (h.live hp).eq (hx hp t ht) (hy hp t ht) (.of_forall fun _ => rfl)


lemma cost {g : Grant s} {x v b} (hx : d.Projected E g x)
    (hs : g.Sailed E U.f v) (hp : g.Paid E sch U.f b) (hl : g.Listed) :
    B.R.rowCost x ≤ (b : EReal) := by
  obtain ⟨_,hy,k⟩ := h.flag hs hp hl
  rwa [h.unique hx hy]

lemma speed_snow {g : Grant s} {x v} (hx : d.Projected E g x)
    (hs : g.Sailed E U.f v) : dist x 0 ^ 2 = v ∧ Snow 0 x := by
  obtain ⟨p,hp⟩ := h.nonempty
  have g1 := hs.glint hp (show (0:ℝ) ≤ 1 by norm_num)
  rw [one_pow, mul_one] at g1
  have h1 := hx hp 1 (by norm_num)
  rw [one_dilate] at h1
  have d2 : dist x 0 ^ 2 = v := by
    rw [← (B.prime p).canSun.dist_zero x, dist_comm]
    exact (h.live hp).square ((h.live hp).base s) h1 g1.2
  refine ⟨d2, ?_⟩
  obtain ⟨e⟩ : Nonempty (B.prime p).Eval := by infer_instance
  have a := h.channel hp e
  have b := a.snow (a.base s) (h1.seen e) (a.sky g1.1)
  have c := a.square (a.base s) (h1.seen e) (g1.2.mono_left a.sky)
  unfold Snow at b ⊢
  rw [dist_comm, d2, ← (h.reflect p).disp (d.rig.neutral _) x e, b, c]

end Broadcasting
end Console
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
