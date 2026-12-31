module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Peak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Concert
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based

/-!
# Nonlinear secant estimates, nonlinear existence and stability

Given a setup as in Peak and a source `z` near the base `x`, we
seek solutions of `T` of the form `z + M f` (`M` = `route`). We
test by the same `B f` as for linearized coercivity, also allowing
a two-level test for the regularity upgrade in vacuum. Then
Galerkin gives existence directly.

* `Stage.test`: energy estimate for a secant in direction `M f`
  plus smoother perturbations. Yields stability as well.
* `Shot.secant`: comparing successful corrections.
* `Shot.css`: stationary corrections (uniqueness by stability).
* `Stage.shoot`: existence with internal choice `kick`.
* `Stage.upgrade`: also gaining very high regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget

noncomputable section

open scoped Dominance

open Red
open scoped FastGear

variable {n m : ℕ} {v : Bool} {I : Set ℝ} {k : ℋ ℕ}
  {a : ℋ Anchor} {x y z : ℋ Cell} {p : ℋ Coat} {L : ℋ LiftOp}
  {d : ℋ ℝ} {f : ℋ Met}

/-! ## Secants -/

/-- Secant setup: cells `y` and `z` near camp `x`, starting point `y`
one derivative smoother. -/
public structure Strum (n : ℕ) (v : Bool) (k : ℋ ℕ) (a : ℋ Anchor) (x : ℋ Cell)
    (m : ℕ) (y z : ℋ Cell) : Prop extends Camp n v k a x where
  lo : 20 ≤ m
  hi : m + 2 ≤ n
  left : Ev (y.Allowed v a.e)
  right : Ev (z.Allowed v a.e)
  start : Gear.o k (m + 2) (y - x) 1
  stop : Gear.o k (m + 1) (z - x) 1

public lemma Camp.strum (h : Camp n v k a x) (lo : 20 ≤ m) (hi : m + 2 ≤ n)
    (e : Ev (z.Allowed v a.e)) (l : Gear.o k (m + 1) (z - x) 1) :
    Strum n v k a x m x z :=
  ⟨h, lo, hi, h.allowed, e, Gear.pace_refl (Ev.all zero_le_one), l⟩

namespace Strum

variable (h : Strum n v k a x m y z)
include h

lemma step : Gear.o k (m + 1) (z - y) 1 :=
  h.stop.trans (h.start.flip.lower ¤)

lemma ok : Ev ((z - y).Allowed v a.e) :=
  (h.right.and h.left).mono fun b => b.1.sub b.2

lemma input : Ev (Input 20 k v a.e (z - y)) :=
  inputs h.ok h.step.has ¤[h.lo]

lemma from_camp : Camp (m + 1) v k a y ∧
    Gear.o k (m + 1 : ℕ) (fill a.ref y - fill a.ref x) 1 :=
  h.nearby ¤[h.lo] ¤[h.hi] h.left (h.start.lower ¤)

lemma to_camp : Camp m v k a z ∧ Gear.o k m (fill a.ref z - fill a.ref x) 1 :=
  h.nearby h.lo ¤[h.hi] h.right h.stop

lemma gauged (b : ℋ Met) :
    Ev (Z b (gauge (z - y)) = Z b (gauge z) - Z b (gauge y)) :=
  gauge_sub h.pos b (h.to_camp.1.has.mono fun g => g.lower ¤[h.lo])
    (h.from_camp.1.has.mono fun g => g.lower ¤[h.lo])

lemma cloth (D : Tariff k m d) :
    D.Cloth x.g ∧ Based k 6 y.g ∧ Based k 6 z.g ∧
    D.Layer false 2 (y.g - x.g) ∧ D.Layer false 1 (z.g - y.g) := by
  have l := h.lo
  exact ⟨D.wrap h.base ¤[h.hi, l],
    h.from_camp.1.base.lower ¤[l], h.to_camp.1.base.lower ¤[l],
    Tariff.layer_bound ((h.start.fst.uloc h.pos).lower ¤[l]),
    Tariff.layer_bound ((h.step.fst.uloc h.pos).lower ¤[l])⟩

/-- Except for the Einstein part, actual differentiability estimate. -/
lemma expansion (b : Gear.O k (m + 1) (z - y) d) :
    Gear.o k m (T a.ref z - T a.ref y - linT k v a x (z - y) -
      (E z.g - E y.g - dE x.g (z.g - y.g))) d ∧
    Gear.o k (m - 1) (fill a.ref z - fill a.ref y - linFill k v a x (z - y)) d := by
  have l := h.lo
  have i := h.hi
  obtain ⟨c, u⟩ := h.from_camp
  have xx := h.lower l ¤[i]
  have zc := h.to_camp.1
  have hy := h.start.uloc h.pos
  have hz := h.stop.uloc h.pos
  have g := u.uloc h.pos
  obtain ⟨gas, cap, bright⟩ := xx.toFleet.secant (c.toFleet.lower l ¤) zc.toFleet
    xx.stress (h.gas.lower ¤[i])
    (g.fst.snd.snd.snd.lower ¤) (g.snd.lower ¤)
    (hy.lower ¤) (hy.fst.lower ¤) (hz.lower ¤) hz.fst
    (b.lower ¤) b.fst
  have e : Gear.o k (m - 1) (fill a.ref z - fill a.ref y - dfill a.ref x (z - y)) d :=
    ((Gear.pace_refl b.nn).prod ((Gear.pace_refl b.nn).prod
      ((Gear.pace_refl b.nn).prod (cap.lower ¤)))).prod bright
  have r := h.entry21 ¤[l, i]
  refine ⟨(gas.neg.sub cap).congr ?_, e.congr ?_⟩
  · evt [h.gauged a.ref.g, r, h.input] with u r s
    unfold gauge at u
    rw [T, T, linT_eq r s, dT, u, show (z - y).g = z.g - y.g from rfl]
    abel
  · evt [r, h.input] with r s
    rw [linFill_eq r s]

/-- Differentiability-type estimate on smoother steps (+2). -/
public lemma secant_smooth (w : Gear.O k (m + 2) (z - y) d) :
    Gear.o k m (T a.ref z - T a.ref y - linT k v a x (z - y)) d := by
  let D := Tariff.cold (k := k) (show 0 ≤ (m : ℝ) from ¤) w.nn
  have u : D.Wave true 2 (z.g - y.g) := Tariff.wave w.fst
  obtain ⟨a, g, l, i, j⟩ := h.cloth D
  obtain ⟨reg, _, t, s⟩ := a.secant g l i j (u.lower ¤)
  exact (h.expansion (w.lower ¤)).1.lhs (s.hi.lhs ((u.lower ¤).run t.small reg ¤).hi)

lemma easy {B : Bool} (b : Gear.Pace true B k (m + 2) (z - y) d) :
    Gear.Pace true B k m (T a.ref z - T a.ref y) d :=
  (h.secant_smooth b.big).any.lhs (h.push' h.lo h.hi h.ok b)

end Strum

public lemma Camp.ease (h : Camp n v k a x)
    (lo : 20 ≤ m) (hi : m + 2 ≤ n) (hy : Ev (z.Allowed v a.e))
    (g : Gear.o k (m + 2) (z - x) 1) :
    Gear.o k m (T a.ref z - T a.ref x) 1 :=
  (h.strum lo hi hy (g.lower ¤)).easy g

/-- Smooth (+2) displacement tangent to the reduced equation. -/
public structure Silent (k : ℋ ℕ) (v : Bool) (a : ℋ Anchor) (x : ℋ Cell) (m : ℕ)
    (w : ℋ Cell) (d : ℋ ℝ) : Prop where
  ok : Ev (w.Allowed v a.e)
  kernel : Ev (linT k v a x w = 0)
  smooth : Gear.O k (m + 2) w d

variable {w : ℋ Cell}

lemma silent (r : Ev (0 ≤ d)) : Silent k v a x m 0 d :=
  ⟨Ev.all Cell.Allowed.zero, Ev.all (LinearMap.map_zero _), Gear.pace_zero r⟩

/-- Core nonlinear energy estimate. The two states lie near the base,
the starting one a derivative smoother. Their difference is a rough
route plus a tangent displacement plus negligible smooth error. Only
`f` is tested. -/
theorem Stage.test (h : Stage n v I k a x p L)
    (g : Strum n v k a x m y z) (key : (m : ℝ) ∈ I)
    (r : Silent k v a x m w d) (pos : Ev (0 < d))
    (hf : Ev (Test k f)) (b : Gear.O k m f d)
    (step : Gear.o k (m + 2) (z - y - w - route k p L f) d)
    {C α : ℝ} (s : Ev (Loud k m (p.lab m α) (opLin k v a x p L) C)) :
    Below (C * Mn k m f ^ 2) (p.hear k m α f (T a.ref z - T a.ref y)) (d ^ 2) := by
  have sm := hf.mono fun f => f 20
  have hi := g.hi
  have u : Gear.O k (m + 2) (z - y - route k p L f) d :=
    (step.big.add r.smooth).congr (by evt []; rw [sub_right_comm _ w, sub_add_cancel])
  have b' : Gear.O k (m + 1) (z - y) d :=
    (u.lower ¤).lhs (route_bound h.toCrest h.low sm b ¤ ¤[hi])
  have ell : Gear.o k m (linT k v a x (z - y) - opLin k v a x p L f) d := by
    refine (h.push' g.lo hi ?_ step).congr ?_
    · evt [g.ok, r.ok, route_valid h.toCrest h.low sm] with i j t
      exact (i.sub j).sub t
    · evt [r.kernel] with e
      rw [LinearMap.map_sub, LinearMap.map_sub, e, sub_zero, opLin_eq]

  -- Thus we can replace the actual step by the route in the linearization;
  -- and we can replace the secant by the linearization when testing, by
  -- Strum.expansion and the rough energy estimate. Reduce to linear coercivity.
  let D := Tariff.cold (k := k) (show 0 ≤ (m : ℝ) from ¤) b.nn
  obtain ⟨l, c, c', i, j⟩ := g.cloth D
  have high : Gear.O k (m + 2) (z.g - y.g - High k p f) d := by
    apply (u.fst.add ((h.low.bound (b.lower ¤)).fst.fst.lower ¤[hi])).congr
    evt []
    change z.g - y.g - (High k p f + (L f).cell.g) + (L f).cell.g = _
    rw [sub_add_eq_sub_sub, sub_add_cancel]
  have nn := pos.mono fun t => pow_pos t 2
  have e : Ev (C * Mn k m f ^ 2 ≤ p.hear k m α f (opLin k v a x p L f)) :=
    (s.and hf).mono fun h => h.1 _ h.2
  refine (Below.of_le nn e).adjust (l.elastic pos h.toCrest key hf
    (Tariff.wave (b.lower ¤)) c c' i j (Tariff.wave high) ?_)
  exact ((g.expansion b').1.add ell).congr (by evt []; abel)

/-! ## Stability -/

public lemma approx_seq {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]
    {s : ℝ} {x : ℋ F} (G : ℋ (F → Prop)) (pos : Ev (0 < d))
    (h : Ev (∀ ε : ℝ, 0 < ε → ∃ y, G y ∧ Gear.Bd k s (y - x) ε)) :
    ∃ y : ℋ F, Ev (G y) ∧ Gear.o k s (y - x) d := by
  obtain ⟨t, c, p⟩ := exists_pos_cv_zero
  have a : Ev (∃ y, G y ∧ Gear.Bd k s (y - x) (t * d)) := by
    evt [h, p, pos]; exact h _ (mul_pos p pos)
  obtain ⟨y, u⟩ := Ev.exists_iff.mp a
  have b : Gear.O k s (y - x) (t * d) := Gear.pace_big (u.mono And.right)
  exact ⟨y, u.mono And.left, b.tiny_mul c (pos.mono fun p => p.le)⟩

lemma fail_o {s : ℝ} (h : Ev (Has k s f)) (pos : Ev (0 ≤ d))
    (n : ¬Gear.o k s f d) :
    Ev (0 < Mn k s f) ∧ ordinary.Dom d (Mn k s f) := by
  refine ⟨?_, of_not_not fun t => n (Gear.little (h.mono And.right) t pos)⟩
  by_contra l
  exact n (fun ε he => by
    evt [h, pos, Ev.not_iff.mpr l] with h p e
    exact ⟨h.2, (not_lt.mp e).trans (mul_nonneg he.le p)⟩)

lemma Below.small {C : ℝ} {u t : ℋ ℝ}
    (a : Below (C * t ^ 2) u (d ^ 2)) (c : 0 < C) (b : Soft u (d ^ 2)) : Soft t d := by
  obtain ⟨_, s, h⟩ := a
  dominance only [c, h, b.add s]

/-- Stability corollary of `Stage.test` (need not assume `f` smooth). -/
lemma Stage.compare (h : Stage n v I k a x p L) (act : Active n I m)
    (g : Strum n v k a x m y z) (r : Silent k v a x m w d)
    (hf : Ev (Has k (m + 1) f))
    (step : Gear.o k (m + 2) (z - y - w - route k p L f) d)
    (t : Gear.o k m (T a.ref z - T a.ref y) d) :
    Gear.o k (m + 1) (z - y - w) d ∧
    Gear.o k (m - 1) (fill a.ref z - fill a.ref y - linFill k v a x w) d := by
  have lo := g.lo
  have hi := act.hi
  have reg := hf.mono fun f => f.lower (show 20 ≤ (m : ℝ) + 1 from ¤[lo])
  -- Route contribution is negligible: otherwise test at scale ‖f‖.
  have u : Gear.o k m f d := by
    have hr := hf.mono fun f => f.lower (show (m : ℝ) ≤ m + 1 from ¤)
    by_contra u
    obtain ⟨pos, b⟩ := fail_o hr t.nn u
    have nn := pos.mono fun p => p.le
    obtain ⟨q, tq, near⟩ := approx_seq (Test k) pos (hf.mono fun f _ => f.approx)
    have sq := near.lower (show (m : ℝ) ≤ m + 1 from ¤)
    have xq := sq.big.lhs (Gear.big_norm (hr.mono And.right))
    have zq := route_bound h.toCrest h.low
      ((tq.and reg).mono fun j => (j.1 20).sub j.2) near ¤ ¤[hi]
    obtain ⟨α, _, _, C, c, concert⟩ := h.concert
    have s := concert.mono fun r => (r _ act.key).2 ¤[hi]
    have e := h.test g act.key ⟨r.ok, r.kernel, r.smooth.dom b nn⟩ pos tq xq
      (((step.dom b nn).sub (zq.lower ¤)).congr (by evt []; rw [LinearMap.map_sub]; abel)) s
    have l := e.small (one_div_pos.mpr c) (h.hear_soft act.key tq xq (t.dom b nn) pos)
    exact (sq.rhs (Gear.little xq.has l nn)).norm_soft pos Gauge.Dom.refl
  -- Thus just the silent displacement to leading order. Use differentiability for filling.
  have b := route_bound h.toCrest h.low reg u ¤ ¤[hi]
  have e := (step.lower ¤).lhs b
  have s := g.expansion (e.big.lhs (r.smooth.lower ¤))
  refine ⟨e, s.2.trans ?_⟩
  have t := h.dfilled lo ¤[hi] ((g.ok.and r.ok).mono fun z => z.1.sub z.2)
    e.has le_rfl e
  exact (t.lower ¤).congr (Ev.all (LinearMap.map_sub ..))

variable {s : ℕ} {c x' z' c' : ℋ Cell} {a' : ℋ Anchor} {p' : ℋ Coat} {L' : ℋ LiftOp}

/-- Preserve continuous scaling symmetry: the rescaled solution must coincide. -/
public theorem Shot.css (h : Shot n v I k m a x z p L c)
    (hs : Active n I s) (hm : s + 10 ≤ m)
    (he : Still I k a p L)
    (hx : Ev (Gear.CSS x)) (hz : Ev (Gear.CSS z)) :
    Ev (Gear.CSS (fill a.ref c)) := by
  have lo := hs.lo
  have hi := hs.hi
  refine Ev.forall_imp.mpr fun t ht => ?_
  obtain ⟨f, _, hf, e⟩ := h.via
  let c' : ℋ Cell := Gear.scale t c
  have g : Strum n v k a x s c c' := by
    refine ⟨h.toCamp, ¤[lo], ¤[hi], h.camp.allowed,
      (h.camp.allowed.and ht).mono (fun a => a.1.scale a.2),
      h.close.lower ¤[hm],
      ((h.close.scale ht).lower ¤[hm]).congr ?_⟩
    evt [hx, ht]; rw [Gear.scale_sub, hx _ ht]
  have r : Ev (fill a.ref c' = Gear.scale t (fill a.ref c)) := by
    evt [h.camp.entry, he.css, ht] with g v ht; exact g.scale_fill v _ ht
  have u : Ev (T a.ref c' = T a.ref c) := by
    evt [g.to_camp.1.entry, h.solves, h.solved, r, ht] with gc z s r ht
    rw [z, gc.T_zero, r, Frame.err_scale ht, s]
    rfl
  have fd : Ev (Has k (s + 1) (Gear.scale t f - f)) := by
    evt [hf, ht]
    have p := hf.lower (show (s : ℝ) + 1 ≤ m from ¤[hm])
    exact Has.sub ⟨p.1.scale _, p.2.scale ht⟩ p
  have step : Ev (c' - c - 0 = route k p L (Gear.scale t f - f)) := by
    evt [hz, e, hf, route_scale h.toCrest he, ht] with hz e hf s ht
    unfold c'
    rw [LinearMap.map_sub, s _ (hf.lower ¤[lo, hm]) _ ht, sub_zero, e, Gear.scale_add, hz _ ht,
      add_sub_add_left_eq_sub]
  have l := (h.compare hs g (silent (Ev.all (le_refl 0))) fd
    (Gear.pace_nil step (Ev.all le_rfl)) (Gear.pace_nil u (Ev.all le_rfl))).1
  evt [r, l.unit, h.pos] with r b hk
  have z := Gear.Bd.eq_zero b hk
  rw [sub_zero, sub_eq_zero] at z
  rw [← r, z]

/-- Stability comparing two successful shots. If the change of
source, to leading order, is a smooth tangent, then to leading
order the change of corrected, filled state is given by linearized
filling on that tangent. Can also change multiplier and anchor
as controlled by `Shift`, `Drift`. -/
public theorem Shot.secant (h : Shot n v I k m a x z p L c)
    (h' : Shot n v I k m a' x' z' p' L' c')
    (hs : Active n I s) (hm : s + 10 ≤ m)
    {d : ℋ ℝ} (hd : Cv d 0) (he : Shift (s + 2) k p L p' L' d)
    (ha : Drift k s a a' x d)
    (hw : Silent k v a x s w d)
    (hz : Gear.o k (s + 2) (z' - z - w) d) :
    Gear.o k (s - 1) (fill a'.ref c' - fill a.ref c - linFill k v a x w) d := by
  obtain ⟨f, fq, hf, e⟩ := h.via
  obtain ⟨f', fq', hf', e'⟩ := h'.via
  have lo := hs.lo
  have hi := hs.hi
  have q := he.flight_tiny h.toCrest h'.toCrest
    (hf'.mono fun f => f.lower ¤[lo, hm]) fq' ¤
    (show (s : ℝ) + 2 ≤ m + 1 from ¤[hm]) ¤
  have step : Gear.o k (s + 2) (c' - c - w - route k p L (f' - f)) d := by
    apply (hz.add q).congr
    evt [e, e']; rw [e, e', LinearMap.map_sub]; abel
  have t : Ev (Has k (s + 1) (f' - f)) :=
    (hf'.and hf).mono fun b => (b.1.sub b.2).lower ¤[hm]
  have g : Strum n v k a x s c c' := by
    have u := route_bound h.toCrest h.low (t.mono fun f => f.lower ¤[lo])
      ((fq'.sub fq).lower (show (s : ℝ) ≤ m from ¤[hm])) ¤ ¤[hi]
    have b := ((step.big.tiny hd).lower ¤).lhs u
    have ok : Ev (c'.Allowed v a.e) := by
      evt [h'.camp.allowed, ha.cone] with r e
      rwa [e.1]
    exact ⟨h.toCamp, ¤[lo], ¤[hi], h.camp.allowed, ok, h.close.lower ¤[hm],
      (b.lhs ((hw.smooth.tiny hd).lower ¤)).trans (h.close.lower ¤[hm])⟩
  -- It remains to handle the change of anchor in comparing solutions.
  obtain ⟨r, w'⟩ := g.to_camp
  obtain ⟨r', b⟩ := (ha.move (g.stop.lower ¤) w').change r
    ((ha.dist.tiny hd).lower ¤{fuel}) (h'.dock.lower ¤[hi]) hd.dom
  have u := (r'.cost h'.solves b.flip).sub (Gear.pace_vanish h.solves he.nn)
  exact ((b.lower ¤).add (h.compare hs g hw t step u).2).congr
    (by evt []; abel)

/-- Stability for even smaller source changes (zero tangent). -/
public theorem Shot.change (h : Shot n v I k m a x z p L c)
    (h' : Shot n v I k m a' x' z' p' L' c')
    (hs : Active n I s) (hm : s + 10 ≤ m)
    {d : ℋ ℝ} (hd : Cv d 0) (he : Shift (s + 2) k p L p' L' d)
    (ha : Drift k s a a' x d)
    (hz : Gear.o k (s + 2) (z' - z) d) :
    Gear.o k (s - 1) (fill a'.ref c' - fill a.ref c) d := by
  apply (h.secant h' hs hm hd he ha (silent he.nn)
    (hz.congr (Ev.all (sub_zero _).symm))).congr
  evt []; rw [LinearMap.map_zero, sub_zero]

/-! ## Two-level test

We use a positive combination of tests at two levels, to solve
on a chest (intersection of two balls). For separation by testing,
it's important that in each `Tune` we can use a common regularizer
`R`. For positivity on the boundary, we want the appropriate test
active on each face, so use weights inversely proportional to the
squared radii. -/

section

variable {k : ℕ} {s t C d e : ℝ} {B A R : Met → Met}

def double (d : ℝ) (A : Met → Met) (e : ℝ) (B : Met → Met) (f : Met) :=
  d • A f + e • B f

lemma double_pair (f w : Met) :
    pairLin k (double d A e B f) w = d * pairLin k (A f) w + e * pairLin k (B f) w := by
  unfold double
  rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply]
  rfl

lemma double_channel (a : Channel k A) (b : Channel k B) : Channel k (double d A e B) := by
  refine ⟨fun f => ((a.reg f).smul _).add ((b.reg f).smul _), fun f g => ?_, fun f r => ?_⟩
  · unfold double
    rw [a.add f g, b.add f g, smul_add, smul_add, add_add_add_comm]
  · unfold double
    rw [a.smul f, b.smul f, smul_add, smul_comm d r, smul_comm e r]

lemma Tune.twin (a : Tune k s A R C) (b : Tune k t B R C) (l : s ≤ t)
    (hk : 0 < k) (p : 0 < d) (q : 0 < e) :
    Channel k (double d A e B) ∧ Detect k t (double d A e B) := by
  refine ⟨double_channel a.clear.toChannel b.clear.toChannel, Focus.detect (R := R) ?_⟩
  intro w hw ne
  have m : s - 1 ≤ t - 1 := ¤[l]
  refine ((a.focus hk w (hw.lower m) ne).and (b.focus hk w hw ne)).mono ?_
  rintro ε ⟨ha, hb⟩ g tg d
  refine ⟨(hb g tg d).1, ?_⟩
  rw [double_pair]
  exact add_pos (mul_pos p (ha g tg (d.lower m)).2) (mul_pos q (hb g tg d).2)

end

/-- Nonnegative total test on the first face. -/
lemma Below.pair {d r x y t u : ℋ ℝ} {C D : ℝ}
    (h : Below (C * t ^ 2) x (r ^ 2)) (l : Below (D * u ^ 2) y (d ^ 2))
    (c : 0 < C) (a : 0 < D) (b : Ev (t = r)) :
    Ev (0 ≤ d ^ 2 * x + r ^ 2 * y) := by
  have p := half_pos c
  evt [h.eps (Ev.all (sq_nonneg _)) p, l.eps (Ev.all (sq_nonneg _)) p, b] with h l b
  have i : C / 2 * r ^ 2 ≤ x := by
    rw [b] at h
    exact le_of_add_le_add_right
      ((show C / 2 * r ^ 2 + C / 2 * r ^ 2 = _ by rw [← add_mul, add_halves]).trans_le h)
  have j : -(C / 2 * d ^ 2) ≤ y :=
    neg_le_iff_add_nonneg.mpr ((mul_nonneg a.le (sq_nonneg _)).trans l)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left i (sq_nonneg d))
    (mul_le_mul_of_nonneg_left j (sq_nonneg r)))
  rw [mul_neg, mul_comm (C / 2) (r ^ 2), mul_left_comm (d ^ 2), mul_comm (d ^ 2),
    add_neg_cancel]

lemma chest_soft {u : ℕ} {r : ℋ ℝ} (l : m ≤ u)
    (h : Ev (f ∈ chest k m u r d)) :
    Ev f.Symm ∧ Gear.O k m f r ∧ Gear.O k u f d :=
  ⟨h.mono (fun g => g.1.1),
   Gear.pace_big (h.mono fun g => ⟨g.1.2.lower ¤[l], g.2.1⟩),
   Gear.pace_big (h.mono fun g => ⟨g.1.2, g.2.2⟩)⟩

/-! ## Selection -/

abbrev aim (k : ℕ) (z : Cell) (p : Coat) (L : LiftOp) (f : Met) :=
  z + route k p L f

abbrev miss (k : ℕ) (a : Anchor) (z : Cell) (p : Coat) (L : LiftOp) (f : Met) :=
  T a.ref (aim k z p L f)

def radius (k m : ℕ) (a : Anchor) (z : Cell) := √(Mn k m (T a.ref z))

def Hit (k m u : ℕ) (a : Anchor) (z : Cell) (p : Coat) (L : LiftOp) (f : Met) :=
  Has k u f ∧ Mn k m f ≤ radius k m a z ∧
    miss k a z p L f = 0 ∧ (T a.ref z = 0 → f = 0)

/-- Internal choice of correction of the source `z`, seeking `f`
regular at level `u`. Fix exact solutions. In the regime of
`Stage.shoot`, correct within test-space radius the square root
of the residual norm. -/
public def kick (k m u : ℕ) (a : Anchor) (z : Cell) (p : Coat) (L : LiftOp) : Cell :=
  aim k z p L (Classical.epsilon (Hit k m u a z p L))

section
variable {k m u : ℕ} {a : Anchor} {z : Cell} {p : Coat} {L : LiftOp}

lemma aim_zero : aim k z p L 0 = z := by rw [aim, LinearMap.map_zero, add_zero]

lemma hit_zero (hz : T a.ref z = 0) : Hit k m u a z p L 0 :=
  ⟨has_zero, (Gear.norm_zero ..).trans_le (Real.sqrt_nonneg _), by rw [miss, aim_zero, hz],
    fun _ => rfl⟩

public lemma kick_fixed (hz : T a.ref z = 0) : kick k m u a z p L = z := by
  have e := Classical.epsilon_spec (show ∃ f, Hit k m u a z p L f from ⟨0, hit_zero hz⟩)
  rw [kick, e.2.2.2 hz, aim_zero]

end

/-! ## Small ball argument -/

/-- Source near base and small residual at an active level `m`. -/
structure Windup (n : ℕ) (v : Bool) (I : Set ℝ) (k : ℋ ℕ) (m : ℕ)
    (a : ℋ Anchor) (x z : ℋ Cell) (p : ℋ Coat) (L : ℋ LiftOp) :
    Prop extends Stage n v I k a x p L where
  act : Active n I m
  start : Gear.o k m (T a.ref z) 1
  small : Gear.o k (m + 2) (z - x) 1
  ok : Ev (z.Allowed v a.e)

variable {u : ℕ}

namespace Windup

local notation "ρ" => radius k m a z

variable (h : Windup n v I k m a x z p L)
include h

lemma cv : Cv ρ 0 := by
  simpa only [radius, Real.sqrt_zero] using h.start.norm_cv.sqrt

lemma residual : Gear.o k m (T a.ref z) ρ :=
  Gear.Pace.tiny_mul ((Gear.big_norm h.start.has).rcongr
      (Ev.all (Real.mul_self_sqrt (Gear.norm_nonneg ..)).symm))
    h.cv (Ev.all (Real.sqrt_nonneg _))

/-- From source to candidate, in good position to test. -/
lemma turn (s : Ev f.Symm) (g : Gear.o k m f 1) :
    Strum n v k a x m z (aim k z p L f) := by
  obtain ⟨lo, hi, _⟩ := h.act
  have u : Ev (Has k 20 f) := s.and (g.lower ¤[lo]).has
  refine ⟨h.toCamp, ¤[lo], ¤[hi], h.ok,
    (h.ok.and (route_valid h.toCrest h.low u)).mono (fun a => a.1.add a.2),
    h.small, Gear.Pace.trans ?_ (h.small.lower ¤)⟩
  exact (route_bound h.toCrest h.low u g ¤ ¤[hi]).congr
    (Ev.all (add_sub_cancel_left ..).symm)

lemma valid (s : Ev f.Symm) (g : Gear.o k m f 1) :
    Ev (Entry m k v a (aim k z p L f)) :=
  (h.turn s g).to_camp.1.entry

lemma short (s : Ev f.Symm) (g : Gear.o k m f 1) :
    Gear.o k (m - 1) (miss k a z p L f) 1 := by
  obtain ⟨lo, hi, _⟩ := h.act
  have e : m - 1 + 1 = m := Nat.sub_add_cancel ¤[lo]
  have t := h.turn s g
  have l : Strum n v k a x (m - 1) z (aim k z p L f) :=
    ⟨h.toCamp, ¤[lo, e], ¤[hi], h.ok, t.right, h.small.lower ¤, t.stop.lower ¤⟩
  exact ((l.easy (t.step.lower ¤[e])).lower ¤).lhs (h.start.lower ¤)

/-- Continuity at lower orders (even Lipschitz) as needed for Galerkin. -/
lemma weak (l : m ≤ u) (d : ℋ ℝ) :
    Ev (WeakLip k u (miss k a z p L) (chest k m u ρ d)) := by
  obtain ⟨lo, hi, _⟩ := h.act
  obtain ⟨D, pD⟩ : ∃ D : ℋ ℝ, Huge D := ⟨_, huge_index⟩
  suffices Ev (∀ f ∈ chest k m u ρ d, ∀ g ∈ chest k m u ρ d,
      Mn k 0 (miss k a z p L f - miss k a z p L g) ≤ D * Mn k 21 (f - g)) from
    this.mono fun e => ⟨_, ¤[lo, l], D, e⟩
  refine Ev.forall_imp.mpr fun f e => Ev.forall_imp.mpr fun g e' => ?_
  obtain ⟨s, b, _⟩ := chest_soft l e
  obtain ⟨s', b', _⟩ := chest_soft l e'
  have cf := h.turn s (b.tiny h.cv)
  have cg := h.turn s' (b'.tiny h.cv)
  have t : Strum n v k a x 20 (aim k z p L g) (aim k z p L f) :=
    ⟨h.toCamp, le_rfl, ¤[hi], cg.right, cf.right, cg.stop.lower ¤[lo], cf.stop.lower ¤[lo]⟩
  have q : Ev (Has k 21 (f - g)) :=
    (e.and e').mono fun b => (b.1.1.sub b.2.1).lower ¤[lo, l]
  apply Ev.mono _ Gear.Bd.le
  apply pD.apply
  apply (t.easy _).lower ¤
  apply ((route_bound h.toCrest h.low (q.mono fun f => f.lower ¤)
    (Gear.big_norm (q.mono And.right)) ¤ ¤[hi]).lower ¤).congr
  evt []; rw [aim, aim, LinearMap.map_sub, add_sub_add_left_eq_sub]

/-- Nonlinear energy estimate at the active level. -/
lemma lower_test {α C : ℝ} (pos : Ev (0 < ρ))
    (e : Ev (Loud k m (p.lab m α) (opLin k v a x p L) C))
    (hf : Ev (Test k f)) (b : Gear.O k m f ρ) :
    Below (C * Mn k m f ^ 2) (p.hear k m α f (miss k a z p L f)) (ρ ^ 2) := by
  have t := h.turn (hf.mono fun f => (f 0).1) (b.tiny h.cv)
  have step : Ev (aim k z p L f - z - 0 = route k p L f) := by
    evt []; rw [sub_zero, aim, add_sub_cancel_left]
  refine (h.test t h.act.key (silent b.nn) pos hf b (Gear.pace_nil step b.nn) e).adjust ?_
  simpa only [miss, LinearMap.map_sub, sub_sub_cancel_left] using
    (h.hear_soft (α := α) h.act.key hf b h.residual pos).neg

lemma finish (l : m ≤ u)
    (exists_sol : Ev (∃ f, Hit k m u a z p L f))
    (entry : ∀ f : ℋ Met, Ev (Has k u f) → Gear.o k m f 1 →
      Ev (Entry u k v a (aim k z p L f))) :
    Shot n v I k m a x z p L (kick k m u a z p L) ∧
    Ev (Entry u k v a (kick k m u a z p L)) := by
  let f : ℋ Met := Classical.epsilon (Hit k m u a z p L)
  have t : Ev (Hit k m u a z p L f) := exists_sol.mono fun h => Classical.epsilon_spec h
  have hf := t.mono And.left
  have s := hf.mono And.left
  have q : Gear.o k m f 1 :=
    Gear.Pace.tiny (B := true) (Gear.pace_big (t.mono fun w => ⟨w.1.2.lower ¤[l], w.2.1⟩)) h.cv
  have g := h.turn s q
  obtain ⟨camp, fill⟩ := g.to_camp
  change Shot n v I k m a x z p L (aim k z p L f) ∧ Ev (Entry u k v a (aim k z p L f))
  exact ⟨⟨h.toStage, camp, g.stop, fill, t.mono (fun g => g.2.2.1),
    f, q, s.and q.has, Ev.all rfl⟩, entry f hf q⟩

/-- Use a two-level chest and test to gain extra regularity (also
letting both levels be the same). We ask to be supplied a second
energy estimate with suitable radius, after fixing the boost to the
test operators and the coercivity constant at the first level. We
also ask for the appropriate entry conditions and regularity for
that higher level. -/
lemma throw (l : m ≤ u) (hi : (u : ℝ) ∈ I)
    (top : ∀ f : ℋ Met, Ev (Has k u f) → Gear.o k m f 1 →
      Ev (Entry u k v a (aim k z p L f) ∧ Gear.Has k (u - 1) (miss k a z p L f)))
    (energy : Ev (0 < ρ) → ∀ α C : ℝ, 0 < C →
      Ev (Loud k m (p.lab m α) (opLin k v a x p L) C) →
      ∃ d : ℋ ℝ, Ev (0 < d) ∧ ∃ D > (0 : ℝ), ∀ f : ℋ Met, Ev (Test k f) →
        Gear.O k m f ρ → Gear.O k u f d →
        Below (D * Mn k u f ^ 2) (p.hear k u α f (miss k a z p L f)) (d ^ 2)) :
    Shot n v I k m a x z p L (kick k m u a z p L) ∧
    Ev (Entry u k v a (kick k m u a z p L)) := by
  apply h.finish l _ (fun f g u => (top f g u).mono And.left)
  by_cases start : Ev (T a.ref z = 0)
  · exact start.mono fun t => ⟨0, hit_zero t⟩
  have nz := Ev.not_iff.mpr start
  have pos : Ev (0 < ρ) := by
    evt [nz, h.start.has, h.pos] with nz e hk
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (Gear.norm_nonneg ..)
      (fun l => nz ((e.norm_eq_zero hk).mp l.symm)))
  obtain ⟨α, _, R, C, c, w⟩ := h.concert
  obtain ⟨lo, max, key⟩ := h.act
  have s := w.mono fun e => (e _ key).2 ¤[max]
  obtain ⟨d, dp, D, q, y⟩ := energy pos α _ (one_div_pos.mpr c) s
  let B : ℋ (Met → Met) := double (d ^ 2) (p.lab m α) (ρ ^ 2) (p.lab u α)

  have ho : Ev (∀ f, Test k f → f ∈ chest k m u ρ d →
      (Mn k m f = ρ ∨ Mn k u f = d) → 0 ≤ pairLin k (B f) (miss k a z p L f)) := by
    refine Ev.forall_imp.mpr fun f hf =>
      Ev.imp_iff.mpr fun b => Ev.imp_iff.mpr fun a => ?_
    obtain ⟨_, small, tall⟩ := chest_soft l b
    simp only [B, double_pair]
    have low := h.lower_test pos s hf small
    have high := y f hf small tall
    rcases Ev.or_iff.mp a with a | a
    · exact low.pair high (one_div_pos.mpr c) q a
    · exact (high.pair low q (one_div_pos.mpr c) a).mono (fun i => i.trans_eq (add_comm ..))
  have reg : Ev (∀ f ∈ chest k m u ρ d, Has k (u - 1) (miss k a z p L f)) := by
    refine Ev.forall_imp.mpr fun f b => ?_
    exact (top f (b.mono And.left) ((chest_soft l b).2.1.tiny h.cv)).mono
      fun t => ⟨t.1.T_symm, t.2⟩
  evt [w, h.pos, pos, dp, reg, ho, h.weak l d, nz] with w hk hr hd reg ho weak nz
  obtain ⟨ch, de⟩ := (w _ key).1.twin (w _ hi).1 ¤[l] hk (pow_pos hd 2) (pow_pos hr 2)
  obtain ⟨f, b, g⟩ := galerkin hk ¤[lo] ¤[l] hr hd ch de reg weak ho
    (chest_compact hk ¤[lo] ¤[l]).isClosed (fun _ _ hf _ => hf)
  exact ⟨f, b.1, b.2.1, g, fun e => (nz e).elim⟩

end Windup

/-- Correct a source close to the base, assuming a small residual. -/
public theorem Stage.shoot (h : Stage n v I k a x p L) (hm : Active n I m)
    (hr : Gear.o k m (T a.ref x) 1)
    (hz : Gear.o k (m + 2) (z - x) 1) (he : Ev (z.Allowed v a.e)) :
    Shot n v I k m a x z p L (kick k m m a z p L) := by
  have t : Windup n v I k m a x z p L :=
    ⟨h, hm, (h.ease ¤[hm.lo] ¤[hm.hi] he hz).lhs hr, hz, he⟩
  exact (t.throw le_rfl hm.key
    (fun _ f g => (t.valid (f.mono And.left) g).and (t.short (f.mono And.left) g).has)
    (fun pos _ C c e => ⟨_, pos, C, c, fun _ f g _ => t.lower_test pos e f g⟩)).1

/-! ## Bootstrapping in vacuum

Also test at a very high level `u`. Data have possibly bad sizes
there; choose `d`, the radius at `u`, sufficiently large after all
these sizes are fixed (individually at each index). For getting
coercivity, we may drop output terms of size o(d); this includes
the cap by a tame estimate. But we will use `Crest.defect` with
two budgets, so that the rough metric coefficients at the base
need not be smoothed at a scale depending on these sizes.
-/

namespace Hot

def localPart (a : Anchor) (x : Cell) : Met := E x.g + Z a.g (gauge x)

lemma E_cost {s : ℝ} (h : Based k (s + 2) f) (lo : 12 ≤ s) :
    Ev (Gear.Has k s (E f)) := by
  let D := Tariff.cold (k := k) (show 0 ≤ s from ¤[lo]) (Ev.all zero_le_one)
  have y := D.wrap h ¤[lo]
  apply (((y.jet.smooth Tariff.fit_E .whole).lower ¤).congr _).has
  evt [y.good] with b
  funext x
  by_cases h : x = 0
  · simp [h, Red.Tide.post, E, dens, len]
  rw [Red.Tide.post_eq h, b.E]

lemma local_cost {s : ℝ} (lo : 12 ≤ s)
    (h : Based k (s + 2) x.g) (b : Based k (s + 1) a.g)
    (g : Ev (Gear.Has k (s + 2) x)) :
    Ev (Gear.Has k s (localPart a x)) := by
  have u := Gear.big_norm g
  have t := (C_bound h.pos (g.mono fun f => f.fst.lower ¤[lo]) u.fst).sub
    (u.snd.snd.fst.lower ¤)
  have z := b.Z_bound ¤[lo] ¤[lo] ¤
    (t.has.mono fun f => f.lower ¤[lo]) t
  evt [E_cost h lo, z.has] with r z
  exact r.add (z.lower ¤)

section
variable {k : ℕ} {a : Anchor} {x : Cell}

lemma split (ok : x.Allowed true a.e) :
    T a.ref x = localPart a x - cap a.ref x := by
  rw [T, (bright_vac (ok.2.noGas rfl)).2, sub_zero, localPart]
  rw [sub_add_eq_add_sub]; rfl

lemma local_has (e : Entry m k true a x) {s : ℝ} (lo : 12 ≤ s)
    (hi : s + 1 ≤ fuel u) (w : ∃ K, Dock u k a K)
    (g : Gear.Has k (s + 2) x) : Gear.Has k s (localPart a x) := by
  obtain ⟨_, t⟩ := e.base
  obtain ⟨_, b⟩ := Base.exists t.pos g.fst t.temp
  obtain ⟨_, i⟩ := w
  exact Ev.const_iff.mp (local_cost lo ⟨_, Ev.all b⟩
    ⟨_, Ev.all (i.toBase.lower hi)⟩ (Ev.all g))

lemma entry_high (e : Entry m k true a x) (lo : 20 ≤ u)
    (w : ∃ K, Dock u k a K) (g : Gear.Has k (u + 1) x) :
    Entry u k true a x ∧ Gear.Has k (u - 1) (T a.ref x) := by
  obtain ⟨_, t⟩ := e.base
  have i : Entry u k true a x :=
    ⟨⟨lo, Base.exists t.pos g.fst t.temp, w, e.safe⟩, g.lower ¤, e.allowed, by simp⟩
  refine ⟨i, ?_⟩
  rw [split e.allowed]
  exact (local_has e ¤[lo] ¤{fuel} w (g.lower ¤)).sub
    (i.filled_has.fst.snd.snd.snd.lower ¤)

end

variable {k : ℕ}

/-- The lower-order terms for testing on large balls. `rep`
below: modulo the error in linearizing the Einstein term, `T(y)`
is its principal linear response `Tay.L` on the metric step from
`x` (separating out any contribution `F` to that step), plus
these terms. -/
def rest (a : Anchor) (x y : Cell) : Met :=
  localPart a x - (cap a.ref y + Z a.g (y.a - x.a))

lemma rep (g : Strum n true k a x m x y) {F : ℋ Met} (hf : Ev (Tariff.Regular F)) :
    Ev (rest a x y + Tay.L a.g x.g (y.g - x.g - F) =
      T a.ref y - Tay.L a.g x.g F - (E y.g - E x.g - dE x.g (y.g - x.g))) := by
  evt [hf, g.gauged a.g, g.right, g.input, g.gauge_split g.input] with hf e r h c
  have v : Tariff.Regular (y.g - x.g) := Tariff.regular h.higher ¤
  change Z a.g (gauge (y - x)) =
    Tay.L a.g x.g (y.g - x.g) - Z a.g (y.a - x.a) - dE x.g (y.g - x.g) at c
  rw [split r, ← Tariff.run_L (v.sub hf), Tariff.run_right v hf,
    Tariff.run_L v, Tariff.run_L hf,
    rest, localPart, localPart,
    ← sub_add_cancel (Z a.g (gauge y)) (Z a.g (gauge x)), ← e, c]
  abel

/-- Uniform cost for a range of states, at one high radius. The data
`a,x` are fixed when finding such a radius; it will later be used with
even `K` possibly divergent. -/
def Pad (k u : ℕ) (a : Anchor) (x : Cell) (K d : ℝ) : Prop :=
  K ≤ d ∧ Gear.Bd k (u + 3) (a.g, x.g) d ∧
    ∀ y : Cell, Base k ((20 : ℕ) + 1) y.g K → Safe k a.ref y.g K →
      Gear.Bd k (u + 1) (y.g - x.g) (K * d) → Gear.Bd k (u + 1) (y.cmd - x.cmd) (K * 1) →
      Gear.Bd k u (rest a x y) (K⁻¹ * d)

lemma pad {a : Anchor} {x : Cell} (lo : 20 ≤ u)
    (w : ∃ M, Dock u k a M) (g : Gear.Has k (u + 3) x)
    (l : Gear.Has k u (localPart a x))
    {K : ℝ} (c : 0 < K) :
    ∃ d, Pad k u a x K d := by
  obtain ⟨d, b⟩ : ∃ d : ℋ ℝ, Huge d := ⟨_, huge_index⟩
  suffices Ev (Pad k u a x K d) by
    exact Ev.const_iff.mp (this.mono fun h => ⟨_, h⟩)
  have i := w.choose_spec.has.lower (show (u : ℝ) + 3 ≤ fuel u from ¤{fuel})
  have nn := b.pos.mono fun p => p.le
  refine Ev.and (b K) (Ev.and ((i.prod g.fst).bounded.soft b.soft nn).unit ?_)
  refine Ev.forall_imp.mpr fun y base => Ev.imp_iff.mpr fun safe =>
    Ev.imp_iff.mpr fun hy => Ev.imp_iff.mpr fun cmd => ?_
  have m : Moored u k a := ⟨_, Ev.all w.choose_spec⟩
  have p : Port 20 k a y.g := ⟨le_rfl, ⟨_, base⟩, m.lower lo, _, safe⟩
  have ch : Gear.O k (u + 1) (y.cmd - x.cmd) 1 := ⟨_, c, cmd⟩
  have t := (ch.lhs (g.snd.bounded.lower ¤)).snd.snd
  have f : Gear.O k (u + 1) (y.g - x.g) d := ⟨_, c, hy⟩
  have u₁ := p.tame lo m (t.lower ¤) (f.lhs ((g.fst.bounded.lower ¤).mono (b 1))) b
  have u₂ := ch.snd.fst
  have z : Gear.O k u (Z a.g (y.a - x.a)) 1 :=
    (m.based.Z_bound ¤{fuel} ¤ ¤{fuel}
      (u₂.has.mono fun g => g.lower ¤[lo]) u₂).lower ¤
  exact ((l.bounded.soft b.soft nn).sub (u₁.add (z.soft b.soft nn))) _ (inv_pos.mpr c)

structure HighData (n : ℕ) (I : Set ℝ) (k m : ℕ)
    (a : ℋ Anchor) (x : ℋ Cell) (p : ℋ Coat) (L : ℋ LiftOp) (u : ℕ) :
    Prop extends Windup n true I k m a x x p L where
  upper : m ≤ u
  key : (u : ℝ) ∈ I
  high : Ev (∃ K, Dock u k a K)
  data : Ev (Gear.Has k (u + 10) x)
  lift : Load (u + 20) true k a.e L

/-- Sequence version of `Pad`, making the lower-order terms cheap. -/
structure Fee (k u : ℕ) (a : ℋ Anchor) (x : ℋ Cell) (d : ℋ ℝ) : Prop where
  enough : Huge d
  pair : Gear.O k (u + 3) (a.g, x.g) d
  cost {y : ℋ Cell} : Port 20 k a y.g →
    Gear.O k (u + 1) (y.g - x.g) d → Gear.O k (u + 1) (y.cmd - x.cmd) 1 →
      Gear.o k u (rest a x y) d

namespace HighData

variable (h : HighData n I k m a x p L u)
include h

lemma size : 100 ≤ u := h.act.lo.trans h.upper

lemma fee : ∃ d, Fee k u a x d := by
  obtain ⟨K, b⟩ : ∃ K : ℋ ℝ, Huge K := ⟨_, huge_index⟩
  have lo := h.size
  have t : Ev (∃ d, Pad k u a x K d) := by
    evt [h.high, h.data, b.pos, h.entry] with i g c e
    exact pad ¤[lo] i (g.lower ¤)
      (local_has e ¤[lo] ¤{fuel} i (g.lower ¤)) c
  obtain ⟨d, w⟩ := Ev.exists_iff.mp t
  have enough := b.mono (w.mono And.left)
  refine ⟨d, enough, Gear.pace_big (w.mono fun t => t.2.1), ?_⟩
  intro y p f cmd
  refine (Gear.pace_big ?_).tiny_mul b.inv_cv (enough.pos.mono fun p => p.le)
  obtain ⟨B, t⟩ := p.base
  obtain ⟨C, s⟩ := p.safe
  evt [w, t, s, b B, b C, f.huge b, cmd.huge b] with w t s i j f cmd
  exact w.2.2 _ (t.weaken i) (s.weaken j) f cmd

lemma top (hf : Ev (Has k u f)) (b : Gear.o k m f 1) :
    Ev (Entry u k true a (aim k x p L f) ∧ Gear.Has k (u - 1) (miss k a x p L f)) := by
  have l := h.size
  have y := route_reg h.toCrest h.lift hf ¤[l] ¤
  evt [y, h.high, h.data, h.valid (hf.mono And.left) b] with y i d e
  exact entry_high e ¤[l] i ((d.lower ¤).add y)

lemma boost (b : Huge d) (hf : Ev (Test k f)) (g : Gear.o k m f 1) (α : ℝ) :
    Soft (p.hear k u 0 f (miss k a x p L f) -
      p.hear k u α f (miss k a x p L f)) (d ^ 2) := by
  have lo := h.act.lo
  have short := h.short (hf.mono fun f => (f 0).1) g
  have one := b 1
  have t := pair_soft ((g.big.mono one).const_smul α) (short.mono one) ¤[lo]
    (b.pos.mono fun p => mul_pos p p)
  simp only [sq]
  apply t.neg.congr
  evt [hf, h.lab_add h.key α] with hf e
  unfold Coat.hear
  rw [e f hf, LinearMap.map_add, LinearMap.add_apply]
  abel

/-- Nonlinear energy estimate in hot regime. -/
lemma energy (e : Fee k u a x d) (α : ℝ) :
    ∃ η > (0 : ℝ), ∀ f : ℋ Met, Ev (Test k f) → Gear.O k m f (radius k m a x) → Gear.O k u f d →
       Below (η * Mn k u f ^ 2) (p.hear k u α f (miss k a x p L f)) (d ^ 2) := by
  have lo := h.act.lo
  have hi := h.act.hi
  have up := h.upper
  have pos := e.enough.pos
  have one := e.enough 1
  obtain ⟨η, c, v⟩ := h.defect h.key (h.bg.lower ¤[hi]) (h.base.lower ¤[hi])
  let D : Tariff k u d := .hot ¤[up, lo] one
  have b : D.Layer true 3 a.g :=
    Tariff.layer_hot (h.bg.bounded.lower ¤[hi]) (e.pair.fst.uloc h.pos)
  have l : D.Layer true 3 x.g :=
    Tariff.layer_hot (h.met.lower ¤[hi]) (e.pair.snd.uloc h.pos)
  refine ⟨η, c, ?_⟩
  intro f hf m₀ top
  have low := m₀.tiny h.cv
  have q : D.Wave true 0 f := Tariff.wave_hot (top.lower ¤) (low.lower ¤[lo])
  -- Defect estimate; now compare outputs when testing (and boost).
  have base := v d D b l _ hf pos q (top.squeeze (low.mono one) ¤)
  refine (base.adjust ?_).adjust (h.boost e.enough hf low α)

  -- Cost of the lower-order terms and local linear response to the low lift
  let y : ℋ Cell := aim k x p L f
  have g := h.turn (hf.mono fun f => (f 0).1) low
  have u₁ : Gear.O k (u + 1) (y.g - x.g) d :=
    (route_bound h.toCrest h.lift (hf.mono fun f => f 20) top ¤ ¤).fst.congr
      (Ev.all (add_sub_cancel_left ..).symm)
  have lift := low.lower (show (0 : ℝ) ≤ m from ¤)
  have cmd : Gear.O k (u + 1) (y.cmd - x.cmd) 1 :=
    ((route_cmd h.lift lift.big).lower ¤).congr
      (Ev.all (add_sub_cancel_left ..).symm)
  have u₂ : Gear.o k (u + 2) (y.g - x.g - High k p f) 1 := by
    apply ((h.lift.bound lift).fst.fst.lower ¤).congr
    evt []
    change _ = x.g + (High k p f + (L f).cell.g) - x.g - _
    rw [add_sub_cancel_left, add_sub_cancel_left]
  have cost := e.cost (g.to_camp.1.lower le_rfl ¤[lo]).toPort u₁ cmd
  have bc : D.Cloth a.g := ⟨h.bg.lower ¤[hi], b.lower ¤⟩
  have xc : D.Cloth x.g := ⟨h.base.lower ¤[hi], l.lower ¤⟩
  have diff : D.Wave false 2 (y.g - x.g - High k p f) :=
    Tariff.wave_hot (u₂.mono one) (u₂.lower ¤[up, lo])
  have lin := Tariff.Due.linear (r := 0) bc xc (diff.lower ¤)
    (u₂.has.mono fun a => Tariff.regular a ¤[up, lo]) ¤ ¤
  -- It remains to absorb the Einstein secant error.
  apply xc.elastic pos h.toCrest h.key hf q xc.base
    (g.to_camp.1.base.lower ¤[lo]) Tariff.due_refl
    (Tariff.layer_hot ((g.stop.fst.uloc h.pos).lower ¤[lo]) (u₁.uloc h.pos)) diff.big
  exact (cost.add lin.hi).congr (rep g (Tariff.high_reg h.toCrest hf))

end HighData
end Hot

/-- Very high finite regularity upgrade, vacuum case. We assume
fixed period and high regularity (not bounded) of data; the low
lift has smoothing bounds through very high levels. -/
public theorem Stage.upgrade {k u : ℕ} (h : Stage n true I k a x p L)
    (hm : Active n I m) (hu : m ≤ u) (hi : (u : ℝ) ∈ I)
    (hr : Gear.o k m (T a.ref x) 1)
    (hd : Ev (∃ K, Dock u k a K))
    (hx : Ev (Gear.Has k (u + 10) x))
    (hl : Load (u + 20) true k a.e L) :
    Shot n true I k m a x x p L (kick k m u a x p L) ∧
    Ev (Entry u k true a (kick k m u a x p L)) := by
  have g : Hot.HighData n I k m a x p L u :=
    ⟨⟨h, hm, hr, Gear.pace_refl (Ev.all zero_le_one), h.allowed⟩, hu, hi, hd, hx, hl⟩
  obtain ⟨d, e⟩ := g.fee
  exact g.throw hu hi (fun _ f b => g.top f b)
    (fun _ α _ _ _ => ⟨d, e.enough.pos, g.energy e α⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
