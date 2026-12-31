module

public import OAI.MathematicalPhysics.NewtonianGravity.One.SE.Specs
import OAI.MathematicalPhysics.NewtonianGravity.One.SE.Free

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SE

open Set Ul
open scoped Gauge

section

variable [World] {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}
  {T : UArc m d} {c : Context}
  {a b t u : Ul ℝ} {S : Finset ι} {i j : ι}
  {O : Outer ι} {P : Fork O.core} {k : Bool}

section NoReturn

/-!
## No return (SE.1–5)

The outer cells fly apart from a small gap ("narrow") or are already
macroscopically separated ("wide"). The core starts sub-macroscopic.
We show stability in either situation. In narrow we allow the full
virial to be of either sign (fixed); in wide we require nonpositive
(wide is only used in the backwards direction). We have access
to both the mode-bound and free-flight hypotheses throughout our
time window.

This is phrased as a contradiction: the endpoint `b` isn't stable.
Under the bootstrap hypotheses (cross distances and exposures good),
once the outer cells are macroscopically separated we get *coherence*
(`Run.slow`) in the core; this in turn gives us good displacement
estimates from then on.

The key step is to renew both bootstrap hypotheses: exposures, by the
displacement estimates; cross distances, by trying a diagonal opening
in reverse. Free flight would rule out even one such return (since
the core or outer spacing was initially small), so on straight
extrapolation towards launch the opposite diagonal must run into
trouble too. This is impossible by the virial arguments.
(See `Run.no_double`, `Run.separate`.)
-/

/-- Backward direction: full virial is nonpositive. -/
def Backward (T : UArc m d) : Prop :=
  ∀ t ∈ T.I, vir T Finset.univ t ≤ 0

structure Wide (c : Context) (T : UArc m d) (O : Outer ι) (a : Ul ℝ) : Prop where
  gap : O.f.gap T a ≍⟦c.f⟧ c.L
  radial : O.f.gap T a * O.f.speed T a ≼₀ O.f.dot T a
  small : diam T O.core a ≍₀ c.X
  backward : Backward T

structure Narrow (c : Context) (T : UArc m d) (O : Outer ι) (a : Ul ℝ) : Prop where
  close : O.f.gap T a ≼⟦c.g⟧ 1
  tiny : diam T O.core a ≺⟦c.f⟧ c.L
  scale : T.R a ≍⟦c.f⟧ c.L
  either : Backward T ∨ 0 ≤ vir T Finset.univ a

/-- Assuming failure at endpoint b; at t within the bootstrap. -/
structure Run (c : Context) (T : UArc m d) (O : Outer ι) (a b t : Ul ℝ) : Prop
    extends Window c T a b where
  bad : ¬ Stable c T O a b
  away : Away c T O a
  kind : Narrow c T O a ∨ Wide c T O a
  sail : Sail c T O a t
  time : t ∈ Icc a b
  across {u : Ul ℝ} : u ∈ Icc a t → ∀ z : Edge O.core, c.X ≼₀ pd T z.i z.j u

namespace Run
variable (h : Run c T O a b t)
include h

lemma trim (hu : u ∈ Icc a t) : Run c T O a b u :=
  { h with
    sail := h.sail.pre hu
    time := ⟨hu.1, hu.2.trans h.time.2⟩
    across := fun hv => h.across ⟨hv.1, hv.2.trans hu.2⟩ }

lemma tiny_start : diam T O.core a ≺⟦c.f⟧ c.L := by
  rcases h.kind with n | w
  · exact n.tiny
  · utrop [w.small]

lemma seg : Window c T a t := h.pre h.time
lemma rest : Window c T t b := h.post h.time
lemma cruise : Cruise c T O a t := h.sail.cruise

lemma no_through (p : Through c T O P t b) : False :=
  h.bad (h.cruise.stable.trans (p.stable h.cruise.stable.cool))

lemma speed : O.f.speed T t ≍⟦c.f⟧ 1 := by utrop [h.cruise.speed, h.sail.unit]

lemma picture (hp : P.Thin T t c.f) : Picture c T O P t :=
  ⟨h.seg.last, h.cruise.stable.thin, hp⟩

lemma spread (hp : P.Thin T t c.f) (hl : c.X ≼₀ P.gap T t) :
    Spread c T O P t :=
  ⟨h.picture hp, by utrop [h.cruise.gap, h.sail.spaced, h.time], hl, h.across h.seg.finish⟩

lemma virial : Virial c T O a := by
  have r := h.trim h.seg.start
  obtain ⟨P, hp⟩ := r.sail.split.find
  have hl : c.X ≼₀ P.gap T a := by
    rcases h.kind with n | w
    · utrop [((r.picture hp).remote n.close).2]
    · utrop [w.small, hp true, hp false, P.diam_le T a]
  exact (r.spread hp hl).virial h.tiny_start

/-! ## Early and macroscopic regimes -/

lemma gap : O.f.gap T t ≍⟦c.f⟧ O.f.gap T a + (t - a) := by
  utrop [h.cruise.gap, h.time, h.sail.unit]

lemma gap_le : O.f.gap T t ≼⟦c.f⟧ c.L := by
  utrop [h.seg.last.radius, O.f.gap_radius h.centered h.seg.right]

lemma early (he : ¬ O.f.gap T t ≍⟦c.f⟧ c.L) :
    Narrow c T O a ∧ t - a ≺⟦c.f⟧ c.L := by
  rcases h.kind with n | w
  · exact ⟨n, by utrop [he, h.gap_le, h.gap, h.time]⟩
  · exfalso; utrop [he, h.gap_le, h.gap, h.time, w.gap]

lemma late (hu : u ∈ Icc a t) (hg : O.f.gap T u ≍⟦c.f⟧ c.L) :
    O.f.gap T t ≍⟦c.f⟧ c.L := by utrop [(h.trim hu).gap, h.gap, h.gap_le, hu, hg]

lemma outward (hg : O.f.gap T t ≍⟦c.f⟧ c.L) :
    0 < O.f.dot T t ∧ O.f.dot T t ≍⟦c.f⟧ c.L := by
  obtain ⟨hp, hv⟩ := h.cruise.outward (by
    rcases h.kind with n | w
    · utrop [h.sail.radial, h.sail.unit, h.time, h.gap, hg, n.close]
    · utrop [h.sail.radial, w.radial, h.time])
  exact ⟨hp, by utrop [hv, h.sail.unit, hg]⟩

section
variable (n : Narrow c T O a)
include n

lemma clear : O.root.Clear T a := by
  have ho := h.sail.clear.size
  have hd : diam T Finset.univ a ≍⟦c.f⟧ c.L := by
    utrop [R_size h.centered h.left, n.scale]
  apply O.root.clear_of_diam
  rintro (_ | _)
  · utrop [ho, hd, n.close]
  · utrop [hd, n.tiny]

lemma root : O.root.gap T a ≍₀ T.R a := by
  utrop [(h.clear n).size, R_size h.centered h.left]

lemma arms (k) : un (O.arm T k a) ≍⟦c.f⟧ c.L := by
  rw [O.arm_eq]; utrop [h.root n, n.scale, n.close]

lemma far (hb : (t - a) * c.B ≺₀ T.R a) (z : Edge O.core) : pd T z.i z.j t ≍₀ T.R a := by
  have hx (i) : un (pos T i t - pos T i a) ≺₀ T.R a := by
    utrop [h.seg.move i, hb, n.scale]
  vtrop [(h.clear n).between z.hi (O.out z.hj), h.root n, hx z.i, hx z.j]

end

lemma late_of_close (z : Edge O.core) (hc : pd T z.i z.j t ≺⟦c.f⟧ c.L) :
    O.f.gap T t ≍⟦c.f⟧ c.L := by
  by_contra hn
  obtain ⟨n, hd⟩ := h.early hn
  utrop [hc, h.far n (by utrop [hd, n.scale]) z, n.scale]

/-! ## Coherence of the core -/

/-- A launch-ready cut: macroscopic time after u, but still quite
early in ordinary comparison. -/
lemma cut (hu : u ∈ Icc a t)
    (he : ¬ O.f.gap T u ≍⟦c.f⟧ c.L) (hg : O.f.gap T t ≍⟦c.f⟧ c.L) :
    ∃ v ∈ Icc u t, v - u ≍⟦c.f⟧ c.L ∧ (v - a) * c.B ≺₀ T.R a ∧
      ∃ D, D ≍⟦c.f⟧ c.L ∧ SD.Ready c.g c.L T v D := by
  obtain ⟨n, hd⟩ := (h.trim hu).early he
  have ht : t - u ≍⟦c.f⟧ c.L := by utrop [h.gap, hg, hu, n.close, hd]
  let d := min (t - u) (T.R a) / c.B ^ 2
  have hd' : 0 < d ∧ d ≍⟦c.f⟧ c.L ∧ d * c.B ≺₀ T.R a ∧ d ≺₀ t - u := by
    utrop [n.scale, ht, hu]
  let x := u + d
  let y := x + d
  have hx : x - u = d := add_sub_cancel_left ..
  have hy : y - x = d := add_sub_cancel_left ..
  have hu' : u ≤ x := sub_nonneg.mp (by utrop [hx, hd'])
  have ht' : y ≤ t := (sub_le_sub_iff_right u).mp
    (by utrop [sub_add_sub_cancel y x u, hx, hy, hd', hu])
  obtain ⟨v, hv, hr⟩ := h.flight (x := x) (y := y) (sub_pos.mp (by utrop [hy, hd']))
    ((Icc_subset_Icc hu' ht').trans (h.seg.post hu).sub)
  have hv' : v - u ≍₀ d := by utrop [hv, sub_add_sub_cancel v x u, hx, hy, hd']
  exact ⟨v, Icc_subset_Icc hu' ht' hv, by utrop [hv', hd'],
    by utrop [sub_add_sub_cancel v u a, hv', hd', hd, n.scale], _, by utrop [hy, hd'], hr⟩

/-- Cannot have an aligned cut in the early interval (SE.1). -/
lemma cut_impossible {D} (n : Narrow c T O a) (ht : t - a ≍⟦c.f⟧ c.L)
    (hb : (t - a) * c.B ≺₀ T.R a)
    (hd : D ≍⟦c.f⟧ c.L) (hr : SD.Ready c.g c.L T t D)
    (sp : Spread c T O P t) (hm : P.Miss c T t b) :
    False := by
  have ha := h.sail.alignment h.seg.duration (fun u hu z => by
    utrop [(h.trim hu).far n (by utrop [hu, hb]) z, n.scale]) n.close
  exact h.no_through (h.rest.aligned sp h.speed (by utrop [h.time, ht]) ht
    (fun z => by utrop [h.far n hb z, hb, n.scale]) ha hm hd hr)

/-- If spread all the way from early in the narrow regime, coherence
is forced; otherwise we'd have an aligned cut. -/
lemma no_fast_early (hu : u ∈ Icc a t)
    (he : ¬ O.f.gap T u ≍⟦c.f⟧ c.L) (hg : O.f.gap T t ≍⟦c.f⟧ c.L)
    (p : Through c T O P u t) (hsmall : P.gap T u ≺⟦c.f⟧ c.L) :
    P.speed T u ≺⟦c.f⟧ 1 := by
  by_contra hn
  obtain ⟨n, hd⟩ := (h.trim hu).early he
  obtain ⟨v, hv, hvd, hb, D, hD, hr⟩ := h.cut hu he hg
  have r := h.trim ⟨hu.1.trans hv.1, hv.2⟩
  have pu := p.pre hv
  have vs : P.speed T v ≍⟦c.f⟧ 1 := by utrop [pu.rel, hn, (p.spread hv).speed_core]
  have hm : P.Miss c T v b := by
    -- Core velocity stable over a macroscopic span; separation
    -- started small, so straight predictions stay separate.
    intro w hw
    vtrop [pu.line (by utrop [hvd]), hsmall, hvd, hv, vs, hw.1, hw.2, r.rest.duration] via
      [((v - u) + w) • P.z T v]
  exact r.cut_impossible n (by utrop [hvd, sub_add_sub_cancel v u a, hd]) hb hD hr
    (p.spread hv) hm

/-- No fast openings in the core once outer spacing is macroscopic (SE.3). -/
lemma no_fast (hg : O.f.gap T t ≍⟦c.f⟧ c.L)
    (sp : Spread c T O P t) (hp : P.gap T t ≼⟦c.g⟧ 1) (hr : 0 ≤ P.dot T t) :
    P.speed T t ≺⟦c.f⟧ 1 := by
  by_contra hn
  have hv : P.speed T t ≍⟦c.f⟧ 1 := by utrop [hn, sp.speed_core]
  have hm := O.f.miss_of_radial h.rest.duration hg
    (by utrop [h.speed]) (h.outward hg).1.le
  have p := (h.rest.straight sp.swap hp hv hr hm).swap
  -- Swapping twice recovers the cells definitionally.
  refine h.no_through (P := P) ⟨p.toSeg, fun hu => ?_⟩
  have q := p.spread hu
  exact ⟨⟨q.toPoint, q.outer, q.core⟩, q.gap_outer, q.gap_core, q.across⟩

/-- Once outer spacing is macroscopic, the well-separated core cells,
if present, move coherently. -/
lemma slow (hg : O.f.gap T t ≍⟦c.f⟧ c.L)
    (hp : P.Thin T t c.f) (he : c.X ^ 2 < P.gap T t) :
    P.speed T t ≺⟦c.f⟧ 1 ∧ P.gap T t ≺⟦c.f⟧ c.L := by
  obtain ⟨u, hu, hw, halt⟩ := P.back h.seg.toSeg
    (fun _ hv => (h.trim hv).sail.split) (by utrop) (by utrop) hp he
  have p : Through c T O P u t :=
    ⟨h.seg.toSeg.post hu, fun hv => (h.trim ⟨hu.1.trans hv.1, hv.2⟩).spread
      (hw _ hv).2 (by utrop [(hw _ hv).1])⟩
  have hsmall : P.gap T u ≺⟦c.f⟧ c.L := by
    rcases halt with rfl | ⟨hd, -⟩
    · utrop [h.tiny_start, P.gap_le T u]
    · utrop [hd]
  have hv : P.speed T u ≺⟦c.f⟧ 1 := by
    by_cases hu' : O.f.gap T u ≍⟦c.f⟧ c.L
    · rcases halt with rfl | ⟨hd, hr⟩
      · -- Impossible in narrow by outer spacing; in wide by core size
        rcases h.kind with n | w
        · utrop [n.close, hu']
        · utrop [w.small, (hw _ p.start).1, P.gap_le T u]
      · exact (h.trim hu).no_fast hu' (p.spread p.start) (by utrop [hd]) hr
    · exact h.no_fast_early hu hu' hg p hsmall
  have hd := (h.seg.post hu).duration
  utrop [p.rel, hv, hsmall, p.line hd, hd]

lemma tiny (hg : O.f.gap T t ≍⟦c.f⟧ c.L) : diam T O.core t ≺⟦c.f⟧ c.L := by
  obtain ⟨P, hp⟩ := h.sail.split.find
  have hd : P.gap T t ≺⟦c.f⟧ c.L := by
    by_contra hn
    exact hn (h.slow hg hp (by utrop [hn])).2
  utrop [P.diam_le T t, hd, hp false, hp true]

lemma coherent_sep (hg : O.f.gap T t ≍⟦c.f⟧ c.L)
    (hs : USepIn (T.q t) (c.X ^ 3) O.core S) :
    un (vel T S t - vel T O.core a) ≺⟦c.f⟧ 1 := by
  rcases eq_or_ne S O.core with rfl | hn
  · exact h.cruise.core_drift
  have hd : 1 ≺⟦c.f⟧ diam T O.core t := by utrop [proper_sep hs hn]
  obtain ⟨P, hp⟩ := h.sail.split.find
  have w := h.slow hg hp (by utrop [proper_sep hs hn, (hp.clear_diam hd).size])
  vtrop [P.sep_vel hs (fun k => by utrop [hp k]), w.1, h.cruise.core_drift]

/-! ## Displacements -/

lemma move_core (hu : u ∈ Icc a t) (hg : O.f.gap T u ≍⟦c.f⟧ c.L) (hi : i ∈ O.core) :
    un (pos T i t - pos T i u - (t - u) • vel T O.core a) ≺⟦c.f⟧ c.X ^ 4 + (t - u) := by
  obtain ⟨v, hv, S, hs, hm⟩ := particle_move (h.seg.toSeg.post hu)
    (show 0 < c.X ^ 3 by utrop) hi (vel T O.core a)
  have r := h.trim ⟨hu.1.trans hv.1, hv.2⟩
  utrop [hu, hm, r.coherent_sep (r.late ⟨hu.1, hv.1⟩ hg) hs]

lemma offset (hj : j ∈ O.f.cell k) : un (pos T j t - O.f.x T k t) ≼⟦c.f⟧ 1 := by
  utrop [loc_le T t hj, h.cruise.stable.thin k]

lemma move_outer (hu : u ∈ Icc a t) (hj : j ∈ O.f.cell k) :
    un (pos T j t - pos T j u - (t - u) • O.f.v T k a) ≺⟦c.f⟧ c.X ^ 4 + (t - u) := by
  obtain ⟨v, hv, hm⟩ := loc_secant (h.seg.toSeg.post hu) (O.f.cell k) (O.f.v T k a)
  vtrop [hu, hm, (h.trim ⟨hu.1.trans hv.1, hv.2⟩).cruise.stable.drift k,
    h.offset hj, (h.trim hu).offset hj]

variable (z : Edge O.core)

lemma displacement (hu : u ∈ Icc a t) (hg : O.f.gap T u ≍⟦c.f⟧ c.L)
    (hj : z.j ∈ O.f.cell k) :
    un ((pos T z.i t - pos T z.j t) - (pos T z.i u - pos T z.j u) -
      (t - u) • O.wind T k a) ≺⟦c.f⟧ c.X ^ 4 + (t - u) := by
  vtrop <Outer.wind> [h.move_core hu hg z.hi, h.move_outer hu hj]

/-! ## Cross distances at the stop -/

/-- At a close approach we won't be dealing with a slow pair.
(Otherwise they'd already be close at launch.) -/
lemma fast (hj : z.j ∈ O.f.cell k) (hc : pd T z.i z.j t ≺⟦c.f⟧ c.L) :
    1 ≼⟦c.f⟧ un (O.wind T k a) := by
  by_contra hn
  have ha : c.L ≼⟦c.f⟧ un (O.arm T k a) := by
    rcases h.kind with n | w
    · utrop [h.arms n k]
    · exact h.virial.not_colocated (w.backward _ h.left) (by utrop [w.gap])
        (by utrop [h.sail.unit]) ((h.trim h.seg.start).outward w.gap) (by utrop [hn])
  have hd : c.L ≼⟦c.f⟧ un (O.arm T k t) := by
    utrop [h.cruise.arm h.seg.duration k, h.seg.duration, hn, ha]
  vtrop <Outer.arm> [loc_le T t z.hi, h.tiny (h.late_of_close z hc), h.offset hj, hd, hc]

lemma initial_gap (P : Fork O.core) :
    O.f.gap T a ≼⟦c.g⟧ 1 ∨ P.gap T a ≼⟦c.g⟧ 1 := by
  rcases h.kind with n | w
  · exact .inl n.close
  · exact .inr (by utrop [P.gap_le T a, w.small])

lemma no_double (hg : O.f.gap T t ≍⟦c.f⟧ c.L) (sp : Spread c T O P t) : ¬ DoubleHit c T O a t := by
  by_cases hb : Backward T
  · exact (sp.virial (h.tiny hg)).backward (hb _ h.seg.right) (h.outward hg) sp.wind_le
  rcases h.kind with n | w
  · exact h.virial.forward (n.either.resolve_left hb) (h.arms n) (by utrop [n.close])
      h.cruise h.seg.duration
  · exact (hb w.backward).elim

/-- At an intermediate close approach in a fast pair, the corresponding
site edge must be receding. Otherwise, trying to apply free flight
in reverse forces a double-hit. We express this as a lower bound
on straight extrapolation. -/
lemma repulse (hj : z.j ∈ O.f.cell k)
    (hc : pd T z.i z.j t ≼⟦c.g⟧ 1)
    (hu : 0 ≤ u) :
    pd T z.i z.j t + u ≼⟦c.f⟧ un ((pos T z.i t - pos T z.j t) + u • O.wind T k a) := by
  have hc' : pd T z.i z.j t ≺⟦c.f⟧ c.L := by utrop [hc]
  have hg := h.late_of_close z hc'
  have hv := h.fast z hj hc'
  obtain ⟨P, hp⟩ := h.sail.split.find
  have hl := (h.picture hp).core_far z hc
  have sp := h.spread hp (by utrop [hl])
  have slow := (h.slow hg hp (by utrop [hl])).1
  obtain ⟨l, hi⟩ := P.cover z.hi
  let x := O.edge P T k l t
  let v := O.rel P T k l t
  have hx := sp.close_edge hj hi
  have hf := sp.across z
  have hd : un (v - O.wind T k a) ≺⟦c.f⟧ 1 := by
    vtrop [O.wind_diff P T t k l, slow, h.cruise.wind k]
  have hv' : un v ≍⟦c.f⟧ 1 := by utrop [hv, hd, sp.rel_le k l]
  have hr : 0 ≤ inn x v := by
    by_contra hn
    exact h.no_double hg sp (h.seg.double (k := k) (l := l) sp
      (h.tiny hg) slow (h.initial_gap P)
      (by utrop [hx, hc]) hv' (le_of_not_ge hn))
  vtrop [hd, hx, hf, recede hr hu, hv', hu] via [u • (v - O.wind T k a)]

/-- A return is impossible: go back to a somewhat larger separation.
There we'd have to be receding, incompatible with the subsequent
displacement. -/
lemma separate : c.X ^ 4 < pd T z.i z.j t := by
  obtain ⟨k, hj⟩ := O.f.cover (O.out z.hj)
  by_contra hn
  obtain ⟨u, hu, he, -⟩ := ulast h.seg.le
    (fun _ ht => pd_cont (h.seg.sub ht) z.i z.j)
    (fun _ _ => .const (c.X ^ (5 : ℕ)))
    (by utrop [h.away z]) (by utrop [hn])
  have hg := (h.trim hu).late_of_close z (by utrop [he])
  have hr := (h.trim hu).repulse z hj (by utrop [he]) (sub_nonneg.mpr hu.2)
  vtrop [hr, h.displacement z hu hg hj, hn, he, hu]

lemma transit (hu : u ∈ Icc a t) :
    t - u ≼⟦c.f⟧ pd T z.i z.j u + pd T z.i z.j t := by
  obtain ⟨k, hj⟩ := O.f.cover (O.out z.hj)
  by_contra hn
  have hc : pd T z.i z.j u ≺⟦c.f⟧ c.L := by utrop [hn, hu, h.seg.duration]
  have hg := (h.trim hu).late_of_close z hc
  utrop [h.displacement z hu hg hj, (h.trim hu).fast z hj hc, hu, h.separate z, hn]

lemma exposure_bound : bill T z.i z.j a t < 1 / c.X := by
  obtain ⟨u, hu, hmin⟩ := uminOn h.seg.le (fun _ ht => pd_cont (h.seg.sub ht) z.i z.j)
  have hb : bill T z.i z.j a t ≼⟦c.f⟧ (c.X ^ 4)⁻¹ := by
    refine bill_cone h.seg.toSeg z.ne (by utrop) u fun v hv => ?_
    have hl := (h.trim hv).separate z
    rcases le_total u v with huv | hvu
    · utrop [hl, hmin v hv, (h.trim hv).transit z ⟨hu.1, huv⟩]
    · rw [abs_sub_comm]
      utrop [hl, hmin v hv, (h.trim hu).transit z ⟨hv.1, hvu⟩]
  utrop [hb]

end Run

/-! ## Completing the bootstrap -/

/-- Stability from either kind of start. -/
lemma Window.no_return (w : Window c T a b) (away : Away c T O a)
    (hk : Kick c T O a) (kind : Narrow c T O a ∨ Wide c T O a) :
    Stable c T O a b := by
  by_contra hn
  have hf := Fence.all fun z : Edge O.core =>
    (Fence.le (fun _ _ => .const (c.X ^ 4)) (fun _ ht => pd_cont (w.sub ht) z.i z.j)).and
    (Fence.le (fun _ ht => bill_cont (w.sub ht) z.ne a) (fun _ _ => .const (1 / c.X)))
  obtain ⟨t, ht, hw, he⟩ := hf.stop w.le (fun z =>
    ⟨by utrop [away z], by rw [bill, sub_self]; utrop⟩)
  have hc : Cross c.f T O.core a t := {
    toSeg := w.toSeg.pre ht
    far hu z := by utrop [(hw _ hu z).1]
    small z := by
      utrop [bill_nn (w.toSeg.pre ht) z.ne, (hw t (w.toSeg.pre ht).finish z).2]
  }
  have run : Run c T O a b t :=
    ⟨w, hn, away, kind, ⟨hk, hc⟩, ht,
      fun hu z => by utrop [(hw _ hu z).1]⟩
  obtain rfl := he (fun z => ⟨run.separate z, run.exposure_bound z⟩)
  exact hn run.cruise.stable

end NoReturn

/-! ## Cases at launch

Beyond the manuscript SE proof with a binary in the sibling triple,
we handle the possibility that both siblings are singles. (Here the
core/outsiders are a triple!) For this, consider an interval
backward from launch. The two singles will reopen, still with positive
energy. At this new opening, since stability in the backward
direction is impossible, we force a macroscopic core diameter.
We'll get free flight forwards by ruling out a wide start backwards;
this step works uniformly whichever type of siblings.
-/

/-! ## Testing against past data -/

lemma Point.window (p : Point c T a) (hab : a ≤ b) (hb : b ∈ T.I)
    (hd : b - a ≼⟦c.f⟧ c.L) :
    Window c T a b :=
  ⟨p, ⟨p.mem, hb, hab⟩, hd⟩

lemma Point.run (p : Point c T a) (hp : 0 ≤ u) (hu : u ≼⟦c.f⟧ c.L) :
    ∃ b, Window c T a b ∧ b - a ≤ u ∧ (b - a = u ∨ b = T.hi) := by
  have h : a ≤ u + a := le_add_of_nonneg_left hp
  rcases le_total (u + a) T.hi with hr | hr
  · exact ⟨u + a, p.window h ⟨p.mem.1.trans h, hr⟩ (by rwa [add_sub_cancel_right]),
      (add_sub_cancel_right ..).le, .inl (add_sub_cancel_right ..)⟩
  · have hd : T.hi - a ≤ u := (sub_le_iff_le_add).mpr hr
    exact ⟨T.hi, p.window p.mem.2 ⟨T.le, le_rfl⟩ (by utrop [hd, sub_nonneg.mpr p.mem.2, hu]),
      hd, .inr rfl⟩

/-- Data available in reverse traversal. -/
structure Past (c : Context) (T : UArc m d) : Prop where
  backward : Backward T
  radius_down : AntitoneOn T.R T.I
  end_slow : un (T.v T.hi) ≺⟦c.f⟧ 1

namespace Past
variable (r : Past c T)
include r

lemma end_speed (O : Outer ι) : O.f.speed T T.hi ≺⟦c.f⟧ 1 := by
  have hv k : un (O.f.v T k T.hi) ≤ un (T.v T.hi) := T.pos.uc_bound ..
  utrop <Fork.z> [hv true, hv false, r.end_slow]

/-- Neither a wide nor a narrow start is possible in the backward direction. -/
lemma test (p : Point c T a) (hk : Kick c T O a) (away : Away c T O a)
    (kind : Narrow c T O a ∨ Wide c T O a) :
    False := by
  -- Choose a duration covering many radii (include c.L to ensure nonzero).
  let u := c.B * (T.R a + c.L) / O.f.speed T a
  obtain ⟨b, w, -, he⟩ := p.run (show 0 ≤ u by utrop) (by utrop [p.radius, hk.unit])
  have h : Cruise c T O a b :=
    ⟨hk, w.toSeg, fun ht => (w.pre ht).no_return away hk kind⟩
  rcases he with he | rfl
  · utrop [h.expansion, r.radius_down w.left w.right w.le, he, hk.unit]
  · utrop [r.end_speed O, h.speed, hk.unit]

end Past

/-! ## Singleton siblings: going into the past -/

/-- Pair virial. -/
lemma Fork.vir_pair (F : Fork S) (T : UArc m d) (a) (hs : S.card = 2) :
    vir T S a = F.mu T * F.dot T a := by
  rw [F.vir_eq, (zero_one T a (F.single hs false)).2.2,
    (zero_one T a (F.single hs true)).2.2, zero_add, zero_add]

/-- Going back a short time. Orientation doesn't matter. -/
structure Turn (c : Context) (T : UArc m d) (O : Outer ι) (a b : Ul ℝ) : Prop
    extends Window c T a b where
  pair : O.outer.card = 2
  gap : O.f.gap T a ≍₀ c.X
  unit : O.f.speed T a ≍⟦c.f⟧ 1
  away : Away c T O a
  brief : b - a ≼⟦c.g⟧ 1

namespace Turn
variable (h : Turn c T O a b)
include h

lemma pre (ht : t ∈ Icc a b) : Turn c T O a t :=
  ⟨h.toWindow.pre ht, h.pair, h.gap, h.unit, h.away, by utrop [ht, h.brief]⟩

lemma clear : O.f.Clear T b := O.f.clear_pair h.pair h.right

lemma diam_outer : diam T O.outer b ≼⟦c.g⟧ 1 := by
  utrop [h.diam_move O.outer, h.brief, (h.pre h.start).clear.size, h.gap]

lemma away_end : Away c T O b :=
  fun z => by vtrop [h.move z.i, h.move z.j, h.brief, h.away z]

lemma far (z : Edge O.outer) : 1 ≺⟦c.g⟧ pd T z.i z.j b := by
  rw [pd_comm]
  exact h.away_end ⟨_, _, O.root.other (k := false) (Finset.mem_univ _) z.hj, O.not_core z.hi⟩

lemma energy_end :
    0 < en T O.outer b ∧ en T O.outer b ≍₀ O.f.speed T a ^ 2 := by
  have pos : 0 < en T O.outer a ∧ en T O.outer a ≍₀ O.f.speed T a ^ 2 := by
    utrop [en_eq T O.outer a, pot_pair T a h.pair, h.gap, h.unit, O.f.gap_le T a,
      O.f.speed_pair T a h.pair]
  have hc : Cross c.g T O.outer a b :=
    Cross.of_far h.toSeg (fun _ ht z => by utrop [(h.pre ht).far z, h.brief])
  have he := hc.energy h.pair (O.root.edges false) (by utrop [pos, h.unit])
  utrop [he, pos, h.unit]

lemma speed :
    O.f.speed T b ^ 2 ≍₀ O.f.speed T a ^ 2 + (O.f.gap T b)⁻¹ := by
  utrop [en_eq T O.outer b, h.energy_end, h.clear.size, pot_pair T b h.pair,
    O.f.speed_pair T b h.pair]

/-- Positive pair virial derivative forces reopening after the
prescribed duration. -/
lemma opening (hd : b - a = c.X ^ 2) :
    0 < O.f.dot T b ∧ c.X ≺₀ O.f.gap T b ∧ O.f.speed T b ≍₀ O.f.speed T a := by
  obtain ⟨t, ht, hm⟩ := umvt_real (vir T O.outer) h.le
  have r := h.pre ht
  obtain ⟨w, hw, deriv⟩ := vir_deriv r.right (O.root.edges false) r.far r.diam_outer
  specialize hm deriv
  rw [O.f.vir_pair T b h.pair, O.f.vir_pair T a h.pair] at hm
  have : 0 < O.f.dot T b ∧ c.X ^ 2 ≼⟦c.f⟧ O.f.dot T b := by
    utrop [hm, hw, r.energy_end, h.unit, h.gap, hd]
  utrop [this, h.speed, h.unit]

/-- This short reopening test implies:

* the two singles have low relative speed at launch,
  by low velocities at reopening;
* core diameter has to be macroscopic at launch,
  by testing for a narrow start at reopening.

-/
lemma reopen (r : Past c T) (hs : T.R a ≍⟦c.f⟧ c.L)
    (he : b - a = c.X ^ 2 ∨ b = T.hi)
    (low : a < b → ∀ {S}, USep (T.q b) c.X S → un (vel T S b) ≺₀ 1) :
    O.f.speed T a ≺₀ 1 ∧ ¬ diam T O.core a ≺⟦c.f⟧ c.L := by
  have hd := he.resolve_right (by rintro rfl; utrop [h.speed, h.unit, r.end_speed O])
  obtain ⟨hr, hg, hv⟩ := h.opening hd
  constructor
  · have hout (k) : un (O.f.v T k b) ≺₀ 1 := by
      refine low (sub_pos.mp (by utrop [hd])) ⟨O.f.ne k, fun i hi j hj => ?_⟩
      change _ ≤ pd T i j b
      by_cases hj' : j ∈ O.outer
      · utrop [h.clear.between hi (O.f.other hj' hj), hg]
      · utrop [h.far ⟨i, j, O.f.sub k hi, hj'⟩]
    utrop <Fork.z> [hv, hout true, hout false]
  · intro ht
    have hk : Kick c T O b := by
      have : O.core.card ≠ 2 := by have := O.sizes; have := h.pair; omega
      exact ⟨h.centered, h.energy, by utrop [hv, h.unit], by utrop [hg], hr.le,
        O.f.tight_two h.pair T b c.f, fun he => (this he).elim⟩
    refine r.test h.last hk h.away_end (.inl {
      close := by utrop [h.clear.size, h.diam_outer]
      tiny := by utrop [h.diam_move O.core, h.brief, ht]
      scale := ?_
      either := .inl r.backward })
    have hm := h.rev.diam_move Finset.univ
    rw [diam_rev, diam_rev, neg_sub_neg] at hm
    utrop [hm, h.brief, hs, R_size h.centered h.left, R_size h.centered h.right, h.last.radius]

end Turn

/-! ## Targeting -/

lemma Fork.dot_rev (F : Fork S) (T : UArc m d) (a) :
    F.dot T.reverse (-a) = -F.dot T a := by
  unfold dot; rw [F.y_rev, F.z_rev, dot_neg_right]

lemma Fork.aim (F : Fork S) (hd : b - a ≼⟦c.f⟧ c.L)
    (hg : F.gap T a ≍⟦c.f⟧ c.L)
    (hv : F.speed T a ≼⟦c.f⟧ 1)
    (hm : ¬ F.Miss c T a b) :
    F.speed T a ≍⟦c.f⟧ 1 ∧ F.dot T a < 0 ∧
      F.gap T a * F.speed T a ≍₀ F.dot T a := by
  unfold Miss SD.Miss at hm
  push Not at hm
  obtain ⟨t, ht, hn⟩ := hm
  utrop [dot_free (F.y T a) (F.z T a) t, ht.1, ht.2, hn, hd, hg, hv]

/-! ## Applying the results at a seed -/

variable {s : Sites m Bool}

/-- Seed with chosen forks. -/
structure Start (c : Context) (T : UArc m d) (a : Ul ℝ) (s : Sites m Bool)
    (O : Outer ι) (P : Fork O.core) : Prop extends Seed c T a s where
  parts : s.part = O.parts P

namespace Start
variable (h : Start c T a s O P)
include h

lemma y_eq : s.uY (T.q a) = O.f.y T a := by
  rw [Sites.uY, Sites.uedge, Sites.upos, Sites.upos, h.parts]
  rfl

lemma z_eq : s.uY (T.v a) = O.f.z T a := by
  rw [Sites.uY, Sites.uedge, Sites.upos, Sites.upos, h.parts]
  rfl

lemma point : Point c T a := ⟨h.toStage, h.mem, by utrop [h.radius]⟩

lemma sign : 0 ≤ vir T Finset.univ a := by
  have := O.nontrivial
  rw [vir_univ h.centered h.mem]
  utrop [h.radial a h.mem]

lemma past : Past c T.reverse := by
  have := O.nontrivial
  exact {
    backward := by
      intro t ht
      rw [vir_univ h.centered.reverse ht, T.reverse_z, Mass.uRS_urev]
      utrop [h.radial _ (T.mem_reverse.mp ht)]
    radius_down := by
      intro t ht u hu htu
      rw [T.reverse_R, T.reverse_R]
      exact T.monotoneOn_R h.radial (T.mem_reverse.mp hu) (T.mem_reverse.mp ht) (neg_le_neg htu)
    end_slow := by
      rw [T.reverse_hi, v_rev, un_neg]
      exact h.initial
  }

lemma size : O.f.gap T a ≍₀ c.X := by
  rw [Fork.gap, ← h.y_eq]
  exact h.gap

lemma close : O.f.gap T a ≼⟦c.g⟧ 1 := by utrop [h.size]

lemma spread : Spread c T O P a :=
  (h.point.picture s h.parts h.binary).spread h.close h.size.2

lemma away : Away c T O a := (h.spread.remote h.close).1

lemma away_rev : Away c T.reverse O (-a) :=
  fun z => by rw [pd_rev]; exact h.away z

lemma slow_cell (k) : un (P.v T k a) ≺₀ 1 := by
  have hv := h.rest k
  rw [Sites.upos, h.parts] at hv
  exact hv

lemma slow : P.speed T a ≺₀ 1 := by
  utrop <Fork.z> [h.slow_cell true, h.slow_cell false]

lemma at_rest : Rest T O a where
  slow := by
    obtain ⟨k, hk⟩ := P.max_speed T a
    utrop [hk, h.slow_cell k]
  bounded := by rw [Fork.speed, ← h.z_eq]; exact h.bounded

lemma kick : Kick c T O a :=
  h.spread.kick
    (by rw [Fork.speed, ← h.z_eq]; exact h.speed)
    (by rw [Fork.dot, ← h.y_eq, ← h.z_eq]; exact h.outward) (fun _ => h.slow)

/-- Singleton siblings: apply the reopening test. -/
lemma singles (hs : O.outer.card = 2) :
    O.f.speed T a ≺₀ 1 ∧ ¬ diam T O.core a ≺⟦c.f⟧ c.L := by
  obtain ⟨b, w, hd, he⟩ := h.point.rev.run (show 0 ≤ c.X ^ 2 by utrop) (by utrop)
  have r : Turn c T.reverse O (-a) b :=
    ⟨w, hs, by rw [O.f.gap_rev]; exact h.size, by rw [O.f.speed_rev]; exact h.kick.unit,
      h.away_rev, by utrop [hd, w.nn]⟩
  rw [← O.f.speed_rev, ← diam_rev]
  refine r.reopen h.past (by rw [R_rev]; exact h.radius) he ?_
  intro hlt S hs
  rw [T.reverse_q] at hs
  rw [vel, T.reverse_v, m.uc_neg, un_neg]
  exact h.earlier (T.mem_reverse.mp w.right) (neg_lt.mp hlt) hs

/-- Wide case backwards: thus if outsiders begin macroscopically
separated, they have to miss (on straight extrapolation). -/
lemma miss (w : Window c T a b) (hd : ¬ diam T O.core a ≺⟦c.f⟧ c.L) :
    P.Miss c T a b := by
  by_contra hn
  have hg : P.gap T a ≍⟦c.f⟧ c.L := by
    utrop [P.gap_radius h.centered h.mem, h.radius, hd, P.diam_le T a,
      h.spread.core true, h.spread.core false]
  obtain ⟨hv, hneg, hr⟩ := P.aim w.duration hg h.spread.speed_core hn
  have hk : Kick c T.reverse (O.swap P) (-a) := by
    have hv' : P.speed T.reverse (-a) ≍⟦c.f⟧ 1 := by rwa [P.speed_rev]
    have hr' : 0 ≤ P.dot T.reverse (-a) := by rw [P.dot_rev]; utrop [hneg]
    exact h.spread.rev.swap.kick hv' hr' fun hs =>
      show O.f.speed T.reverse (-a) ≺₀ 1 by rw [O.f.speed_rev]; exact (h.singles hs).1
  refine h.past.test h.point.rev hk (h.away_rev.swap P) (.inr ⟨?_, ?_, ?_, h.past.backward⟩)
  · exact P.gap_rev T a ▸ hg
  · change P.gap T.reverse (-a) * P.speed T.reverse (-a) ≼₀ P.dot T.reverse (-a)
    rw [P.gap_rev, P.speed_rev, P.dot_rev]
    utrop [hr]
  · change diam T.reverse O.outer (-a) ≍₀ c.X
    rw [diam_rev]
    utrop [h.kick.clear.size, h.size]

omit h in
lemma calm_pair (hs : O.core.card = 2) : Calm c T O b := fun h => by omega

lemma stable (w : Window c T a b) : Stable c T O a b ∧ Calm c T O b := by
  by_cases hd : diam T O.core a ≺⟦c.f⟧ c.L
  · rcases O.alt with ⟨hs, _⟩ | ⟨_, hs⟩
    · exact ((h.singles hs).2 hd).elim
    exact ⟨w.no_return h.away h.kick (.inl ⟨h.close, hd, h.radius, .inr h.sign⟩), calm_pair hs⟩
  · have p := w.straight h.spread h.close h.kick.unit h.kick.radial (h.miss w hd)
    exact ⟨p.stable h.kick.cool, p.calm h.slow⟩

lemma cruise (w : Window c T a b) : Cruise c T O a b where
  toKick := h.kick
  toSeg := w.toSeg
  stable_on ht := (h.stable (w.pre ht)).1

lemma fast (hv : 1 ≼₀ O.f.speed T a) (j : Seg T a b) (hs : USep (T.q b) (c.X / c.B) S) :
    un (vel T S b) ≼₀ 1 := by
  rcases O.alt with ⟨hk, _⟩ | ⟨_, hk⟩
  · utrop [hv, (h.singles hk).1]
  have r := Cruise.extend h.at_rest hv hk h.radius j (fun _ ht hd =>
    h.cruise (h.point.window ht.1 (j.sub ht) hd))
  exact (r.ceiling h.at_rest (calm_pair hk) hs).1

lemma protects : Protection c T a s where
  expansion ht hat hd := by
    rw [h.z_eq]
    exact (h.cruise (h.point.window hat ht hd)).expansion
  slow hv {t} ht hat hd {S} hs := by
    rw [h.z_eq] at hv
    have w := h.point.window hat ht hd
    exact ((h.cruise w).ceiling h.at_rest (h.stable w).2 hs).2 hv
  fast hv {t} ht hat {S} hs := by
    rw [h.z_eq] at hv
    exact h.fast hv ⟨h.mem, ht, hat⟩ hs

end Start
end

/-- Persistence implication SE. -/
public theorem Seed.protection [World] {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}
    {c : Context} {T : UArc m d} {a : Ul ℝ} {s : Sites m Bool}
    (h : Seed c T a s) : Protection c T a s := by
  obtain ⟨O, P, he⟩ := exists_layout s
  exact Start.protects ⟨h, he⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.SE
