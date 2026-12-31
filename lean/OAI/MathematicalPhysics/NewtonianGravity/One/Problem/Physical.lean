module

public import OAI.MathematicalPhysics.NewtonianGravity.OutgoingSpec
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.MissSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Basic
import OAI.MathematicalPhysics.NewtonianGravity.One.Outer
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Flight
import OAI.MathematicalPhysics.NewtonianGravity.Pass
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Sweep
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge
import OAI.MathematicalPhysics.NewtonianGravity.Volume
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics

/-!
# Physical steps

Paper I §§Q, ZD, M. Proof of `physical`. We derive
through legs and misses at links, track the physical steps, and prove
the central sweep estimate.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Set Filter
open Ultrafilter renaming eventually_imp → ul_imp
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord
set_option maxSynthPendingDepth 3

/-!
## Flights and turns on a link

Take a tile in departure track and also its image tile on arrival.
We extract:

* a pair of half flights through, meeting in the middle;
* the turned departure half (kick on the departure tile);
* the turned arrival half (kick on the arrival tile).

For the turns, we need the width accuracy of the bookings. So we
obtain cards on both ends, and use `Half.Card.turn`.
-/

section

variable {P : Problem} {α : Type} {l : Filter α} {q : α → P.Query} {s : Side}

namespace Bridge

variable {b : α → P.Bridge} {n : α → ℕ} {c : α → Seat P.D.p P.D.d}
    {η : α → Key P.D.d}

lemma Batch.rebase (h : Batch l b) {E : Type} [SeminormedAddCommGroup E] {f : α → E}
    (hf : ModLe l (fun i => (b i).d.a) f (fun i => (b i).d.w)) :
    ModLe l (fun i => ((b i).q s).a) f (fun i => ((b i).q s).w) := by
  cases s
  · exact hf
  · have e : Era l _ _ := ⟨h.query, rfl⟩
    simp only [q]
    growth [hf, e.next_a, e.a, e.next_w]

lemma Booked.to_card (h : Booked l b n c η) (join : P.GoodJoin) {y : α → Tile P.D}
    (hy : ∀ᶠ i in l, (b i).port s (n i) (c i, η i) = y i)
    (secure : ∀ᶠ i in l, Linkage.Secure ((b i).q s) (y i))
    (panel : ∀ᶠ i in l, (b i).p s = ((b i).q s).localPanel (y i)) :
    Half.Card l (fun i => (b i).half s) y (fun _ => 0)
      (fun i => (b i).args s (n i) (c i, η i)) n := by
  have hg : ∀ᶠ i in l, (y i).1 = c i := hy.mono fun i e => congrArg Prod.fst e.symm
  refine ⟨⟨h.tendsto s, panel, ?_, ?_⟩, ?_, Tiny.zero, ?_, ?_⟩
  · filter_upwards [hg, h.scene.mem] with i e g
    rwa [e]
  · exact secure.mono fun _ hi => hi.eligible.2.2.2.2
  · filter_upwards [hy] with i e
    rw [← e]; rfl
  · have en := ((h.levels s).fst.trans h.w2).sub_zero
    have err := en.prod ((h.base_le s).prod (join.flights s h).ticket_err)
    apply h.rebase
    refine err.congr_left (hg.mono fun i e => ?_)
    beta_reduce
    rw [e, Half.bent_zero]
    rfl
  · apply h.rebase
    refine (h.roster.count_le s).congr_left (hg.mono fun i e => ?_)
    beta_reduce
    rw [e]

end Bridge

/-- Inputs to the physical steps. -/
structure Realization (P : Problem) : Prop where
  outgoing : OutgoingCriterion
  screen : P.ScreenOK
  layout : P.Layouts
  terminal : P.Terminals
  engine : P.GoodDigital
  half : P.GoodHalf
  join : P.GoodJoin
  link : P.Linked

def Query.plus (q : P.Query) (x : Tile P.D) : Tile P.D :=
  (x.1, x.2 + q.missDelta .future x.1.gr.zeta)

lemma Query.plus_unshift (q : P.Query) (x : Tile P.D) :
    q.plus (q.unshift x) = x :=
  Prod.ext rfl (sub_add_cancel ..)

/-- The through hop. -/
structure Hop (l : Filter α) (q : α → P.Query) (x y : α → Tile P.D)
    (σ τ : α → ℝ) (z : α → P.D.State) : Prop where
  leave : Piece l q .future x (fun _ => 0) σ z
  land : Piece l (fun i => (q i).next) .past y (fun _ => 0) τ z
  drift : ∀ᶠ i in l, |(y i).delay - (x i).delay| ≤ (q i).priceError

def Turned (l : Filter α) (q : α → P.Query) (s : Side) (x : α → Tile P.D) : Prop :=
  ∃ τ z, Piece l q s x (fun i => (q i).deflection) τ z

lemma Turned.landed {x : α → Tile P.D} (h : Turned l q s x) : Landed l q s x :=
  let ⟨_, _, p⟩ := h; p.toLanded

/-- Through or turned flights available at a link. -/
structure Options (l : Filter α) (q : α → P.Query) (x y : α → Tile P.D) : Prop where
  hop : ∃ σ τ z, Hop l q x y σ τ z
  future : Turned l q .future (fun i => (q i).plus (x i))
  past : Turned l (fun i => (q i).next) .past (fun i => (q i).next.shiftPast (y i))
  eligible : ∀ᶠ i in l, y i ∈ (q i).next.eligible

namespace Options
variable {x y : α → Tile P.D}

lemma left (o : Options l q x y) : Landed l q .future x :=
  let ⟨_, _, _, h⟩ := o.hop; h.leave.toLanded

lemma past_eligible (o : Options l q x y) :
    ∀ᶠ i in l, (q i).next.shiftPast (y i) ∈ (q i).next.eligible := by
  filter_upwards [o.eligible, o.past.landed.small] with i h hz
  exact ⟨h.1, h.2.1, h.2.2.1, hz, h.2.2.2.2⟩
end Options

lemma Half.Card.turned {h : α → P.Half s} {x : α → Args P.D} {y} {n}
    (c : Half.Card l h y (fun _ => 0) x n) (R : P.Realization) :
    Turned l (fun i => (h i).q) s
      (fun i => ((y i).1, (y i).2 + (h i).q.missDelta s (y i).1.gr.zeta)) :=
  let ⟨_, j⟩ := c.turn R.screen R.half (Eventually.of_forall fun _ => rfl)
  ⟨_, _, j.piece R.terminal R.half (Eventually.of_forall fun _ => rfl)⟩

namespace Realization
variable {x : α → Tile P.D}

lemma options (R : P.Realization) (hq : Tendsto q l P.queries)
    (hx : ∀ᶠ i in l, x i ∈ P.link.track (q i)) :
    Options l q x (fun i => P.link.arrive (q i) (x i)) := by
  let y := fun i => P.link.arrive (q i) (x i)
  let b := fun i => Linkage.bridge (q i) (x i)
  let n := fun i => P.link.count (q i) (x i)
  let u := fun i => P.link.booking (q i) (x i)
  let v := fun i => (b i).flip .future (n i) (u i)
  have h : Bridge.Booked l b n (fun i => (u i).1) (fun i => (u i).2) := R.link.booked hq hx
  have p : ∀ᶠ i in l, P.link.Passage (q i) (x i) := by
    filter_upwards [hq.eventually R.link.local_properties, hx] with i h hx using h.passage hx
  have hv : Bridge.Booked l b n (fun i => (v i).1) (fun i => (v i).2) := by
    apply h.flip (R.join.flights .future h)
    · exact p.mono fun _ hi => hi.src.patch.le.trans (by norm_num [Gr.width])
    · growth [R.layout.ω_unit.comp_tendsto h.query, P.above_a.comp_tendsto h.query]

  have lft := h.to_card R.join (y := x) (s := .future)
    (p.mono fun _ hi => hi.departure) (p.mono fun _ hi => hi.src)
    (Eventually.of_forall fun _ => rfl)
  have rgt := hv.to_card R.join (y := y) (s := .past)
    (p.mono fun _ hi => hi.arrival) (p.mono fun _ hi => hi.dst)
    (p.mono fun _ hi => hi.panel)
  refine ⟨?_, lft.turned R, rgt.turned R, p.mono fun _ hi => hi.dst.eligible⟩
  exact ⟨_, _, _,
    lft.piece R.terminal R.half (Eventually.of_forall fun _ => rfl),
    rgt.piece R.terminal R.half ((R.join.flights .future h).exact.mono fun _ hi => hi.endpoint),
    p.mono fun _ hi => hi.drift⟩

lemma turned (R : P.Realization) (hq : Tendsto q l P.queries)
    (hx : ∀ᶠ i in l, (q i).unshift (x i) ∈ P.link.track (q i)) :
    Turned l q .future x := by
  simpa only [Query.plus_unshift] using (R.options hq hx).future

end Realization
end

/-!
## Following steps

Each processor passage takes negligible time, and hardly budges
the bodies on the scales of the through leg. Purely physical
conclusions about flight, processor and miss are deduced by:
* composing regularized passages;
* showing recession and line geometry everywhere along through steps,
  and estimating duration;
* using collision exclusion at either end to justify ordinary dynamics;
* applying the scatter result.
-/

section

open Miss

section Pass
variable {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}
  {x y z : Phase ι d} {v a b t : ℝ}

lemma pass_center (hm : m.Pos) (h : m.Pass t x y) (hc : m.com x = 0) : m.com y = 0 := by
  rw [h.com hm, hc]
  simp

lemma stint_fwd (hm : m.Pos) (h : Stint m v a false x y) :
    Stint m v a true y x := by
  obtain ⟨t, ht, hlen, hp, h⟩ := h
  replace ht : t ≤ 0 := ht
  refine ⟨-t, neg_nonneg.mpr ht, (abs_neg t).trans_le hlen, hp.symm hm,
    fun s z hs hz hc => ?_⟩
  rw [uIcc_of_le (neg_nonneg.mpr ht)] at hs
  rw [max_comm]
  exact h (t+s) z (by
    rw [uIcc_of_ge ht]
    exact ⟨le_add_of_nonneg_right hs.1, (add_le_add_right hs.2 t).trans_eq (add_neg_cancel t)⟩)
    (hp.trans hz hm) (pass_center hm (hp.symm hm) hc)

lemma stint_trans (hm : m.Pos) (h : Stint m v a true x y) (k : Stint m v b true y z) :
    Stint m v (a+b) true x z := by
  obtain ⟨t, ht, ha, hp, h⟩ := h
  obtain ⟨r, hr, hb, kp, k⟩ := k
  replace ht : 0 ≤ t := ht
  replace hr : 0 ≤ r := hr
  refine ⟨t+r, add_nonneg ht hr, ?_, hp.trans kp hm, fun s p hs ps hc => ?_⟩
  · rw [add_div]; exact (abs_add_le ..).trans (add_le_add ha hb)
  rw [uIcc_of_le ht] at h
  rw [uIcc_of_le hr] at k
  rw [uIcc_of_le (add_nonneg ht hr)] at hs
  have hy := pass_center hm hp hc
  rw [add_div]
  rcases le_total s t with l|l
  · obtain ⟨hx, h₁⟩ := max_le_iff.mp (h _ _ ⟨hs.1, l⟩ ps hc)
    have h₂ := (max_le_iff.mp (k 0 y ⟨le_rfl, hr⟩ (.refl hm (kp.left_mem hm)) hy)).2
    exact max_le (le_add_of_le_of_nonneg hx ((norm_nonneg _).trans h₂))
      ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h₁ h₂))
  · rw [add_comm]
    have sp : m.Pass (s-t) y p := by
      rw [sub_eq_neg_add]
      exact (hp.symm hm).trans ps hm
    obtain ⟨h₁, hz⟩ := max_le_iff.mp (k _ _
      ⟨sub_nonneg.mpr l, sub_le_iff_le_add'.mpr hs.2⟩ sp hy)
    have h₂ := (max_le_iff.mp (h t y ⟨ht, le_rfl⟩ hp hc)).1
    exact max_le ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h₁ h₂))
      (le_add_of_le_of_nonneg hz ((norm_nonneg _).trans h₂))

lemma pass_exists (hm : m.Pos) (ht : 0 ≤ t) (p : m.Pass t x y)
    (h : NoCollision m x ∨ NoCollision m y) : t ∈ (m.vf d).times x := by
  rcases h with h|h
  · exact p.mem_times_future hm ht (h _)
  · have k := (p.symm hm).mem_times_past hm (neg_nonpos.mpr ht) (h _)
    rw [← (p.symm hm).flow_eq hm k]
    simpa only [neg_neg] using (VF.neg_pair _ k).1

end Pass

variable {P : Problem} {α : Type} {u : Ultrafilter α} {o : α → P.Outer}
  {q : α → P.Query} {s : Side}

/-- Passage (possibly passing through regularized collisions)
in the indicated direction. -/
structure Route (P : Problem) (u : Ultrafilter α) (s : Side)
    (t : α → ℝ) (x y : α → P.D.State) : Prop where
  time : ∀ᶠ i in u, 0 ≤ t i
  pass : ∀ᶠ i in u, P.m.Pass (s.time (t i)) (x i) (y i)

namespace Route
variable {x y z : α → P.D.State} {t r : α → ℝ}

lemma flip (h : Route P u s t x y) : Route P u s.flip t y x :=
  ⟨h.time, h.pass.mono fun _ hi => by rw [Side.time_flip]; exact hi.symm P.m_pos⟩

lemma trans (h : Route P u s t x y) (k : Route P u s r y z) :
    Route P u s (fun i => t i + r i) x z := by
  refine ⟨h.time.mp (k.time.mono fun _ hi ht => add_nonneg ht hi), ?_⟩
  filter_upwards [h.pass, k.pass] with i p q
  rw [Side.time_add]
  exact p.trans q P.m_pos

end Route

variable {a : α → V P.D.d}

/-- Also have a vista everywhere ordinary. -/
structure Scenic (u : Ultrafilter α) (o : α → P.Outer) (q : α → P.Query)
    (a : α → V P.D.d) (s : Side) (t : α → ℝ) (x y : α → P.D.State) : Prop extends
    Route P u s t x y where
  vista {b : α → ℝ} {z : α → P.D.State} :
    (∀ᶠ i in u, b i ∈ Icc 0 (t i)) →
    (∀ᶠ i in u, P.m.Pass (s.time (b i)) (x i) (z i)) →
    Vista u o q a z

namespace Scenic
variable {x y z : α → P.D.State} {t r : α → ℝ}
  (h : Scenic u o q a s t x y)
include h

lemma last : Vista u o q a y :=
  h.vista (h.time.mono fun _ hi => ⟨hi, le_rfl⟩) h.pass

lemma flip : Scenic u o q a s.flip t y x := by
  refine ⟨h.toRoute.flip, ?_⟩
  intro b z hb hz
  apply h.vista (b := fun i => t i - b i)
  · exact hb.mono fun _ hi => ⟨sub_nonneg.mpr hi.2, sub_le_self _ hi.1⟩
  · filter_upwards [h.pass, hz] with i p r
    rw [Side.time_sub, sub_eq_add_neg, ← Side.time_flip]
    exact p.trans r P.m_pos

lemma trans (k : Scenic u o q a s r y z) : Scenic u o q a s (fun i => t i + r i) x z := by
  refine ⟨h.toRoute.trans k.toRoute, ?_⟩
  intro b w hb hw
  by_cases he : ∀ᶠ i in u, b i ≤ t i
  · exact h.vista ((hb.and he).mono fun _ ⟨h, e⟩ => ⟨h.1, e⟩) hw
  apply k.vista (b := fun i => b i - t i)
  · filter_upwards [Ultrafilter.eventually_not.mpr he, hb] with i nt h
    exact ⟨sub_nonneg.mpr (le_of_not_ge nt), sub_le_iff_le_add'.mpr h.2⟩
  · filter_upwards [h.pass, hw] with i p r
    rw [Side.time_sub, sub_eq_neg_add]
    exact (p.symm P.m_pos).trans r P.m_pos
end Scenic

variable {x y w : α → Tile P.D} {σ τ : α → ℝ} {z : α → P.D.State}

namespace Piece
variable {r : α → ℝ}

lemma route (p : Piece u q s x r τ z) :
    Route P u s (fun i => (q i).extent s (τ i)) (fun i => (q i).cut s (x i)) z := by
  constructor
  · filter_upwards [p.portion, p.mark] with i h m
    have lo := inv_pos.mpr (zero_lt_one.trans_le m.one_le_cap)
    exact mul_nonneg (lo.trans_le h.duration.1).le (q i).tick_pos.le
  · filter_upwards [p.portion] with i h
    rw [← h.flow_end]
    exact P.m_pos.pass_flow h.mem_end

lemma scenic {q' : α → P.Query} (p : Piece u q' s x r τ z) (e : Era u o q)
    (step : q' = q ∨ q' = (fun i => (q i).next)) (ht : P.Terminals)
    (clear : ClearRays u o q z a) :
    Scenic u o q a s (fun i => (q' i).extent s (τ i)) (fun i => (q' i).cut s (x i)) z := by
  refine ⟨p.route, ?_⟩
  intro b v hb hv
  apply p.vista e step ht clear hb
  filter_upwards [hv, hb, p.portion] with i pass hi g
  exact (pass.flow_eq P.m_pos (g.on_path hi)).symm

end Piece

def crossing (q : P.Query) (σ τ : ℝ) :=
  q.extent .future σ + q.next.extent .past τ

namespace Hop
variable (h : Hop u q x y σ τ z)
include h

lemma route : Route P u .future (fun i => crossing (q i) (σ i) (τ i))
    (fun i => (q i).point (x i)) (fun i => (q i).next.cut .past (y i)) :=
  h.leave.route.trans h.land.route.flip

lemma scenic (R : P.Realization) (e : Era u o q) :
    ∃ a, (∀ᶠ i in u, ‖a i‖ = 1) ∧
      Scenic u o q a .future (fun i => crossing (q i) (σ i) (τ i))
      (fun i => (q i).point (x i)) (fun i => (q i).next.cut .past (y i)) := by
  obtain ⟨a, clear⟩ := h.leave.through e R.layout
  exact ⟨a, clear.unit, (h.leave.scenic e (.inl rfl) R.terminal clear).trans
    (h.land.scenic e (.inr rfl) R.terminal clear).flip⟩

lemma size (R : P.Realization) (e : Era u o q) :
    Size u o (fun i => crossing (q i) (σ i) (τ i)) (fun i => (q i).tick) := by
  unfold crossing
  growth [h.leave.extent_size e R.terminal, h.land.extent_size e.next R.terminal, e.next_tick]

omit h in
lemma crossing_eq (q : P.Query) (X Y σ τ : ℝ) :
    crossing q σ τ / q.tick - X * q.time =
      (σ - X * q.time / 2) -
      q.gain.time * (τ - -(Y * q.next.ownTime .past / 2)) +
      (Y - X) * q.time / 2 := by
  have hp : 0 < q.gain.time := div_pos q.gainPos₁ q.gainPos₂
  simp only [crossing, Query.extent, Side.time_future, Side.time_past, q.tick_next_eq,
    Query.ownTime, q.next_prev]
  vector [hp, q.tick_pos]

lemma timing (R : P.Realization) (e : Era u o q) :
    OuterLt u o
      (fun i => crossing (q i) (σ i) (τ i) / (q i).tick - (x i).delay * (q i).time)
      (fun i => Volume.err (q i).h) := by
  simp only [fun i => crossing_eq (q i) (x i).delay (y i).delay (σ i) (τ i)]
  have t₁ : Tiny u (fun i => (q i).a)
      (fun i => σ i - (x i).delay * (q i).time / 2) := h.leave.time
  have t₂ : Tiny u (fun i => (q i).next.a)
      (fun i => τ i - -((y i).delay * (q i).next.ownTime .past / 2)) := h.land.time
  have ht : Size u o (fun i => (q i).time) (fun _ => 1) :=
    e.ownTime R.layout .future
  have hg : Size u o (fun i => (q i).gain.time) (fun _ => 1) := by
    unfold Gain.time
    growth [e.gain]
  have drift := h.drift
  unfold Query.priceError at drift
  unfold Volume.err
  growth [t₁, t₂, e.next_a, ht, hg, drift, e.sep, e.h, e.a]

end Hop

/-! ### Through a processor -/

def totalWork (q : P.Query) (x y : Tile P.D) :=
  q.work .past x + q.labor + q.work .future y

lemma stint_through (q : P.Query) (x y : Tile P.D)
    (hx : q.Marked .past x) (hy : q.Marked .future y)
    (h : Stint P.m q.V q.labor true (q.state false x) (q.state true y)) :
    Stint P.m q.V (totalWork q x y) true (q.cut .past x) (q.point y) :=
  stint_trans P.m_pos (stint_trans P.m_pos (stint_fwd P.m_pos hx.stint) h) hy.stint

/-- From arrival cut to departure cut (crossing just one processor).
Takes little time and preserves the positional vista. -/
structure Detour (u : Ultrafilter α) (o : α → P.Outer) (q : α → P.Query)
    (x y : α → Tile P.D) (t : α → ℝ) : Prop where
  route : Route P u .future t
    (fun i => (q i).next.cut .past (x i)) (fun i => (q i).next.point (y i))
  timing : OuterLt u o (fun i => t i / (q i).tick) (fun i => Volume.err (q i).h)
  scenic {a : α → V P.D.d} : Vista u o q a (fun i => (q i).next.cut .past (x i)) →
    Scenic u o q a .future t
      (fun i => (q i).next.cut .past (x i)) (fun i => (q i).next.point (y i))

lemma Realization.detour (R : P.Realization) (e : Era u o q)
    (hx : Landed u (fun i => (q i).next) .past x)
    (hy : Landed u (fun i => (q i).next) .future y)
    (success : ∀ᶠ i in u, x i ∈ (q i).next.success)
    (exec : ∀ᶠ i in u, (q i).next.exec (x i) = y i) :
    ∃ t, Detour u o q x y t := by
  let w := fun i => totalWork (q i).next (x i) (y i)
  have hw : Moderate u (fun i => (q i).a) w := by
    unfold w totalWork Query.labor
    growth [hx.work R.terminal, hy.work R.terminal, e.a, e.next_a]
  have hs : ∀ᶠ i in u, Stint P.m (q i).next.V (w i) true
      ((q i).next.cut .past (x i)) ((q i).next.point (y i)) := by
    filter_upwards [hx.mark, hy.mark, success, exec, e.next.query.eventually R.engine.step]
      with i hx hy h he k
    apply stint_through _ _ _ hx hy
    rw [← he]
    exact (k.executed _ h).stint
  obtain ⟨t, ht⟩ := ul_ex.mp hs
  have r : Route P u .future t
      (fun i => (q i).next.cut .past (x i)) (fun i => (q i).next.point (y i)) :=
    ⟨ht.mono fun _ hi => hi.1, ht.mono fun _ hi => hi.2.2.1⟩
  refine ⟨t, r, ?_, ?_⟩
  · growth [ht.mono fun _ hi => hi.2.1, hw, e.a, e.next_V, e.lengths, e.speed,
      e.err, e.relief]
  · intro a hv
    refine ⟨r, ?_⟩
    intro b z hb pass
    apply hv.near e
    · filter_upwards [pass, hv.center] with i p c using pass_center P.m_pos p c
    · have g : ∀ᶠ i in u, ‖(z i).1 - ((q i).next.cut .past (x i)).1‖ ≤
            w i / (q i).next.V ^ 2 := by
        filter_upwards [ht, hb, pass, hv.center] with i h k p c
        exact (max_le_iff.mp (h.2.2.2 _ _ (Icc_subset_uIcc k) p c)).1
      growth [g, hw, e.a, e.next_V, e.speed, e.relief]

variable {t : α → ℝ}

lemma Era.err_tiny (e : Era u o q) :
    OuterTiny u o (fun i => Volume.err (q i).h) := by
  unfold Volume.err
  growth [e.h]

lemma Detour.short (d : Detour u o q x y t) (e : Era u o q) :
    OuterLt u o t (fun i => (q i).tick) := by
  growth [d.timing, e.err_tiny, e.next_tick]

lemma Detour.total_size (d : Detour u o q y w t)
    (h : Hop u q x y σ τ z) (R : P.Realization) (e : Era u o q) :
    Size u o (fun i => crossing (q i) (σ i) (τ i) + t i) (fun i => (q i).tick) := by
  growth [d.short e, h.size R e]

lemma Detour.total_time (d : Detour u o q y w t)
    (h : Hop u q x y σ τ z) (R : P.Realization) (e : Era u o q) :
    ∀ᶠ i in u, |(crossing (q i) (σ i) (τ i) + t i) / (q i).tick -
      (x i).delay * (q i).time| ≤ Volume.err (q i).h := by
  simp only [add_div, add_sub_right_comm]
  growth [d.timing, h.timing R e, e.err]

/-! ### Physical conclusions -/

variable {ε : ℝ} {C : α → ℝ}

def aligned (ε : ℝ) (q : P.Query) (a : V P.D.d) (X : P.D.State) (t : ℝ) :=
  ∀ r ∈ Icc 0 t, Volume.OnLine P.m ε (P.t.bin 0) (P.t.bin 1) (Volume.err q.h)
    a ((P.m.vf P.D.d).flow r X)

lemma Scenic.segment {X Y : α → P.D.State} (h : Scenic u o q a .future t X Y)
    (e : Era u o q) (hε : 0 < ε) (hc : Above u o C)
    (safe : ∀ᶠ i in u, NoCollision P.m (X i) ∨ NoCollision P.m (Y i)) :
    ∀ᶠ i in u, Segment P.m (C i) (q i).span (t i) (X i) (Y i) ∧
      aligned ε (q i) (a i) (X i) (t i) := by
  have ok : ∀ᶠ i in u, t i ∈ (P.m.vf P.D.d).times (X i) := by
    filter_upwards [h.time, h.pass, safe] with i ht p s using pass_exists P.m_pos ht p s
  have all : ∀ᶠ i in u, ∀ r ∈ Icc 0 (t i),
      (q i).onCourse ε (C i) (a i) ((P.m.vf P.D.d).flow r (X i)) := by
    refine ul_all.mpr fun _ => ul_imp.mpr fun hr => (h.vista hr ?_).course e hε hc
    filter_upwards [hr, ok] with i hr ok
    exact P.m_pos.pass_flow (VF.uIcc_subset_times _ ok (Icc_subset_uIcc hr))
  filter_upwards [h.time, h.pass, ok, all] with i ht p k g
  exact ⟨⟨ht, k, p.flow_eq P.m_pos k, fun _ hr => (g _ hr).1⟩, fun _ hr => (g _ hr).2⟩

lemma Turned.signal (p : Turned u q s y)
    (R : P.Realization) (e : Era u o q) {T v : α → ℝ} {X : α → P.D.State}
    (r : Route P u s t X (fun i => (q i).cut s (y i)))
    (hv : Size u o v (fun i => (q i).V))
    (hT : Size u o T (fun i => (q i).tick))
    (ht : OuterLe u o t T) (hc : Above u o C)
    (safe : ∀ᶠ i in u, NoCollision P.m (X i)) :
    ∀ᶠ i in u, Miss.Signal P.m s (C i) (T i) (v i) (X i) := by
  obtain ⟨τ, z, p⟩ := p
  have h := r.trans p.route
  apply p.signal R.outgoing e R.layout R.terminal hc hv hT
    (b := fun i => t i + (q i).extent s (τ i))
  · growth [ht, hT, p.extent_size e R.terminal]
  · filter_upwards [h.time, h.pass, safe] with i ht p g
    have k := p.mem_times P.m_pos ht (g _)
    exact ⟨ht, k, p.flow_eq P.m_pos k⟩

namespace Options
variable (k : Options u q x y) (R : P.Realization) (e : Era u o q) (hc : Above u o C)
include k R e hc

lemma segment (hε : 0 < ε)
    (success : ∀ᶠ i in u, y i ∈ (q i).next.success)
    (exec : ∀ᶠ i in u, (q i).next.exec (y i) = w i)
    (hw : ∀ᶠ i in u, w i ∈ P.link.track (q i).next)
    (safe : ∀ᶠ i in u,
      NoCollision P.m ((q i).point (x i)) ∨ NoCollision P.m ((q i).next.point (w i))) :
    ∀ᶠ i in u, ∃ t ∈ Icc ((q i).tick / C i) (C i * (q i).tick),
      Segment P.m (C i) (q i).span t ((q i).point (x i)) ((q i).next.point (w i)) ∧
      |t / (q i).tick - (x i).delay * (q i).time| ≤ Volume.err (q i).h ∧
      ∃ a, ‖a‖ = 1 ∧ aligned ε (q i) a ((q i).point (x i)) t := by
  obtain ⟨σ, τ, z, h⟩ := k.hop
  obtain ⟨a, unit, path⟩ := h.scenic R e
  obtain ⟨t, d⟩ := R.detour e h.land.toLanded (R.options e.next.query hw).left success exec
  have seg := (path.trans (d.scenic path.last)).segment e hε hc safe
  have dur : ∀ᶠ i in u, crossing (q i) (σ i) (τ i) + t i ∈
      Icc ((q i).tick / C i) (C i * (q i).tick) := by
    simp only [mem_Icc]
    growth [d.total_size h R e, hc]
  filter_upwards [dur, seg, d.total_time h R e, unit] with i hd s ht un
  exact ⟨_, hd, s.1, ht, _, un, s.2⟩

lemma signal
    (success : ∀ᶠ i in u, y i ∈ (q i).next.success)
    (exec : ∀ᶠ i in u, (q i).next.exec (y i) = w i)
    (hw : ∀ᶠ i in u, (q i).next.unshift (w i) ∈ P.link.track (q i).next)
    (safe : ∀ᶠ i in u, NoCollision P.m ((q i).point (x i))) :
    ∀ᶠ i in u, Miss.Signal P.m .future (C i) (q i).tick (q i).V ((q i).point (x i)) := by
  obtain ⟨_, _, _, h⟩ := k.hop
  have turn := R.turned e.next.query hw
  obtain ⟨_, d⟩ := R.detour e h.land.toLanded turn.landed success exec
  refine turn.signal R e.next (h.route.trans d.route) ?_ ?_ ?_ hc safe
  · growth [e.next_V]
  · growth [e.next_tick]
  · growth [d.total_size h R e]

lemma signalPast
    (success : ∀ᶠ i in u, (q i).next.shiftPast (y i) ∈ (q i).next.success)
    (exec : ∀ᶠ i in u, (q i).next.exec ((q i).next.shiftPast (y i)) = w i)
    (hw : ∀ᶠ i in u, w i ∈ P.link.track (q i).next)
    (safe : ∀ᶠ i in u, NoCollision P.m ((q i).next.point (w i))) :
    ∀ᶠ i in u, Miss.Signal P.m .past (C i) (q i).next.tick (q i).next.V
      ((q i).next.point (w i)) := by
  obtain ⟨_, d⟩ := R.detour e k.past.landed (R.options e.next.query hw).left success exec
  refine k.past.signal R e.next d.route.flip ?_ ?_ ?_ hc safe
  · growth [e.next_V]
  · growth [e.next_tick]
  · growth [e.next_tick, d.short e]

end Options

def Query.Sweeps (q : P.Query) (C : ℝ) :=
  CentralSweep P.m q.x.c C (q.song.T 0) (q.song.D 0) q.flux (P.link.track q) q.point
    (P.m.vol (.joint q.x.E q.x.J))

lemma Realization.at_query (R : P.Realization) (e : Era u o q)
    (hε : 0 < ε) (hc : Above u o C)
    (sweep : ∀ᶠ i in u, (q i).i = 0 → (q i).Sweeps (C i)) :
    ∀ᶠ i in u, PhysicalAt ε (C i) (q i) := by
  have mk := sweep.mp (Eventually.of_forall fun i => PhysicalAt.mk (ε := ε))
  simp only [ul_imp] at mk
  refine mk ?_ ?_ ?_ ?_ ?_ ?_
  · refine ul_all.mpr fun x => ul_imp.mpr fun hx => ?_
    obtain ⟨_, _, _, hop⟩ := (R.options e.query hx).hop
    exact hop.leave.visit e R.terminal
  · refine ul_all.mpr fun x => ul_imp.mpr fun hx => ul_imp.mpr fun s =>
      ul_imp.mpr fun hw => ul_imp.mpr fun safe => ?_
    exact (R.options e.query hx).segment R e hc hε s (Eventually.of_forall fun _ => rfl) hw safe
  · refine ul_all.mpr fun x => ul_imp.mpr fun hx => ul_imp.mpr fun s =>
      ul_imp.mpr fun hw => ul_imp.mpr fun safe => ?_
    exact (R.options e.query hx).signal R e hc s (Eventually.of_forall fun _ => rfl) hw safe
  · exact Eventually.of_forall fun i => (q i).next.carries_shiftPast
  · exact ul_all.mpr fun x => ul_imp.mpr fun hx => (R.options e.query hx).past_eligible
  · refine ul_all.mpr fun x => ul_imp.mpr fun hx => ul_imp.mpr fun s =>
      ul_imp.mpr fun hw => ul_imp.mpr fun safe => ?_
    exact (R.options e.query hx).signalPast R e hc s (Eventually.of_forall fun _ => rfl) hw safe

end

/-!
## The central sweep and physical steps

Finishing the physical specifications: sweep the outgoing cut at
index zero. Within this query the whole track uses a single panel,
giving a single chart. By the section density and
`Miss.centralSweep`, we need only check:

* The swept points are in a compact launch region.
* All positive recuts within the sweep duration are at times of
  comparable size.

These follow from the safety conditions on the first half flight.
-/

section

open Miss MeasureTheory Module

variable {P : Problem}

lemma rank_Biv (d : ℕ) : finrank ℝ (Biv d) = bivDim d := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

lemma rank_sweep (D : Three.Dim) (hp : 2 ≤ D.p) :
    finrank ℝ (Trunk D.d × ℝ × Tile D) = finrank ℝ (Phase D.Body D.d) := by
  have z : finrank ℝ D.Z = D.d + D.d := by
    rw [finrank_pi, Fintype.card_sum, Fintype.card_fin]
  have v (n : ℕ) : finrank ℝ (V n) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have cfg : finrank ℝ (Config D.Body D.d) = D.N * D.d := by
    rw [finrank_pi_fintype]
    simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold Trunk Tile Seat Gr Spinor Phase
  simp only [finrank_prod, finrank_self, v, cfg, z]
  rw [D.size, add_mul, mul_comm D.p]
  have h := Gauge.shape_balance hp D.hd
  have d := D.two_le
  rw [mul_assoc] at h
  omega

namespace Query

lemma Marked.energy {q : P.Query} {x} (m : q.Marked .future x) :
    P.m.H (q.point x) = q.e * q.V ^ 2 :=
  m.state_ok.near.self_of_nhds.2.2.1

variable (q : P.Query)

/-- Lower bound on cut-to-cut time used to count multiplicity only. -/
def spacing (C : ℝ) := (q.V ^ 3)⁻¹ / √C

def ReadyLaunch (C : ℝ) :=
  ∀ x ∈ P.link.track q, ∀ t ∈ Icc 0 (q.tick / C),
    t ∈ (P.m.vf P.D.d).times (q.point x) ∧
    let z := (P.m.vf P.D.d).flow t (q.point x)
    z ∈ launch P.m P.D.d q.x.c ∧ q.span / C ≤ diameter z.1

def Spaced (C : ℝ) :=
  ∀ x ∈ P.link.track q, ∀ y ∈ P.link.track q,
    ∀ t ∈ Ioc 0 (q.tick / C),
    (P.m.vf P.D.d).flow t (q.point x) = q.point y →
    t / q.spacing C ∈ Icc 1 (C / 2)

lemma sweeps_of_ready (ends : EndsVolume) (hq : q.i = 0)
    (ok : CutOK q) (hs : MeasurableSet (P.link.track q))
    (mark : ∀ x ∈ P.link.track q, q.Marked .future x)
    {C : ℝ} (hc : 2 ≤ C)
    (ready : q.ReadyLaunch C) (spaced : q.Spaced C) :
    q.Sweeps C := by
  have panel (x) : q.localPanel x = q.panel 0 := ok.panel (by
    rw [ok.empty hq]
    simp [Predict.cell])
  have many : 3 ≤ Fintype.card P.D.Body := by
    rw [Fintype.card_fin, P.D.size]
    exact Nat.le_add_left _ _
  have inj : InjOn q.point (P.link.track q) := by
    intro x hx y hy eq
    exact (mark x hx).unique (mark y hy) ((panel x).trans (panel y).symm) eq
  have cp := zero_lt_two.trans_le hc
  have δ : 0 < q.spacing C :=
    div_pos (inv_pos.mpr (pow_pos q.V_pos _)) (Real.sqrt_pos_of_pos cp)
  let χ (p : Panel P.D) (b : Spread P.D P.D.Z) := (q.dispatch p .future).state (q.e, b)
  unfold Sweeps
  rw [← hq, ← q.smul_ang]
  unfold flux
  refine centralSweep P.m_pos P.m_total (P.m_pos.density _) (rank_sweep P.D P.hp)
    (div_pos q.L_pos q.V_pos) hs (χ (q.panel 0)) ?_ δ
    (div_nonneg cp.le zero_le_two) (by linarith) ready ?_ inj spaced
  · intro x hx
    rw [← panel x]
    let p := q.localPanel x
    have m : StateOK (q.enc p) P.m q.e (χ p) ((q.ang, x.1), x.2) := (mark x hx).state_ok
    refine ⟨rfl, m.analyticAt.contDiffAt, ?_, congrArg _ ?_⟩
    · filter_upwards [m.near] with b hb
      exact Prod.ext hb.2.1 (Prod.ext (hb.2.2.1.trans q.e_mul) hb.2.2.2)
    · rw [Mass.symp, m.density, rank_Biv, div_eq_mul_inv, ← inv_pow, inv_div, mul_right_comm]
      rfl
  · exact (ends (le_trans (by decide) many) P.D.hd P.m_pos
      (P.m.admissible_of_three_le _ many)).ae_not_collision

end Query

namespace Realization

variable {α : Type} {u : Ultrafilter α} {o : α → P.Outer} {q : α → P.Query} {C : α → ℝ}
variable (R : P.Realization) (e : Era u o q) (hc : Above u o C)
include R e hc

lemma reach {x r τ z} (p : Piece u q .future x r τ z) :
    ∀ᶠ i in u, (q i).tick / C i ≤ (q i).extent .future (τ i) := by
  growth [p.extent_size e R.terminal, hc]

lemma spaced : ∀ᶠ i in u, (q i).Spaced (C i) := by
  refine ul_all.mpr fun x => ul_imp.mpr fun hx => ul_all.mpr fun y =>
    ul_imp.mpr fun hy => ul_all.mpr fun t => ul_imp.mpr fun ht => ul_imp.mpr fun hit => ?_
  obtain ⟨τ, _, _, h⟩ := (R.options e.query hx).hop
  obtain ⟨_, _, _, k⟩ := (R.options e.query hy).hop
  have hb : ∀ᶠ i in u, t i ∈ Ioc 0 ((q i).extent .future (τ i)) := by
    filter_upwards [ht, R.reach e hc h.leave] with i ht r using ⟨ht.1, ht.2.trans r⟩
  simp only [mem_Icc, Query.spacing]
  growth [h.leave.return_size k.leave e R.terminal hb hit, hc]

lemma ready (hq : ∀ᶠ i in u, (q i).i = 0) : ∀ᶠ i in u, (q i).ReadyLaunch (C i) := by
  refine ul_all.mpr fun x => ul_imp.mpr fun hx => ul_all.mpr fun t => ul_imp.mpr fun ht => ?_
  let X := fun i => (P.m.vf P.D.d).flow (t i) ((q i).point (x i))
  obtain ⟨τ, _, _, h⟩ := (R.options e.query hx).hop
  have hb : ∀ᶠ i in u, t i ∈ Icc 0 ((q i).extent .future (τ i)) := by
    filter_upwards [ht, R.reach e hc h.leave] with i ht r using ⟨ht.1, ht.2.trans r⟩
  have s : Snapshot u o q X :=
    h.leave.snap e R.terminal hb (Eventually.of_forall fun _ => rfl)
  have d : ∀ᶠ i in u, (q i).span / C i ≤ diameter (X i).1 := by
    growth [s.diameter_size, hc]
  have energy : OuterLt u o (fun i => P.m.H (X i)) (fun i => (q i).V ^ 2) := by
    have h₁ := (e.query.eventually P.query_valid).mono fun i hi => (q i).e_le hi
    have h₂ : ∀ᶠ i in u, P.m.H (X i) = (q i).e * (q i).V ^ 2 :=
      h.leave.mark.mono fun _ hi => (P.m.H_flow ..).trans hi.energy
    growth [h₁, h₂, e.a, e.delta, e.speed]
  filter_upwards [h.leave.portion, hb, s.launch_mem hq energy, d] with i p b launch d
  exact ⟨p.on_path b, launch, d⟩

lemma sweeps (ends : EndsVolume) : ∀ᶠ i in u, (q i).i = 0 → (q i).Sweeps (C i) := by
  have mark : ∀ᶠ i in u, ∀ x ∈ P.link.track (q i), (q i).Marked .future x :=
    ul_all.mpr fun _ => ul_imp.mpr fun hx => (R.options e.query hx).left.mark
  refine ul_imp.mpr fun hq => ?_
  filter_upwards [hq, e.query.eventually R.screen.cuts, e.query.eventually R.link.local_properties,
    mark, hc (fun _ => 2), R.ready e hc hq, R.spaced e hc] with i hi ok hl m h ready spaced
  exact (q i).sweeps_of_ready ends hi ok hl.track m h.le ready spaced

end Realization

/-- Physical guarantees for through steps and misses, and the central sweep. -/
public theorem physical (ends : EndsVolume) (outgoing : OutgoingCriterion)
    (P : Problem) (screen : P.ScreenOK) (layouts : P.Layouts) (terminals : P.Terminals)
    (engine : P.GoodDigital) (half : P.GoodHalf) (join : P.GoodJoin) (link : P.Linked) :
    P.Physical := by
  intro ε hε
  have R : P.Realization := ⟨outgoing, screen, layouts, terminals, engine, half, join, link⟩
  apply test_constants (p := fun q C => PhysicalAt ε C q) Query.o
  intro α u q C hq hc
  have e : Era u (Query.o ∘ q) q := ⟨hq, rfl⟩
  exact R.at_query e hε.1 hc (R.sweeps e hc ends)

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
