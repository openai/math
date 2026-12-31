module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Low
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopWorkshopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRenewalAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Instant
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue

open scoped Names

open_stabilization_methods

/-!
# Perturbed one-period estimates

Base lemmas for high/low stability. We use erased chambers to have a fixed
phase space even when the actual inner chamber moves.

* Offer, Wallet: erased slab solution estimates with standard constants.
* Bond: compare two true flows with a loss of regularity.
* Wallet.gain: the difference from a paradifferential, high-passed
  proxy step is smoothing. Uses the coefficient regularity for the
  true-vs-para estimate and smoothing nature of the delayed term.

For Ha2-4.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Machine

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

abbrev X (I : Type) := Phase (I → ℝ)
abbrev W (I : Type) := Ground (I → ℝ)

abbrev slab (P : ℝ) := Icc 0 P

abbrev ok (c : Shop) (x : X I) := (c.erase.state 20 0).mem x

section
variable {P q p : ℝ} {c : Shop} {R : Hy ℝ → Hy ℝ → Prop} {d : Hy ℝ}

theorem vx : EvValid (Phase.gauge (E := I → ℝ) q) :=
  Phase.gauge_valid.evValid

theorem vw : EvValid (Wave (E := I → ℝ) q (slab P)) :=
  Wave_valid.evValid

theorem weakx {x : Hy (X I)} (hle : q ≤ p)
    (h : GBound R (Phase.gauge p) x d) : GBound R (Phase.gauge q) x d :=
  h.map (.of_forall fun _ Hb => Phase.gauge_of_le Hb hle)

theorem weakw {T : Hy (Set ℝ)} {u : Hy (W I)} (hle : q ≤ p)
    (h : GBound R (Wave p T) u d) : GBound R (Wave q T) u d :=
  h.map (.of_forall fun _ Hb => Wave_of_le Hb hle)

theorem trace_price {T : Hy (Set ℝ)} {u : Hy (W I)} {t : Hy ℝ}
    (h : GBound R (Wave q T) u d) (ht : Ev (t ∈ T)) :
    GBound R (Phase.gauge q) (Ground.trace t u) d := by
  apply h.map
  filter_upwards [ht] with _ ht A hw
  rw [(waveBall hw).smooth.trace_eq ht]
  exact (waveBall hw).pair _ ht

structure Cost (c : Shop) (P q : ℝ) (R : Hy ℝ → Hy ℝ → Prop) (f : Hy (W I))
    (d : Hy ℝ) : Prop where
  mem : Ev ((c.erase.force (max q 20) (slab P)).mem f)
  ws : GBound R (WS (q - 1) 0 (slab P)) f d

namespace Cost

variable {f g : Hy (W I)}

theorem of_force (hq : 20 ≤ q) (h : GBound R (c.erase.force q (slab P)) f d) :
    Cost c P q R f d where
  mem := by simpa only [max_eq_left hq] using h.mem
  ws := h.map (.of_forall fun _ hx => (Shop.forceBall hx).ws)

variable [hR : GRel R .base]
include hR

theorem zero : Cost (I := I) c P q R 0 d where
  mem := .of_forall Shop.force_valid.zero_mem
  ws := WS_valid.evValid.zero

theorem add (hf : Cost c P q R f d) (hg : Cost c P q R g d) :
    Cost c P q R (f + g) d where
  mem := by
    filter_upwards [hf.mem, hg.mem] with _ hf hg using Shop.force_valid.add_mem hf hg
  ws := WS_valid.evValid.add hf.ws hg.ws

end Cost

structure Offer (m : Hy (Machine I)) (c : Shop) (P q : ℝ) : Prop where
  pos : 0 < P
  ready : Ev (m.Ready c.erase threshold (slab P))
  bid : Bid .base m c.erase q 0 P

namespace Offer

variable {m : Hy (Machine I)}
  {x : Hy (X I)} {f u : Hy (W I)}
  (h : Offer m c P q)
include h

theorem sol [RunAPI] (hx : Ev (ok c x)) (hf : Ev ((c.erase.force 20 (slab P)).mem f)) :
    Ev (m.Sol c.erase 20 (slab P) f (m.solve c 0 P (x, f)) ∧
      Ground.trace 0 (m.solve c 0 P (x, f)) = x) := by
  filter_upwards [h.ready, hx, hf] with _ hr hx hf
  obtain ⟨hu, ht⟩ := hr.solve h.pos Delay.aligned_zero hx hf
  exact ⟨hu, ((waveBall hu.wave.choose_spec).smooth.trace_eq (left_mem_Icc.mpr h.pos.le)).trans ht⟩

variable [hR : GRel R .base]
include hR

theorem price
    (hu : Ev (m.Sol c.erase 20 (slab P) f u))
    (hx : GBound R (Phase.gauge q) (Ground.trace 0 u) d)
    (hf : Cost c P q R f d) :
    GBound R (Wave q (slab P)) u d := by
  refine h.bid.ws (Budget.of_bound _ (.const _)) hu (hx.congr ?_) hf.mem hf.ws
  filter_upwards [hu] with _ hu
  exact (waveBall hu.wave.choose_spec).smooth.trace_eq (left_mem_Icc.mpr h.pos.le)

variable [RunAPI]

theorem solve (hm : Ev (ok c x))
    (hx : GBound R (Phase.gauge q) x d) (hf : Cost c P q R f d) :
    GBound R (Wave q (slab P)) (m.solve c 0 P (x, f)) d :=
  h.bid.solve h.ready (.of_forall h.pos) (.of_forall Delay.aligned_zero)
    (Budget.of_bound _ (.const _)) hm hf.mem hx hf.ws

theorem cycle (hm : Ev (ok c x)) (hx : GBound R (Phase.gauge q) x d) :
    GBound R (Phase.gauge q) (m.monoMap c P x) d :=
  trace_price (h.solve hm hx Cost.zero) (.of_forall (right_mem_Icc.mpr h.pos.le))

/-- A competitor gives the correct endpoint to the precision of its defects. -/
theorem compare (hu : Ev (m.Sol c.erase 20 (slab P) f u)) (hm : Ev (ok c x))
    (hx : GBound R (Phase.gauge q) (Ground.trace 0 u - x) d)
    (hf : Cost c P q R f d) :
    GBound R (Phase.gauge q) (Ground.trace P u - m.monoMap c P x) d := by
  have hh := h.sol hm (.of_forall Shop.force_valid.zero_mem)
  have hw : GBound R (Wave q (slab P)) (u - m.solve c 0 P (x, 0)) d := by
    refine h.price ?_ (hx.congr ?_) hf
    · filter_upwards [hu, hh] with _ hu hh
      simpa only [sub_zero] using hu.sub hh.1
    · filter_upwards [hh] with _ hh
      rw [map_sub, hh.2]
  exact (trace_price hw (.of_forall (right_mem_Icc.mpr h.pos.le))).congr
    (.of_forall (map_sub _ _ _))

end Offer
end

/-! ## Time grid -/

def tick (P : ℝ) (i : ℤ) : ℝ := i * P

def Slot (P : ℝ) (T : Set ℝ) (i : ℤ) : Prop :=
  Icc (tick P i) (tick P (i + 1)) ⊆ T

abbrev shift (m : Machine I) (P : ℝ) (i : ℤ) := m.advance (tick P i)

abbrev hop (m : Machine I) (c : Shop) (P : ℝ) (i : ℤ) :=
  (shift m P i).monoMap c P

section
variable {P : ℝ} {i : ℤ} {T : Set ℝ}

theorem tick_add (P : ℝ) (i j : ℤ) : tick P (i + j) = tick P i + tick P j := by
  simp [tick, add_mul]

theorem tick_succ (P : ℝ) (i : ℤ) : tick P (i + 1) = P + tick P i := by
  rw [tick_add]
  simp [tick, add_comm]

theorem tick_mono (hp : 0 < P) : StrictMono (tick P) :=
  fun _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) hp

theorem Slot.raw (h : Slot P T i) : Icc (i * P) ((i + 1) * P) ⊆ T := by
  simpa only [Slot, tick, Int.cast_add, Int.cast_one] using h

theorem Slot.maps (h : Slot P T i) : MapsTo (· + tick P i) (slab P) T :=
  (shiftMaps ..).mono_right (by rw [zero_add, ← tick_succ]; exact h)

variable [RunAPI] {r s C : ℝ} {m : Machine I} {c : Shop}

theorem cycle_hop (hp : 0 < P) (ha : m.Aligned P) (hr : m.Ready c r T)
    (hi : Slot P T i) {x : X I} (hx : (c.state 20 (tick P i)).mem x) :
    m.cycle c (tick P i) (tick P (i + 1)) x = hop m c P i x := by
  let t := tick P i
  have hr' : m.Ready c r (Icc (0 + t) (P + t)) := hr.mono (by rw [zero_add, ← tick_succ]; exact hi)
  have hx' : (c.state 20 (0 + t)).mem x := by simpa using hx
  have he := hr'.cycle_advance hp Delay.aligned_zero (ha.int_mul i) hx'
  rw [zero_add] at he
  rw [tick_succ]
  exact he.symm

theorem slot_estimate (ha : m.Aligned P) (hr : m.Ready c.erase r T)
    (hi : Slot P T i) (h : (shift m P i).Estimate c.erase s 0 P C) :
    m.Estimate c.erase s (tick P i) (tick P (i + 1)) C := by
  suffices m.Estimate c.erase s (0 + tick P i) (P + tick P i) C by
    rwa [zero_add, ← tick_succ] at this
  exact Estimate.of_advance h (hr.mono (by rw [zero_add, ← tick_succ]; exact hi))
    Delay.aligned_zero (ha.int_mul i)

end

/-- Common erased-shop setup for all variants of the stability problem.
On aligned slabs we have a uniform estimate at the level of interest. -/
structure Partner (m : Hy (Machine I)) (c : Shop) (P s : ℝ) (T : Hy (Set ℝ)) : Prop where
  pos : 0 < P
  level : 1 ≤ s
  ready : Ev (m.Ready c.erase threshold T)
  aligned : Ev (m.Aligned P)
  offer : ∀ i : Hy ℤ, Ev (Slot P T i) → Offer (shift m P i) c P s

section
variable {P s : ℝ} {m : Hy (Machine I)} {c : Shop} {T : Hy (Set ℝ)}

/-- The slab estimates in unshifted time. -/
theorem Partner.price [RunAPI] (h : Partner m c P s T) :
    ∃ C : ℝ, Ev (m.Price c P s T C) := by
  have hp (i : ℤ) := (tick_mono h.pos (show i < i + 1 by omega)).le
  obtain ⟨C, hC⟩ := uniformize
    (fun n i => Slot P T i → m.Estimate c.erase s (tick P i) (tick P (i + 1)) n)
    (.of_forall fun i _ _ hnm f hi => (f hi).mono (hp i) (Nat.cast_le.mpr hnm))
    (by
      intro i
      by_cases hi : Ev (Slot P T i)
      · obtain ⟨A, ha, he⟩ := (h.offer i hi).bid
        obtain ⟨B, hb⟩ := bound_one_iff.mp (Budget.bound_base.mp ha)
        obtain ⟨n, hn⟩ := exists_nat_ge B
        refine ⟨n, ?_⟩
        filter_upwards [he, hb, h.ready, h.aligned] with _ he hb hr ha hi
        exact (slot_estimate ha hr hi he).mono (hp _) ((le_abs_self _).trans (hb.trans hn))
      · exact ⟨0, ev_imp.mpr fun hi' => (hi hi').elim⟩)
  refine ⟨C, ?_⟩
  simpa only [Price, Slot, tick, Int.cast_add, Int.cast_one] using hC

end

/-! ## Transport closeness data on a slab -/

section

theorem tiny_witness (p : Hy (ℝ → Prop)) (h : ∀ ε : ℝ, 0 < ε → Ev (p ε)) :
    ∃ ε : Hy ℝ, ε ≺₀[.base] 1 ∧ Ev (p ε) := by
  obtain ⟨n, hn, hh⟩ := overspill (fun n => p (1 / (n + 1))) (fun _ => h _ (by positivity))
  refine ⟨_, Budget.little_base.mpr ?_, hh⟩
  have ht : Near (nhds (0:ℝ)) (1 / (n + 1)) := hn.map tendsto_one_div_add_atTop_nhds_zero_nat
  intro ε hε
  filter_upwards [ht.ev (Metric.ball_mem_nhds _ hε)] with _ hx
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_one, mul_one] using (Metric.mem_ball.mp hx).le

theorem ev_lt {p : Hy (ℕ → Prop)} {n : ℕ} (h : ∀ i < n, Ev (p i)) :
    Ev (∀ i < n, p i) :=
  (Filter.eventually_all_finite (finite_Iio n) (p := fun i j => @p j i)).mpr h

variable {q : ℝ} {T : Hy (Set ℝ)}

theorem tinier {d : Delay I} {e : Hy (Delay I)} (h : d.Closer e q T) :
    ∃ δ : Hy ℝ, δ ≺₀[.base] 1 ∧ Ev (e.Change d q T δ) := by
  apply tiny_witness
  intro ε hε
  have hs : Ev (∀ i < d.count, WS 0 0 T (e.sensor i - d.sensor i) ε) :=
    ev_lt fun i hi => (EvValid.little_one (Ev.of_forall WS_valid)).mp (h.sensor i hi) ε hε
  have ht : Ev (∀ i < d.count, WS q 0 T (e.sender i - d.sender i) ε) :=
    ev_lt fun i hi => (EvValid.little_one (Ev.of_forall WS_valid)).mp (h.sender i hi) ε hε
  filter_upwards [h.layout, hs, ht] with _ hl hs ht
  exact ⟨hl.1, by rw [hl.1]; exact hl.2, hε.le, by rw [hl.1]; exact hs, by rw [hl.1]; exact ht⟩

theorem change_cost {T : Set ℝ} {d e : Delay I} {C δ : ℝ}
    (h : e.Change d q T δ) (g : d.Cost q T C) : e.Cost q T (δ + C) where
  count := by rw [h.count]; exact g.count.trans (le_add_of_nonneg_left h.nonneg)
  sensor i hi := by
    simpa only [sub_add_cancel] using WS_valid.add (h.sensor i hi)
      (g.sensor i (h.count ▸ hi))
  sender i hi := by
    simpa only [sub_add_cancel] using WS_valid.add (h.sender i hi)
      (g.sender i (h.count ▸ hi))

theorem affordable {d : Delay I} {e : Hy (Delay I)}
    (h : d.Closer e q T) (g : Delay.Cheap .base d q T) :
    Delay.Cheap .base e q T := by
  obtain ⟨δ, hδ, hc⟩ := tinier h
  obtain ⟨C, hC, hg⟩ := g.cost
  refine Delay.Cheap.of_cost ?_ ((GRel.bound hδ).add hC)
  filter_upwards [hc, hg] with _ hc hg using change_cost hc hg

variable {l : Machine I} {m : Hy (Machine I)} {P p : ℝ}

theorem aligned (h : Change l m q T) (g : l.Periodic P) : Ev (m.Aligned P) := by
  filter_upwards [h.delay.layout] with _ he hn
  have hd := he.1 ▸ hn
  rw [he.2 hd]
  exact g.delay.aligned hd

theorem ws_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a q p A : ℝ} {S T : Set ℝ} {u v : Ground E}
    (h : WS q 0 T (u - v) A) (hs : MapsTo (· + a) S T) (hle : p ≤ q) :
    WS p 0 S (Ground.advance a u - Ground.advance a v) A :=
  WS_of_le (WS_advance h hs) hle le_rfl

theorem move (h : Change l m q T) (g : l.Periodic P)
    {i : Hy ℤ} (hi : Ev (Slot P T i)) (hle : p ≤ q) :
    Change l (shift m P i) p (slab P) where
  bare := h.bare
  lc := h.lc.map (by
    filter_upwards [hi] with _ hi A ha
    have he : shift l P i = l := (g.int_mul i).advance
    rw [← he]
    exact ws_shift ha hi.maps hle)
  delay := {
    layout := h.delay.layout
    sensor := fun n hn => (h.delay.sensor n hn).map (by
      filter_upwards [hi, h.delay.layout] with _ hi he A ha
      change WS 0 0 (slab P) ((m.delay.advance (tick P i)).sensor n - l.delay.sensor n) A
      have hl : l.delay.advance (tick P i) = l.delay := (g.int_mul i).delay.advance
      rw [← hl, Delay.sensor_advance _ (he.1.symm ▸ hn), Delay.sensor_advance _ hn]
      exact ws_shift ha hi.maps le_rfl)
    sender := fun n hn => (h.delay.sender n hn).map (by
      filter_upwards [hi, h.delay.layout] with _ hi he A ha
      change WS p 0 (slab P) ((m.delay.advance (tick P i)).sender n - l.delay.sender n) A
      have hl : l.delay.advance (tick P i) = l.delay := (g.int_mul i).delay.advance
      rw [← hl, Delay.sender_advance _ (he.1.symm ▸ hn), Delay.sender_advance _ hn]
      exact ws_shift ha hi.maps hle)
  }

end

variable {l : Machine I} {m : Hy (Machine I)} {c : Shop} {P r s p q : ℝ}
  {T : Hy (Set ℝ)} {x : Hy (X I)} {u : Hy (W I)}

/-! ## Offers for regular machines -/

def SpanBound (m : Hy (Machine I)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Ev (m.delay.count ≠ 0 → δ ≤ m.delay.span)

theorem spanBound (h : Post l c P r) (g : Change l m q T) :
    SpanBound m := by
  obtain ⟨_, hh⟩ := h.ready
  obtain ⟨δ, hp, hd⟩ := hh.delay.span_lb
  refine ⟨δ, hp, ?_⟩
  filter_upwards [g.delay.layout] with _ he hn
  rw [he.2 (he.1 ▸ hn)]
  exact hd (he.1 ▸ hn)

/-- High-regularity bounds on a slab (erased shop). -/
structure Wallet (m : Hy (Machine I)) (c : Shop) (P r : ℝ) : Prop where
  pos : 0 < P
  bare : Ev m.Bare
  reg : ∃ C : ℝ, Ev (m.Regular c.erase r (slab P) C)
  span : SpanBound m

theorem reserve (h : Post l c P r) : Wallet l c P r where
  pos := h.stationary.pos
  bare := .of_forall h.bare
  reg := h.ready.erase.imp fun _ hr => Ev.of_forall (hr.mono (subset_univ _))
  span := spanBound h (h.bare.change_self 0 univ)

namespace Wallet

variable (h : Wallet m c P r)
include h

theorem ready : Ev (m.Ready c.erase r (slab P)) := by
  obtain ⟨C, hr⟩ := h.reg
  filter_upwards [hr] with _ hr using hr.ready

theorem high : threshold ≤ r :=
  h.ready.exists.choose_spec.reg

theorem cheap (hq : q ≤ r) : Delay.Cheap .base m.delay q (slab P) := by
  obtain ⟨C, hr⟩ := h.reg
  refine .of_cost ?_ (.const C)
  filter_upwards [hr] with _ hr using hr.delay.cost.of_le hq

variable [RunAPI] [DelayAPI]

theorem plan : Plan .base m c.erase r 0 P := by
  -- Blanking the inoperative damper deletes an uncharged knob.
  let n : Hy (Machine I) := fun [UIdx] => { (m : Machine I) with damp := 0 }
  obtain ⟨C, hr⟩ := h.reg
  have hn : Ev (n.Regular c.erase r (slab P) C) := by
    filter_upwards [hr, h.bare] with _ hr hb
    exact { hr with
      damp := ⟨1, zero_lt_one, He.Damp.zero_good _⟩
      pad := fun h => (h hb.2).elim }
  have hc : Ev (n.choice = .actual) := by
    filter_upwards [h.bare] with _ hb using hb.1
  have hp := plan_basic .base hn (.of_forall h.pos) (.of_forall aligned_zero) (.const _)
    ⟨_, .of_forall rfl⟩ ⟨_, hc⟩ ⟨_, .of_forall rfl⟩ h.span
  refine ⟨hp.order, hp.aligned, hp.span, h.ready, fun s hs he => ?_⟩
  refine (hp.bid s hs he).agree ?_ hp.ready h.ready
  filter_upwards [h.bare] with _ hb
  exact ⟨fun _ _ => eqOn_refl .., rfl, rfl, fun h => (h hb.2).elim, rfl⟩

theorem offer (hq : 1 ≤ q) (hr : q ≤ r + 1) : Offer m c P q :=
  ⟨h.pos, by filter_upwards [h.ready] with _ h using h.can20.ready,
    h.plan.bid q hq (.of_forall (.inl hr))⟩

end Wallet

/-! ## High and low Perturbations on one slab -/

/-- Data for comparisons of flows at level q with a loss. -/
structure Bond (l : Machine I) (c : Shop) (P r q : ℝ) (m : Hy (Machine I)) : Prop where
  ref : Post l c P r
  low : 1 ≤ q
  range : q ≤ r
  offer : Offer m c P q
  change : Change l m (q - 1) (slab P)

/-- Upper perturbation reduced to one slab. -/
structure Strong (l : Machine I) (c : Shop) (P r s : ℝ) (m : Hy (Machine I)) : Prop where
  wallet : Wallet m c P r
  change : Change l m (s - 1) (slab P)
  medium : He.Medium .base P l.w m.w

theorem strong (h : Post l c P r) (hu : Upper l c P r s m (slab P)) :
    Strong l c P r s m where
  wallet := ⟨h.stationary.pos, hu.change.bare, hu.regular, spanBound h hu.change⟩
  change := hu.change
  medium := by
    simpa only [Int.cast_zero, zero_mul, advance_zero] using
      hu.medium 0 (.of_forall (by simp [slab]))

theorem strong_shift [RunAPI] (h : Post l c P r) (hu : Upper l c P r s m T)
    {i : Hy ℤ} (hi : Ev (Slot P T i)) :
    Strong l c P r s (shift m P i) where
  wallet := by
    refine ⟨h.stationary.pos, hu.change.bare, ?_, spanBound (m:=m) h hu.change⟩
    obtain ⟨C, hr⟩ := hu.regular
    refine ⟨C, ?_⟩
    filter_upwards [hi, hr, aligned hu.change h.periodic] with _ hi hr ha
    exact hr.advance (ha.int_mul _) hi.maps
  change := move hu.change h.periodic hi le_rfl
  medium := hu.medium i (hi.mono fun hi => hi.raw)

theorem Strong.bond [RunAPI] [DelayAPI]
    (g : Strong l c P r s m) (h : Post l c P r) (hs : 22 ≤ s) (hr : s ≤ r + 1) :
    Bond l c P r (s - 1) m where
  ref := h
  low := by linarith
  range := by linarith
  offer := g.wallet.offer (by linarith) (by linarith)
  change :=
    { g.change with
      lc := g.change.lc.ws_of_le (by linarith) le_rfl
      delay := { g.change.delay with
        sender := fun i hi => (g.change.delay.sender i hi).ws_of_le (by linarith) le_rfl } }

theorem upper_partner [RunAPI] [DelayAPI] (h : Post l c P r) (hu : Upper l c P r s m T)
    (hs : 22 ≤ s) (hr : s ≤ r + 1) :
    Partner m c P s T where
  pos := h.stationary.pos
  level := by linarith
  ready := hu.regular.choose_spec.mono fun h => h.ready.can20.ready
  aligned := aligned hu.change h.periodic
  offer _ hi := (strong_shift h hu hi).wallet.offer (by linarith) hr

section
variable [DecidableEq I]

/-- One-slab data in the low-regularity setting (also fitted). -/
structure Light (l : Machine I) (c : Shop) (P : ℝ) (m : Hy (Machine I)) : Prop where
  bond : Bond l c P threshold 1 m
  ready : Ev (m.Ready c threshold (slab P))
  free : Offer m.free c P 1
  near : He.NearWave P l.w (He.period P 1 m.free.onTorus)

theorem near_congr {F G : Hy (FOp 3 (Bool × I) (Bool × I))}
    (h : He.NearWave P l.w F) (he : Ev (F = G)) :
    He.NearWave P l.w G where
  bd := GBound.congr h.bd he
  test := by
    obtain ⟨a, b, ha, hb, hh⟩ := h.test
    refine ⟨a, b, ha, hb, fun x hx hy => ?_⟩
    obtain ⟨hxy, hw⟩ := hh x hx hy
    have hx' : Ev (F x = G x) := he.mono fun h => by rw [h]
    refine ⟨⟨GBound.congr hxy.bound hx', GBound.congr hxy.tiny hx'⟩, fun H hh hn => ?_⟩
    refine hw H hh (hn.congr (.of_forall rfl) ?_)
    filter_upwards [he] with _ he
    rw [he]

variable [RunAPI] [DelayAPI] [TransferAPI]

theorem light (h : Post l c P threshold) (hl : Lower l c P m T)
    {i : Hy ℤ} (hi : Ev (Slot P T i)) :
    Light l c P (shift m P i) := by
  let v : Hy (Machine I) := shift m P i
  have hp := h.stationary.pos
  have hc : Change l v (1 - 1) (slab P) :=
    move hl.change h.periodic hi (by norm_num)
  have hr : Ev (v.Can c 1 (slab P)) := by
    filter_upwards [hl.ready, hi, aligned hl.change h.periodic] with _ hr hi ha
    have hh := hr.advance (ha.int_mul _) hi.maps
    rw [(h.periodic_shop.int_mul _).advance] at hh
    exact hh.can20.of_le (by norm_num)
  obtain ⟨⟨B, hb, hw⟩, hn⟩ := hl.tor i (hi.mono fun h => h.raw)
  have he : Ev (v.free.onTorus = v.bareWave) := hc.bare.mono fun h => h.bareWave
  have ht : Offer v.free c P 1 := by
    refine ⟨hp, hr.mono fun hr => hr.free.erase.ready, ?_⟩
    refine bid_of_uwp le_rfl ⟨_, .of_forall rfl⟩ (.of_forall hp) (.of_forall free_noDelay)
      (hr.mono fun hr => hr.free.erase) ⟨B, hb, ?_⟩
    filter_upwards [hw, he] with _ hw he
    rw [he]
    exact hw.wp hp.le (subset_refl _)
  have hd : Offer v c P 1 :=
    ⟨hp, hr.mono fun h => h.erase.ready,
      DelayAPI.bid le_rfl (.of_forall hp) (.of_forall aligned_zero) (.const _)
        (spanBound h hc) (hr.mono fun hr => hr.erase)
        (affordable hc.delay ((reserve h).cheap (by norm_num [threshold]))) ht.bid⟩
  refine ⟨⟨h, le_rfl, by norm_num [threshold], hd, hc⟩,
    hr.mono fun hr => hr.ready, ht, ?_⟩
  apply near_congr hn
  exact he.mono fun he => congrArg (He.period P 1) he.symm

theorem lower_partner (h : Post l c P threshold) (hl : Lower l c P m T) :
    Partner m c P 1 T where
  pos := h.stationary.pos
  level := le_rfl
  ready := hl.ready.mono fun hr => hr.erase
  aligned := aligned hl.change h.periodic
  offer _ hi := (light h hl hi).bond.offer

end

/-! ## Discrepancies by comparison of solutions -/

variable {R : Hy ℝ → Hy ℝ → Prop} {d : Hy ℝ}

section
variable {n : Hy (Machine I)}

theorem lc_bound (I : Type) [Fintype I] :
    ∃ K : ℝ, ∀ {l : Machine I} {c : Shop} {r C : ℝ} {T : Set ℝ},
      l.Regular c r T C → WS r 0 T l.lc (K * C) := by
  refine ⟨‖Instant.re I‖, fun {l c r C T} h => WS_zero_iff.mpr
    ⟨mul_nonneg (norm_nonneg _) h.nonneg, fun t ht => ?_⟩⟩
  rw [← Instant.re_w]
  exact (h.path.tor _ ht).clm _

theorem lc_qual (h : Ev (m.Ready c r (slab P))) :
    Ev ((WS (20 - 1) 0 (slab P)).mem m.lc) := by
  obtain ⟨K, hk⟩ := lc_bound I
  filter_upwards [h] with _ h
  obtain ⟨_, hr⟩ := h
  exact ⟨_, WS_of_le (hk hr) ((show 20 - 1 ≤ threshold by norm_num [threshold]).trans hr.reg) le_rfl⟩

theorem Wallet.lc (h : Wallet m c P r) : m.lc ≲g[.base, WS r 0 (slab P)] 1 := by
  obtain ⟨C, hr⟩ := h.reg
  obtain ⟨K, hk⟩ := lc_bound I
  exact ⟨K * C, hr.mono fun hr => hk hr, .const _⟩

theorem jets [RegAPI] (hw : GBound R (Wave s (slab P)) u d)
    (hu : Ev (u.Class 2 (slab P))) :
    GBound R (WS (s - 2) 0 (slab P)) u.j2x d := by
  apply hw.map
  filter_upwards [hu] with _ hu A hw
  obtain ⟨-, h₁, h₂⟩ := Wave_iff.mp hw
  exact WS_j2x (by simpa using h₁) (by rw [show s - 2 + 1=s - 1 by ring]; exact h₂) hu

/-- Baseline erased readiness. -/
abbrev OK (m : Hy (Machine I)) (c : Shop) (P : ℝ) :=
  Ev (m.Ready c.erase threshold (slab P))

theorem force_diff [BoxAPI] (hp : 0 < P) (hm : OK m c P) (hn : OK n c P)
    (hu : Ev (u.Class 2 (slab P))) (hw : Ev ((Wave 20 (slab P)).mem u))
    (h : GBound R (WS (q - 1) 0 (slab P)) (m.op u - n.op u) d) :
    GBound R (c.erase.force q (slab P)) (m.op u - n.op u) d := by
  apply h.map
  filter_upwards [hm, hn, hu, hw] with _ hm hn hu hw A hx
  refine ⟨fun _ _ _ h => h.elim, ?_, hx⟩
  have cm := BoxAPI.rest_cont hm (Delay.window_Icc aligned_zero) (.Icc hp) hu hw
  have cn := BoxAPI.rest_cont hn (Delay.window_Icc aligned_zero) (.Icc hp) hu hw
  simpa only [rest, sub_sub_sub_cancel_right] using cm.sub cn

theorem now_plain {u : W I} {t : ℝ} (hk : l.k = 0) (hu : u.Class 2 (slab P))
    (ht : t ∈ slab P) :
    l.now u t = l.choice.op l.lc u t := by
  rw [l.now_apply hu ht, hk, He.Damp.op_off, Pi.zero_apply, add_zero]

theorem now_diff [RegAPI] [TorBoxAPI] [gr : GRel R .base]
    (hm : OK m c P) (hn : OK n c P) (hb : Ev m.Bare) (hb' : Ev n.Bare)
    (hq : 1 ≤ q) (hs : 22 ≤ s) (hle : q ≤ s - 1)
    (hl : GBound R (WS (q - 1) 0 (slab P)) (m.lc - n.lc) d)
    (hu : Ev (u.Class 2 (slab P))) (hw : u ≲g[.base, Wave s (slab P)] 1) :
    GBound R (WS (q - 1) 0 (slab P)) (m.now u - n.now u) d := by
  have ha : SobProd 3 (q - 1) (s - 2) (q - 1) := by
    left; refine ⟨?_, le_rfl, ?_, ?_⟩ <;> linarith
  have hz := WS_evValid.neg (hl.ws_physAccel_actual (jets hw hu) ha (.left (R := R)))
  simp only [mul_one] at hz
  apply hz.ws_congr
  filter_upwards [hm, hn, hb, hb', hu] with _ hm hn hb hb' hu t ht
  rw [Pi.sub_apply, now_plain hb.2 hu ht, now_plain hb'.2 hu ht, hb.1, hb'.1]
  funext x
  have he : (m.lc t x).1 0 0 = (n.lc t x).1 0 0 :=
    Eq.trans (b := -1) ((hm.choose_spec.path.hyp t ht).time x)
      (Eq.symm ((hn.choose_spec.path.hyp t ht).time x))
  simp only [Pi.neg_apply, Pi.sub_apply, map_sub, LinearMap.sub_apply, WaveChoice.op_slice, he]
  abel

/-- Comparator: promote a solution to a competitor for a different machine. -/
theorem competitor {m : Machine I} {f u : W I} (hu : l.Sol c s (slab P) f u) :
    m.Sol c s (slab P) (f + (m.op u - l.op u)) u :=
  { hu with
    eqn := by
      intro t ht x hx
      simp only [Pi.add_apply, Pi.sub_apply, hu.eqn t ht hx, add_sub_cancel] }

theorem wxlow (h : Ev ((Wave 1 (slab P)).mem u))
    [DelayAPI] (hm : OK m c P) :
    Ev ((c.erase.force 20 (slab P)).mem (m.delay.actL u)) := by
  filter_upwards [hm, h] with _ hm h
  exact hm.choose_spec.delay.force_mem (Delay.window_Icc aligned_zero) h
    (by norm_num [threshold])

theorem runs {a : Hy Shop} (h : Ev (m.Ready a r (slab P))) :
    Ev (m.delay.Runs a (slab P)) := h.mono fun h => h.delay_runs (Delay.window_Icc aligned_zero)

end

theorem cost_low {f : Hy (W I)}
    (h : GBound R (c.erase.force q (slab P)) f d)
    (g : Ev ((c.erase.force 20 (slab P)).mem f)) :
    Cost c P q R f d where
  ws := h.map (.of_forall fun _ hf => (Shop.forceBall hf).ws)
  mem := by
    rcases le_total q 20 with hl | hl
    · rwa [max_eq_right hl]
    · rw [max_eq_left hl]; exact h.mem

/-- Infinitesimal proximity of phase data. -/
def Close (s : ℝ) (x y : Hy (X I)) : Prop := x - y ≺₀g[Phase.gauge s] 1

namespace Close

variable {y z : Hy (X I)}

theorem of_ev (h : Ev (x = y)) : Close s x y := by
  apply vx.zero.congr
  filter_upwards [h] with _ h using (sub_eq_zero.mpr h).symm

theorem refl (x : Hy (X I)) : Close s x x := of_ev (.of_forall rfl)

theorem symm (h : Close s x y) : Close s y x := by
  unfold Close at *
  simpa only [neg_sub] using vx.neg h

theorem trans (h : Close s x y) (g : Close s y z) : Close s x z := by
  unfold Close at *
  simpa only [sub_add_sub_cancel] using vx.add h g

theorem of_le (h : Close s x y) (hp : p ≤ s) : Close p x y :=
  weakx hp h

theorem zero : Close s x 0 ↔ x ≺₀g[Phase.gauge s] 1 := by
  simp only [Close, sub_zero]

end Close

namespace Bond

variable (h : Bond l c P r q m)
include h

theorem base : OK l c P :=
  (reserve h.ref).ready.mono fun hr => hr.can20.ready

variable [DelayAPI]

theorem sending (hu : u ≲g[.base, Wave 1 (slab P)] 1) :
    Cost c P q Budget.base.Little (m.delay.actL u - l.delay.actL u) 1 := by
  have cheap := (reserve h.ref).cheap ((sub_le_self q zero_le_one).trans h.range)
  obtain ⟨δ, hd, he⟩ := tinier h.change.delay
  refine cost_low ((affordable h.change.delay cheap).diff cheap (runs h.offer.ready) (runs h.base)
    (.of_forall (Delay.lengths_Icc h.offer.pos.le)) (.const _) he hd hu) ?_
  filter_upwards [wxlow hu.mem h.offer.ready, wxlow hu.mem h.base] with _ hm hl
  exact Shop.force_valid.sub_mem hm hl

variable [BoxAPI] [RegAPI] [TorBoxAPI]

theorem fee (hs : 22 ≤ s) (hq : q ≤ s - 1)
    (hu : Ev (u.Class 2 (slab P))) (hw : u ≲g[.base, Wave s (slab P)] 1) :
    Cost c P q Budget.base.Little (m.op u - l.op u) 1 := by
  rw [show (fun [UIdx] => m.op u - l.op u) =
        (fun [UIdx] => m.free.op u - l.free.op u + (m.delay.actL u - l.delay.actL u))
      from funext fun _ => by rw [op_free m, op_free l, LinearMap.add_apply,
        LinearMap.add_apply, add_sub_add_comm]]
  refine Cost.add (cost_low ?_ ?_) (h.sending (weakw (by linarith) hw))
  · refine force_diff h.offer.pos (h.offer.ready.mono fun h => h.free) (h.base.mono fun h => h.free)
      hu (weakw (by linarith) hw).mem ?_
    simp only [free_noDelay.op_eq_now]
    exact now_diff (m := m) (n := l) h.offer.ready h.base h.change.bare (.of_forall h.ref.bare)
      h.low hs hq h.change.lc hu hw
  · have hm : Ev ((WS (20 - 1) 0 (slab P)).mem (m.lc - l.lc)) := by
      filter_upwards [lc_qual h.offer.ready, lc_qual h.base] with _ hm hl using WS_valid.sub_mem hm hl
    obtain ⟨D, hD⟩ := ev_exists.mp hm
    refine (force_diff h.offer.pos (h.offer.ready.mono fun h => h.free) (h.base.mono fun h => h.free)
      hu (weakw (by linarith) hw).mem (R := Budget.base.Bound) (d := D) ?_).mem
    simp only [free_noDelay.op_eq_now]
    exact now_diff (m := m) (n := l) h.offer.ready h.base h.change.bare (.of_forall h.ref.bare)
      (by norm_num) hs (by linarith) ⟨D, hD, .refl D⟩ hu hw

/-- Convergence at lower level by comparison to a regular reference solution. -/
theorem cycle [RunAPI] (hs : 22 ≤ s) (hq : q ≤ s - 1) (hr : s ≤ r + 1)
    {y : Hy (X I)} (hx : Ev (ok c x)) (hy : Ev (ok c y))
    (hb : y ≲g[Phase.gauge s] 1) (hxy : Close q x y) :
    Close q (m.monoMap c P x) (l.monoMap c P y) := by
  have offer := (reserve h.ref).offer (by linarith) hr
  have sol := offer.sol hy (.of_forall Shop.force_valid.zero_mem)
  have fee := h.fee hs hq (sol.mono fun h => h.1.smooth) (offer.solve hy hb Cost.zero)
  refine .symm (h.offer.compare (u := l.solve c 0 P (y, 0)) ?_ hx
    (Close.trans (.of_ev (sol.mono fun h => h.2)) hxy.symm) fee)
  exact sol.mono fun h => by simpa only [zero_add] using competitor (m := m) h.1

end Bond

/-! ## Smoothing error against a paradifferential proxy -/

def cfg (st : Stencil 3) : ParaCfg 3 := ⟨st, 0, true⟩

def flag (st : Stencil 3) : WaveChoice 3 := .para (cfg st) (cfg st)

def proxy (st : Stencil 3) (m : Machine I) : Machine I :=
  ⟨m.lc, flag st, 0, 0, Delay.off⟩

variable {st : Stencil 3}

omit [Fintype I] in
theorem proxy_para : (proxy st l).Para :=
  ⟨by simp [proxy, flag], rfl⟩

theorem proxy_reg (hst : c.Accepts st) {T : Set ℝ} {C : ℝ} (h : l.Regular c r T C) :
    (proxy st l).Regular c r T C :=
  { h with
    choice := rfl
    stencil := by rintro _ _ ⟨⟩; exact ⟨hst, hst⟩
    damp := ⟨1, zero_lt_one, He.Damp.zero_good _⟩
    k := le_refl _
    pad := fun h => (h rfl).elim
    delay := Delay.regular_off h.nonneg }

theorem proxy_ready (hst : c.Accepts st) {T : Set ℝ} (h : l.Ready c r T) :
    (proxy st l).Ready c r T := h.imp fun _ => proxy_reg hst

theorem Wallet.proxy_offer [RunAPI] (h : Wallet m c P r)
    (hst : c.erase.Accepts st) (hs : 1 ≤ s) :
    Offer (proxy st m) c P s := by
  obtain ⟨C, hr⟩ := h.reg
  have hp := plan_basic .base (hr.mono fun hr => proxy_reg hst hr)
    (.of_forall h.pos) (.of_forall aligned_zero) (.const _)
    ⟨_, .of_forall rfl⟩ ⟨_, .of_forall rfl⟩ ⟨_, .of_forall rfl⟩
    ⟨1, zero_lt_one, .of_forall fun hn => (hn rfl).elim⟩
  exact ⟨h.pos, hp.ready.mono fun h => h.can20.ready,
    hp.bid _ hs (.of_forall (.inr proxy_para))⟩

variable [gr : GRel R .base]
include gr

theorem smooth [StateAPI] (hc : c.erase.Good) (D : Drum)
    (hp : p ≤ s) (hx : GBound R (Phase.gauge p) x d) :
    GBound R (Phase.gauge s) (D.low c x) d := by
  obtain ⟨K, -, hk⟩ := StateAPI.low_bound I c.erase.st D.stencil hp
  obtain ⟨A, hx, ha⟩ := hx
  let L := K * ((2 : ℝ) ^ (D.n + D.len)) ^ (s - p)
  exact ⟨L * A, hx.mono fun hx => hk (c := c.erase) (D := D) hc rfl rfl hx, by
    simpa only [one_mul] using GRel.mul_right (.const L) ha⟩

variable [RunAPI] [DelayAPI] [RegAPI] [BoxAPI] [WaveRegAPI]

namespace Wallet

variable (h : Wallet m c P r)
include h

theorem fee (hst : c.erase.Accepts st)
    (hp : 1 ≤ p) (hs : 20 ≤ s) (hr : s ≤ r + 1) (hgap : s ≤ p + 32)
    (hu : Ev (u.Class 2 (slab P))) (hv : Ev ((Wave 20 (slab P)).mem u))
    (hw : GBound R (Wave p (slab P)) u d) :
    Cost c P s R ((proxy st m).op u - m.op u) d := by
  refine .of_force hs (force_diff h.pos (h.proxy_offer hst (le_trans (by norm_num) hs)).ready
    (h.ready.mono fun h => h.can20.ready) hu hv ?_)
  have hq : Ev (∀ y ∈ slab P, (torGauge (sob 5)).mem (u.j2x y)) := by
    filter_upwards [hu, hv] with _ hu hv y hy
    obtain ⟨_, hj : TorBall ..⟩ := Instant.jet_mem hu hv hy
    exact ⟨_, hj.wmono (Phase.sob_mono (by norm_num))⟩
  have gain : ParaGain 3 r (p - 2) (s - 1) 0 := by
    have hi : 50000 ≤ r := h.high
    constructor <;> norm_num <;> linarith only [hi, hgap, hr, hs]
  have hc : ParaCfg.SmallCfg .base (cfg st) := ⟨⟨_, .of_forall rfl⟩, .const _⟩
  have hj := h.lc.ws_op_diff_qual (jets hw hu) hq gain hc hc (.right (R := R))
  simp only [one_mul] at hj
  have hd : GBound R (WS (s - 1) 0 (slab P)) (m.delay.actL u) d :=
    ((h.cheap (sub_le_iff_le_add.mpr hr)).force (runs h.ready)
      (.of_forall (Delay.lengths_Icc h.pos.le)) (.const _) (weakw hp hw)).map
      (.of_forall fun _ hf => (Shop.forceBall hf).ws)
  apply (WS_evValid.sub hj hd).ws_congr
  filter_upwards [hu, h.bare] with _ hu hb t ht
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, proxy_para.2.op_eq_now, op_def m,
    LinearMap.add_apply, Pi.add_apply, now_plain hb.2 hu ht,
    now_plain (l := proxy st m) rfl hu ht, hb.1, sub_sub]
  rfl

/-- The difference of the full seam and the unmasked proxy high-pass
is smoothing, with the price carried along. -/
theorem gain [StateAPI] {D : Drum}
    (hst : c.erase.Accepts st) (hd : D.Good c.erase) (he : D.period = P)
    (hp : 1 ≤ p) (hs : 20 ≤ s) (hr : s ≤ r + 1) (hle : p ≤ s) (hgap : s ≤ p + 32)
    (hx : Ev (ok c x)) (hb : GBound R (Phase.gauge p) x d) :
    GBound R (Phase.gauge s) (m.monoMap c P x - D.step (proxy st m) c x) d := by
  have hc := h.ready.exists.choose_spec.shop
  have hm := h.offer hp (hle.trans hr)
  have sol := hm.sol hx (.of_forall Shop.force_valid.zero_mem)
  have fee := h.fee hst hp hs hr hgap (sol.mono fun h => h.1.smooth)
    (sol.mono fun h => h.1.wave) (hm.solve hx hb Cost.zero)
  simp only [Drum.step, he, LinearMap.comp_apply]
  refine (h.proxy_offer hst (by linarith)).compare (u := m.solve c 0 P (x,0)) ?_
    ?_ ((smooth hc D hle hb).congr ?_) fee
  · exact sol.mono fun h => by simpa only [zero_add] using competitor (m := proxy st m) h.1
  · exact hx.mono fun hx => hd.high_mem hc hx
  · filter_upwards [sol] with _ h
    rw [h.2]
    exact (sub_sub_cancel _ _).symm

end Wallet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue
