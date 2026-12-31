module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicSupply
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Comparison accounting

Method for high-accuracy comparison of actual traces with a pared
(fundamental-profile) calculation, the latter to be assembled later.
We assign accuracy requirements to wires and prove local estimates
meeting them; thus we'll be able to compose through-circuit comparisons.
Compare even with rough cut inputs!

* `Head`: a prediction of the fundamental of an input. `Input`: moreover
  the entire input is close to being fundamental-only. `Sent`: like
  `Input` at the producing end (and gives `Input` for non-cuts).
* `Route.Armed.send`: from `Input`, use **full linear** transfer to predict
  the result (`Sent`).
* Jobs: retain only bare row interactions, and harmonics other than
  the fundamental pair are suppressed by an auxiliary Master pump input per row
  at these high prices. Thus given just `Head` per input in the row we can
  predict row delivery (`Job.Key.ticket`). Deliveries add (`Job.Armed.settle`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped EvRW Price

open Scale
open Ep (K)
open Relay (topCap)
open scoped Relay

variable [Epoch]
variable {s : ℋ Socket}

/-! ## Accuracy accounts

`Credit s p`: the taker of wire s can use accuracy p.
`Debit s p`: accuracy p must be guaranteed by the producer.
(All in powers, after pricing.) These coincide on live non-cuts
in the installed circuit; at a cut production has lower requirements.

Accuracy ceiling 300s, charging one whole `lineLoss` per step of
circuit depth; final deliveries through at least 200s.
-/

def account (n : ℕ) : ℝ := 300 * Ep.s - n * lineLoss

def Credit (s : ℋ Socket) (p : ℝ) : Prop :=
  ∃ n : ℕ, Ev (Ready 0 Ep.layout n s) ∧ p ≤ account n

def Debit (s : ℋ Socket) (p : ℝ) : Prop :=
  p ≤ 200 * Ep.s ∨ (Credit s p ∧ Ev (s.cut = false))

derive_ev Credit, Debit

variable {p : ℝ}

theorem Credit.hi (h : Credit s p) : p ≤ 300 * Ep.s := by
  obtain ⟨n, _, b⟩ := h
  exact b.trans (sub_le_self _ (mul_nonneg (by positivity) (Epoch.big_pos _).le))

theorem Debit.hi [Ladder] (h : Debit s p) : p ≤ 300 * Ep.s :=
  h.elim (fun h => by price) (fun h => h.1.hi)

-- Keep depth variable here to avoid reducing Ready at depthMax.

private theorem flow_ready {n : ℕ} (f : Ev (Flow 0 n Ep.layout)) (l : Live s) :
    Ev (Ready 0 Ep.layout n s) := by
  evt [l, f]
  exact f _ l

/-- A production obligation is matched (with margin) by all take credits. -/
theorem Debit.back [Ep.Designed] [Ladder] {g : ℋ Gate} (hg : OnBoard g)
    {a b : ℋ Addr} (ha : Ev (a ∈ g.ins)) (hb : Ev (b ∈ g.links))
    (d : Debit (g.sends b) p) :
    Credit (g.consumes a) (p + lineLoss) := by
  rcases d with lo | ⟨⟨n, h, le⟩, hc⟩
  · -- Accept base debit even for cut outputs
    exact ⟨depthMax, flow_ready Ep.design_ok.flow (hg.consumes ha),
      by unfold account; price only [lo]⟩
  -- Non-cut: undo one readiness step
  have hnc : Ev (¬ (g.sends b ∈ (0 : Multiset Socket) ∨ (g.sends b).cut)) :=
    hc.mono fun e => by simp [e]
  cases n with
  | zero => exact (Ev.not_iff.mp hnc h).elim
  | succ n =>
    have le' : p ≤ account n - lineLoss := by
      simpa only [account, Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub] using le
    refine ⟨n, ?_, le_sub_iff_add_le.mp le'⟩
    evt [hnc, h, hg, ha, hb, Ep.design_ok.wired] with hnc h hg ha hb w
    rw [Ready] at h
    obtain ⟨g', hg', hs, k⟩ := h.resolve_left hnc
    obtain ⟨b', hb', he⟩ := Gate.mem_give.mp hs
    obtain ⟨rfl, _⟩ := w.sends_uniq hg' hb' hg hb he
    exact k _ (Gate.consumes_mem ha)

/-! ## Comparisons -/

variable {j : ℋ Job} {d : ℋ Route} {A : Audience} {f : ℋ LF} {r : ℋ Run}

section
variable (r : ℋ Run) (s : ℋ Socket) (k : ℋ ℤ) (x : ℋ Profile)

/-- Comparison at the fundamental only. -/
def Head : Prop :=
  ∀ p, Credit s p → K.Pays p (r.take s k 1 - x)

/-- Full comparison of actual take to fundamental prediction. -/
def Input : Prop :=
  ∀ p, Credit s p → K.TrPays p (r.take s k - fundamental x)

structure Sent : Prop where
  output : ∀ p, Debit s p → K.TrPays p (r.give s k - fundamental x)
  onward : Ev (s.cut = false) → Input r s k x

end

derive_ev Head, Input, Sent

variable {k : ℋ ℤ} {x y : ℋ Profile}

theorem Input.head (h : Input r s k x) : Head r s k x :=
  fun _ e => pays_fund (h _ e)

theorem Sent.pays (h : Sent r s k x) : K.TrPays (200*Ep.s) (r.give s k - fundamental x) :=
  h.output _ (.inl le_rfl)

theorem Sent.input (h : Sent r s k x) (hs : Ev (s.cut = false) := by exact Ev.all rfl) :
    Input r s k x :=
  h.onward hs

theorem Sent.head (h : Sent r s k x) (hs : Ev (s.cut = false) := by exact Ev.all rfl) :
    Head r s k x :=
  (h.input hs).head

theorem Sent.mk_supply (hr : Exec 0.051 r) (hs : Live s) (hz : Ev s.zone.Supply)
    (hp : ∀ p, Debit s p → K.TrPays p (r.give s k - fundamental x)) :
    Sent r s k x := by
  refine ⟨hp, fun e p h => ?_⟩
  refine (hp p (.inr ⟨h, e⟩)).of_similar ((hr.join hs ?_ k).symm.sub .refl)
  evt [e, hz]
  simp only [Socket.Open, e, Bool.false_eq_true, false_or, not_and]
  rintro h
  rw [h] at hz
  cases hz <;> contradiction

omit [Epoch] in
theorem tr_compare {p : ℝ} {u : ℋ HTrace}
    (h : K.TrPays p (u - fundamental x)) (e : K.Pays p (x-y)) :
    K.TrPays p (u - fundamental y) := by
  apply (h.add e.fundamental).congr
  evt []
  rw [fundamental_sub, sub_add_sub_cancel]

theorem Input.change (h : Input r s k x) (e : K.Pays (300*Ep.s) (x-y)) :
    Input r s k y :=
  fun _ c => tr_compare (h _ c) (e.mono c.hi)

theorem Sent.change [Ladder] (h : Sent r s k x) (e : K.Pays (300*Ep.s) (x-y)) :
    Sent r s k y :=
  ⟨fun _ d => tr_compare (h.output _ d) (e.mono d.hi), fun g => (h.onward g).change e⟩

/-! ## High-accuracy route comparison -/

open Relay in
theorem account_line [Ep.Designed] [Ladder] {L : ℋ Line} (H : ActiveLine L)
    (d : Debit L.output p) : Credit L.input (p + lineLoss) := by
  have step (n : ℕ) (h : Index L (n+1)) (d : Debit (L.station (n+1)) p) :
      Credit (L.station n) (p + lineLoss) :=
    (Debit.back (H.hop h.lt).gate (leaf_in _ 0) (hlink _) d :)
  have many (n : ℕ) (h : Index L (n+1))
      (d : Debit (L.station (n+1)) p) : Credit L.input (p + lineLoss) := by
    induction n with
    | zero => exact step 0 h d
    | succ n ih =>
      have c' : Credit (L.station (n+1)) p := by
        obtain ⟨t, ht, le⟩ := step _ h d
        exact ⟨t, ht, le_trans (by price only) le⟩
      have nc := h.lt.mono fun hn => L.station_ne_cut (Nat.succ_pos _) hn
      exact ih h.pred (.inr ⟨c', nc⟩)
  have P : Stocked L := ⟨H.pass, H.installed⟩
  obtain ⟨n, e, hn⟩ := P.last
  have ho : Ev (L.output = L.station (n+1)) := by
    evt [e, P.output] with e p
    rw [← e]
    exact p.symm
  evrw [ho] at d
  exact many n hn d

theorem supplied (h : Ev (Signal s)) : Ev s.zone.Supply :=
  h.mono fun h => .inr h.zone

variable [lad : Ladder] [shop : Shop]

open Relay in
private theorem line_sent {L : ℋ Line} (H : ActiveLine L)
    (hs : Ev (Signal L.input)) (ho : Ev (Signal L.output))
    (b : HasBank L.layout L.program r)
    {c : ℝ} (hx : K.Rapid topCap c x)
    (i : Input r L.input k x) :
    Sent r L.output (k+L.ticks) (L.transfer r.lf k x) := by
  have live := H.installed.gives
    (H.pass.build.wiring.mono fun w => w.output (Multiset.mem_singleton_self _))
  refine .mk_supply b.exec live (supplied ho) fun p d => ?_
  have P : Stocked L := ⟨H.pass, H.installed⟩
  have real := (b.exec.take (H.hop P.count).live k).real
  have bump := account_line H d
  have le : p + lineLoss ≤ U := bump.hi.trans (by price)
  have move := (H.transport k).approx (light_bank b.good)
    (P.input_allowed k b) real hx
    (hs.mono fun s => le.trans s.price.1) (ho.mono fun s => le.trans s.price.1) (i _ bump)
  rw [add_sub_cancel_right] at move
  exact move.of_similar ((H.sent b k).symm.sub .refl)

theorem Route.Armed.send (H : Route.Armed A d)
    (hr : A.allows r) {c : ℝ} (hx : K.Rapid topCap c x)
    (i : Input r d.src.socket k x) :
    Sent r d.dst.socket (k+d.ticks) (d.line.transfer r.lf k x) :=
  line_sent H.active H.src.signal H.dst.signal (H.plays hr) hx i

/-! ## High-accuracy job comparison -/

namespace Job

def src (j : Job) (a : Addr) (i : Fin 3) : Socket := j.socket (j.shape.leaf a i)
def dst (j : Job) (a : Addr) : Socket := j.out (j.shape.out a)

/-- Actual-input crude bare term (one row). -/
def played [Cur] (j : Job) (r : Run) (k : ℤ) (a : Addr) (n : ℤ) : Profile :=
  j.gate.gain a • j.gate.rawBare r.lf k a n ((j.gate.recipe.row a).read n (r.input j.gate k))

/-- Candidate for the output produced by one row; priced, before
any demodulation. -/
structure Ticket (j : ℋ Job) (r : ℋ Run) (k : ℋ ℤ) (a : ℋ Addr) (x : ℋ Profile) : Prop where
  low {p : ℝ} : Debit (j.dst a) p → K.Pays p (j.played r k a 1 - x)
  high (n : ℋ ℤ) : Ep.Tone n →
    Ev (n ≠ 1) → Ev (n ≠ -1) → K.Pays (300*Ep.s) (j.played r k a n)

derive_ev Ticket

variable {a b : ℋ Addr}

omit lad shop in
theorem link (hb : Ev (b ∈ j.shape.outs)) : Ev (b ∈ j.gate.links) := by
  simpa only [links]

namespace Armed

variable (H : Job.Armed A j) (hr : A.allows r)
include H

omit lad shop in
theorem out_signal (hb : Ev (b ∈ j.shape.outs)) : Ev (Signal (j.out b)) := by
  evt [hb, H.warm] with hb w
  exact w.out _ hb

include hr

theorem data (k : ℋ ℤ) : StepData 0.051 (-runBudget) j.gate r.lf (r.input j.gate k) :=
  ⟨H.board, le_rfl, by price, (A.exec hr).good,
    fun ha => ((A.exec hr).take (H.board.consumes ha) k).safe⟩

theorem bare (hb : Ev (b ∈ j.shape.outs)) (k : ℋ ℤ) {n : ℋ ℤ} (hn : Ep.Tone n) :
    K.Pays (300*Ep.s)
      (r.give (j.out b) (k+δ) n - ∑ a ∈ j.gate.rowsFor b, j.played r k a n) := by
  have hi : Ev (∀ a ∈ j.gate.ins, U ≤ (j.gate.consumes a).price) :=
    H.warm.mono fun w _ ha => (w.prices ha).2.2.1
  have ho : Ev (U ≤ (j.gate.sends b).price) :=
    (H.out_signal hb).mono fun h => h.price.1
  have raw := (Pricing.step H.board k (link hb)).bare (H.data hr k) hi ho hn
  have e := ((A.exec hr).eqn H.board k (link hb)).symm.similar n
  exact (raw.mono (by price)).of_similar (e.sub .refl)

/-- Settle all rows at a job output, in any enumeration. -/
theorem settle {ι : Type} [Fintype ι] {row : ℋ (ι → Addr)} {v : ℋ (ι → Profile)}
    (hb : Ev (b ∈ j.shape.outs))
    (sum : Ev (∀ f : Addr → Profile,
      ∑ a ∈ j.gate.rowsFor b, f a = ∑ i, f (row i)))
    (hm : ∀ i, Ev (j.shape.out (row i) = b))
    (row_ok : ∀ i, Ticket j r k (row i) (v i)) :
    Sent r (j.out b) (k+δ) (∑ i, v i) := by
  have live : Live (j.out b) := H.board.sends (link hb)
  refine .mk_supply (A.exec hr) live (supplied (H.out_signal hb)) fun p d => ?_
  have bnd := (A.exec hr).give live (k+δ)
  have z (i : ι) : Debit (j.dst (row i)) p := by
    have e : Ev (j.dst (row i) = j.out b) := (hm i).mono fun h => congrArg j.out h
    evrw [e]
    exact d
  refine near_fund bnd.safe bnd.real ?_ ?_
  · have e := Pays.sum Finset.univ (fun i _ => (row_ok i).low (z i))
    apply (((H.bare hr hb k .one).mono d.hi).add e).congr
    evt [sum]
    rw [sum (fun a => j.played r k a 1), Finset.sum_sub_distrib, sub_add_sub_cancel]
  · intro n hn hp hneg
    have e := Pays.sum Finset.univ (fun i _ => (row_ok i).high n hn hp hneg)
    apply (((H.bare hr hb k hn).add e).mono d.hi).congr
    evt [sum]
    rw [sum (fun a => j.played r k a n), sub_add_cancel]

theorem settle_one (ha : Ev (a ∈ j.shape.keys))
    (only : Ev (j.gate.rowsFor (j.shape.out a) = {a}))
    (ok : Ticket j r k a x) :
    Sent r (j.dst a) (k+δ) x := by
  have hb := ha.mono fun h => j.shape.out_mem h
  have sum : Ev (∀ f : Addr → Profile,
      ∑ c ∈ j.gate.rowsFor (j.shape.out a), f c = ∑ _ : Unit, f a) := by
    evt [only]
    simp [only]
  have s := H.settle hr (row := fun _ : Unit => a) (v := fun _ => x)
    hb sum (fun _ => Ev.all rfl) (fun _ => ok)
  simpa [dst] using s

end Armed

section
variable (j : Job) (a : Addr)

/-- Leaf address, unpacking the star row in fixed cubic order. -/
def leaf : Fin 3 → Addr := j.shape.leaf a

def pack {α : Type} (x : Fin 3 → α) (b : Addr) : α :=
  x (Function.invFun (j.leaf a) b)

def raw (j : Job) (a : Addr) : Far.Row := j.shape.row a

omit [Epoch] lad shop

theorem leaf_inj : Function.Injective (j.leaf a) :=
  j.shape.leaf_inj a

theorem leaf_mem (i : Fin 3) : j.leaf a i ∈ (j.raw a).inputs :=
  (j.raw a).leaf_mem i

theorem tone (i : Fin 3) (n : ℤ) :
    (j.raw a).tone n (j.leaf a i) = Far.sign i * n := by
  change (∑ k : Fin 3, if j.leaf a k = j.leaf a i then Far.sign k * n else 0) = _
  simp only [(j.leaf_inj a).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp] theorem pack_leaf {α : Type} (x : Fin 3 → α) (i : Fin 3) :
    j.pack a x (j.leaf a i) = x i :=
  congrArg x (Function.leftInverse_invFun (j.leaf_inj a) i)

end

omit [Epoch] lad shop in
theorem leaf_cases (hb : Ev (b ∈ (j.raw a).inputs)) :
    ∃ i : Fin 3, Ev (b = j.leaf a i) := by
  apply Ev.exists_finite.mp
  evt [hb]
  obtain ⟨i, e⟩ := ((j.raw a).mem_inputs _).mp hb
  exact ⟨i, e.symm⟩

structure Key (A : Audience) (j : ℋ Job) (a : ℋ Addr) : Prop extends Armed A j where
  mem : Ev (a ∈ j.shape.keys)

def act [Cur] (j : Job) (a : Addr) (f : LF) (k : ℤ) (x : Fin 3 → Profile) : Profile :=
  j.gate.gain a • j.gate.bare f k a (j.pack a x)

namespace Key

variable (H : Key A j a)
include H

section
omit lad shop

theorem ins (i : Fin 3) : Ev (j.leaf a i ∈ j.gate.ins) :=
  H.mem.mono fun h => j.shape.leaf_mem h i

theorem input (hb : Ev (b ∈ (j.raw a).inputs)) : Ev (b ∈ j.gate.ins) := by
  obtain ⟨i, e⟩ := leaf_cases hb
  evt [H.ins i, e] with h e
  rwa [e]

theorem out : Ev (j.shape.out a ∈ j.shape.outs) :=
  H.mem.mono fun h => j.shape.out_mem h

end

omit lad

theorem law : BareLaw j.gate a :=
  ScatterLaw.link H.board H.mem (link H.out)

theorem gain : K.Bd (rowSlack+1) (j.gate.gain a) :=
  Pricing.gain H.board H.mem (link H.out)

end Key

end Job

abbrev Wide (p : ℝ) := K.Rapid (E := X 3) (F := ER.Ten ℂ) topCap p

abbrev Working (f : ℋ LF) := Ep.LFGood 0.051 1.001 f

omit lad shop in
theorem Audience.working (hr : A.allows r) : Working r.lf :=
  (A.exec hr).good.mono le_rfl le_rfl (by norm_num)

namespace Job.Key
variable {a : ℋ Addr} (H : Job.Key A j a)
include H

open Ep.Zoom in
/-- High accuracy at all leaves passes through the fundamental-term
calculation. Here interpolate leaf inputs to use just plots and rough costs. -/
theorem lip (hf : Working f) (k : ℋ ℤ) {u v : ℋ (Addr → Profile)} {p : ℝ}
    (h : ∀ b : ℋ Addr, Ev (b ∈ (j.raw a).inputs) →
      Wide (-runBudget) (u b) ∧ Wide (-runBudget) (v b) ∧ K.Pays p (u b - v b)) :
    K.Pays (p - lineLoss) (j.gate.gain a • (j.gate.bare f k a u - j.gate.bare f k a v)) := by
  let W : ℋ (Addr → Profile) := K.val ^ max p 0 • (u - v)
  have hw (b : ℋ Addr) (hb : Ev (b ∈ (j.raw a).inputs)) : Wide (-runBudget) (W b) := by
    obtain ⟨hu, hv, he⟩ := h b hb
    rcases le_total 0 p with lo | lo
    · exact (((hu.sub hv).renew he).smul (K.pow_mag (max p 0)).bd).mono le_rfl (by price)
    · exact (hu.sub hv).smul_zero ((K.pow_mag (max p 0)).bd.mono (by price))
  let L : ℋ (ℝ → Addr → Profile) := line p u v
  have hl (t : ℋ ℝ) (ht : K.Bd 0 t) (b : ℋ Addr) (hb : Ev (b ∈ (j.raw a).inputs)) :
      Wide (-runBudget) (L t b) :=
    (h b hb).2.1.add ((hw b hb).smul_zero ht)
  have pl := H.law.bare.plots (m := .arc) (u := L) (fun _ _ => hf) k hl
    (fun y hy => Plot.const_bd (hf.bd.of_val y hy))
    (fun b hb => (Plots.const (h b hb).2.1.pays).add
      ((Plots.const (hw b hb).pays).smul (K.plot_id _)))
  have d : K.Pays (p - (4*runBudget + 1)) (j.gate.bare f k a u - j.gate.bare f k a v) := by
    intro x
    have b := difference (z := p) (pl x)
      (fun t h => (H.law.bare.rough hf k (u := L t) (.four (by price) (hl t h))).pays x)
    simp only [L, line_tiny, line_zero] at b
    exact b.mono (by price)
  exact (d.smul H.gain).mono (by price)

variable (hr : A.allows r) (k : ℋ ℤ)
include hr

omit lad in
theorem actual {b : ℋ Addr} (hb : Ev (b ∈ (j.raw a).inputs)) :
    TraceOK 0.051 (-runBudget) (r.input j.gate k b) :=
  (A.exec hr).take (H.board.consumes (H.input hb)) k

theorem head {x : ℋ (Fin 3 → Profile)}
    (hx : ∀ i, Wide (-runBudget) (x i))
    (hh : ∀ i, Head r (j.src a i) k (x i)) (d : Debit (j.dst a) p) :
    K.Pays p (j.played r k a 1 - j.act a r.lf k x) := by
  let u : ℋ (Addr → Profile) := fun b => r.input j.gate k b 1
  have g := Audience.working hr
  have e := (H.law.raw_to_bare_real g k (u := r.input j.gate k)
    (fun _ hb => ⟨_, (H.actual hr k hb).safe, (H.actual hr k hb).real⟩)).smul H.gain.modt
  have h := H.lip g k (u := u) (v := j.pack a x) (p := p + lineLoss) fun b hb => by
    refine ⟨(H.actual hr k hb).safe.rapid _, ?_⟩
    obtain ⟨i, f⟩ := leaf_cases hb
    evrw [f]
    simp only [pack_leaf]
    exact ⟨hx i, hh i _ (d.back H.board (H.ins i) (link H.out))⟩
  simp only [add_sub_cancel_right, smul_sub] at h
  exact h.of_similar (e.symm.sub .refl)

end Job.Key

namespace Job.Armed

variable {b : ℋ Addr} (H : Job.Armed A j) (hr : A.allows r) (hp : Ev (b ∈ j.pumps))
include H hr hp

theorem pump_tape :
    K.TSimilar (r.take (j.socket b)) ((j.source b).output r.lf) := by
  have hl : Live (j.socket b) :=
    H.board.consumes (hp.mono fun h => ((j.mem_pumps b).mp h).1)
  refine ((A.exec hr).join hl ?_).trans ((H.power hp).delivers (H.hears hr hp))
  evt [hp]
  obtain ⟨_, hc, hz⟩ := j.pump_data hp
  simp [Socket.Open, hc, hz]

theorem pump_head (k : ℋ ℤ) : Head r (j.socket b) k ((j.source b).output r.lf k 1) :=
  fun p _ => ((H.pump_tape hr hp k).similar 1).vanish.pays p

theorem pump_high (k : ℋ ℤ) (n : ℋ ℤ) (hn : Ev (n ≠ 1 ∧ n ≠ -1)) :
    K.Pays (320*Ep.s) (r.input j.gate k b n) := by
  have pred := (H.power hp).high (H.plays hr).good (320*Ep.s)
    (by
      evt [H.warm, hp] with w hp
      have h := (w.prices (((j.mem_pumps b).mp hp).1)).2.2.1
      price)
    k n hn
  exact pred.of_similar ((H.pump_tape hr hp k).symm.similar n)

end Job.Armed

omit [Epoch] lad shop in
theorem cost_one {r : ℋ Far.Row} {P : (ℋ Addr) → ℝ → Prop}
    {c p : ℝ} (hp : p ≤ 0) (h : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → P i p)
    {s : ℋ Addr} (hs : Ev (s ∈ r.inputs)) (k : ∀ i : ℋ Addr, Ev (i = s) → P i c) :
    RowCost r (c+3*p) P := by
  refine ⟨fun i => (if i = s then c-p else 0) + p, ?_, ?_⟩
  · evt [hs]
    rintro (h | h) <;>
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hs, ite_true,
        Finset.sum_const, h, nsmul_eq_mul] <;> push_cast <;> linarith only [hp]
  · intro i hi
    by_cases e : Ev (i = s)
    · exact ⟨c, by evt [e]; rw [ite_eq_left e, sub_add_cancel], k i e⟩
    · exact ⟨p, by evt [Ev.not_iff.mpr e] with g; rw [ite_eq_right g, zero_add], h i hi⟩

namespace Job.Key
variable {a : ℋ Addr} (H : Job.Key A j a) (hr : A.allows r) (k : ℋ ℤ)
include H hr

theorem high {i : Fin 3} (hp : Ev (j.leaf a i ∈ j.pumps))
    (n : ℋ ℤ) (hn : Ep.Tone n) (pos : Ev (n ≠ 1)) (neg : Ev (n ≠ -1)) :
    K.Pays (300*Ep.s) (j.played r k a n) := by
  let u : ℋ (Addr → Profile) := (j.raw a).read n (r.input j.gate k)
  have pump : Wide (320*Ep.s) (u (j.leaf a i)) := by
    refine ((H.actual hr k (Ev.all (j.leaf_mem a i))).safe.rapid _).renew
      (H.pump_high hr hp k _ ?_)
    evt [pos, neg]
    rw [tone]
    have sg : Far.sign i = 1 ∨ Far.sign i = -1 := by fin_cases i <;> decide
    rcases sg with h | h
    · rw [h, one_mul]
      exact ⟨pos, neg⟩
    rw [h, neg_one_mul]
    omega
  have cost : RowCost (j.raw a) (320*Ep.s + 3*(-runBudget)) (fun b c => Wide c (u b)) := by
    refine cost_one (by price)
      (fun _ hb => (H.actual hr k hb).safe.rapid _) (Ev.all (j.leaf_mem a i)) ?_
    intro b e
    evrw [e]
    exact pump
  have high := H.law.rough (Audience.working hr) k hn (u := u) cost
  exact (high.pays.smul H.gain).mono (by price)

theorem ticket {i : Fin 3} (hp : Ev (j.leaf a i ∈ j.pumps))
    {x : ℋ (Fin 3 → Profile)}
    (hx : ∀ i, Wide (-runBudget) (x i))
    (hh : ∀ i, Head r (j.src a i) k (x i)) :
    Ticket j r k a (j.act a r.lf k x) where
  low := H.head hr k hx hh
  high := H.high hr k hp

end Job.Key

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
