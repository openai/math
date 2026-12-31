module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantPrograms
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusSup -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFireAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGateProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelObstacle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthPelMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScoreAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelaySem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
-- Tuning (including private seedOK from CodeAPI) -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantSupply -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFExtension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScatter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGatePatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusCodeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Theorem

-- internal

/-!
# Programming the bus

A feedback memory-and-drive reply on specified detector readings and
memory inputs, implemented by the bus layout after tuning. This uses
a witness programming the tokens and pumps. The accuracy contract,
in the full plant with external cuts, includes both:

* The sharp test. Through required score the returned cuts are the
  scalar reply on these inputs, encoded.
* Low residual control on this part of the system.

After the setup and high-accuracy comparison in `Sup`, it remains
to prove the refined caps on lower-band inputs (`FineKit`).

Adapting Bus.1–3,5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Tactic.Generic
set_option autoImplicit false

-- begin internal

/-!
## Fine caps on bus execution

Proof of `FineKit`. If LF and memory cap allow, sharpen the
rough execution caps, on traces and residue at bus gates. Allow
arbitrarily small slack and error through high accuracy. For
traces use high-part cost as the invariant (`Sharp`).

* Coverage: every bus gate screen-compatible with **time**
  normal, every foreign input to it sufficiently regular. Foreign
  inputs use relay/master contracts and DAC output at the token
  leaf. The latter may need approximation, in the low range.
* Truncated step and induction through circuit depth. Improve cap
  using `GateTwist`. For the input family to this step we can
  furnish a single comparison feed: low-pass the actual input,
  below target cap.
* Residue. By `Pel.obstacle`, failure of improved cap on a root
  cell gives a normalized covector at some point (transport to
  gate Minkowski space). Pairs trivially with screen velocities;
  with *all* velocities if no contact near point. But nearby
  contact implies mask active there, so covector must be null.
  Contradiction.
-/

section
namespace Fifth.Bus

open scoped Accelerate FastAdditive
open Ep (K q s b)
variable [Epoch]

namespace Fine
open scoped Price VDom

/-- Actual execution (coarse cap), with lower-cap LF. -/
structure Session (y : ℝ) (R : ℋ Reply) (r : ℋ Run) : Prop extends Enabled R r where
  lower : 4 * q ≤ y
  upper : y ≤ 0.051
  lf : Ep.LFGood (y-q) (0.01*b) r.lf

/-- High-part cost for every cutoff above y. -/
def Sharp (y c : ℝ) (v : ℋ HTrace) : Prop :=
  ∀ z : ℝ, y < z → z ≤ 0.051 → High z c v

/-- Gate amenable to fine step; inputs crossing into zone already sharp. -/
structure Capable (y : ℝ) (r : ℋ Run) (g : ℋ Gate) : Prop where
  glide : Glide 0 g (X.cons 1 0)
  foreign {a : ℋ Addr} : Ev (a ∈ g.ins) → Ev ((g.consumes a).zone ≠ .bus) →
    ∀ i : ℋ ℤ, Sharp y (50*s) (r.input g i a)

variable {y : ℝ} {R : ℋ Reply} {r : ℋ Run} {g : ℋ Gate}

namespace Sharp

variable {c d : ℝ} {v w : ℋ HTrace}

theorem mono (h : Sharp y c v) (hle : d ≤ c) : Sharp y d v :=
  fun z hz hz' => (h z hz hz').mono hle

theorem congr (h : Sharp y c v) (e : Ev (v = w)) : Sharp y c w :=
  fun z hz hz' => (h z hz hz').congr e

theorem of_near (hy : Ep.a ≤ y) (hv : TraceOK 0.051 d v) {p : ℝ}
    (hw : TraceOK y p w) (e : K.TrPays c (v-w)) : Sharp y c v :=
  fun _ hz _ => High.move (hy.trans hz.le) hv hw e (High.below hw (hy.trans_lt hz) hz)

end Sharp

namespace Session

theorem base [Ladder] (h : Session y R r) : Ep.a ≤ y := by price [h.lower]

theorem input [Ep.Designed] (h : Session y R r) (hg : OnBoard g)
    (i : ℋ ℤ) {a : ℋ Addr} (ha : Ev (a ∈ g.ins)) :
    TraceOK 0.051 (-runBudget) (r.input g i a) :=
  h.supply.exec.take (hg.consumes ha) i

variable [Ladder] [Bench]

section Coverage

/-! ### Coverage -/

variable {c : ℋ Calc}

theorem computing (hg : OnBoard g) (hc : Ev (c ∈ calcs)) (e : Ev (g = c.gate)) :
    Capable y r g := by
  constructor
  · have hsc := hg.valid.screenOK
    refine ⟨hsc, ?_⟩
    intro k hk
    have hk' : Ev (k ∈ c.shape.keys) := by
      evt [e, hk]; rwa [e] at hk
    obtain ⟨_, hr⟩ := Calc.rowOf hc hk'
    obtain ⟨b, h⟩ := hr.good
    cases b
    · have hp : FlatPhase g k := by
        evt [e, h.flat rfl] with e hf
        rw [e]
        exact hf
      exact hp.slow.glideRow hsc
    · obtain ⟨u, v, hv, hp⟩ := (h.screened rfl).mismatch
      refine SingleScreen.glideRow ⟨hsc, u, v, hv, ?_⟩
      evt [e, hp]; rw [e]; exact hp
  · intro a ha he
    have hz : Ev ((g.consumes a).zone = .bus) := by
      evt [hc, e, ha]
      rw [e] at ha ⊢
      exact Calc.input_zone hc ha
    exact (Ev.not_iff.mp he hz).elim

/-- Foreign trace at DAC end of a token line. -/
theorem leaf (h : Session y R r) (hc : Ev (c ∈ calcs))
    {a : ℋ Addr} (ha : Ev (a ∈ c.tokens))
    (hl : Live (c.token a).leaf)
    (i : ℋ ℤ) :
    Sharp y (50*s) (r.take (c.token a).leaf i) := by
  have hd := h.delivery hc ha
  have hu := h.supply.exec.take hl i
  obtain hm | hm := le_total Ep.m (y - Ep.a)
  · have hok : Dac.High (y-Ep.a) := ⟨hm, by linarith only [h.upper]⟩
    have hf : Dac.FullLF (y-Ep.a) r.lf := h.lf.mono le_rfl (by price) le_rfl
    have hw := (hd.caps hok hf).1 i
    rw [sub_add_cancel] at hw
    exact fun _ hz _ => High.below hw (h.base.trans_lt hz) hz
  · have hok : Dac.Low (y-q) := ⟨by price [h.lower], by price⟩
    have hf : Dac.FullLF (y-q) r.lf := h.lf.mono le_rfl (by price) le_rfl
    have hs : Dac.SharpLF (y-q) r.lf := h.lf.mono le_rfl (by price) (by price)
    let j : ℋ ℤ := i + Token.ticks
    -- Index payload by epoch of final receipt; drive is still at launch.
    have ht := Calc.token_target h.valid hc ha (j % Ep.B)
    have hv := ((Calc.token_active hc ha).drive.fit hok hs j (by price) (by price) ht).fundamental
    have herr := hd.drive hok hf j
    dsimp [j] at herr
    simp only [add_sub_cancel_right] at herr
    have hv := hv.mono (show _ ≤ y - Ep.a from by price [h.lower]) le_rfl
    exact Sharp.of_near h.base hu ⟨hv.safe, hv.real⟩
      (herr.mono (by price))

open Relay

/-- Every hop is capable. Crossings are master pumps or line input. -/
theorem line (h : Session y R r) (hg : OnBoard g) (hz : Ev (g.zone = .bus))
    {L : ℋ Line} (active : ActiveLine L) (runs : HasBank L.layout L.program r)
    (clock : Ev (∀ n, (L.cfg n).τ = dt))
    (hop : Ev (∃ n < L.count, g = (L.hop n).gate))
    (first : Live L.input → Ev (L.input.zone ≠ .bus) →
      ∀ i : ℋ ℤ, Sharp y (50*s) (r.take L.input i)) :
    Capable y r g := by
  simp only [Ev.exists_iff, Ev.and_iff] at hop
  obtain ⟨n, hn, e⟩ := hop
  have hh := active.hop hn
  constructor
  · have hsc := hg.valid.screenOK
    refine ⟨hsc, ?_⟩
    intro k hk
    obtain ⟨u, v, hv, hp⟩ := (hh.pass.screen 0).mismatch
    refine SingleScreen.glideRow ⟨hsc, u, v, hv, ?_⟩
    evt [e, hk, hp, clock]
    rw [e, Hop.keys, Finset.mem_singleton] at hk
    have et : (L.hop n).cfg.τ = X.cons 1 0 := by
      change (L.cfg n).τ = _
      rw [clock]
      ext i
      fin_cases i <;> rfl
    rw [e, hk, hp, et]
  · intro a ha he i
    have ha' : Ev (a ∈ (L.hop n).gate.ins) := by evt [e, ha]; rwa [← e]
    simp only [Hop.mem_ins, Ev.or_iff, Ev.exists_finite] at ha'
    rcases ha' with ha' | ⟨j, hj⟩
    · have heq : Ev (g.consumes a = L.input) := by
        evt [ha', he, e, hz]
        rw [e, Hop.zone] at hz
        change (L.station (n+1)).zone = .bus at hz
        rw [Line.station_zone _ (Nat.succ_pos _)] at hz
        rw [e, ha', Hop.consumes_zero] at he ⊢
        change L.station n = L.input
        obtain hp | hp := Nat.eq_zero_or_pos n
        · rw [hp, Line.station_zero]
        · cases he ((L.station_zone hp).trans hz)
      have hi : Live L.input := by
        evt [hg.consumes ha, heq] with hl heq; rwa [← heq]
      apply (first hi (by evt [heq, he]; rwa [← heq]) i).congr
      evt [heq]; rw [← heq]; rfl
    · have hf := (hh.pump j).fit (show Master.Allowed 0 (y-Ep.a) from
        ⟨by price [h.lower], by price [h.upper], .inl rfl⟩)
        (h.lf.mono le_rfl (by price) (by price)) i
      refine Sharp.of_near h.base (h.input hg i ha) ⟨hf.safe, hf.real⟩ ?_
      have t := active.transit runs (i - L.elapsed n) hn (.all (Hop.leaf_mem _ (leg j)))
      simp only [sub_add_cancel, Hop.feed, bundle_leg] at t
      apply (t.vanish.pays _).congr
      evt [e, hj]
      rw [e, hj]

theorem capable (h : Session y R r)
    (hg : OnBoard g) (hz : Ev (g.zone = .bus)) :
    Capable y r g := by
  have hc : Ev ((∃ c ∈ calcs, g = c.gate ∨ ∃ a ∈ c.tokens, g ∈ (c.token a).layout) ∨
      (∃ k ∈ cables, g ∈ k.line.layout)) := by
    evt [Ep.in_bus hg hz] with hm
    rw [layout_eq, hardware] at hm
    obtain ⟨c | k, ht, hg⟩ := Multiset.mem_sum.mp hm
    · left
      refine ⟨c, mem_calc.mp ht, ?_⟩
      change g ∈ c.supplies + {c.gate} at hg
      rcases Multiset.mem_add.mp hg with hg | hg
      · exact .inr (Multiset.mem_sum.mp hg)
      · exact .inl (Multiset.mem_singleton.mp hg)
    · exact .inr ⟨k, mem_cable.mp ht, hg⟩
  simp only [Ev.or_iff, Ev.exists_iff, Ev.and_iff] at hc
  rcases hc with ⟨c, hc, e | ⟨a, ha, hm⟩⟩ | ⟨k, hk, hm⟩
  · exact computing hg hc e
  · have act := Calc.token_active hc ha
    refine h.line hg hz act.chain (h.delivery hc ha).runs.toPrePlug.bank (.all fun _ => rfl)
      ?_ (fun hl _ => h.leaf hc ha hl)
    evt [hz, hm, act.pass.hops] with hz hm hp
    exact hp g hm (by rw [hz]; rintro (h | h) <;> cases h)
  · have act := Seed.cable hk
    refine h.line hg hz act (h.cable hk) (.all fun _ => rfl) ?_ ?_
    · evt [hz, hm, act.pass.nonBank] with hz hm hp
      exact hp g hm (by rw [hz]; nofun)
    · intro _ hi
      exact (Ev.not_iff.mp hi (.all (Cable.input_zone _))).elim

end Coverage

/-! ### Truncated step -/

def Aligned (y : ℝ) (r : ℋ Run) (g : ℋ Gate) (c : ℝ) : Prop :=
  ∀ a : ℋ Addr, Ev (a ∈ g.ins) → ∀ i : ℋ ℤ, Sharp y c (r.input g i a)

theorem align (h : Session y R r)
    (hg : OnBoard g) (hz : Ev (g.zone = .bus)) {c : ℝ} (hc : c ≤ 50*s)
    (bus : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → Ev ((g.consumes a).zone = .bus) →
      ∀ i : ℋ ℤ, Sharp y c (r.input g i a)) :
    Aligned y r g c := by
  intro a ha i
  by_cases he : Ev ((g.consumes a).zone = .bus)
  · exact bus a ha he i
  · exact ((h.capable hg hz).foreign ha (Ev.not_iff.mpr he) i).mono hc

theorem rough (h : Session y R r) (hg : OnBoard g) (i : ℋ ℤ) :
    StepData 0.051 (-runBudget) g r.lf (r.input g i) :=
  ⟨hg, le_rfl, by price, h.supply.exec.good, fun ha => (h.input hg i ha).safe⟩

variable [Ep.GateTwist]

/-- Feed approximation and gate twist at improved cap. -/
theorem finer (h : Session y R r) (hg : OnBoard g) (hz : Ev (g.zone = .bus))
    {c : ℝ} (hi : Aligned y r g c) (i : ℋ ℤ)
    {x : ℝ} (hx : y < x) (hu : x ≤ 0.051) :
    ∃ u : ℋ Ep.Feed,
      StepData 0.051 (-runBudget) g r.lf u ∧
      Ep.GateCapLaw x g r.lf u (X.cons 1 0) i ∧
      (∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrReal (u a)) ∧
      (∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrPays c (r.input g i a - u a)) := by
  let u : ℋ Ep.Feed := fun a => Ep.trLow x (r.input g i a)
  have hb := h.base.trans hx.le
  have ok (a : ℋ Addr) (ha : Ev (a ∈ g.ins)) : TraceOK x (-runBudget) (u a) :=
    Ep.trLow_ok (h.input hg i ha) hb
  refine ⟨u, ⟨hg, le_rfl, by price, h.supply.exec.good, fun ha => ((ok _ ha).mono hu le_rfl).safe⟩,
    ?_, fun a ha => (ok a ha).real, fun a ha => hi a ha i x hx hu⟩
  have hd : StepData x (-runBudget) g r.lf u :=
    ⟨hg, hu, by price, h.lf.mono le_rfl (by price) (by price), fun ha => (ok _ ha).safe⟩
  exact Ep.GateTwist.cap hd ⟨hb, .inl (by price [h.lower])⟩
    ((h.capable hg hz).glide.mono (by price)) i

/-- Push through the gate: intermediate cutoff between y and the tested z. -/
theorem out (h : Session y R r) (hg : OnBoard g) (hz : Ev (g.zone = .bus))
    {c : ℝ} (hi : Aligned y r g c) (i : ℋ ℤ)
    {a : ℋ Addr} (ha : Ev (a ∈ g.links)) :
    Sharp y (c-stepLoss) (r.output g i a) := by
  intro z hy hu
  obtain ⟨x, hx, hx'⟩ := exists_between hy
  obtain ⟨u, hd, law, re, near⟩ := h.finer hg hz hi i hx (hx'.le.trans hu)
  have p := Pricing.step hg i ha
  have ok : TraceOK x (8*(-runBudget)) (g.step r.lf i u a) :=
    ⟨law.cap_priced ha (p.safe hd h.supply.exec.cap (by price)), p.real hd re⟩
  have ha' := h.base.trans_lt hy
  refine High.move ha'.le (h.supply.exec.give (hg.sends ha) _) ok ?_ (High.below ok ha' hx')
  exact tr_via ((h.supply.exec.eqn hg i ha).vanish.pays _)
    (p.lip (h.rough hg i) hd (by simp only [sub_self]; intro y _; exact Gauge.Dom.zero) near)

/-! ### Induction -/

def margin (n : ℕ) : ℝ := 50*s - n*stepLoss

omit [Bench] [Ep.GateTwist] in
theorem margins (n : ℕ) (hn : n ≤ depthMax+1) : 40*s ≤ margin n ∧ margin n ≤ 50*s := by
  have hn' : (n:ℝ) ≤ depthMax+1 := by exact_mod_cast hn
  unfold margin
  constructor
  · have := mul_le_mul_of_nonneg_right hn' (show 0 ≤ stepLoss from by price)
    price
  · exact sub_le_self _ (mul_nonneg (by positivity) (by price))

structure Settled (y : ℝ) (r : ℋ Run) : Prop where
  give (o : ℋ Socket) : Live o → Ev (o.zone = .bus) →
    ∀ i : ℋ ℤ, Sharp y (40*s) (r.give o i)
  inputs {g : ℋ Gate} : OnBoard g → Ev (g.zone = .bus) → Aligned y r g (40*s)

theorem settle (h : Session y R r)
    (base : ∀ o : ℋ Socket, OpenSocket o → Ev (o.zone = .bus) →
      ∀ i : ℋ ℤ, Sharp y (50*s) (r.take o i)) :
    Settled y r := by
  let P (T : ℋ (Socket → Tape)) (n : ℕ) (o : ℋ Socket) :=
    Ev (o.zone = .bus) → ∀ i : ℋ ℤ, Sharp y (margin n) (T o i)
  refine (Installed.all.progress (P r.take) (P r.give) ?_ ?_ ?_).elim ?finish
  case finish =>
    intro ht hg
    constructor
    · exact fun o ho hz i => (hg o ho hz i).mono (margins _ le_rfl).1
    · intro g hg' hz
      apply h.align hg' hz (by price)
      exact fun _ ha e i =>
        (ht _ (hg'.consumes ha).taken e i).mono (margins _ (Nat.le_succ _)).1
  · intro n hn o hb hz i
    exact (base o (Boundary.whole.mp hb) hz i).mono (margins n (by omega)).2
  · intro n hn g hg ih a ha o he hz i
    change OnBoard g at hg
    have hz' : Ev (g.zone = .bus) := by
      evt [hg.discipline, ha, he, hz] with d ha he hz
      rw [← (d.output _ ha).zone, he, hz]
    have hi := h.align hg hz' (margins n (by omega)).2 ih
    have hs := h.out hg hz' hi (i-g.shift a) ha
    rw [show margin (n+1) = margin n-stepLoss by unfold margin; push_cast; ring]
    apply hs.congr
    evt [he]; rw [Run.output, he, sub_add_cancel]
  · intro n _ o _ ho hc hs hz i z hz₀ hz₁
    exact High.move (h.base.trans hz₀.le)
      (h.supply.exec.take ho i) (h.supply.exec.give ho i)
      ((h.supply.exec.join ho hc i).vanish.pays _) (hs hz i z hz₀ hz₁)

end Session

/-! ### Residue -/

open Ep (Cell Pel LFRun GateCapLaw)

omit [Epoch] in
/-- Trial velocity: nonzero pairing, spatial in the active case. -/
private theorem trial (N : ℋ (X 4)) (active : Prop) (mag : K.Mag 0 N)
    (null : active → K.Fine 0 ((mink 3).bil N N)) :
    ∃ d : ℋ (X 4), K.Bd 0 d ∧
      (active → Ev (X.cons 1 0 ⬝ᵥ d = 0)) ∧ ¬ K.Fine 0 (N ⬝ᵥ d) := by
  have h : K.Lo 0 (N ⬝ᵥ N) := by
    have hl : K.Lo 0 (len N) := by vdom [mag, Ev.all (norm_le_len N)]
    simp only [← len_sq_dot]
    simpa using hl.pow 2
  by_cases ha : active
  · refine ⟨N + (mink 3).mv N, mag.1.add ?_, fun _ => ?_, ?_⟩
    · have hm : K.Bd 0 (mink 3) := by vdom []
      simpa only [add_zero] using hm.mv mag.1
    · evt []
      simp [Mat.mv, dotProduct, mink, Fin.sum_univ_succ]
    · simp only [dotProduct_add, ← Mat.bil_eq_dot]
      intro hf
      have w : K.Fine 0 (N ⬝ᵥ N) := (hf.sub (null ha)).congr (.all (add_sub_cancel_right ..))
      exact w (by simpa using h)
  · exact ⟨N, mag.1, fun a => (ha a).elim, by vdom [h]⟩

variable [SupKit]

private theorem power [PriceCells] (hg : OnBoard g) (hz : Ev (g.zone = .bus)) (c : ℋ Cell) :
    PowerLevel 0 g c := by
  have : Ladder := inferInstance
  apply PriceCells.floor hg
  evt [hz]
  rw [hz]
  simp only [Zone.floor]
  price

/-- Improve remainder cap on root cell. -/
theorem root_cap [PriceCells] [Ep.GatePatches] (hg : OnBoard g) (hz : Ev (g.zone = .bus))
    (i : ℋ ℤ) {u : ℋ Ep.Feed} {f : ℋ LF} (hd : StepData 0.051 (-runBudget) g f u)
    (hy : Ep.e ≤ y) (law : GateCapLaw y g f u (X.cons 1 0) i) :
    (Cell.view (Cell.gate g i)).Cap y (LFRun g f u (Cell.gate g i) .rem) := by
  have : Ladder := inferInstance
  let c : ℋ Cell := Cell.gate g i
  have hc : Ev c.Ok := by evt [hg]; exact Cell.gate_ok hg _
  have hz' : Ev (c.zone = .bus) := by
    evt [Ep.cellNet, hg, hz]
    exact (Cell.zone_gate hg i).trans hz
  have rule := PriceCells.cell hg hc (.all rfl)
  have cap (tag : Ep.FieldTag) (ht : tag.lowOnly) :=
    (rule.band hd ⟨by price, le_rfl⟩ (power hg hz c) ht).cap
  by_contra fail
  obtain ⟨x, v, P, h⟩ := Ep.Pel.obstacle (cap .driver trivial) (cap .rem trivial) hy fail
  obtain ⟨N, hN⟩ := h.flat hg
  obtain ⟨d, hb, dt, hf⟩ := trial N _ hN.mag hN.null
  refine hf (hN.tangent hb ?_)
  intro w hw dw
  refine law.gate_plot .rem hw ?_ ?_
  · vdom [hb, hN.lt]
  · intro hit
    have hc' := Ep.Pel.contact hg hw hit
    have active : Ep.Pel.Active c x := by
      -- Contact means w is close to the gate, thus mask is active
      -- on the whole aperture.
      intro z hz dz
      apply Cell.elMask_bus_center hz' (.all rfl) hz
      change K.Bd _ (w - c.loc) at hc'
      vdom [hc', dz, dw]
    evt [dt active] with e
    rw [dotProduct_smul, dotProduct_smul, e, smul_zero, smul_zero]

theorem bus_cell (c : ℋ Cell) (hc : Ev c.Ok) (hz : Ev (c.zone = .bus)) :
    ∃ g : ℋ Gate, OnBoard g ∧ Ev (g.zone = .bus) ∧ Ev (c.vertex = .gate g.addr) := by
  unfold OnBoard
  suffices h : Ev (∃ g ∈ Ep.layout, g.zone = .bus ∧ c.vertex = .gate g.addr) by
    simpa only [Ev.exists_iff, Ev.and_iff] using h
  evt [Ep.cellNet, hc, hz]
  have hv := hc.vertex
  unfold Cell.zone at hz
  cases e : c.vertex with
  | print => rw [e] at hz; cases hz
  | gate a =>
    rw [e] at hv hz
    obtain ⟨hg, ha⟩ := Layout.get_spec hv
    exact ⟨_, hg, hz, congrArg _ ha.symm⟩

/-- Improve cap (legs too) on the truncated step, getting the desired approximant. -/
theorem residue [Ep.GateTwist] [PriceCells] [Ep.GatePatches]
    (h : Session y R r) (hs : Session.Settled y r)
    {z : ℝ} (hy : y < z) (hu : z ≤ 0.051)
    (c : ℋ Cell) (hc : Ev c.Ok) (hz : Ev (c.zone = .bus)) :
    ∃ f : ℋ ER.TenF, (Cell.view c).Cap z f ∧
      (Cell.view c).Bd (-(10*s)) (r.residue c - f) := by
  have : Ladder := inferInstance
  obtain ⟨g, hg, hb, hv⟩ := bus_cell c hc hz
  obtain ⟨u, hd, law, _, hn⟩ := h.finer hg hb (hs.inputs hg hb) c.ep hy hu
  let re : ER.Ten ℂ →L[ℝ] ER.Ten ℝ :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  have hp : (Cell.view c).Cap z (LFRun g r.lf u c .rem) := by
    rcases Cell.gate_split hg hc hv with he | ⟨a, ha, he⟩
    · exact Cell.transfer_cap he (root_cap hg hb _ hd (by price [h.lower]) law)
    · exact Cell.transfer_cap he (law.leg_cap (by price [h.lower]) .rem ha)
  refine ⟨_, hp.map re, ?_⟩
  have err := (PriceCells.cell hg hc hv).lip (h.rough hg c.ep) hd
    (by simp only [sub_self]; intro _ _; exact Gauge.Dom.zero)
    hn (power hg hb c) (tag := .rem) trivial
  intro x hx
  apply ((err.mono (show _ ≤ -(10*s) from by price) x hx).clm re).congr
  evt [Run.journal_gate r hg hv] with he
  rw [Run.residue, he, Pi.sub_apply, map_sub]
  rfl

/-! ### Proof of FineKit -/

open Ep (Cuts plantRun jack used)

theorem jack_of_open {o : ℋ Socket} (ho : OpenSocket o) (hz : Ev (o.zone = .bus)) :
    ∃ j : ℋ Out, Ev (used j) ∧ Ev (o = jack j) := by
  suffices h : Ev (∃ j, used j ∧ o = jack j) by
    simpa only [Ev.exists_iff, Ev.and_iff] using h
  evt [Ep.partition, ho.1, ho.2, hz] with p hl ho hz
  rcases ho with h | h
  · rcases p.cut hl h with osc | hm
    · have e := osc.2
      rw [hz] at e
      rcases e with e | e <;> cases e
    · obtain ⟨j, hj⟩ := Ep.mem_memList.mp hm
      exact ⟨.inl j, trivial, hj.symm⟩
  · obtain ⟨j, hj, e⟩ := Ep.mem_driveList.mp (p.drive_iff.mpr ⟨hl, h⟩)
    exact ⟨.inr j, hj, e.symm⟩

theorem kit [PriceCells] [Ep.GatePatches] [Ep.GateTwist] : FineKit := by
  have : Ladder := inferInstance
  constructor
  intro R W h y hy f d hf hd z hz hu
  have a := hz.le.trans hu
  have ok := h.plant_ok (hf.mono le_rfl (by price) le_rfl)
    (d := d) (fun o i => (hd o i).mono a le_rfl)
  have s₀ : Session y R (plantRun W f d) := ⟨h.enabled ok, hy, a, hf⟩
  have s₁ : Session.Settled y (plantRun W f d) := by
    apply s₀.settle
    intro o ho hb i z hz _
    obtain ⟨j, hj, e⟩ := jack_of_open ho hb
    apply ((High.smul (e := 50*s) (High.below (hd j i) (s₀.base.trans_lt hz) hz)
      (K.pow_mag (-Ep.derating)).1).mono (by price)).congr
    evt [e, Ep.SupplyKit.jack_take W f d hj] with e ht
    rw [e, ht]
    rfl
  refine ⟨?_, residue s₀ s₁ hz hu⟩
  intro o i
  by_cases ho : Ev (used o)
  · have sh := s₁.give _ (Ep.SupplyKit.jack_open ho).1 (by evt []; cases o <;> rfl) i z hz hu
    apply ((sh.smul (K.pow_mag Ep.derating).1).mono (by price)).congr
    evt [ho]; rw [Run.reply, ite_eq_left ho]; rfl
  · apply (High.below (TraceOK.zero (c := 0)) (s₀.base.trans_lt hz) hz).congr
    evt [Ev.not_iff.mpr ho] with ho
    rw [Run.reply, ite_eq_right ho]; rfl

end Fine

end Fifth.Bus
end

/-! ## Tuning -/

namespace Fifth.Bus

theorem bench : Usually Bench := by
  generic e =>
    exact ⟨demand% Ep.assembled, demand% seedOK, ⟨demand% Token.active⟩, demand% scatterLaw,
      demand% pricing⟩

theorem supKit : Usually SupKit := by
  generic e =>
    have h := demand% Ep.rims
    refine ⟨demand% bench, demand% Ep.beamOK, demand% Ep.sensor_ok, demand% Ep.supplyKit,
      demand% Ep.bus_code, h.extLFKit, ?_⟩
    intro x
    exact h.work_reg (.all (show (55:ℝ) ∈ Ep.levels from ⟨by norm_num, by norm_num⟩))

end Fifth.Bus

-- end internal

/-! ## Main result -/

namespace Ep

open Fifth

public theorem busProgram : Usually (∀ R : ℋ Bus.Reply,
    Bus.Valid R → Reserved R → ∃ w : ℋ Witness, BusProgram R w) := /-impl-/ by
  generic e =>
    have : Bus.SupKit := demand% Bus.supKit
    have : Ep.GateTwist := demand% Ep.gateTwist
    have : Ep.GatePatches := demand% Ep.gatePatches
    have : PriceCells := demand% priceCells
    have : Bus.FineKit := Bus.Fine.kit
    exact fun R h hr => ⟨_, Bus.realization R h hr⟩

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
