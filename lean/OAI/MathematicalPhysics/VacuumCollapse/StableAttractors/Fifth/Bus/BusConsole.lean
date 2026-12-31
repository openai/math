module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusStem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitCommands
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Setting and reading the bus programs

Token payloads as functions of token output epoch. The collecting
gate applies the multiplier `Route.coeff` to one positive token; other
nontrivial payloads are supplied by Reset. We form a joint certified
program and prove execution restrictions at tokens and cables.

In a `Test` (mild LF), computing steps on that program through high
precision (`Test.sends`, `Test.single`). Replace tokens at the input by
their linear deliveries, then apply StepRule to recover bare contributions
at each tone. A positive token forces the non-fundamental tones to vanish
at that precision; on the positive fundamental, recover the selected
beat. `Test.compare` substitutes a comparison profile for the fundamental
taken on the signal leaf; `Test.nominal` further compares to the nominal
operation (LF 0, era 0), with cable analogue `Test.through`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Price

open Ep (K)

/-- Active installed token lines. -/
class Tokens [Epoch] : Prop where
  get (t : ℋ Token) : Token.Valid t → Installed t.layout → Token.Active t

section
variable [Epoch]

/-! ## Row payloads -/

namespace Calc

section
variable [Cur]

def multiplier (c : Calc) (R : Reply) (i : ℤ) (a : Addr) : ℂ :=
  if a = (c.beat a.tail).leaf 1 then
    (Route.ofKey a.tail).coeff R (i + outputLag)
  else 1

/-- Token payload at entry epoch of a computing node. -/
def pay (c : Calc) (R : Reply) (i : ℤ) : Payload :=
  match c with
  | .detect p => Ep.detPay p
  | .one s n => s.reset.pay n
  | .fan _ => fun a => (c.token a).unit
  | .collect _ => fun a => c.multiplier R i a • (c.token a).unit

theorem pay_period (c : Calc) {R : Reply} (h : Proper R) : Function.Periodic (c.pay R) Ep.B := by
  intro i
  cases c with
  | detect | one | fan => rfl
  | collect o =>
    funext a
    simp only [pay, multiplier, add_right_comm i Ep.B]
    rw [Route.coeff_period h]

theorem pay_mod (c : Calc) {R : Reply} (h : Proper R) (i : ℤ) :
    c.pay R (i % Ep.B) = c.pay R i := by
  have e : i % Ep.B = i - (i / Ep.B) • Ep.B := by
    rw [smul_eq_mul, mul_comm, Int.emod_def]
  rw [e, (pay_period c h).sub_zsmul_eq]

end

variable {c : ℋ Calc} {k : ℋ Addr} {sig : Option (Fin 3)}

theorem row_detect (p : ℋ Probe) (b : ℋ Bool) : Row (detect p) (Soft.key b) none :=
  ⟨.all (mem_detect _), .all (detect_key ..), .all rfl⟩

theorem row_one {s : ℋ Stream} (hs : Ev (s ∈ streams))
    {n : ℋ ℕ} (hn : Ev (n ∈ s.steps)) :
    Row (one s n) [] (some 2) :=
  ⟨(hs.and hn).mono (mem_one _ _).mpr, .all (Finset.mem_singleton_self _), .all rfl⟩

variable {a : ℋ Addr}

theorem Row.token (h : Row c k sig) {j : Fin 3} (hj : some j ≠ sig) :
    Ev ((c.beat k).leaf j ∈ c.tokens ∧ ((c.beat k).leaf j).tail = k) := by
  evt [h.key, h.slot] with hk hs
  exact token_leaf hk (by rwa [hs])

theorem token_row (hc : Ev (c ∈ calcs)) (ha : Ev (a ∈ c.tokens)) :
    ∃ (k : ℋ Addr) (sig : Option (Fin 3)) (j : Fin 3),
      Row c k sig ∧ some j ≠ sig ∧ Ev (a = (c.beat k).leaf j) := by
  obtain ⟨k, h⟩ := Ev.exists_iff.mp (ha.mono token_cover)
  obtain ⟨hk, h⟩ := Ev.and_iff.mp h
  obtain ⟨j, h⟩ := Ev.exists_finite.mp h
  obtain ⟨sig, hs⟩ := rowOf hc hk
  refine ⟨k, sig, j, hs, Ev.const_iff.mp ?_, (Ev.and_iff.mp h).2⟩
  evt [h, hs.slot] with h hs
  exact hs ▸ h.1

theorem token_active [Ladder] [Tokens] (hc : Ev (c ∈ calcs)) (ha : Ev (a ∈ c.tokens)) :
    Token.Active (c.token a) := by
  obtain ⟨hv, hi⟩ := Metadata.token hc ha
  exact Tokens.get _ hv hi

/-! ### Payload allowed on every row -/

/-- On a collector row the programmed payload at collecting epoch i
is obtained from unit payload by scaling token slot 1. -/
theorem pay_collect {r : ℋ Route} (hr : Route.Live r)
    {j : Fin 3} (hj : Ev (r.signal = j)) (R : ℋ Reply) (i : ℋ ℤ)
    (n : Fin 3) (hn : n ≠ j) :
    Ev ((collect r.dst).pay R i (r.sumBeat.leaf n) =
      (if n = 1 then r.coeff R (i+outputLag) else 1) •
        r.sumBeat.unitPay (r.sumBeat.leaf n)) := by
  have ht := (hr.collectRow hj).token (Option.some_inj.not.mpr hn)
  evt [ht]
  unfold Route.sumBeat
  simp only [pay, multiplier, ht.2, Route.decode, (Beat.leaf_inj _).eq_iff]
  rfl

variable [Seed] [Tokens] [Ladder] {R : ℋ Reply}

private theorem allowed_collect {r : ℋ Route} (hr : Route.Live r)
    {j : Fin 3} (hj : Ev (r.signal = j)) (hR : Valid R) (i : ℋ ℤ) :
    Beat.Allowed r.sumBeat (some j) ((collect r.dst).pay R i) := by
  intro n hn
  have h := hr.collectRow hj
  have ht : Token.Target 0 0 (r.sumBeat.unitPay (r.sumBeat.leaf n)) :=
    (token_active h.live ((h.token hn).mono And.left)).mask
  have hm : K.Bd (10^6) (if n = 1 then r.coeff R (i+outputLag) else 1) := by
    by_cases e : n = 1
    · simp only [e, ite_true]
      exact hr.coeff_bd hR _
    · simp only [ite_eq_right e]
      exact (K.const_bd (1 : ℂ)).mono (by norm_num)
  exact ((ht.smul hm).mono (by price) (by price)).congr
    ((pay_collect hr hj R i n (Option.some_inj.not.mp hn)).mono Eq.symm)

omit [Seed] [Tokens] [Ladder] in
/-- Five cases to check payload validity, with standard finite bounds on stream indices. -/
private theorem classify [Cur] (c : Calc) (k : Addr) (hc : c ∈ calcs)
    (hk : k ∈ c.shape.keys) :
    (∃ p b, c = detect p ∧ k = Soft.key b) ∨
    (∃ (s : Stream) (m : Fin (last-4)), c = one s (m.val+4) ∧ k = [] ∧ s ∈ streams) ∨
    (∃ p b, ∃ m : Fin 3, c = one (.head (.inr (p, b))) (m.val+1) ∧ k = []) ∨
    (∃ r ∈ routes, c = fan r.src ∧ k = r.key) ∨
    (∃ r ∈ routes, c = collect r.dst ∧ k = r.key) := by
  cases c with
  | detect p =>
    rw [detect_keys] at hk
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hk
    exact .inl ⟨_, _, rfl, rfl⟩
  | one s n =>
    right
    obtain ⟨hs, hn⟩ := (mem_one s n).mp hc
    have e : k = [] := Finset.mem_singleton.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    obtain h | h := le_or_gt 4 n
    · exact .inl ⟨s, ⟨n-4, by omega⟩, congrArg _ (Nat.sub_add_cancel h).symm, e, hs⟩
    · right; left
      cases s with
      | tail => exact (h.not_ge hlo).elim
      | head i =>
        rcases i with _ | ⟨p, b⟩
        · exact (h.not_ge hlo).elim
        · have : 1 ≤ n := hlo
          exact ⟨p, b, ⟨n-1, by omega⟩, congrArg _ (Nat.sub_add_cancel this).symm, e⟩
  | fan i =>
    right; right; right; left
    obtain ⟨r, h, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨e, rfl⟩ := mem_from.mp h
    exact ⟨_, e, rfl, rfl⟩
  | collect o =>
    right; right; right; right
    obtain ⟨r, h, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨e, rfl⟩ := mem_to.mp h
    exact ⟨_, e, rfl, rfl⟩

theorem Row.allowed (h : Row c k sig) (hR : Valid R) (i : ℋ ℤ) :
    Beat.Allowed (c.beat k) sig (c.pay R i) := by
  have step {c' : ℋ Calc} {k' : ℋ Addr} {sig' : Option (Fin 3)}
      (hc : Ev (c = c')) (hk : Ev (k = k')) (hs : Ev (c'.sig k' = sig'))
      (ha : Beat.Allowed (c'.beat k') sig' (c'.pay R i)) :
      Beat.Allowed (c.beat k) sig (c.pay R i) := by
    have e : sig = sig' := Ev.const_iff.mp (by
      evt [hc, hk, hs, h.slot] with hc hk hs ht
      rw [← ht, hc, hk, hs])
    rw [e]
    intro j hj
    apply (ha j hj).congr
    evt [hc, hk]
    rw [hc, hk]
  have w := (h.live.and h.key).mono fun ⟨hc, hk⟩ => classify c k hc hk
  simp only [Ev.or_iff, Ev.exists_finite, Ev.exists_iff, Ev.and_iff] at w
  rcases w with ⟨p, b, hc, hk⟩ | ⟨s, m, hc, hk, hs⟩ | ⟨p, b, m, hc, hk⟩ |
    ⟨r, hr, hc, hk⟩ | ⟨r, hr, hc, hk⟩
  · exact step hc hk (row_detect _ _).slot (Ep.DetectorOK.law p b).payload
  · exact step hc hk (.all rfl) ((stream_law hs).pay (m.val+4) (by omega))
  · exact step hc hk (.all rfl) ((Ep.DetectorOK.law p b).pay (m.val+1) (by omega))
  · have hg := Route.Live.fanRow hr
    exact step hc hk hg.slot (Beat.Operations.unit (hg.beat (b := true) (.all rfl)))
  · obtain ⟨_, hj⟩ := Ev.exists_const r.signal
    exact step hc hk (Route.Live.collectRow hr hj).slot (allowed_collect hr hj hR i)

theorem token_target (hR : Valid R) (hc : Ev (c ∈ calcs)) (ha : Ev (a ∈ c.tokens))
    (i : ℋ ℤ) :
    Token.Target (1.5 * Ep.q) Token.minimum (c.pay R i a) := by
  obtain ⟨k, s, j, h, hj, he⟩ := token_row hc ha
  exact (h.allowed hR i j hj).congr (he.mono fun e => congrArg _ e.symm)

end Calc

/-! ## Joint certification -/

section
variable [Cur]

def Calc.plan (c : Calc) (R : Reply) : Witness :=
  Witness.assemble c.tokens (fun a => (c.token a).layout)
    (fun a => (c.token a).program fun i => c.pay R i a)

def plan (R : Reply) : Node → Witness :=
  Sum.elim (fun c => c.plan R) (fun k => k.line.program)

def program (R : Reply) : Witness :=
  Witness.assemble nodes block (plan R)

end

section
variable {c : ℋ Calc} {a : ℋ Addr}

theorem cert_congr {L M : ℋ Layout} {u v : ℋ Witness}
    (h : Cert L u) (e : Ev (L = M)) (f : Ev (u = v)) :
    Cert M v :=
  Cert.cover fun _ hs _ =>
    ⟨L, u, e.mono Eq.le, by evt [e, hs]; rwa [e],
     f.mono fun e a b _ _ => congrFun (congrFun e.symm a) b, h⟩

variable {k : ℋ Cable}

theorem cable_cert [Seed] (hk : Ev (k ∈ cables)) : Cert k.line.layout k.line.program := by
  apply (Seed.cable hk).cert
  evt []
  intro ho
  have he : k.output.zone.Supply := ho.2
  rw [Cable.output_zone] at he
  rcases he with h | h <;> cases h

section
variable [Seed] [Ep.Designed] [Tokens] [Ladder] {R : ℋ Reply}

theorem calc_cert (hR : Valid R) (hc : Ev (c ∈ calcs)) :
    Cert c.layout (c.plan R) := by
  apply Cert.pair (l := c.supplies) (k := {c.gate}) _ _ .refl .refl
  · exact Cert.assemble (L := fun a => (c.token a).layout)
      (supplies_installed hc)
      fun _ ha => (Calc.token_active hc ha).cert
        (fun i => (Calc.token_target hR hc ha i).mono (by price) le_rfl)
  · apply Cert.empty
    evt [hc]
    intro s hs ho
    obtain ⟨g, hg, h⟩ := Layout.mem_gives.mp hs
    obtain rfl := Multiset.mem_singleton.mp hg
    obtain ⟨a, ha, rfl⟩ := Gate.mem_give.mp h
    cases (Calc.uncut hc ha).symm.trans ho.1

theorem program_cert (hR : Valid R) : Cert hardware (program R) := by
  apply Cert.assemble (L := block) hardware_installed
  intro n hn
  simp only [nodes, Finset.mem_disjSum, Ev.or_iff, Ev.exists_iff, Ev.and_iff] at hn
  rcases hn with ⟨c, hc, e⟩ | ⟨k, hk, e⟩
  · exact cert_congr (calc_cert hR hc)
      (e.mono (fun e => congrArg block e)) (e.mono (fun e => congrArg (plan R) e))
  · exact cert_congr (cable_cert hk)
      (e.mono (fun e => congrArg block e)) (e.mono (fun e => congrArg (plan R) e))

end

/-! ## Executions with this program -/

structure Enabled (R : ℋ Reply) (r : ℋ Run) : Prop where
  valid : Valid R
  supply : HasSupply hardware (program R) r

namespace Enabled

variable [Ep.Designed]
variable {R : ℋ Reply} {r : ℋ Run}

theorem block_supply (h : Enabled R r) {n : ℋ Node} (hn : Ev (n ∈ nodes)) :
    HasSupply (block n) (plan R n) r :=
  h.supply.sub
    (hn.mono fun hn => Finset.single_le_sum (f := block) (fun _ _ => zero_le) hn)
    (Stores.item (L := block) hardware_installed hn)

theorem cable [Ladder] (h : Enabled R r) (hk : Ev (k ∈ cables)) :
    HasBank k.line.layout k.line.program r :=
  (h.block_supply (hk.mono mem_cable.mpr)).toPrePlug.bank

theorem delivery [Seed] [Tokens] [Ladder] (h : Enabled R r) (hc : Ev (c ∈ calcs))
    (ha : Ev (a ∈ c.tokens)) :
    Token.Delivery (c.token a) (fun i => c.pay R i a) r := by
  have h₁ : HasSupply c.layout (c.plan R) r := h.block_supply (hc.mono mem_calc.mpr)
  have h₂ : HasSupply c.supplies (c.plan R) r :=
    h₁.sub (.all (Multiset.le_add_right _ _)) .refl
  exact (Calc.token_active hc ha).delivers
    (fun i => (Calc.token_target h.valid hc ha i).mono (by price) le_rfl)
    (h₂.sub (ha.mono fun ha => Finset.single_le_sum
        (f := fun a => (c.token a).layout) (fun _ _ => zero_le) ha)
      (Stores.item (L := fun a => (c.token a).layout) (supplies_installed hc) ha))

end Enabled

end

/-! ## Internal wires (not cuts)

These are not drive sockets as their IDs lie deeper in the address tree.
-/

structure Hidden (s : Socket) : Prop where
  uncut : s.cut = false
  deep : 2 < s.id.length
  zone : s.zone = .bus

theorem closed [Ep.Assembled] {s : ℋ Socket} (hl : Live s) (h : Ev (Hidden s)) :
    Ev (¬s.Open) := by
  evt [Ep.partition, hl, h] with p hl h
  rintro (hc | hd)
  · cases h.uncut.symm.trans hc
  obtain ⟨_, _, e⟩ := Ep.mem_driveList.mp (p.drive_iff.mpr ⟨hl, hd⟩)
  rw [← e] at h
  exact lt_irrefl 2 h.deep

theorem Wire.hidden (w : Wire) (h : w.slot.cut = false) : Hidden w.slot := by
  unfold Wire.slot at h ⊢
  split at h
  · cases h
  · exact ⟨h, show 2 < 4 from by decide, rfl⟩

theorem Calc.give_hidden [Cur] (c : Calc) (a : Addr) (h : (c.give a).cut = false) :
    Hidden (c.give a) := by
  cases c <;> exact Wire.hidden _ h

theorem Calc.token_hidden [Cur] (c : Calc) (a : Addr) : Hidden (c.token a).out :=
  ⟨rfl, show 2 < 6 from by decide, rfl⟩

theorem output_live {L : ℋ Relay.Line} (h : Relay.ActiveLine L) : Live L.output :=
  h.installed.gives (h.pass.build.wiring.mono fun hw => hw.output (Multiset.mem_singleton_self _))

theorem input_live [Ep.Designed] {L : ℋ Relay.Line} (h : Relay.ActiveLine L) : Live L.input := by
  evt [h.installed, h.pass.build.wiring, Ep.design_ok.wired] with hi hw w
  rw [← w.balance]
  obtain ⟨_, hg, hs⟩ := Layout.mem_takes.mp (hw.input (Multiset.mem_singleton_self _))
  exact Layout.mem_takes.mpr ⟨_, Multiset.mem_of_le hi hg, hs⟩

theorem floor [Ep.Designed] {s : ℋ Socket} (h : Live s) (hz : Ev (s.zone = .bus)) :
    Ev (200 * Ep.q * Ep.s ≤ s.price) := by
  evt [hz, h.emit] with hz he
  rw [hz] at he
  apply he.floor
  have := he.strong
  cases e : s.strong
  · rfl
  · cases this e

variable [Ep.Assembled] [Seed]
variable {r : ℋ Run} {R : ℋ Reply}

theorem branch_join (h : Enabled R r) {r' : ℋ Route} (hr : Route.Live r') :
    K.TSimilar (r.take r'.drain) (r.give r'.drain) := by
  have hl : Live r'.drain := output_live (Seed.cable (hr.mono mem_branch.mpr))
  exact h.supply.exec.join hl (closed hl (.all (Wire.hidden _ rfl)))

end

open Ep (q s)

section

/-! ## Approximation helpers -/

variable {x y z v : ℋ Profile} {u t w : ℋ HTrace} {d : ℝ}

theorem via (h : K.Pays d (x-y)) (f : K.Pays d (y-z)) :
    K.Pays d (x-z) :=
  (h.add f).congr (.all (sub_add_sub_cancel ..))

theorem tr_via (h : K.TrPays d (t-u)) (f : K.TrPays d (u-w)) :
    K.TrPays d (t-w) :=
  (h.add f).congr (.all (sub_add_sub_cancel ..))

/-- Trace through accuracy d sends v on fundamental (and star), nothing else. -/
def Sends (d : ℝ) (t : ℋ HTrace) (v : ℋ Profile) : Prop :=
  K.TrPays d (t - fundamental v)

namespace Sends

theorem one (h : Sends d t v) : K.Pays d (t 1 - v) :=
  Fifth.pays_fund h

theorem mono (h : Sends d t v) {d' : ℝ} (e : d' ≤ d) : Sends d' t v :=
  Scale.TrPays.mono h e

theorem weaken (h : Sends d t v) (e : K.Pays d (v-x)) : Sends d t x :=
  tr_via h (e.fundamental.congr (.all (fundamental_sub ..)))

theorem congr (h : Sends d t v) (ht : Ev (t = u)) (hv : Ev (v = x)) :
    Sends d u x :=
  Scale.TrPays.congr h (by evt [ht, hv]; rw [ht, hv])

end Sends

end

variable [Epoch]

/-- Base cost (external units) on our sup ball. -/
@[price_unfold] def disk : ℝ := Ep.uBudget - 10^7

abbrev Mild (f : ℋ LF) := Ep.LFGood (4*q) disk f

/-- Execution of the program with mild LF. -/
structure Test (R : ℋ Reply) (r : ℋ Run) : Prop extends Enabled R r where
  low : Mild r.lf

class Bench : Prop where
  assembly : Ep.Assembled
  seed : Seed
  tokens : Tokens
  scatter : ScatterLaw
  pricing : Pricing

attribute [instance] Bench.assembly Bench.seed Bench.tokens Bench.scatter Bench.pricing

theorem Mild.small [Ladder] {f : ℋ LF} (h : Mild f) :
    Ep.LFGood (4*q) 1.008 f :=
  h.mono le_rfl le_rfl (by price)

/-! ## Actual step through a computing gate -/

section
variable [Cur]

/-- Comparison step inputs: as in execution except linear tokens. -/
def Calc.test (c : Calc) (R : Reply) (r : Run) (i : ℤ) (a : Addr) : HTrace :=
  if a ∈ c.tokens then fundamental ((c.token a).linear r.lf i (c.pay R i a))
  else r.input c.gate i a

/-- Selected row contribution, with these comparison inputs. -/
def Calc.sel (c : Calc) (R : Reply) (r : Run) (i : ℤ) (k : Addr) : Profile :=
  (c.beat k).bare r.lf i (fun a => c.test R r i a 1)

end

local notation "topCap" => (0.051 - Ep.a)

namespace Test

variable [Ladder] [Bench] {R : ℋ Reply} {r : ℋ Run}
variable {c : ℋ Calc} {a : ℋ Addr}

/-- Each comparison input is admissible and close to actual, through
accuracy a fraction of the bus price. -/
theorem inputs (h : Test R r) (hc : Ev (c ∈ calcs)) (ha : Ev (a ∈ c.gate.ins)) (i : ℋ ℤ) :
    TraceOK 0.051 (-runBudget) (c.test R r i a) ∧
    K.TrPays (180*q*s) (r.input c.gate i a - c.test R r i a) := by
  have hl := (calc_gate hc).consumes ha
  by_cases ht : Ev (a ∈ c.tokens)
  case neg =>
    have e : Ev (c.test R r i a = r.input c.gate i a) :=
      (Ev.not_iff.mpr ht).mono fun hn => ite_eq_right hn
    exact ⟨(h.supply.exec.take hl i).congr (e.mono Eq.symm),
      Scale.TrPays.zero.congr (by evt [e]; rw [e, sub_self])⟩
  obtain ⟨k, sig, j, hr, hj, e⟩ := Calc.token_row hc ht
  obtain ⟨_, hg⟩ := hr.good
  have hsock := ht.mono Calc.token_out
  constructor
  · have hp := Beat.Operations.inputs hg (hr.allowed h.valid i) h.low.small i j hj
    have ho : TraceOK 0.051 (-runBudget)
        (fundamental ((c.beat k).inputs r.lf i (c.pay R i) ((c.beat k).leaf j))) :=
      ⟨safe_fundamental (hp.mono le_rfl (by price)), K.trReal_fundamental _⟩
    apply ho.congr
    evt [e, ht]
    rw [Calc.test, ite_eq_left ht, e]
    rfl
  · have hl' : Live (c.token a).out := by
      evt [hsock, hl]
      rwa [hsock]
    have hv : Dac.Low (4*q) := ⟨by price, by price⟩
    have hf : Dac.FullLF (4*q) r.lf :=
      h.low.mono le_rfl (by price) (by change -disk ≤ -(0.01*Ep.b); price)
    have h₁ := (h.delivery hc ht).linear hv hf i (floor hl' (.all rfl))
    have h₂ := h.supply.exec.join hl' (closed hl' (.all (Calc.token_hidden ..))) i
    apply ((tr_via (h₂.vanish.pays _) h₁).mono (show 180*q*s ≤ _ from by price)).congr
    evt [hsock, ht, h.valid.proper] with hs ht hp
    rw [hs, c.pay_mod hp]
    simp only [Calc.test, ht, ite_true]
    rfl

/-- At a computing step (read through storage to the next user), step Lipschitz
allows switching to comparison inputs; high input prices allow passing to bare rows. -/
theorem bare (h : Test R r) (hc : Ev (c ∈ calcs)) (ha : Ev (a ∈ c.gate.links)) (i : ℋ ℤ)
    {n : ℋ ℤ} (hn : Ep.Tone n) :
    K.Pays (150*q*s) (r.take (c.gate.sends a) (i+Ep.beatShift) n -
      c.gate.bareSum r.lf i (c.test R r i) a n) := by
  have hg := calc_gate hc
  have he := h.supply.exec
  have step := Pricing.step hg i ha
  have hl := hg.sends ha
  have hd : Ev (Hidden (c.gate.sends a)) := by
    evt [hc, ha]
    exact c.give_hidden _ (Calc.uncut hc ha)
  have readout := (he.join hl (closed hl hd) _).trans (he.eqn hg i ha)
  have h₁ : StepData 0.051 (-runBudget) c.gate r.lf (r.input c.gate i) :=
    ⟨hg, le_rfl, by price, he.good, fun hx => (he.take (hg.consumes hx) i).safe⟩
  have h₂ : StepData 0.051 (-runBudget) c.gate r.lf (c.test R r i) :=
    ⟨hg, le_rfl, by price, he.good, fun hx => (h.inputs hc hx i).1.safe⟩
  have close := step.lip h₁ h₂ (by simp only [sub_self]; intro y _; exact Gauge.Dom.zero)
    (fun _ hx => (h.inputs hc hx i).2)
  refine via (readout.vanish.pays _ n) ?_
  refine via ((close n).mono (by price)) ?_
  refine (step.bare h₂ ?_ (floor hl (hd.mono Hidden.zone)) hn).mono (by price)
  apply Ev.forall_iff.mpr
  intro x
  apply Ev.imp_iff.mpr
  intro hx
  exact floor (hg.consumes hx) (by evt [hc, hx]; exact Calc.input_zone hc hx)

end Test

namespace Calc.Row

variable {c : ℋ Calc} {k a : ℋ Addr} {sig : Option (Fin 3)}

theorem mem_input (h : Row c k sig) (ha : Ev (a ∈ (c.beat k).row.inputs)) :
    Ev (a ∈ c.gate.ins) := by
  evt [h.key, ha] with hk ha
  exact Finset.mem_biUnion.mpr ⟨k, hk, ha⟩

theorem leaf (h : Row c k sig) (j : Fin 3) : Ev ((c.beat k).leaf j ∈ c.gate.ins) :=
  h.mem_input (.all (Beat.leaf_mem _ _))

theorem law [Bench] [Ladder] (h : Row c k sig) : BareLaw c.gate k := by
  obtain ⟨_, hg⟩ := h.good
  exact ScatterLaw.link hg.onBoard hg.key hg.link

theorem gain [Bench] [Ladder] (h : Row c k sig) : K.Modt (c.gate.gain k) := by
  obtain ⟨_, hg⟩ := h.good
  exact ⟨_, Pricing.gain (calc_gate h.live) h.key hg.link⟩

/-- Row token locations in the comparison feed are exact fundamentals. -/
theorem mono_token (h : Row c k sig) {j : Fin 3} (hj : some j ≠ sig)
    (R : ℋ Reply) (r : ℋ Run) (i : ℋ ℤ) :
    Ev (c.test R r i ((c.beat k).leaf j) =
      fundamental ((c.beat k).inputs r.lf i (c.pay R i) ((c.beat k).leaf j))) :=
  (h.token hj).mono fun ht => ite_eq_left ht.1

end Calc.Row

namespace Test

variable [Ladder] [Bench] {R : ℋ Reply} {r : ℋ Run}
variable {c : ℋ Calc} {k a : ℋ Addr} {sig : Option (Fin 3)}

omit [Bench] in
theorem full (h : Test R r) : Ep.LFGood 0.051 1.001 r.lf :=
  h.low.mono le_rfl (by price) (by price)

theorem read_ok (h : Test R r) (hr : Calc.Row c k sig) (i n : ℋ ℤ) :
    Ep.LeafOK c.gate k topCap ((c.gate.recipe.row k).read n (c.test R r i)) :=
  fun _ ha => ⟨_, (h.inputs hr.live (hr.mem_input ha) i).1.safe.rapid _⟩

/-- Off the fundamental pair a positive token gives zero slot input,
killing the raw row by linearity. -/
private theorem off (h : Test R r) (hr : Calc.Row c k sig) (i : ℋ ℤ)
    {n : ℋ ℤ} (hn : Ep.Tone n) (hoff : Ev (n ≠ 1 ∧ n ≠ -1)) :
    K.Vanish (c.gate.gain k • c.gate.rawBare r.lf i k n
      ((c.gate.recipe.row k).read n (c.test R r i))) := by
  obtain ⟨j, hj, hsgn⟩ : ∃ j : Fin 3, some j ≠ sig ∧ Far.sign j = 1 := by
    by_cases he : some 0 = sig
    · exact ⟨1, by rw [← he]; decide, rfl⟩
    · exact ⟨0, he, rfl⟩
  apply Scale.Vanish.smul _ hr.gain
  have hok := h.read_ok hr i n
  have hleaf : Ev ((c.beat k).leaf j ∈ (c.gate.recipe.row k).inputs) :=
    .all (Beat.leaf_mem (c.beat k) j)
  have hp := (hr.law.raw hn).smul h.full i hok hok hleaf
    (z := 0) ⟨0, K.const_bd _⟩ (Scale.Similar.of_eq (by
      evt [hoff, hr.mono_token hj R r i] with hn e
      change c.test R r i _ ((c.beat k).row.tone n _) = _
      rw [e, Beat.tone_leaf, hsgn, one_mul, fundamental_of_ne _ hn.1 hn.2, zero_smul]))
    (fun _ _ _ => .refl)
  simpa only [Gate.inputScalar, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    zero_smul, sub_zero] using hp.vanish

private theorem first (h : Test R r) (hr : Calc.Row c k sig) (i : ℋ ℤ) :
    K.Similar (c.gate.gain k • c.gate.rawBare r.lf i k 1
      ((c.gate.recipe.row k).read 1 (c.test R r i))) (c.sel R r i k) := by
  have e := hr.law.raw_to_bare_real h.full i (u := c.test R r i) fun a ha =>
    let ok := (h.inputs hr.live (hr.mem_input ha) i).1
    ⟨_, ok.safe, ok.real⟩
  exact e.smul hr.gain

/-- Local computing node readout, accurate through a large bus power. -/
theorem sends (h : Test R r) (hc : Ev (c ∈ calcs)) (ha : Ev (a ∈ c.gate.links)) (i : ℋ ℤ) :
    Sends (150*q*s) (r.take (c.gate.sends a) (i+Ep.beatShift))
      (∑ k ∈ c.gate.rowsFor a, c.sel R r i k) := by
  have hg := calc_gate hc
  have row {k : ℋ Addr} (hk : Ev (k ∈ c.gate.rowsFor a)) : ∃ sig, Calc.Row c k sig :=
    Calc.rowOf hc (hk.mono fun hk => (Finset.mem_filter.mp hk).1)
  have hs : K.Modt ((c.gate.rowsFor a).card : ℋ ℝ) := by
    refine ⟨_, Scale.Bd.mono_left hg.valid.keys (.all ?_)⟩
    intro _
    simpa using Finset.card_le_card
      (show c.gate.rowsFor a ⊆ c.gate.recipe.keys from Finset.filter_subset ..)
  have ht := h.supply.exec.take (hg.sends ha) (i+Ep.beatShift)
  apply Fifth.near_fund ht.safe ht.real
  · apply via (h.bare hc ha i .one)
    apply Scale.Vanish.pays
    apply Scale.Similar.hsum hs
    intro k hk
    obtain ⟨_, hr⟩ := row hk
    exact h.first hr i
  · intro n hn hp hm
    have hz : K.Vanish (c.gate.bareSum r.lf i (c.test R r i) a n) := by
      apply Scale.Vanish.hsum hs
      intro k hk
      obtain ⟨_, hr⟩ := row hk
      exact h.off hr i hn (hp.and hm)
    exact ((h.bare hc ha i hn).add (hz.pays _)).congr (.all (sub_add_cancel ..))

/-- For outputs with a single row (all except collectors). -/
theorem single (h : Test R r) (hr : Calc.Row c k sig)
    {skt : ℋ Socket} (hout : Ev (OutputAt c k skt)) (i : ℋ ℤ) :
    Sends (150*q*s) (r.take skt (i+Ep.beatShift)) (c.sel R r i k) := by
  obtain ⟨_, hg⟩ := hr.good
  apply (h.sends hr.live hg.link i).congr
  · evt [hout]
    rw [← hout.output]; rfl
  · evt [hout]
    rw [hout.rows, Finset.sum_singleton]

/-! Reinterpret a selected contribution as a beat run, by congruence at the leaves. -/

private theorem replace (h : Test R r) (hr : Calc.Row c k sig) (i : ℋ ℤ)
    {v : ℋ (Addr → Profile)}
    (e : ∀ j : Fin 3, Ev (c.test R r i ((c.beat k).leaf j) 1 = v ((c.beat k).leaf j))) :
    K.Similar (c.sel R r i k) ((c.beat k).bare r.lf i v) := by
  let u : ℋ (Addr → Profile) := fun a => c.test R r i a 1
  have hok : Ep.LeafOK c.gate k topCap u :=
    fun _ ha => ⟨_, (h.inputs hr.live (hr.mem_input ha) i).1.safe.rapid 1⟩
  have he (a : ℋ Addr) (ha : Ev (a ∈ (c.beat k).row.inputs)) : Ev (u a = v a) := by
    obtain ⟨j, hj⟩ := Beat.leaf_cases ha
    evt [hj, e j] with hj e
    rw [← hj]
    exact e
  have hv : Ep.LeafOK c.gate k topCap v :=
    fun a ha => (hok a ha).imp fun _ hx => hx.congr (he a ha)
  have w := hr.law.bare.congr h.full i hok hv fun a ha => .of_eq (he a ha)
  exact w.smul hr.gain

theorem detect (h : Test R r) (hr : Calc.Row c k none) (i : ℋ ℤ) :
    K.Similar (c.sel R r i k) ((c.beat k).detect r.lf i (c.pay R i)) := by
  apply h.replace hr i
  intro j
  evt [hr.mono_token (j := j) (by simp) R r i] with e
  rw [e, fundamental_one]

private theorem run (h : Test R r) {j : Fin 3} (hr : Calc.Row c k (some j)) (i : ℋ ℤ) :
    K.Similar (c.sel R r i k) ((c.beat k).run r.lf i (c.pay R i) j
      (c.test R r i ((c.beat k).leaf j) 1)) := by
  apply h.replace hr i
  intro n
  by_cases e : n = j
  · subst n
    evt []
    rw [Function.update_self]
  evt [hr.mono_token (j := n) (Option.some_inj.not.mpr e) R r i] with ht
  rw [ht, fundamental_one, Function.update_of_ne ((Beat.leaf_inj _).ne e)]

theorem law (h : Test R r) {j : Fin 3} (hr : Calc.Row c k (some j)) (i : ℋ ℤ) :
    Beat.RunLaw (c.beat k) j (c.pay R i) := by
  obtain ⟨_, hg⟩ := hr.good
  exact Beat.Operations.run hg (hr.allowed h.valid i)

end Test

/-! ## Comparing stepwise to exact runs -/

theorem Beat.RunLaw.lip {b : ℋ Beat} {j : Fin 3} {pay : ℋ Payload}
    (l : Beat.RunLaw b j pay) {f : ℋ LF} (hf : Ep.LFGood (4*q) 1.008 f) (i : ℋ ℤ)
    {v w : ℋ Profile} {d d' e : ℝ}
    (hv : K.Rapid topCap d v) (hw : K.Rapid topCap d' w)
    (he : K.Pays e (v-w)) :
    K.Pays (e-10^9) (b.run f i pay j v - b.run f i pay j w) := by
  have hx := ((hv.mono le_rfl (min_le_left d d')).sub
    (hw.mono le_rfl (min_le_right d d'))).renew he
  apply via
  · have h := l.add hf i hx hw
    simp only [sub_add_cancel] at h
    exact h.vanish.pays _
  · exact (l.rough hf i hx).pays.congr (.all (add_sub_cancel_right ..).symm)

namespace Test
variable [Ladder] [Bench] {R : ℋ Reply} {r : ℋ Run} {c : ℋ Calc} {k : ℋ Addr}
variable {j : Fin 3} {v : ℋ Profile} {d e : ℝ}

/-- Signal hypothesis only required on the fundamental. -/
theorem compare (h : Test R r) (hr : Calc.Row c k (some j)) (i : ℋ ℤ)
    (hv : K.Rapid topCap d v) (he : e ≤ 150*q*s)
    (hs : K.Pays e (r.take ((c.beat k).input j) i 1 - v)) :
    K.Pays (e-10^9) (c.sel R r i k - (c.beat k).run r.lf i (c.pay R i) j v) := by
  obtain ⟨ok, approx⟩ := h.inputs hr.live (hr.leaf j) i
  refine via ((h.run hr i).vanish.pays _) ?_
  apply (h.law hr i).lip h.low.small i (ok.safe.rapid 1) hv
  exact via (((approx 1).mono (he.trans (by price))).neg.congr (.all (neg_sub ..))) hs

end Test

/-! ## Reverting to nominal LF and timing -/

section
omit [Epoch]

/-- Affine stretching factor on an arc. -/
def stretch [Cur] (d t : ℝ) := K.val ^ d * t

theorem stretch_hit [Cur] (d : ℝ) : stretch d (K.val ^ (-d)) = 1 := by
  rw [stretch, ← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero]

theorem stretch_zero [Cur] (d : ℝ) : stretch d 0 = 0 := mul_zero _

theorem stretch_bd (d : ℝ) {t : ℋ ℝ} (ht : K.PlotDom .arc t) :
    K.Bd d (stretch d t) :=
  ((K.pow_mag d).bd.mul ht).mono (add_zero d).le

theorem stretch_plot (d : ℝ) : K.Plot .arc (stretch d) :=
  (Scale.Plot.const ⟨_, (K.pow_mag d).bd⟩).mul (K.plot_id _)

theorem close_bd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℋ (ℝ → E)} (hp : K.Plot .arc F)
    {c d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ t : ℋ ℝ, K.PlotDom .arc t → K.Bd (-c) (F t)) :
    K.Bd (-(c+d)) (F (K.val ^ (-d)) - F 0) := by
  rw [neg_add]
  have h := (K.pow_mag (-d)).bd
  exact hp.lip hb (h.mono (neg_nonpos.mpr hd)) (K.const_bd 0)
    (by simp only [sub_zero]; exact h)

theorem close_pays {F : ℋ (ℝ → Profile)} (hp : K.Plots .arc F)
    {c d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ t : ℋ ℝ, K.PlotDom .arc t → K.Pays c (F t)) :
    K.Pays (c+d) (F (K.val ^ (-d)) - F 0) :=
  fun x => close_bd (hp x) hd (fun t ht => hb t ht x)

end

theorem stretch_lf {f : ℋ LF} {c x : ℝ} (hf : Ep.LFGood x c f)
    (d : ℝ) {t : ℋ ℝ} (ht : K.PlotDom .arc t) :
    Ep.LFGood x (c-d) (stretch d t • f) :=
  (hf.const_smul (stretch_bd d ht)).mono le_rfl le_rfl (by linarith only)

theorem stretch_lf_plot {f : ℋ LF} {c x : ℝ} (hf : Ep.LFGood x c f)
    (d : ℝ) : Ep.lfView.Plot .arc (fun t => stretch d t • f) :=
  fun y hy => (stretch_plot d).smul (.const ⟨_, hf.bd.of_val y hy⟩)

/-- Return to nominal LF, gaining b beyond the size bound. -/
theorem to_zero [Ladder] {f : ℋ LF} (hf : Mild f)
    {F : ℋ (LF → Profile)} {d : ℝ}
    (hd : ∀ g : ℋ LF, Ep.LFGood (4*q) 1.008 g → K.Pays d (F g))
    (hp : ∀ g : ℋ (ℝ → LF),
      (∀ t : ℋ ℝ, K.PlotDom .arc t → Ep.LFGood (4*q) 1.008 (g t)) →
      Ep.lfView.Plot .arc g → K.Plots .arc (fun t => F (g t))) :
    K.Pays (d+Ep.b) (F f - F 0) := by
  let g : ℋ (ℝ → LF) := fun t => stretch Ep.b t • f
  have hg (t : ℋ ℝ) (ht : K.PlotDom .arc t) : Ep.LFGood (4*q) 1.008 (g t) :=
    (stretch_lf hf _ ht).mono le_rfl le_rfl (by price)
  have h := close_pays (hp g hg (stretch_lf_plot hf _))
    (show 0 ≤ Ep.b from by price) (fun _ ht => hd _ (hg _ ht))
  simpa only [g, stretch_hit, stretch_zero, one_smul, zero_smul] using h

namespace Test

variable [Ladder] [Bench] {R : ℋ Reply} {r : ℋ Run} {v : ℋ Profile} {d e : ℝ}

/-- Tracking a small input versus a nominal path with slack at most b. -/
theorem nominal {c : ℋ Calc} {k : ℋ Addr} {j : Fin 3}
    (h : Test R r) (hr : Calc.Row c k (some j)) (i : ℋ ℤ)
    (hv : K.Rapid topCap d v) (he : e ≤ 150*q*s) (hg : e ≤ d+Ep.b)
    (hs : K.Pays e (r.take ((c.beat k).input j) i 1 - v)) :
    K.Pays (e-10^9) (c.sel R r i k - (c.beat k).run 0 0 (c.pay R i) j v) := by
  have l := h.law hr i
  have hz := to_zero h.low
    (F := fun f => (c.beat k).run f i (c.pay R i) j v)
    (fun _ hf => (l.rough hf i hv).pays)
    (fun _ hf hp => l.plots hf hp i (fun _ _ => hv) (.const hv.pays))
  exact via (h.compare hr i hv he hs)
    (via (hz.mono (by linarith only [hg])) ((l.nominal i hv).vanish.pays _))

theorem through {k : ℋ Cable} (h : Test R r) (hk : Ev (k ∈ cables)) (i : ℋ ℤ)
    (hv : K.Rapid topCap d v) (he : e ≤ 200*q*s) (hg : e ≤ d+Ep.b)
    (hs : Sends e (r.take k.input i) v) :
    Sends (e-lineLoss) (r.give k.output (i+k.ticks)) (k.nominal v) := by
  have light {f : ℋ LF} (hf : Ep.LFGood (4*q) 1.008 f) : Relay.Light Relay.topCap f :=
    hf.mono le_rfl (by price) (by price)
  have l := Seed.cable hk
  have hz := to_zero h.low (F := fun f => k.line.transfer f i v)
    (fun _ hf => ((l.propagate i).rapid (by price) le_rfl (light hf) hv).pays)
    (fun _ hf hp => (l.propagate i).plot (fun t ht => light (hf t ht))
      hp (fun _ _ => hv) (.const hv.pays))
  have hl := input_live l
  have ha := h.supply.exec.take hl i
  have p := (l.transport i).approx (light h.low.small)
    (ha.safe.mono le_rfl (by price)) ha.real hv
    ((floor hl (.all (Cable.input_zone _))).mono he.trans)
    ((floor (output_live l) (.all (Cable.output_zone _))).mono he.trans)
    hs
  exact Sends.weaken (tr_via ((l.sent (h.cable hk) i).vanish.pays _) p)
    (via (hz.mono (by linarith only [hg])) ((Cable.vary hk hv i).vanish.pays _))

end Test

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
