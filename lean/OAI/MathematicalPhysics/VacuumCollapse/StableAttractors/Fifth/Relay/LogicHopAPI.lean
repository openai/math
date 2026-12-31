module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitActiveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriceCellsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitCommands
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitZoom
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.CircuitActive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelaySem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI

/-!
# Stocked relay hops

Setup and basic lemmas for propagation through relays.

* `Kit`: organize the proof in an epoch satisfying this package of hypotheses.
* Stock the pumps, yielding bank certificates for a hop/line. If the
  output isn't itself an oscillator cut, this gives complete certificates.
* Per-hop gate input data and plots.

See `Circuit.Active` for definitions. Used to establish `ActiveLine`; through-line estimates start in `Logic.Flow`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

open scoped EvRW
open Ep (K Feed RefTime)
open Scale
variable [Epoch]

/-! ## Setting -/

section

/-- Ingredients on an epoch for the deterministic calculations.
`Logic.Link` verifies this package on the tuned board. -/
class Kit : Prop extends Ep.Designed where
  pricing : Pricing
  cells : PriceCells
  firing : Firing
  master : Master.Solutions Master.supply
  gates : Ep.GateTwist
  relay : Ep.RelayTwist
  scatter : ScatterLaw
  split : Ep.SplitGood
  root (g : ℋ Gate) (i : ℋ ℤ) :
    (Ep.rootView (.gate g.addr) i).Sub Ep.lfView
  reg : Ep.Zoom.LFReg
  budget : 8 ^ maxCount * gainBudget ≤ lineBudget

attribute [scoped instance] Kit.pricing Kit.cells Kit.firing Kit.gates Kit.relay
  Kit.scatter Kit.split Kit.reg

end

-- Congruence library here for evrw calls in this subtree
-- (independent of other subtrees).

derive_ev Plot, Plots
derive_ev Pays, Vanish, Similar
derive_ev TrPays, TrVanish, TrSimilar, TrPlots, TrReal
derive_ev View.Band, Rapid, Ep.Safe
derive_ev Split, Fit
derive_ev Twists, TrTwists

/-! ## Stocking the pumps -/

open scoped Price

theorem HopPass.active [Kit] {h : ℋ Hop}
    (p : HopPass h) (i : Installed h.layout) :
    ActiveHop h := /-impl-/
  ⟨p, i, fun b => Kit.master (h.bankRegion b) _ _ (p.bank b) (i.sub (Ev.all (h.bank_le b)))⟩

namespace ActiveHop

variable {h : ℋ Hop} (H : ActiveHop h)
include H

theorem gate : OnBoard h.gate := H.installed.member (Ev.all h.gate_mem)

theorem banks : Installed (h.bank false + h.bank true) :=
  Installed.left H.installed

variable [Ep.Designed]

theorem stores (b : Bool) : Stores h.program (h.bank b) (h.source b) := by
  cases b
  · exact .left
  · exact .right H.banks

theorem has {r : ℋ Run} (hr : HasBank h.layout h.program r) (b : Bool) :
    HasBank (h.bank b) (h.source b) r :=
  hr.sub (Ev.all (h.bank_le b)) (H.stores b)

private theorem sources : Cert (h.bank false + h.bank true) h.program :=
  .union H.banks (H.pump false).cert (H.pump true).cert

theorem cert (hn : Ev (¬ h.output.Osc)) : Cert h.layout h.program := by
  refine Cert.pair H.sources (Cert.empty ?_) .refl .refl
  evt [hn]
  simpa [Layout.gives, Hop.give] using hn

theorem bank : PlugCert .bank h.layout h.program := by
  refine PlugCert.pair H.sources.bank (PlugCert.empty ?_) .refl .refl
  evt [H.pass.ends] with e
  simpa [Layout.gives, Hop.give] using fun _ => e.zone

end ActiveHop

/-- Preconditions for the active line theorem; given these and
`Kit`, the calculations along a line can start. -/
structure Stocked (L : ℋ Line) : Prop where
  pass : LinePass L
  installed : Installed L.layout

theorem hop_le {L : ℋ Line} {i : ℋ ℕ} (hi : Ev (i < L.count)) :
    Ev ((L.hop i).layout ≤ L.layout) :=
  hi.mono fun h => L.hop_le h

namespace Stocked
variable {L : ℋ Line} (P : Stocked L)
include P

theorem count : Ev (0 < L.count) :=
  P.pass.count.mono fun h => lt_of_lt_of_le (by decide) h.1

theorem output : Ev (L.station L.count = L.output) := P.count.mono L.station_last

theorem elapsed : Ev (L.elapsed L.count = L.ticks) := P.count.mono L.elapsed_last

variable [Kit]

theorem hop {i : ℋ ℕ} (hi : Ev (i < L.count)) : ActiveHop (L.hop i) :=
  (P.pass.hop i hi).active (P.installed.sub (hop_le hi))

theorem stores {i : ℋ ℕ} (hi : Ev (i < L.count)) :
    Stores L.program (L.hop i).layout (L.hop i).program := by
  unfold Line.program
  exact .item P.installed (hi.mono fun h => Finset.mem_range.mpr h)

theorem bank : PlugCert .bank L.layout L.program := by
  unfold Line.layout Line.program
  exact .assemble P.installed fun _ h => (P.hop (h.mono fun hi => Finset.mem_range.mp hi)).bank

theorem cert (hn : Ev (¬ L.output.Osc)) : Cert L.layout L.program := by
  unfold Line.layout Line.program
  refine .assemble P.installed fun i h => ?_
  have hi := h.mono fun hi => Finset.mem_range.mp hi
  apply (P.hop hi).cert
  evt [hi, hn]
  change ¬ (L.station i.succ).Osc
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with e | e
  · intro ho
    have := L.station_ne_cut (Nat.succ_pos i) e
    exact Bool.false_ne_true (this.symm.trans ho.1)
  · rw [e, L.station_last (Nat.zero_le i |>.trans_lt hi)]
    exact hn

end Stocked

/-- A standard station index. All prefixes have such an index
(`Stocked.index`; equality eventually). -/
@[expose] def Index (L : ℋ Line) (j : ℕ) := Ev (j ≤ L.count)

theorem Index.pred {L : ℋ Line} {j : ℕ} (h : Index L (j+1)) :
    Index L j :=
  Ev.mono h fun h => Nat.le_of_lt h

theorem Index.lt {L : ℋ Line} {j : ℕ} (h : Index L (j+1)) :
    Ev (j < L.count) := h

namespace Stocked
variable {L : ℋ Line} (P : Stocked L)
include P

theorem index_le {j : ℕ} (h : Index L j) : j ≤ maxCount := by
  apply Ev.const_iff.mp
  evt [h, P.pass.count] with h c
  exact h.trans c.2

theorem index {j : ℋ ℕ} (h : Ev (j ≤ L.count)) :
    ∃ i : ℕ, Ev (j = i) ∧ Index L i := by
  have : Ev (∃ i : Fin (maxCount + 1), j = i) := by
    evt [h, P.pass.count] with h c
    exact ⟨⟨j, Nat.lt_succ_of_le (h.trans c.2)⟩, rfl⟩
  obtain ⟨i, e⟩ := Ev.exists_finite.mp this
  exact ⟨i, e, by evt [e, h]; rwa [← e]⟩

theorem last : ∃ j : ℕ, Ev (L.count = j+1) ∧ Index L (j+1) := by
  obtain ⟨_ | j, hj, hv⟩ := P.index (j := L.count) (Ev.all le_rfl)
  · exact (Ev.not_iff.mp (P.count.mono fun h => h.ne') hj).elim
  · exact ⟨j, hj, hv⟩

end Stocked

/-! ## Domain and causality -/

@[expose] def FineWidth (d : ℝ) : Prop := 0 ≤ d ∧ d ≤ topCap

theorem FineWidth.cap {d : ℝ} (hd : FineWidth d) : d + Ep.a ≤ 0.051 :=
  le_sub_iff_add_le.mp hd.2

theorem topAdd : topCap + Ep.a = 0.051 := sub_add_cancel _ _

theorem top_fin [Ladder] : FineWidth topCap := ⟨by price, le_rfl⟩

theorem top_work [Ladder] : WorkCap 0.051 := ⟨by price, le_rfl⟩

theorem FineWidth.allowed {d : ℝ} (hd : FineWidth d) : Master.Allowed 0 d :=
  ⟨hd.1, hd.cap, Or.inl rfl⟩

variable {d d' : ℝ} {f f' : ℋ LF}

theorem Light.weaken (hf : Light d f) (hd : d ≤ d') : Light d' f :=
  hf.mono le_rfl (add_le_add_left hd _) le_rfl

theorem Light.good (hf : Light d f) : Ep.LFGood (d + Ep.a) 1.004 f :=
  hf.mono le_rfl le_rfl (by norm_num)

theorem Light.bank (hf : Light topCap f) : Zone.bank.Good f :=
  hf.mono le_rfl topAdd.le le_rfl

theorem light_bank (hf : Zone.bank.Good f) : Light topCap f :=
  View.Band.mono hf le_rfl topAdd.ge le_rfl

theorem Light.goodTop (hf : Light topCap f) : Ep.LFGood 0.051 1.004 f :=
  hf.good.mono le_rfl topAdd.le le_rfl

variable {τ : RefTime}

theorem root_agrees [Kit] (he : τ.Agrees Ep.lfView f f') (g : ℋ Gate) (i : ℋ ℤ) :
    τ.Agrees (Ep.rootView (.gate g.addr) i) f f' :=
  he.mono fun x hx => (Kit.root g i x hx).1

theorem bank_agrees [Kit] (hf : Light topCap f) (hf' : Light topCap f')
    (he : τ.Agrees Ep.lfView f f') :
    Zone.bank.Agrees τ f f' :=
  fun g hg _ => Firing.agree hg hf.goodTop hf'.goodTop (root_agrees he g)

theorem here_agrees : RefTime.here.Agrees Ep.lfView f f := by
  apply Ep.RefTime.here_agrees.mpr
  intro x _
  simp only [sub_self]
  exact Negl.zero

theorem has_pred {k d : ℋ ℤ} (h : τ.has (Ep.mark (k+d))) (ht : Ev (1 ≤ Ep.delay d)) :
    τ.has (Ep.mark k) :=
  h.epoch (ht.mono fun t => le_add_of_nonneg_right
    (Ep.delay.strictMono.le_iff_le.mp (Ep.delay.zero.le.trans (zero_le_one.trans t))))

/-! ## Fine cap propagation (including priced DAC steps) -/

theorem data_top {x c : ℝ} {g : ℋ Gate} {u : ℋ Feed}
    (S : StepData x c g f u) : StepData 0.051 c g f u where
  gate := S.gate
  cap := le_rfl
  size := S.size
  lf := S.lf.mono le_rfl S.cap le_rfl
  input ha := (S.input ha).mono (sub_le_sub_right S.cap _) le_rfl

theorem cap_step [Ladder] [Kit] {x c : ℝ} {g : ℋ Gate} {u : ℋ Feed}
    (S : StepData x c g f u) (hr : Ep.TwistRange g x)
    {e : ℋ (X 4)} (he : Glide (x - Ep.a) g e)
    (k : ℋ ℤ) {a : ℋ Addr} (ha : Ev (a ∈ g.links))
    (hc : c ≤ -rowSlack) :
    Ep.Safe (x - Ep.a) (8 * c) (g.step f k u a) :=
  (Ep.GateTwist.cap S hr he k).cap_priced ha
    ((Pricing.step S.gate k ha).safe (data_top S) top_work hc)

/-! ## Relay gate structure -/

variable {h : ℋ Hop}

theorem leaf_cases {a : ℋ Addr} (ha : Ev (a ∈ h.gate.ins)) :
    Ev (a = leaf 0) ∨ ∃ i : Bool, Ev (a = leaf (leg i)) := by
  rw [← Ev.exists_finite, ← Ev.or_iff]
  exact ha.mono fun ha => (h.mem_ins a).mp ha

theorem hlink (h : ℋ Hop) : Ev (row.out ∈ h.gate.links) :=
  Ev.all h.out_mem

theorem leaf_in (h : ℋ Hop) (j : Fin 3) : Ev (leaf j ∈ h.gate.ins) :=
  Ev.all (h.leaf_mem j)

/-- Port-specific version for the relay gate. -/
theorem port_label {a : ℋ Addr} (_ha : Ev (a ∈ h.gate.ports)) :
    ∃ i : Far.RayId 3, Ev (h.gate.label a = h.cfg.P.atLeg i) :=
  -- Does not need membership for our extension of the labels to all Addr.
  Config.legLabel h.cfg a

namespace ActiveHop

variable (H : ActiveHop h)
include H

theorem screen (d : ℝ) : SingleScreen d h.gate [] h.cfg.τ := H.pass.screen d

theorem screenOK : ScreenOK h.gate h.cfg.τ := (H.screen 0).toScreenOK

theorem glide (d : ℝ) : Glide d h.gate h.cfg.τ := by
  refine ⟨H.screenOK, fun {k} hk => SingleScreen.glideRow ⟨H.screenOK, ?_⟩⟩
  have e : Ev (k = []) := by simpa only [Hop.keys, Finset.mem_singleton] using hk
  evrw [e]
  exact (H.screen d).mismatch

theorem link : RelayLink h.gate [] (leaf 0) := H.pass.link

theorem input_time {k : ℋ ℤ}
    (hk : τ.has (Ep.mark (k + h.ticks))) : τ.has (Ep.mark k) :=
  has_pred hk (H.pass.gate.discipline.mono fun d => (d.delay _ h.out_mem).1)

end ActiveHop

/-! ## Relay gate inputs -/

/-- Value in signal slot (leaf 0). -/
theorem Hop.feed_zero [Cur] (h : Hop) (f : LF) (k : ℤ) (v : HTrace) :
    h.feed f k v (leaf 0) = v := rfl

theorem Hop.feed_leg [Cur] (h : Hop) (f : LF) (k : ℤ) (v : HTrace) (i : Bool) :
    h.feed f k v (leaf (leg i)) = h.fuel i f k :=
  bundle_leg _ _ _

variable {u u' : ℋ HTrace} {c : ℝ}

namespace ActiveHop
variable (H : ActiveHop h) (k : ℋ ℤ)
include H

theorem fit_fuel (hd : FineWidth d) (hf : Light d f) (i : Bool) :
    FitTrace (h.pump i) 0 d 0 (h.fuel i f k) :=
  (H.pump i).fit hd.allowed hf k

theorem data (hd : FineWidth d) (hf : Light d f)
    (hu : Ep.Safe d c u) (hs : -stepBudget ≤ c) (hc : c ≤ -1) :
    StepData (d + Ep.a) c h.gate f (h.feed f k u) where
  gate := H.gate
  cap := hd.cap
  size := hs
  lf := hf.good
  input ha := by
    rw [add_sub_cancel_right]
    rcases leaf_cases ha with e | ⟨i, e⟩
    · evrw [e]
      exact hu
    · evrw [e]
      simp only [Hop.feed_leg]
      exact (H.fit_fuel k hd hf i).safe.mono le_rfl (by rwa [zero_sub])

theorem plots {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Light topCap (f t))
    (hp : Ep.lfView.Plot m f)
    {u : ℋ (ℝ → HTrace)} (hu : K.TrPlots m u)
    (a : ℋ Addr) (ha : Ev (a ∈ h.gate.ins)) :
    K.TrPlots m (fun t => h.feed (f t) k (u t) a) := by
  rcases leaf_cases ha with e | ⟨i, e⟩
  · evrw [e]
    exact hu
  · evrw [e]
    simp only [Hop.feed_leg]
    exact (H.pump i).plots (fun t ht => (hf t ht).bank) hp k

end ActiveHop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
