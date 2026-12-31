module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicStatic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicSharp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Hardware
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps

/-!
# Logic: executing the actual DAC plan

The bank certificate and semantics of any plan of routes and jobs (`Staged`).

Then, on the DAC machine (`UnitPlan`), the actual open return: run the whole
layout with this machine's bank prescribed and DAC return cut given as input.
Prove execution (including a determinacy property), causality, plotting and
rough price/width bounds. Also a reduction for the sharper price bounds: for
actual return at full cost it will suffice to compare at nominal LF.

See `Accuracy` for comparison principles that will be used to obtain precise
results on the machine.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped EvRW Price

open Scale
open Ep (K RefTime)
open Relay (topCap Light)
open scoped Relay

variable [Epoch]

/-- Setting for DAC semantics. -/
class Shop : Prop extends Relay.Kit, FitsGrating where
  bare : Ep.BareTwist

attribute [scoped instance] Shop.bare

/-! ## Programs and their restrictions -/

section
open scoped Classical
variable [Cur]

def Job.source (j : Job) (a : Addr) : Master.Supply :=
  Master.supply (j.bankRegion a) (j.socket a) (j.target a)

def Job.program (j : Job) : Witness :=
  Witness.assemble j.pumps j.bank (fun a => (j.source a).witness)

def Part.program : Part → Witness
  | .job j => j.program
  | .route d => d.line.program

def Plan.program (p : Plan) : Witness :=
  Witness.assemble p.toFinset Part.layout Part.program

theorem Plan.finite_le (p : Plan) : ∑ t ∈ p.toFinset, t.layout ≤ p.layout := by
  obtain ⟨q, h⟩ := exists_add_of_le (Multiset.dedup_le p)
  change layout p.dedup ≤ _
  rw [(congrArg layout h).trans (layout_add ..)]
  exact le_self_add

theorem Plan.part_le {p : Plan} {t : Part} (ht : t ∈ p) : t.layout ≤ p.layout :=
  Multiset.le_bind p ht

end

variable {j : ℋ Job} {d : ℋ Route} {p : ℋ Plan}

open scoped Classical in
theorem Plan.stores [Ep.Designed] {t : ℋ Part}
    (hi : Installed p.layout) (ht : Ev (t ∈ p)) :
    Stores p.program t.layout t.program :=
  Stores.item (hi.sub (Ev.all (finite_le _))) (ht.mono (by simp))

theorem Job.stores [Ep.Designed] {a : ℋ Addr} (hi : Installed j.layout) (ha : Ev (a ∈ j.pumps)) :
    Stores j.program (j.bank a) (j.source a).witness :=
  Stores.item (Installed.left hi) ha

theorem Plan.where_gate {g : ℋ Gate} (h : Ev (g ∈ p.layout)) :
    (∃ j : ℋ Job, Ev (.job j ∈ p) ∧ Ev (g ∈ j.layout)) ∨
    (∃ d : ℋ Route, Ev (.route d ∈ p) ∧ Ev (g ∈ d.line.layout)) := by
  suffices u : Ev ((∃ j : Job, .job j ∈ p ∧ g ∈ j.layout) ∨
      (∃ d : Route, .route d ∈ p ∧ g ∈ d.line.layout)) by
    simpa only [Ev.or_iff, Ev.exists_iff, Ev.and_iff] using u
  evt [h]
  obtain ⟨t, ht, hg⟩ := Multiset.mem_bind.mp h
  cases t with
  | job j => exact .inl ⟨j, ht, hg⟩
  | route d => exact .inr ⟨d, ht, hg⟩

/-! ## Contexts

Use a parameter ("audience") for a set of runs on the installed layout.
When a part is staged, it is installed, armed with its pumps, and its
program requirements are met by every run of the audience. We can
therefore compare the pared calculation to such runs throughout.
-/

structure Audience where
  allows : (ℋ Run) → Prop
  exec {r : ℋ Run} : allows r → Exec 0.051 r

def Plan.audience (p : ℋ Plan) : Audience :=
  ⟨HasBank p.layout p.program, fun h => h.exec⟩

structure Job.Armed (A : Audience) (j : ℋ Job) : Prop extends Job.Valid j where
  installed : Installed j.layout
  plays {r : ℋ Run} : A.allows r → HasBank j.layout j.program r

structure Route.Armed (A : Audience) (d : ℋ Route) : Prop extends Route.Valid d where
  installed : Installed d.line.layout
  plays {r : ℋ Run} : A.allows r → HasBank d.line.layout d.line.program r

structure Staged (A : Audience) (p : ℋ Plan) : Prop where
  jobs {j : ℋ Job} : Ev (.job j ∈ p) → Job.Armed A j
  routes {d : ℋ Route} : Ev (.route d ∈ p) → Route.Armed A d

private theorem Plan.play [Ep.Designed] {r : ℋ Run}
    (hi : Installed p.layout) (hr : (Plan.audience p).allows r)
    {t : ℋ Part} (ht : Ev (t ∈ p)) :
    HasBank t.layout t.program r :=
  HasBank.sub (v := p.program) hr (ht.mono Plan.part_le) (Plan.stores hi ht)

theorem Plan.stage [Ep.Designed] (hs : Sound p) (hi : Installed p.layout) :
    Staged (Plan.audience p) p := by
  constructor
  · intro j hj
    have sub := hj.mono Plan.part_le
    exact ⟨hs.job j hj, hi.sub sub, fun hr => Plan.play hi hr (t := .job j) hj⟩
  · intro d hd
    have sub := hd.mono Plan.part_le
    exact ⟨hs.route d hd, hi.sub sub, fun hr => Plan.play hi hr (t := .route d) hd⟩

variable {A : Audience} {q : ℋ Plan}

theorem Staged.job (h : Staged A j.plan) : Job.Armed A j :=
  h.jobs (Ev.all (Multiset.mem_singleton_self _))

theorem Staged.route (h : Staged A d.plan) : Route.Armed A d :=
  h.routes (Ev.all (Multiset.mem_singleton_self _))

theorem Staged.sub (h : Staged A p) (hq : Ev (q ≤ p)) : Staged A q :=
  ⟨fun hj => h.jobs (by evt [hq, hj]; exact Multiset.mem_of_le hq hj),
   fun hd => h.routes (by evt [hq, hd]; exact Multiset.mem_of_le hq hd)⟩

theorem Staged.left (h : Staged A (p+q)) : Staged A p := h.sub (Ev.all le_self_add)

theorem Staged.right (h : Staged A (p+q)) : Staged A q := h.sub (Ev.all le_add_self)

theorem Staged.item {ι : Type*} {s : Finset ι} {p : ℋ (ι → Plan)}
    (h : Staged A (∑ i ∈ s, p i)) {i : ι} (hi : i ∈ s) :
    Staged A (p i) :=
  h.sub (Ev.all (Finset.single_le_sum (f := p) (fun _ _ => Multiset.zero_le _) hi))

theorem Job.Armed.board (H : Job.Armed A j) : OnBoard j.gate :=
  H.installed.member (Ev.all j.gate_mem)

theorem Job.Armed.hears [Ep.Designed] (H : Job.Armed A j)
    {r : ℋ Run} (hr : A.allows r) {a : ℋ Addr} (ha : Ev (a ∈ j.pumps)) :
    HasBank (j.bank a) (j.source a).witness r :=
  (H.plays hr).sub (ha.mono fun h => j.bank_le h) (Job.stores H.installed ha)

variable [lad : Ladder] [shop : Shop]

omit shop in
theorem Route.Armed.stock (H : Route.Armed A d) : Relay.Stocked d.line :=
  ⟨H.good.pass, H.installed⟩

theorem Route.Armed.active (H : Route.Armed A d) : Relay.ActiveLine d.line :=
  H.stock.active

theorem Job.Armed.power (H : Job.Armed A j) {a : ℋ Addr} (ha : Ev (a ∈ j.pumps)) :
    Master.Provides (j.bank a) (j.socket a) (j.target a) (j.source a) :=
  Relay.Kit.master _ _ _ (H.pump ha) (H.installed.sub (ha.mono fun h => j.bank_le h))

theorem Job.Armed.cert (H : Job.Armed A j) : PlugCert .bank j.layout j.program := by
  have c : PlugCert .bank (∑ a ∈ j.pumps, j.bank a) j.program :=
    .assemble (Installed.left H.installed) (fun _ ha => (H.power ha).cert.bank)
  refine .pair c (.empty ?_) .refl .refl
  evt [H.board.discipline] with g
  intro s hs _ he
  obtain ⟨g', hg', hs⟩ := Layout.mem_gives.mp hs
  obtain rfl := Multiset.mem_singleton.mp hg'
  obtain ⟨a, ha, rfl⟩ := Gate.mem_give.mp hs
  rw [(g.output _ ha).zone, Job.zone] at he
  cases he

/-- Assemble the bank supply certificate of an installed plan. The covered-plan
form lets us interface multisets (`Plan`) with finsets (`Plan.program`). -/
theorem Staged.bank (h : Staged A p) (hi : Installed p.layout) :
    PlugCert .bank p.layout p.program := by
  apply PlugCert.cover
  intro s hs
  obtain ⟨g, hg, hs'⟩ : ∃ g : ℋ Gate, Ev (g ∈ p.layout) ∧ Ev (s ∈ g.give) := by
    simpa only [Ev.exists_iff, Ev.and_iff] using hs.gives.mono Layout.mem_gives.mp
  suffices ∃ t : ℋ Part, Ev (t ∈ p) ∧ Ev (g ∈ t.layout) ∧ PlugCert .bank t.layout t.program by
    obtain ⟨t, ht, hg, c⟩ := this
    refine ⟨_, _, ht.mono Plan.part_le, ?_, (Plan.stores hi ht).forZone (.inl rfl), c⟩
    evt [hg, hs', hs]
    exact ⟨Layout.mem_gives.mpr ⟨_, hg, hs'⟩, hs.2⟩
  rcases Plan.where_gate hg with ⟨j, hj, hg⟩ | ⟨d, hd, hg⟩
  · exact ⟨.job j, hj, hg, (h.jobs hj).cert⟩
  · exact ⟨.route d, hd, hg, (h.routes hd).active.bank⟩

/-! ## Gate cap propagation -/

derive_ev Glide

omit shop in
theorem Job.Valid.screen (H : Job.Valid j) : ScreenOK j.gate Relay.dt := by
  have e : Relay.dt = X.cons 1 0 := by ext i; fin_cases i <;> rfl
  rw [e]
  exact H.gate.screenOK

omit shop in
theorem Job.Valid.glide (H : Job.Valid j) : Glide Ep.m j.gate Relay.dt := by
  refine ⟨H.screen, fun {k} hk => ?_⟩
  have e : Ev (j.gate.mismatch k = (j.phase k).eval) := by
    evt [H.mismatch, hk] with hm hk
    exact hm k hk
  rcases H.phase k hk with h | ⟨b, hb, he⟩
  · obtain ⟨_, hb, ha⟩ := (Quad4.bd_iff ..).mp h
    exact (SlowPhase.of_quad (by price) e hb ha).glideRow H.screen
  · refine SingleScreen.glideRow ⟨H.screen, 0, b, hb, ?_⟩
    evrw [← he]
    exact e

theorem Staged.glide {g : ℋ Gate} (h : Staged A p)
    (hg : Ev (g ∈ p.layout)) (b : OnBoard g) :
    ∃ t : ℋ (X 4), Glide Ep.m g t := by
  by_cases hz : Ev (g.zone = .bank)
  · exact ⟨_, (b.valid.glide_bank hz).mono (by price)⟩
  have hn := Ev.not_iff.mpr hz
  rcases Plan.where_gate hg with ⟨j, hj, hg⟩ | ⟨d, hd, hg⟩
  · have e : Ev (g = j.gate) := by
      evt [(h.jobs hj).nonBank, hn, hg] with n hn hg
      exact n g hg hn
    refine ⟨Relay.dt, ?_⟩
    evrw [e]
    exact (h.jobs hj).glide
  · have l := (h.routes hd).active
    obtain ⟨i, hi, e⟩ : ∃ i : ℋ ℕ, Ev (i < d.line.count) ∧ Ev (g = (d.line.hop i).gate) := by
      have : Ev (∃ i < d.line.count, g = (d.line.hop i).gate) := by
        evt [l.pass.nonBank, hn, hg] with n hn hg
        exact n g hg hn
      simpa only [Ev.exists_iff, Ev.and_iff] using this
    refine ⟨(d.line.hop i).cfg.τ, ?_⟩
    evrw [e]
    exact (l.hop hi).glide _

abbrev Regular (w : ℝ) : ℋ Tape → Prop := TapeOK (w+Ep.a) (-runBudget)

variable {w : ℝ} {r : ℋ Run}

/-- Propagation down to DAC cap (below generic work caps) via twist. -/
theorem Staged.regular (h : Staged A p) (hi : Installed p.layout)
    (hw : High w) (hr : Exec 0.051 r) (hf : Light w r.lf)
    (hb : ∀ s : ℋ Socket, Boundary p.layout s → Regular w (r.take s)) :
    ∀ s : ℋ Socket, Ev (s ∈ p.layout.gives) → Regular w (r.give s) := by
  refine (hi.propagate (fun s => Regular w (r.take s))
    (fun s => Regular w (r.give s)) hb ?_ ?_).2
  · intro g hg hu a ha s e k
    have b := hi.member hg
    have live : Live s := by
      evt [b.sends ha, e] with hb e
      rwa [← e]
    let i : ℋ ℤ := k - g.shift a
    have S : StepData (w+Ep.a) (-runBudget) g r.lf (r.input g i) :=
      ⟨b, hw.2, by price, hf.good, fun h => (hu _ h i).safe⟩
    obtain ⟨t, gl⟩ := h.glide hg b
    have step := Relay.cap_step S ⟨by price [hw.1], .inl (by price [hw.1])⟩
      (gl.mono (by price [hw.1])) i ha (by price)
    have v := hr.give live k
    have near := (hr.eqn b i ha).symm
    refine ⟨((step.of_similar v.safe ?_).renew v.pays), v.real⟩
    refine near.congr (Ev.all rfl) ?_
    evt [e]
    rw [Run.output, show i + g.shift a = k from sub_add_cancel .., e]
  · intro s _ hs ho v
    have l := hi.gives hs
    exact v.of_similar (hr.take l) (hr.join l ho).symm

/-! ## Actual open loop -/

namespace UnitPlan

section
variable (u : UnitPlan)

def src : Socket := cut u.region
def dst : Socket := output u.port

variable [Cur]

def bankSlot (s : Socket) : Prop :=
  s ∈ u.plan.layout.gives ∧ s.cut ∧ s.zone = .bank

open scoped Classical in
def slotData (f : LF) (x : Tape) (s : Socket) : Tape :=
  if s = u.src then x else if u.bankSlot s then u.plan.program f s else 0

/-- Run for testing both the return and the readout. -/
def run (f : LF) (x : Tape) : Run := Ep.fire f (u.slotData f x)
def ret (f : LF) (x : Tape) := (u.run f x).give u.src
def out (f : LF) (x : Tape) := (u.run f x).give u.dst

end

variable {u : ℋ UnitPlan}

abbrev Mounted (u : ℋ UnitPlan) : Prop := Installed u.plan.layout

variable {s : ℋ Socket} {x y : ℋ Tape} {f g : ℋ LF}

namespace Mounted
variable (H : Mounted u)
include H

theorem staged : Staged (Plan.audience u.plan) u.plan :=
  Plan.stage (checked u).sound H

theorem bank : PlugCert .bank u.plan.layout u.plan.program :=
  H.staged.bank H

theorem boundary (b : Boundary u.plan.layout s) :
    CutOf .bank u.plan.layout s ∨ Ev (s = u.src) := by
  rcases b.supply H (build u) with h | h
  · exact .inl h
  right
  evt [only_cut u, h] with x h
  exact x.2 s h.1 h.2.1 (by simp [h.2.2])

end Mounted

variable (u) in
theorem src_gives : Ev (u.src ∈ u.plan.layout.gives) :=
  (Ev.and_iff.mp (only_cut u)).1

variable (u) in
theorem dst_gives : Ev (u.dst ∈ u.plan.layout.gives) :=
  (build u).wiring.mono fun h => h.output (Multiset.mem_singleton_self _)

section
omit lad shop

theorem take_src [Cur] (u : UnitPlan) (f : LF) (x : Tape) :
    (u.run f x).take u.src = x := by
  rw [run, Ep.take_fire _ _ _ (.inl rfl), slotData, ite_eq_left rfl]

theorem supply_slot (hs : CutOf .bank u.plan.layout s) :
    Ev (∀ f x, u.slotData f x s = u.plan.program f s) := by
  evt [hs]
  have hn : s ≠ u.src := fun h => by
    have eq := hs.2.2
    rw [h] at eq
    cases eq
  intro f x
  rw [slotData, ite_eq_right hn, ite_eq_left (show u.bankSlot s from hs)]

theorem slot_cases (u : ℋ UnitPlan) (s : ℋ Socket) :
    Ev (∀ f x, u.slotData f x s = x) ∨ CutOf .bank u.plan.layout s ∨
    Ev (∀ f x, u.slotData f x s = 0) := by
  unfold CutOf
  rw [← Ev.or_iff, ← Ev.or_iff]
  evt []
  unfold slotData
  by_cases h : s = u.src
  · exact .inl fun _ _ => ite_eq_left h
  by_cases g : u.bankSlot s
  · exact .inr (.inl g)
  exact .inr (.inr fun _ _ => by rw [ite_eq_right h, ite_eq_right g])

end

omit shop in
theorem high : High topCap := ⟨by price, by price⟩

namespace Mounted
variable (H : Mounted u)
include H

theorem slots (hw : High w) (hf : Light w f) (hx : UnitAt u.src w x) (s : ℋ Socket) :
    TapeOK (w+Ep.a) (-100) (u.slotData f x s) := by
  rcases slot_cases u s with e | h | e
  · refine TapeOK.congr (f := x) ?_ (e.mono fun e => (e f x).symm)
    intro i
    exact ⟨(hx i).safe.mono (by price) (by norm_num), (hx i).real⟩
  · have cap : FineCap (w+Ep.a) := ⟨by price [hw.1], hw.2⟩
    exact (H.bank.ok cap hf s h).congr ((supply_slot h).mono fun e => (e f x).symm)
  · exact TapeOK.zero.congr (e.mono fun e => (e f x).symm)

theorem input (hf : Light topCap f) (hx : FUnit u.src x) :
    InputOK 0.051 f (u.slotData f x) :=
  ⟨Relay.top_work, hf.goodTop, fun _ =>
    (H.slots high hf hx _).mono high.2 (by price)⟩

theorem runs (hf : Light topCap f) (hx : FUnit u.src x) :
    HasBank u.plan.layout u.plan.program (u.run f x) := by
  refine ⟨⟨Firing.exec (H.input hf hx), hf.bank, fun e => by cases e⟩, fun s hs => ?_⟩
  refine .of_eq ?_
  evt [hs, supply_slot hs] with hs e
  rw [run, Ep.take_fire _ _ s (.inl hs.2.1)]
  exact e f x

theorem open_boundary (h : Boundary u.plan.layout s) : Ev s.Open := by
  rcases H.boundary h with p | e
  · exact (p.openSocket H).2
  evt [e]
  rw [e]
  exact .inl rfl

theorem rough (hw : High w) (hf : Light w f) (hx : UnitAt u.src w x) :
    Regular w (u.ret f x) ∧ Regular w (u.out f x) := by
  have le : w ≤ topCap := by price [hw.2]
  have cap := H.staged.regular H hw (H.runs (hf.weaken le) (hx.mono le le_rfl)).exec hf
  have slots (s : ℋ Socket) (h : Boundary u.plan.layout s) :
      Regular w ((u.run f x).take s) := by
    apply ((H.slots hw hf hx s).mono le_rfl (by price)).congr
    evt [H.open_boundary h] with ho
    exact (Ep.take_fire _ _ _ ho).symm
  exact ⟨cap slots _ (src_gives u), cap slots _ (dst_gives u)⟩

theorem plots {k : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ z : ℋ ℝ, K.PlotDom k z → Light topCap (f z))
    (hp : Ep.lfView.Plot k f)
    {x : ℋ (ℝ → Tape)} (hx : ∀ z : ℋ ℝ, K.PlotDom k z → FUnit u.src (x z))
    (h : K.TPlots k x) :
    K.TPlots k (fun z => u.ret (f z) (x z)) ∧ K.TPlots k (fun z => u.out (f z) (x z)) := by
  suffices hr : RunPlots k (fun z => u.run (f z) (x z)) by
    exact ⟨hr.give (H.gives (src_gives u)), hr.give (H.gives (dst_gives u))⟩
  refine Firing.fire_plots (fun z hz => H.input (hf z hz) (hx z hz)) hp ?_
  intro s _
  rcases slot_cases u s with e | b | e
  · exact h.congr fun _ _ => e.mono fun e => (e ..).symm
  · exact (H.bank.plots (fun z hz => (hf z hz).bank) hp s b).congr
      fun _ _ => (supply_slot b).mono fun e => (e ..).symm
  · exact TPlots.zero.congr fun _ _ => e.mono fun e => (e ..).symm

private theorem causal {r' : ℋ Run} (a : HasBank u.plan.layout u.plan.program r)
    (b : HasBank u.plan.layout u.plan.program r') (hf : Ev (r.lf = r'.lf)) {n : ℋ ℤ}
    (h : K.TThrough n (r.take u.src) (r'.take u.src)) :
    ∀ s : ℋ Socket, Ev (s ∈ u.plan.layout.gives) → K.TThrough n (r.give s) (r'.give s) := by
  refine (Firing.through H a.exec b.exec hf ?_).2
  intro s hs
  rcases H.boundary hs with k | e
  · refine ((a.plugged s k).trans (.trans (.of_eq ?_) (b.plugged s k).symm)).through n
    evt [hf]
    rw [hf]
  intro i hi
  evrw [e]
  exact h i hi

/-- Epoch causality in the cut input at fixed LF. -/
theorem through (hf : Light topCap f) (n : ℋ ℤ)
    (hx : FUnit u.src x) (hy : FUnit u.src y) (he : K.TThrough n x y) :
    K.TThrough n (u.ret f x) (u.ret f y) := by
  refine H.causal (H.runs hf hx) (H.runs hf hy) (Ev.all (Eq.refl f)) ?_ _ (src_gives u)
  simpa only [take_src]

theorem sync (hf : Light topCap f) (hg : Light topCap g)
    (τ : RefTime) (hfg : Zone.Agrees .dac τ f g)
    (hx : FUnit u.src x) (hy : FUnit u.src y)
    (he : τ.TSync x y) :
    τ.TSync (u.ret f x) (u.ret g y) := by
  have a := H.runs hf hx
  have b := H.runs hg hy
  refine (Firing.sync H a.exec b.exec ?_ ?_).2 _ (src_gives u)
  · intro v hv
    apply hfg _ (H.member hv)
    evt [hv, (build u).scope] with hv sc
    exact sc _ hv
  intro s hs
  rcases H.boundary hs with h | e
  · have z : Zone.Agrees .bank τ f g := by
      intro v hv e
      apply hfg _ hv
      evt [e]
      revert e
      cases v.zone <;> simp [Zone.Sub]
    have d := H.bank.sync hf.bank hg.bank τ (by nofun) z s h
    exact d.of_similar (a.plugged s h).symm (b.plugged s h).symm
  refine he.congr ?_ ?_
  all_goals
    evt [e]
    rw [e, take_src]

/-- Return and readout depend only on LF and cut take in a run with this bank.
So among other things we really can use our test run, zero at unrelated open sockets,
for the purposes of input/output analysis. -/
theorem execute (hr : PrePlug .dac u.plan.layout u.plan.program r)
    (hx : FUnit u.src (r.take u.src)) :
    K.TSimilar (r.give u.src) (u.ret r.lf (r.take u.src)) ∧
    K.TSimilar (r.give u.dst) (u.out r.lf (r.take u.src)) := by
  have a := hr.bank
  let v : ℋ Run := u.run r.lf (r.take u.src)
  have b := H.runs (Relay.light_bank a.good) hx
  have d (s : ℋ Socket) (hs : Ev (s ∈ u.plan.layout.gives)) :
      K.TSimilar (r.give s) (v.give s) := fun i =>
    H.causal a b (Ev.all rfl)
      ((TSimilar.of_eq (Ev.all (take_src ..).symm)).through i) s hs i (Ev.all le_rfl)
  exact ⟨d _ (src_gives u), d _ (dst_gives u)⟩

end Mounted
end UnitPlan

/-! ## Small-LF perturbation -/

variable {f : ℋ LF}

omit shop in
theorem sharp (hf : FullLF w f) : SharpLF w f :=
  hf.mono le_rfl le_rfl (by dsimp [Zone.lfcost]; price)

omit lad shop in
theorem light (hf : SharpLF w f) : Light w f :=
  hf.mono le_rfl le_rfl (by norm_num)

omit shop in
theorem short (hf : FGood f) : Light topCap f :=
  Relay.light_bank hf.bank

omit lad shop in
theorem full_top (hf : FGood f) : FullLF topCap f := by
  unfold FullLF Relay.topCap
  rw [sub_add_cancel]
  exact hf

open Ep.Zoom in
/-- Operators on a larger ball, with plot preservation, are almost
independent of LF on the full-cost ball. -/
theorem lf_small {O : ℋ (LF → Profile)} (hf : FullLF w f)
    (hb : ∀ g : ℋ LF, SharpLF w g → K.Pays (-runBudget) (O g))
    (hp : ∀ g : ℋ (ℝ → LF), (∀ z : ℋ ℝ, K.Bd 0 z → SharpLF w (g z)) →
      Ep.lfView.Plot .arc g → K.Plots .arc (fun z => O (g z))) :
    K.Pays (0.009 * Ep.b) (O f - O 0) := by
  let b := 0.0099 * Ep.b
  have disk (z : ℋ ℝ) (hz : UnitArg z) : SharpLF w (line b f 0 z) := by
    refine line_lf (g := 0) (sharp hf) .zero ?_ hz
    simp only [sub_zero]
    exact hf.bd.mono (by dsimp [Zone.lfcost, b]; price)
  intro y
  have v := difference (z := b) (hp _ disk (plot_lf (sharp hf) .zero _) y)
    (fun z hz => hb _ (disk z hz) y)
  simp only [line_zero, line_tiny] at v
  exact v.mono (by unfold b; price)

namespace UnitPlan.Mounted

variable {u : ℋ UnitPlan} (H : Mounted u) {x : ℋ Tape}
include H

/-- Even on rough cut inputs: in the high cost LF regime (`FGood`), comparison
to nominal return gains one power. -/
theorem nominal (hf : FGood f) (hx : FUnit u.src x) (k : ℋ ℤ) :
    SplitTrace u.src 0 1 (u.ret f x k - u.ret 0 x k) := by
  have b : K.TrPays (0.009 * Ep.b) (u.ret f x k - u.ret 0 x k) :=
    fun n => lf_small (O := fun g => u.ret g x k n) (full_top hf)
      (fun _ hg => (H.rough high (light hg) hx).1.pays k n)
      (fun _ hg p => (H.plots (k := .arc) (fun z hz => light (hg z hz)) p (fun _ _ => hx)
        (TPlots.const hx.pays)).1 k n)
  exact .of_pays b (by price) (by price)

/-- For actual `HWGood.bounds` it suffices to prove that the nominal
return fits the split bound. -/
theorem bounds (hw : High w) (hf : FullLF w f) (hx : UnitAt u.src w x)
    (h : ∀ k : ℋ ℤ, SplitTrace u.src 0 0 (u.ret 0 x k)) :
    UnitAt u.src w (u.ret f x) ∧ Regular w (u.out f x) := by
  have r := H.rough hw (light (sharp hf)) hx
  have hf' : FGood f := hf.mono le_rfl hw.2 le_rfl
  have hx' : FUnit u.src x := hx.mono (by price [hw.2]) le_rfl
  refine ⟨fun k => ?_, r.2⟩
  have s := ((H.nominal hf' hx' k).mono_cost (by norm_num : (0 : ℝ) ≤ 1)).add (h k)
  simp only [sub_add_cancel] at s
  have t := (r.1 k).safe
  rw [add_sub_cancel_right] at t
  exact ⟨s, t.renew ((s.pays le_rfl).mono (by price)), (r.1 k).real⟩

end UnitPlan.Mounted

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
