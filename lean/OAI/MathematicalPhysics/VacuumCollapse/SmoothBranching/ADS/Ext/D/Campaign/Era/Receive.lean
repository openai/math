module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era.Console
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Open
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Spectacle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Clock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares

/-!
# Operator guarantees for earlier booths

* A run of the earlier elimination
* Receiving earlier effective operators
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-!
## A run of the earlier elimination

We use Crown with **no guests or tones** and **zero pen
programs** to define each run's effective operators. Here
we prove theorems on such a run.

* A plugged-in console has also passed the snapshot validity
  checks. See `Plug.run` for actually getting a paid run,
  with invariants.
* `Plug.scan` then gives the `Scans` conclusion: we preserve
  grammar, also when parameters vary and the sky family has
  been posed in terms of those parameters. In particular we
  can use this to preserve special equalities.
* `Plug.read`, `Plug.turn` give, at individual snapshots,
  the bill and covariance. This time we don't need
  parameters (or nontrivial watchers).
* `Plug.raw`: when there's nothing to eliminate, we have
  the **uneffective** operators exactly.
* To get to such a run, besides a pair of scales and
  brochure, we need to supply essentially a portfolio,
  ether and weather. `Booth.OK` at the end reduces
  validity to those inputs.

-/

section

open ZoomCalc DSL Crown Score Pen
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {p : Plan} {σ β ρ : Type}

structure Plug (a : Agency p σ β ρ) (n : Bed β ρ)
    (r w price : ℝ) [Finite σ] [Press] : Prop extends Wired a n r w where
  dues : 0 < price
  accepts (i : p.Leaf) : (i.key a.m).w 800000 ≤ price
  nominal (i b) : (a.snap i b).nominal = n b
  badges : a.stamps.Badged
  cap (k : MI σ) : k.size ≤ a.cap → k ∈ a.D

namespace Plug

abbrev film (p : Plan) (g : Bed β ρ) : Screenplay p β ρ := ⟨0, g⟩

variable [Press] [Chief] [Finite σ] {a : Agency p σ β ρ}
variable {n : Bed β ρ} {r w price : ℝ}
variable (h : Plug a n r w price)

structure Run (u : User a) (g : Bed β ρ) : Prop where
  build : ∃ G, u.Built 0 G
  legal : u.Use (film p g).plays
  paid (b) : u.Paid (film p g).plays b

include h

omit [Chief] in
theorem watch [ArcTheory] [Finite ρ]
    {β' ρ' : Type} [Finite ρ'] {v : Camera β ρ β' ρ'} (hv : v.Mild) :
    Plug (v.watch a) (n ∘ v.pose) r w price :=
  ⟨Camera.wired hv h.toWired, h.dues, h.accepts, fun i _ => h.nominal i _, h.badges, h.cap⟩

variable [Finite ρ] {P : DSL.Ground β ρ → Prop} {g : Bed β ρ}

theorem run [CupTheory] [Crown.Theory]
    (c : Console a w P) (lit : Lit g n r price) (hg : recognizes P g) :
    ∃ u : User a, Display u P r w ∧ Run u g := by
  obtain ⟨u, d⟩ := h.power c
  refine ⟨u, d, d.build h.toLicensed a.allows_zero, ?_, ?_⟩
  · have ha : u.Accepts g := by
      refine ⟨?_, fun hv => (h.visits hv).elim, fun hr => (h.rings hr).elim⟩
      intro i b x _
      rw [h.nominal]
      exact (lit.close b x).mono (h.accepts i)
    exact (film p g).usable h.rings d.toBooking (h.header c d h.dues lit hg) ha
      (fun _ => .zero d.zero)
  · intro b
    refine .ordinary ⟨⟨h.cap, ?_, fun _ _ => .zero _ _, fun hv => (h.visits hv).elim,
      fun _ _ hr => (h.rings hr).elim⟩, ?_⟩
    · intro k _ x
      change ((Series.single 0 (g b)) k x).IsSymm
      by_cases e : k = 0
      · rw [e, Series.single_same]; exact lit.symm _ _
      rw [Series.single_ne e]; exact Matrix.isSymm_zero
    · intro k _ e
      change Price _ ((Series.single 0 (g b)) k)
      rw [Series.single_ne e]; exact .zero

abbrev absent {p : Plan} (v : ¬ p.visits) : Visitor p :=
  fun h => (v h).elim

abbrev ticket (v : ¬p.visits) : Invoice.Visit p :=
  fun h => (v h).elim

abbrev card (a : Agency p σ β ρ) (b : Cases β ρ) : Card p K KC :=
  ⟨a.Λ, a.terrain.stage b, 0⟩

abbrev play (a : Agency p σ β ρ) (v : ¬p.visits) (r : ¬p.rings) (b : Cases β ρ) (g : MF) : MF × OH :=
  screen r a.m (card a b) (absent v) g

abbrev ledger (a : Agency p σ β ρ) (v : ¬p.visits) (b : Cases β ρ) : Invoice.Ledger :=
  Invoice.Ledger.card (p.years a.m) (card a b) (ticket v)

omit [Finite ρ] in
theorem screen' (u : User a) (b) :
    play a h.visits h.rings b (g b) =
      screen h.rings a.m ((film p g).card a b) (u.tape b).guest (g b) := by
  have e : absent h.visits = (u.tape b).guest := funext (fun z => (h.visits z).elim)
  unfold play; rw [e]; rfl

omit [Finite ρ] in
theorem reply_eq (u : User a) (b) :
    play a h.visits h.rings b (g b) =
      reply a.cap (u.score b) (u.ink 0 (film p g).plays b) :=
  (h.screen' u b).trans ((film p g).screen h.rings h.badges u b)

variable {u : User a}

theorem verdict [RawTheory] [Invoice.Theory] (e : Run u g) (b) :
    Invoice.Answer (ledger a h.visits b) (a.world b) (g b)
      (play a h.visits h.rings b (g b)).1 (play a h.visits h.rings b (g b)).2 := by
  obtain ⟨G, hG⟩ := e.build
  have t : (ticket h.visits).Fits u b := .absent h.visits
  rw [h.screen' u]
  exact t.answer (c := film p g) h.rings hG e.legal (e.paid b) h.badges

theorem symm [Score.Theory] (e : Run u g) (b x) :
    ((play a h.visits h.rings b (g b)).1 x).IsSymm := by
  obtain ⟨G, hG⟩ := e.build
  have c := (hG.played e.legal).correct
  rw [h.reply_eq u, ← hG.score b]
  have hd := c.dens_symm ((e.paid b).deposit.symm 0)
  refine Matrix.IsSymm.ext (fun i j => ?_)
  simp only [reply, Series.eval, Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  let s := a.hall.score (u.lines 0) b
  let f := s.dens (u.ink 0 (film p g).plays b) k
  change Clocks.before Set.univ f (0, x) j i = Clocks.before Set.univ f (0, x) i j
  rw [Clocks.before_apply_apply, Clocks.before_apply_apply,
    show (fun w => f w j i) = _ from funext fun z => (hd k (h.cap k (MI.mem_cap.mp hk)) z).apply i j]

/-! ### Rotate the view -/

open Rotate Set

variable {φ : Rotate.Map} {Y : Avg.Port} {c : K}

structure Bridge (a : Agency p σ β ρ) (φ : Rotate.Map) (Y : Avg.Port) (c : K)
    (b b' : Cases β ρ) : Prop where
  domain : PhaseDomain φ Y c (a.Ω b) (a.Ω b')
  cell (i : p.Leaf) :
    CellMatch φ univ Y c (i.year a.m) (a.terrain.leaflet i) i.cell false true
      (a.terrain.stage b i).lobby (a.terrain.stage b' i).lobby
  lambda : a.Λ = φ.scalar a.Λ

abbrev Together (φ : Rotate.Map) (Y : Avg.Port) (c : K) (f f' : MF × OH) : Prop :=
  FieldMatch φ univ f.1 f'.1 ∧ PhaseMatch φ Y c 2 f.2 f'.2

omit h [Press] [Chief] [Finite σ] in
private theorem token {m} {s : Stamps p m σ} (h : s.Badged) (φ : Rotate.Map) :
    ∃ π, TokenMatch φ 1 π s s := by
  cases h
  exact ⟨_, TokenMatch.badge ..⟩

theorem rotate [CrownTheory] (e : Run u g)
    {b b'} (br : Bridge a φ Y c b b') (bg : FieldMatch φ univ (g b) (g b')) :
    Together φ Y c (play a h.visits h.rings b (g b)) (play a h.visits h.rings b' (g b')) := by
  obtain ⟨π, hπ⟩ := token h.badges φ
  have t : CrownMatch φ univ Y c .off (fun _ => true) 1 π a.D
      u (film p g).plays b u (film p g).plays b' := {
    domains := ⟨fun _ _ => .univ, br.domain, fun _ _ => mem_univ _⟩
    years := rfl
    leaflet _ := rfl
    cell := br.cell
    guest v := (h.visits v).elim
    tone v := (h.rings v).elim
    coverage := ⟨h.down, Subset.rfl, fun _ hx => h.cap _ (by rw [size_perm]; exact h.depth _ hx)⟩
    token := hπ
    lambda := br.lambda
    bed := InSync.single 0 bg
    pen _ _ _ _ := .zero true
    guestSeed v := (h.visits v).elim
    toneSeed v := (h.rings v).elim }
  obtain ⟨_, hu⟩ := e.build
  have s := t.sync h.toLicensed hu.booking e.legal h.toLicensed hu.booking e.legal
  rw [h.reply_eq u, h.reply_eq u]
  exact ⟨((s.e univ).eval h.cap).freeze (.zero _),
    ((s.ham isLowerSet_univ).eval h.cap).freeze (.zero _)⟩

end Plug

section
open Plug Rotate
open E.Engine (Air)
variable [Press] [Chief] [Finite σ] {t : Tower p σ}

structure Entry (n : Bed Unit (Fin 3)) (r price : ℝ) (v : Air) (g : MF) : Prop where
  width : UniformZ r g
  symm (x) : (g x).IsSymm
  close : Price price (g - n ((), v))

variable [CupTheory] [Crown.Theory] [ArcTheory]
variable {n : Bed Unit (Fin 3)} {r w price : ℝ}
variable (h : Plug t n r w price)

namespace Plug
include h

theorem scan [HullTheory] [Score.Theory] :
    Scans t (fun v g => play t h.visits h.rings ((), v) g) (Entry n r price) r w := by
  intro β ρ _ cam hv P c g e wide mem
  have t' := h.watch hv
  obtain ⟨u, d, ⟨G, build⟩, legal, _⟩ := t'.run c (g := g)
    ⟨wide, fun b => (e b).symm, fun b => (e b).close⟩ mem
  have out := d.reads c (fun k hk => t'.cap k (MI.mem_cap.mp hk)) build.toInstalled legal
  convert out using 1
  funext b
  exact t'.reply_eq u b

theorem read [RawTheory] [Invoice.Theory] [Score.Theory]
    {v g} (e : Entry n r price v g) :
    let f := play t h.visits h.rings ((), v) g
    Invoice.Answer (ledger t h.visits ((), v)) (t.world ((), v)) g f.1 f.2 ∧
    ∀ x, (f.1 x).IsSymm := by
  let k : Camera Unit (Fin 3) Unit Empty := ⟨id, fun _ _ => v⟩
  have t' := h.watch (v := k) (fun _ => .const _)
  obtain ⟨_, _, play⟩ := t'.run .full (g := fun _ => g)
    ⟨fun _ => e.width.pre_snd, fun _ => e.symm, fun _ => e.close⟩ (fun _ _ => trivial)
  exact ⟨t'.verdict play ((), 0), t'.symm play ((), 0)⟩

theorem turn [CrownTheory] {v v' g g' φ Y c}
    (e : Entry n r price v g) (e' : Entry n r price v' g')
    (br : Bridge t φ Y c ((), v) ((), v')) (hg : FieldMatch φ Set.univ g g') :
    Together φ Y c (play t h.visits h.rings ((), v) g) (play t h.visits h.rings ((), v') g') := by
  let k : Camera Unit (Fin 3) Bool Empty := ⟨fun _ => (), fun b _ => cond b v v'⟩
  let f := fun b => cond b g g'
  have t' := h.watch (v := k) (fun _ => .const _)
  have hentry b : Entry n r price (cond b v v') (f b) := by cases b; exact e'; exact e
  obtain ⟨_, _, run⟩ := t'.run .full (g := fun b => f b.1)
    ⟨fun b => (hentry b).width.pre_snd, fun b => (hentry b.1).symm, fun b => (hentry b.1).close⟩
    (fun _ _ => trivial)
  exact t'.rotate run (b := (true, 0)) (b' := (false, 0)) ⟨br.domain, br.cell, br.lambda⟩ hg

end Plug
end

/-! ### Empty reply -/

omit [Request] [Design] [Forecast] in
private theorem blank {t : Tune} [IsEmpty t.Note] [Finite σ] [IsEmpty σ]
    (d : ℕ) (s : Score t) (k : Score.Ink t σ) {g : MF}
    (e : k.lead = g) (hg : ∀ x, (g x).det ≠ 0) :
    reply d s k = (Raw.E s.Λ g, Q g) := by
  have cap : MI.cap d = ({0} : Finset (MI σ)) := by
    ext j
    rw [Subsingleton.elim j 0]
    simp
  simp only [reply, Set.univ_eq_empty_iff.mpr ‹IsEmpty t.Note›, e_empty, ham_empty,
    Series.eval, cap, Finset.sum_singleton, Prod.mk.injEq]
  have h (x) : ((s.fabric k) 0 (0, x)).det ≠ 0 := by
    rw [fabric_zero, e]
    exact hg x
  constructor
  · funext x
    rw [dens, Logic.dens_zero (h x), fabric_zero, e]; rfl
  · funext z
    change form (Logic.upper (s.fabric k) 0 (0, z.1)) z.2 = _
    rw [Logic.upper_zero (h z.1), fabric_zero, e]; rfl

private theorem quiet [Press] [Chief] [IsEmpty p.Leaf] [IsEmpty (Fin p.cameo.colors)]
    (v : ¬p.visits) (h : ¬p.rings) (m : Counter.Mileage) (c : Card p K KC)
    (guest : Visitor p) {g : MF} (hg : ∀ x, (g x : KM).det ≠ 0) :
    screen h m c guest g = (Raw.E c.Λ g, Q g) := by
  have : IsEmpty p.tune.Note :=
    ⟨p.noteCases (fun _ => False) (fun i => isEmptyElim i) v (fun e _ => h e)⟩
  have : IsEmpty (p.Badge (p.menus m)) := by
    constructor
    rintro (⟨i, _⟩|i) <;> exact isEmptyElim i
  apply blank _ _ _ _ hg
  exact Series.single_same ..

theorem Plug.raw [Press] [Chief] [Finite σ] {t : Tower p σ}
    {n : Bed Unit (Fin 3)} {r w price : ℝ} (h : Plug t n r w price)
    (empty : p = ⟨∅, none, ∅, none⟩) {v g} (e : Entry n r price v g) :
    play t h.visits h.rings ((), v) g = (Raw.E t.Λ g, Q g) := by
  have : IsEmpty p.Leaf := by
    rw [empty]
    constructor
    rintro ⟨_|_, a, h⟩ <;> exact Finset.notMem_empty a h
  have : IsEmpty (Fin p.cameo.colors) := by
    rw [empty]
    exact inferInstanceAs (IsEmpty (Fin 0))
  apply quiet h.visits
  intro x
  exact (step (h.venue _ _) (e.symm x) h.dues (e.close x)).det_ne

/-! ### A booth -/

open Silo Silo.Passport Silo.Tabs
open Counter

variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine]

structure Booth where
  short : Bool
  sky : Weather (Fin 3)
  ether : Lucid.Ether Unit (Fin 3)

/-- Venue: the sky-posed nominal metric. -/
abbrev venue (n : Brochure) (a : E.Engine.Air) : MF :=
  fun x => ((stageISO n a).lobby.base x).map KC.ofK

abbrev house (n : Brochure) : Bed Unit (Fin 3) := fun b => venue n b.2

namespace Booth
open scoped XPay
variable (d : Booth) (y : Slip) (n : Brochure) (k : Look)

abbrev plan := k.plan n.hall.lane

abbrev alphabet := (plan n k).Badge ((plan n k).menus (k.meter y n.slip).m)

omit [Geo.Widget] in
theorem visits : ¬(plan n k).visits := by intro e; cases e
omit [Geo.Widget] in
theorem rings : ¬(plan n k).rings := by intro e; cases e

variable [Relay.Head]

abbrev album := file n .full d.short

abbrev land := Passport.terrain (plan n k) (fun _ => d.album n) (fun j => Fin.elim0 j)

def tower : Tower (plan n k) (alphabet y n k) where
  meter := k.meter y n.slip
  stamps := .badge ..
  D := ↑(MI.cap (σ := alphabet y n k) n.slip.year.depth)
  Λ := n.hall.lam
  terrain := d.land n k
  air := Tabs.Air d.sky
  wA := k.floor y
  Ω _ := k.Ω y
  ether := d.ether
  relax := false
  frugal _ := ∅
  noPay _ := False

/-- Requirements to run on this set of cells and with this tuning. -/
structure OK : Prop where
  steps : Scales y n.slip
  valid : Weather.Valid d.sky
  broad : broad (k.toll y n.slip) ⊆ d.sky
  album : (d.album n).Valid d.sky (k.toll y n.slip) (k.cells n.hall.lane)
  lambda : Price 0 (n.hall.lam : KC)
  venue (a x) : Logic.Background 0 (venue n a x)
  reciprocal : Cue d.sky (fun z => (Era.venue n z.1 z.2).det⁻¹)
  vol : Cue d.sky (fun z => Kitchen.vol (Era.venue n z.1 z.2))
  band : Bandwidth (fun _ => k.Ω y) (k.floor y) d.ether
  takes : ∀ f ∈ (d.land n k).offers, d.ether (joint f)

omit [Geo.Widget] [Relay.Head] in
theorem contains (i : (plan n k).Leaf) : i.cell ∈ k.cells n.hall.lane := by
  obtain ⟨_|_, a, h⟩ := i
  · exact (Finset.notMem_empty a h).elim
  · exact h

theorem diploma (a : (d.album n).Valid d.sky (k.toll y n.slip) (k.cells n.hall.lane)) :
    Diploma (plan n k) (k.meter y n.slip).m (k.toll y n.slip) d.sky
      (fun _ => d.album n) (fun j => Fin.elim0 j) where
  year s _ := by cases s <;> rfl
  valid := by
    rintro (_|_)
    · exact a.mono (Finset.empty_subset _)
    · exact a
  after := Portfolio.after_empty
  guest j := Fin.elim0 j
  beats j := Fin.elim0 j

namespace OK
variable {d y n k}
variable (h : d.OK y n k)
include h

theorem balanced : Balanced (k.toll y n.slip) := by
  have t := (h.steps.meter_ok k).toll
  exact ⟨t.wide_nonneg, t.wide_le, le_trans
    (show n.slip.year.η ≤ n.slip.year.η * c 60 by xpay n.slip.year.pos []) t.wide_le⟩

private theorem dues (i : (plan n k).Leaf) :
    n.slip.year.x * c 150 ≤ k.dues y n.slip := by
  suffices k.dues y n.slip = n.slip.year.dues from this ▸ by xpay n.slip.year.pos []
  cases k with
  | side => rfl
  | main l =>
    cases l
    · exact (Finset.notMem_empty _ (contains n (.main .bare) i)).elim
    all_goals rfl

theorem plug [Tabs.Theory] [Glass.Theory] [Press] :
    Plug (d.tower y n k) (house n) (k.entry y) (k.exit y) (k.dues y n.slip) := by
  have key (i : (plan n k).Leaf) (j) :
      let p := (i.key (k.meter y n.slip).m).w j
      n.slip.year.B0 ≤ p ∧ p < n.slip.year.x * c 150 := by
    rcases i with ⟨_|_, a, _⟩ <;> exact n.slip.year.width_bounds (Year.penPage a) _
  have z := h.steps.budget k
  have due : 0 < k.dues y n.slip :=
    lt_of_lt_of_le (mul_pos (by norm_num) Scales.width_pos) z.due
  have a : k.floor y ≤ k.exit y := (k.entry_charge y).trans z.fits
  have w : k.exit y ≤ n.slip.year.x * c 154 := z.porch.trans (by xpay n.slip.year.pos [])
  have stage := diploma _ _ _ _ h.album
  exact {
    meter := h.steps.good k _
    stamps := Stamps.Badged.badge.good
    down := MI.down_cap _
    depth := fun _ hx => MI.mem_cap.mp hx
    lambda := h.lambda
    one := ⟨.const 1, fun _ ha => ⟨(h.valid _ ha).const (1 : KC).re,
      (h.valid _ ha).const (1 : KC).im⟩⟩
    firm := stage.firm h.balanced h.valid
    aperture := ⟨stage.deserves, le_rfl, a.trans w,
      fun i => a.trans (z.porch.trans (key i _).1), k.ports _ _, h.band, h.takes⟩
    frugal := fun hx => (show False from hx).elim
    missing := fun _ hx => (show False from hx).elim
    aura := stage.aura
    visits := visits _ _
    rings := rings _ _
    lo := z.lo
    hi := z.sip
    meters := ⟨show 0 ≤ n.slip.year.x * c 154 by xpay n.slip.year.pos [], w,
      show 0 ≤ n.slip.year.x * c 155 by xpay n.slip.year.pos []⟩
    rooms := fun i => z.porch.trans (key i _).1
    weather := fun hf _ => (Cue.uniform hf h.broad).mono' (k.entry_charge y)
    venue := fun _ _ => h.venue _ _
    reciprocal := h.reciprocal
    vol := h.vol
    dues := due
    accepts := fun i => (key i _).2.le.trans (h.dues i)
    nominal := fun _ _ => rfl
    badges := .badge
    cap := fun _ hx => MI.mem_cap.mpr hx }

end OK

open Plug

omit [Relay.Head] [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] in
private theorem world : ((k.meter y n.slip).world n.hall.lam (k.Ω y)).Refines
    (market n.hall.lam n.slip.year (k.Ω y)) := by
  refine ⟨rfl, Set.Subset.rfl, ?_, le_rfl, le_rfl⟩
  change n.slip.year.x * c 155 ≤ n.slip.year.x * c 191
  xpay n.slip.year.pos []

theorem ledger_eq (v) :
    ledger (d.tower y n k) (visits n k) ((), v) = earlierBill n (k.cells n.hall.lane) v := by
  open Invoice in
  have hc (f) : Ledger.cells (plan n k).ahead f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨a, ha, _⟩ := Ledger.mem_cells.mp he
    exact Finset.notMem_empty a ha
  unfold ledger Invoice.Ledger.card Invoice.Ledger.collection Invoice.Ledger.visit
  rw [dite_eq_right (visits n k), hc, List.nil_append, List.nil_append]
  rfl

variable [Press] [Chief]

abbrev Accepts := Entry (house n) (k.entry y) (k.dues y n.slip)

/-- The straight output (prior to taper). -/
abbrev send (v : E.Engine.Air) :=
  play (d.tower y n k) (visits n k) (rings n k) ((), v)

namespace OK
variable [Tabs.Theory] [Glass.Theory] [CupTheory] [Crown.Theory]
  [ArcTheory] [RawTheory] [Invoice.Theory] [Score.Theory]
variable {d y n k} (h : d.OK y n k)
include h

theorem outcome {v g} (e : Accepts y n k v g) :
    let f := d.send y n k v g
    k.Answer y n v g f.1 f.2 ∧ ∀ x, (f.1 x).IsSymm := by
  obtain ⟨bill, s⟩ := h.plug.read e
  rw [ledger_eq] at bill
  exact ⟨bill.weaken (h.steps.market_ok h.lambda k) (world ..), s⟩
end OK
end Booth

end

/-!
## Receiving earlier effective operators

* `Booth.oracle`: this is where we assemble the main earlier
  operator. `Commission` reduces its guarantees (bill,
  `Oracle.Valid`, local preservation, symmetry and second
  cutoff) to having equipped and priced the booth at each load.
* `Booth.lateral`: side run, including fly packets. Its
  guarantees need warm propagation. To that end we amplify
  the probe grammar by axial spikes and ask for transport
  of this grammar on all its edges. See `Charter`.

We do not yet construct the booths.

-/

section
namespace Booth

open ZoomCalc DSL Crown Silo Rotate
open E.Engine Pen
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
  [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable (d : Booth) (i : G.Issue) (n : Brochure)

/-! ### Common checks for both operators -/

variable (k : Look)

/-- Spin symmetry criterion. -/
def Spins : Prop :=
  ∀ {φ : Rotate.Map} {a b}, Dance i a b φ.iso →
    ∀ c Y, 0 < c → PhaseDomain φ Y c (k.Ω i.y) (k.Ω i.y) →
      Plug.Bridge (d.tower i.y n k) φ Y c ((), a) ((), b)

theorem Spins.paired [Tabs.Theory] [Glass.Theory] [Pen.Press] [Pen.Chief]
    [CupTheory] [Crown.Theory] [ArcTheory] [CrownTheory]
    {d i n k} (s : Spins d i n k) (h : d.OK i.y n k)
    {a b g g'} {φ : Rotate.Map} (t : Dance i a b φ.iso)
    (e : Accepts i.y n k a g) (e' : Accepts i.y n k b g')
    (bg : FieldMatch φ Set.univ g g') :
    Paired φ (k.Ω i.y) (d.send i.y n k a g) (d.send i.y n k b g') := by
  have f c Y p dom := h.plug.turn e e' (s t c Y p dom) bg
  have nil : PhaseDomain φ ∅ 1 (k.Ω i.y) (k.Ω i.y) :=
    ⟨one_ne_zero, fun _ => False.elim, Set.empty_subset _, fun _ => False.elim⟩
  exact ⟨(f _ _ one_pos nil).1, fun _ _ p dom => (f _ _ p dom).2⟩

abbrev ray (n : Brochure) (b : Year.Cell) (e : Bool) (a : Air) :=
  ((stageISO n a).lobby.stave b).wing e

omit [Relay.Head] [Request] [Design] [Forecast] [Block]
  [Geo.Widget] [Relay.Press] [T.Disk.Engine] in
theorem base_pull (g : K4 → RM) (φ : Iso) :
    (fun x => (Breeze.base φ g x).map KC.ofK) = φ.pull (fun x => (g x).map KC.ofK) := by
  funext x j k
  simp [Breeze.base, Iso.pull, Iso.unmat, Iso.mc, Matrix.mul_apply, KC.ofK_sum]

variable (y : Slip)

abbrev color := (plan n k).tune.Color

abbrev ink := (d.tower y n k).palette

theorem color_ray (c : color n k) :
    ∃ b ∈ k.cells n.hall.lane, ∃ e,
      (d.ink n k y c).rule = fun _ a => Tabs.ruling (ray n b e a) := by
  cases c using (plan n k).colorCases with
  | pen i e =>
    refine ⟨i.cell, contains n k i, e, ?_⟩
    rw [ink, Agency.palette, Terrain.palette_pen]
    rfl
  | guest j => exact Fin.elim0 j

namespace OK
variable {d n k y} (h : d.OK y n k)
include h

theorem bounds (j : color n k) :
    0 ≤ (d.ink n k y j).band ∧ (d.ink n k y j).band ≤ n.slip.year.η * c 60 :=
  Terrain.band _ (h.steps.meter_ok k).toll _

theorem quality (j : color n k) :
    (d.ink n k y j).Quality (k.charge y) (k.charge y) n.slip.year.η := by
  obtain ⟨_, hb, e, eq⟩ := d.color_ray n k y j
  have q := (h.album.admitted hb e).quality
  refine ⟨(h.bounds j).1, q.nonneg, q.fee, q.cost_nonneg, fun _ => ?_, fun _ => ?_⟩
  · unfold Palette.chart; rw [eq]; exact q.chart ()
  · unfold Palette.chart Palette.warp; rw [eq]; exact q.warp ()
end OK

/-! ### Main oracle -/

variable [Press] [Chief]

abbrev desk (l : Load) := d.tower i.y n (.main l)

/-- Straight output. -/
abbrev straight (l : Load) := d.send i.y n (.main l)

/-- Raw operators. -/
abbrev mill (g : MF) := (Raw.E n.hall.lam g, Score.Q g)

/-- Tapered second output; other loads are straight, with
the bare one defined by raw operators even for invalid inputs. -/
def result (l : Load) (a : Air) (g : MF) : MF × OH :=
  match l with
  | .bare => mill n g
  | .second => draw i (d.straight i n .second a g) (mill n g)
  | _ => d.straight i n l a g

def oracle : Oracle where
  Λ := n.hall.lam
  venue := venue n
  serve l a g := (d.result i n l a g).1
  light l a g := (d.result i n l a g).2
  Ω := aperture i.y
  cue l := broadcast (d.desk i n l)
  ether l := spectrum (d.desk i n l)
  w := width i.y
  base := n.slip.year.dues
  cost := cost n.slip

/-- Main commissioning criteria. -/
structure Commission : Prop where
  issue : i.Credible
  ready (l) : d.OK i.y n (.main l)
  skies : d.sky = weather i
  width : UniformZ (i.y.x * c 98) (Function.uncurry (venue n))
  tails (b) : b ∈ (Look.main .second).cells n.hall.lane →
    ∀ a e, Curtain.Local i (ray n b e a)
  spin (l) : d.Spins i n (.main l)

variable {d i n}
local notation "o" => d.oracle i n

theorem accepts {l a g} (hg : (o).Ready l a g) :
    Accepts i.y n (.main l) a g := by
  refine ⟨hg.width, hg.symm, ?_⟩
  cases l <;> exact hg.price

namespace Commission

variable (h : d.Commission i n)
include h

omit [Press] [Chief] in
theorem scales : Scales i.y n.slip := (h.ready .bare).steps

private theorem prev {l a g} (hg : (o).Ready l a g) : (o).Ready l.prev a g := by
  refine ⟨hg.symm, hg.width, hg.price.mono ?_⟩
  cases l <;> first | exact le_rfl | exact h.scales.due

private theorem bare {l a g} (hg : (o).Ready l a g) : (o).Ready .bare a g := by
  refine ⟨hg.symm, hg.width, hg.price.mono ?_⟩
  cases l
  · exact le_rfl
  all_goals exact h.scales.due

local notation "b" => Look.main Load.bare

omit h in
private theorem fee :
    0 < (b).charge i.y ∧ 1000 * (b).charge i.y ≤ (o).w :=
  ⟨(b).charge_pos _, (b).entry_charge _⟩

omit h in
private theorem range : (b).charge i.y ≤ (o).w := by
  linarith only [fee (d := d) (i := i) (n := n)]

omit h in
private theorem pos : 0 < (o).w := Scales.width_pos

private theorem patch [RawTheory] (a x) : Raw.Patch (o).w ((o).venue a) x := by
  have bg (y) : Logic.Background (o).w ((o).venue a y) :=
    ((h.ready .bare).venue _ _).mono pos.le
  refine ⟨pos.le, ?_, fun y _ => (bg y).price, fun y _ => (bg y).symmetric,
    by simpa using neg_pos.mpr (bg x).negative, by simpa using (bg x).lower.neg⟩
  exact (((h.width.freeze a).mono (((b).venue i.y).trans range)).hol x)

private theorem background {a g} (hg : (o).Ready .bare a g) (x) :
    Logic.Background ((b).charge i.y) (g x) :=
  (step ((h.ready .bare).venue a x) (hg.symm x)
    (mul_pos (by norm_num) pos) (hg.price x)).mono ((b).charge_pos _).le

private theorem price_Q {a g} (hg : (o).Ready .bare a g) :
    Raw.PriceOn (o).Ω (-(o).w) (Score.Q g) := by
  intro z hz
  apply Price.mono (Score.form_price (Score.price_inv ((b).charge_pos _).le (h.background hg _))
    ((b).moment hz).1)
  linarith only [fee (d := d) (i := i) (n := n)]

private theorem lip_Q {a g g' p} (hg : (o).Ready .bare a g) (hg' : (o).Ready .bare a g')
    (hp : Price p (g - g')) :
    Raw.PriceOn (o).Ω (p - 100 * (o).w) (Score.Q g - Score.Q g') := by
  intro z hz
  apply Price.mono (Score.Q_price_sub ((b).charge_pos _).le (h.background hg _)
    (h.background hg' _) ((b).moment hz).1 (hp z.1))
  linarith only [fee (d := d) (i := i) (n := n)]

variable [Tabs.Theory] [Glass.Theory]

private theorem raw {a g} (hg : (o).Ready .bare a g) :
    d.straight i n .bare a g = mill n g :=
  (h.ready .bare).plug.raw rfl (accepts hg)

omit [Tabs.Theory] [Glass.Theory] h in
theorem second_outside {a g x} (tail : 3 * i.y.nextDial.Odiam ≤ i.h.level x) :
    (o).serve .second a g x = (o).serve .bare a g x ∧
    ∀ p, (o).light .second a g (x, p) = (o).light .bare a g (x, p) := by
  have f := Curtain.tail tail
  simp [oracle, result, draw, f]

variable [CupTheory] [Crown.Theory] [ArcTheory]

theorem paired [CrownTheory] {l} {φ : Rotate.Map} {u v g g'}
    (t : Dance i u v φ.iso) (hg : (o).Ready l u g) (hg' : (o).Ready l v g')
    (match_g : FieldMatch φ Set.univ g g') :
    Paired φ (o).Ω (d.result i n l u g) (d.result i n l v g') := by
  have main : Paired φ (o).Ω (d.straight i n l u g) (d.straight i n l v g') :=
    Spins.paired (h.spin l) (h.ready _) t (accepts hg) (accepts hg') match_g
  have base : Paired φ (o).Ω (mill n g) (mill n g') := by
    rw [← h.raw (h.bare hg), ← h.raw (h.bare hg')]
    exact Spins.paired (h.spin _) (h.ready _) t (accepts (h.bare hg)) (accepts (h.bare hg')) match_g
  cases l
  · exact base
  · exact main
  · exact Paired.fade_blend h.issue t main base
  · exact main

variable [Score.Theory]

section
open Curtain
variable [RawTheory] [Invoice.Theory]

theorem decoded : Decoded n o :=
  ⟨funext (fun _ => base_pull ..), fun hg => ((h.ready .full).outcome (accepts hg)).1⟩

private theorem symm {l a g} (hg : (o).Ready l a g) (x) :
    ((d.result i n l a g).1 x).IsSymm := by
  have base : ((mill n g).1 x).IsSymm := by
    rw [← h.raw (h.bare hg)]
    exact ((h.ready _).outcome (accepts (h.bare hg))).2 x
  have main := ((h.ready _).outcome (accepts hg)).2 x
  cases l
  · exact base
  · exact main
  · exact (main.smul _).add (base.smul _)
  · exact main

variable [Warden.RepairTheory] [Geo.Wind] [Stave.Theory] [RawTune] [Invoice.Guarantee]

private theorem close {l a g} (hg : (o).Ready l a g) :
    Close (o).Ω n.slip.year.cap (d.result i n l a g) (d.straight i n l a g) := by
  have refl f : Close (o).Ω n.slip.year.cap f f := by
    constructor <;> rw [sub_self] <;> exact .zero
  cases l
  · rw [h.raw hg]; exact refl _
  · exact refl _
  · exact cheap h.issue h.scales ((h.ready _).outcome (accepts hg)).1
      (fun b' hb e => h.tails b' hb _ e)
  · exact refl _

private theorem toggle {l a g} (hg : (o).Ready l a g) :
    Close (o).Ω ((o).cost l) (d.result i n l a g) (d.result i n l.prev a g) := by
  have hp := h.prev hg
  obtain ⟨t, s⟩ := Look.toggle h.scales ((h.ready _).outcome (accepts hg)).1
    ((h.ready _).outcome (accepts hp)).1
  have x := h.close hg
  have y := h.close hp
  have bound := (cost_bounds n.slip l).2.1
  exact ⟨(x.1.mono bound).sub_trans (t.sub_trans (y.1.mono bound).sub_symm),
    (x.2.mono bound).sub_trans (s.sub_trans (y.2.mono bound).sub_symm)⟩

end

variable [HullTheory]

variable (d i n) in
private abbrev detects (l) (f) :=
  Scans (d.desk i n l) f ((o).Ready l) (o).w (2 * (o).w)

private theorem basic (l) :
    detects d i n l (fun _ g => mill n g) := by
  have c : detects d i n l (d.straight i n .bare) := by
    refine (h.ready .bare).plug.scan.pass rfl rfl rfl ?_ (fun _ _ hg => accepts (h.bare hg))
    intro j
    obtain ⟨_, nh, _⟩ := d.color_ray n b i.y j
    exact (Finset.notMem_empty _ nh).elim
  intro _ _ _ _ mild _ ok g hg hw hr
  convert c _ mild ok g hg hw hr using 1
  funext j
  exact (h.raw (h.bare (hg j))).symm

variable [RawTheory] [ElemTheory] [Warden.RepairTheory]

private theorem scans (l) :
    detects d i n l (d.result i n l) := by
  have main : detects d i n l (d.straight i n l) := by
    intro _ _ _ _ m _ ok _ hg
    exact (h.ready l).plug.scan _ m ok _ (fun j => accepts (hg j))
  cases l
  · exact h.basic .bare
  · exact main
  · refine Scans.fade_blend h.issue main (h.basic _) ?_ ?_
    · exact fee.2.trans (by linarith only [pos (d := d) (i := i) (n := n)])
    · intro _ pass; rw [← h.skies] at pass; exact pass
  · exact main

theorem equal {l u v U g g'} (hg : (o).Ready l u g) (hg' : (o).Ready l v g')
    (hU : WideZ U) (he : Set.EqOn g g' U)
    (cue : ∀ f ∈ ((o).cue l).cue, Set.EqOn (f u) (f v) U)
    (air : ∀ f, (o).ether l f → ∀ xp ∈ (o).Ω, xp.1 ∈ U → f u xp = f v xp)
    (moves : ∀ E ∈ ((o).cue l).move, ∀ f f', Lifts f → Lifts f' → Set.EqOn f f' U →
      Set.EqOn (E u f) (E v f') U) :
    Set.EqOn ((o).serve l u g) ((o).serve l v g') U ∧
    ∀ xp ∈ (o).Ω, xp.1 ∈ U → (o).light l u g xp = (o).light l v g' xp := by
  obtain ⟨r, s⟩ := (h.scans l).pair hg hg' hg.width hg'.width hU he cue moves
  exact ⟨r, fun z hz hx => s z hz hz hx (fun f hf => air f hf _ hz hx)⟩

theorem valid [Invoice.Theory] [RawTune] [Invoice.Guarantee]
    [Geo.Wind] [Stave.Theory] [ChartTheory] :
    (o).Valid where
  pos := pos
  large := h.scales.due
  high l := (cost_bounds _ l).1
  wide := (b).wide range
  lambda := (h.ready .bare).lambda.mono (neg_nonpos.mpr pos.le)
  patch := h.patch
  bare _ _ := rfl
  ray _ _ := rfl
  price_Q := h.price_Q
  lip_Q := h.lip_Q
  symm := h.symm
  toggle := h.toggle
  normal := by
    rintro _ _ _ _ l _ ⟨j, _, hm, rfl⟩
    exact Era.normal ((h.ready l).quality j) hm
  preserve := by
    intro _ _ _ _ l _ _ ha
    exact Scans.preserve ha pos.le rfl rfl rfl (h.scans l)

end Commission

end Booth
end

/-! ### Warm test with axial spikes

To get exact independence, we strengthen the warm test: while moving
on the trip, the observer may also make arbitrary changes of the axial
sky component. We pay for this strengthening at input, by a Liouville
argument. -/

open ZoomCalc DSL E.Engine G.Wx

variable [Request] [Design] [Forecast] [Zoom]

abbrev days (i : G.Issue) := warmOn i.y (lowerShelf i.y)

abbrev bedrock (i : G.Issue) :=
  {x | i.h.level x ∈ field i.y ∩ lowerShelf i.y}

/-- Coverage and nudgeability in these warm chambers. -/
structure Pathways (i : G.Issue) : Prop where
  plan {s} : s ∈ days i → Plan i.y i.ann s
  cover {x} : x ∈ bedrock i → ∃ s ∈ days i, x ∈ patch i.ann s

abbrev shift (a : Air) (k : K) := a + Pi.single 1 k

def Spiked (i : G.Issue) {X : Type} [Arcs X] (f : Air → K4 → X) : Prop :=
  ∀ ⦃s⦄, s ∈ days i → ∀ ⦃u x⦄, Trip i.ann s u x → ∀ k : K → K,
    Arc (fun t => f (shift (u t) (k t)) (x t))

namespace Spiked

variable {i : G.Issue}
variable {X : Type} [Arcs X] {f : Air → K4 → X}

theorem test (h : Spiked i f) : Test i.ann (days i) f := by
  intro s hs a p hp
  simpa [shift] using h hs hp.trip (fun _ => 0)

variable [ArcTheory] [AddCommGroup X] [Module K X] [Prices X] [Cart X]

theorem still (h : Spiked i f) {s} (hs : s ∈ days i) {x} (hx : x ∈ patch i.ann s)
    (a k) : f a x = f (shift a k) x := by
  simpa [shift] using silent (fun _ k => f (shift a k) x)
    (h hs (Trip.const a hx)) zero_mem_delta 0 k

theorem quiet (h : Spiked i f) (m : Pathways i) {x} (hx : x ∈ bedrock i)
    (a k) : f a x = f (shift a k) x := by
  obtain ⟨_, hs, p⟩ := m.cover hx
  exact h.still hs p a k

omit [ArcTheory] [AddCommGroup X] [Module K X] [Prices X] [Cart X] in
theorem mk (m : Pathways i) (h : Test i.ann (days i) f)
    (q : ∀ s ∈ days i, ∀ x ∈ patch i.ann s, ∀ a k, f a x = f (shift a k) x) :
    Spiked i f :=
  fun s hs _ _ p _ =>
    (h.trip hs p).congr fun _ ht => q s hs _ (((m.plan hs).visits p).patch ht) _ _

theorem strengthen (m : Pathways i) (h : Test i.ann (days i) f) {p} (price : Price p f) :
    Spiked i f := by
  apply mk m h
  rintro s hs _ ⟨x, hx, rfl⟩ a k
  have ax : s.axial := by obtain ⟨_, _, rfl⟩ := hs; trivial
  convert h.axis hs ax hx (a 0) (a 2) (fun _ => price _ _) (a 1) (a 1 + k) using 2 <;>
    funext j <;> fin_cases j <;> simp [shift]

end Spiked

abbrev Audible (i : G.Issue) (f : Ground Unit (Fin 3)) :=
  Spiked i (Function.curry (f ()))

variable {i : G.Issue}

namespace Audible
variable [ArcTheory] [HullTheory]

theorem stable (m : Pathways i) {Q} (s : Hull.Stable Q) :
    Hull.Stable (fun f => Q f ∧ Audible i f) := by
  let P := fun f => Q f ∧ Audible i f
  suffices e : P = Hull P by change Hull.Stable P; rw [e]; exact Hull.stable
  ext f
  refine ⟨fun hf => Hull.mem hf (s.good hf.1), fun h => ⟨h.elim s (fun _ hg _ => hg.1), .mk m ?_ ?_⟩⟩
  · intro t ht u p pr
    have x := (m.plan ht).visits pr.trip
    exact (h.elim (Hull.stable_arc () (x.fair.arc.pair x.arc))
      (fun _ hg g => ⟨g, Spiked.test hg.2 ht pr⟩)).2
  · intro t ht y hy a k
    exact (h.elim (Hull.stable_eqAt () (a, y) () (shift a k, y))
      (fun _ hg g => ⟨g, Spiked.still hg.2 ht hy a k⟩)).2

theorem dx (m : Pathways i) {f w} (h : Audible i f) (hw : ∀ b, UniformZ w (f b)) (j) :
    Audible i (Ground.dx j f) := by
  let v : Air × K4 := (0, Pi.single j 1)
  obtain ⟨r, hr⟩ := exists_price v.2
  have lift : Hull.Good f := fun _ => (hw _).lifts
  convert ((stable m Hull.stable_good).difZ_of_translations ⟨lift, h⟩ hw v (tiny i.y+1-r) ?_).2 using 1
  · funext b z
    exact difZ_congr_line (Filter.Eventually.of_forall fun t => by cases z; simp [v])
  · intro t ht
    refine ⟨fun b => (lift b).comp (LiftsOn.id.add (.const _)) (fun _ _ => trivial), ?_⟩
    intro s hs u x p k
    have visits := (m.plan hs).visits p
    have hi : High (tiny i.y) (t • v.2) := (ht.smul hr).high (by linarith)
    have p' := visits.nudge visits.fair.arc (visits.arc.add (.const (t • v.2))) (by
      intro z _
      rw [mem_disc, Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
      exact .pair .zero hi)
    exact (h hs p' k).congr (fun _ _ => by simp [v])

end Audible

/-- Transport of warm probes by a side edge (in Cartesian
coordinates; edge parameter can see axial spikes). -/
def Reach (i : G.Issue) (E : Geo.Echo.Move Air) : Prop :=
  ∀ ⦃s⦄, s ∈ days i → ∀ ⦃A x⦄, Trip i.ann s A x →
  ∀ ⦃f : K → K4 → KC⦄, (∀ t ∈ delta, Lifts (f t)) →
    (∀ y, Trip i.ann s A y → Arc (fun t => f t (y t))) →
    ∀ a : K → Air, Arc (fun t => E (a t) (f t) (x t))

theorem Reach.short [G.Fares] (m : Pathways i) {c E}
    (e : Earlier i.ann i.y c) (h : Edge c E) :
    Reach i E := by
  intro s hs A x p f hf test a
  simpa using (e.hops.hears h).arc_mul a (fun _ => 1) (m.plan hs) p hf
    (fun y t _ => by simpa using test y t)

/-! ### Side operator -/

namespace Booth
open Ext.Crown G.Wx.Crown Silo Pen

variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable (d : Booth) (i) (n : Brochure)

abbrev hut := d.tower i.y n .side

structure Charter : Prop where
  ready : d.OK i.y n .side
  map : Pathways i
  air {f} : (d.hut i n).air f → Audible i f
  reach {E} : E ∈ (broadcast (d.hut i n)).move → Reach i E
  still {f} : d.ether f → ∀ z l, z ∈ bedrock i → ∀ a b, f () (a, z, l) = f () (b, z, l)
  spin : d.Spins i n .side

variable [Press] [Chief]

abbrev lateral := d.send i.y n .side

abbrev setback (a g) := (d.lateral i n a g).1
abbrev dawn (a g) := (d.lateral i n a g).2

variable {d i n}

namespace Charter

private theorem accepts_side {c : Booth} {a g}
    (hg : (c.oracle i n).Ready .full a g) : Accepts i.y n .side a g :=
  ⟨hg.width.mono' (Look.side.entry_width _), hg.symm, hg.price⟩

variable (h : d.Charter i n)
include h

omit [Press] [Chief] in
private theorem console [ArcTheory] [HullTheory] (w) :
    Console (d.hut i n) w (Audible i) where
  stable s _ := Audible.stable h.map s
  one := fun _ _ _ _ _ _ => Arc.const 1
  mul f g _ hs _ _ p k := (f hs p k).mul (g hs p k)
  air := h.air
  dx := Audible.dx h.map
  edge {m f} j hm hf hw := by
    intro s hs u x p k
    let a t := shift (u t) (k t)
    exact h.reach ⟨j, m, hm, rfl⟩ hs p
      (f := fun t z => f () (a t, z))
      (fun _ _ => (hw ()).lifts.comp ((LiftsOn.const _).pair .id) (fun _ _ => trivial))
      (fun _ q => hf hs q k) a

omit [Press] [Chief] in
private theorem price {a g} (e : Accepts i.y n .side a g) : Price 0 g := by
  have bg (x) := step (h.ready.venue _ _) (e.symm x) (by
    exact (mul_pos (by norm_num) Scales.width_pos).trans_le h.ready.steps.due) (e.close x)
  exact fun x => by simpa using (bg x).price

theorem side [Tabs.Theory] [Glass.Theory] [ArcTheory] [HullTheory] [CupTheory]
    [Crown.Theory] [Score.Theory] [RawTheory] [Invoice.Theory] [Rotate.CrownTheory]
    (c : Booth) :
    Side i n (c.oracle i n) (d.setback i n) (d.dawn i n) where
  answer e := (h.ready.outcome (accepts_side e)).1
  symmetry t e e' := Spins.paired h.spin h.ready t (accepts_side e) (accepts_side e')
  symm e := (h.ready.outcome (accepts_side e)).2
  width g e hw :=
    h.ready.plug.scan.width h.ready.plug.toLicensed rfl
      ((Look.side.entry_charge _).trans (h.ready.steps.budget .side).fits)
      g (fun a => accepts_side (e a)) (hw.mono' (Look.side.entry_width _))
  warm g e hw test := by
    have ok a := accepts_side (e a)
    have spike := Spiked.strengthen h.map test (fun a => h.price (ok a))
    have out := h.ready.plug.scan.sky (h.console _) g ok (hw.mono' (Look.side.entry_width _))
      (fun j k _ hs _ _ p l => (spike hs p l).entry j k)
    have sp : Spiked i (fun a => d.setback i n a (g a)) :=
      fun _ hs _ _ p l => arc_matrix_iff.mpr (fun j k => (out.e j k).2 hs p l)
    refine ⟨sp.test, fun x hx a t => ⟨sp.quiet h.map hx a t, fun p hp => ?_⟩⟩
    exact out.ham.eq (x := (a, x, p)) (y := (shift a t, x, p)) hp hp
      (fun _ hf => h.still hf _ _ hx _ _)
      (fun _ hf => Spiked.quiet hf.2 h.map hx a t)

end Charter
end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era
