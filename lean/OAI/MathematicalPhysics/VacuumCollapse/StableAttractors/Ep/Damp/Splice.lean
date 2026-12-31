module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Damp.Muffle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamCellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPositive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPasteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps

/-!
# Damping the constraint: splicing lemma

This supplies the *global* test used in `Muffle` from the local propagation
of positive harmonics. We will launch small monochromatic signals on the
legs **L** preceding the active inputs of a cubic gate **G**, then watch
its output leg **M** at the print vertex **P**. The nonlinear (frozen
counterterm, raw) solution can be pasted globally since

* every cell propagates data one-sided on each slot; in particular
  has no low residual;
* we can not only afford the path to **P**, but also all side exits
  from **G** and **P**;
* we can even afford to drop the launch boundary mismatch (through
  cost `2b`), thanks to long leg attenuation.

This file includes:

* `Trial` / `Run` / `Fires`: positive propagation bookkeeping;
* `Grid`: assignment of cells and flows; internal graph lemmas;
* `Testbed`: splice the local runs into a global test;
* `Testbed.prism`: thus local expansion on **P** gives a prism.

See `Incident.DampingAPI` for actual positive propagation and application.

-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Damp

set_option autoImplicit false

open scoped Price

open Scale ER Fifth

variable [Epoch]
open Cell
open scoped Accelerate FastAdditive

/-! ## Runs -/

@[price_unfold] abbrev slopeCost : ℝ := 0.051
@[price_unfold] abbrev capCost : ℝ := slopeCost - a
@[price_unfold] abbrev runCost : ℝ := 0.0032*b

def yieldAt [Cur] (e : LF) (c : Cell) (u : Feed) : Feed :=
  c.give (c.raw e u)

/-- We will run above cost `runCost`. -/
structure Trial (e : ℋ LF) (c : ℋ Cell) (q : ℝ) (u : ℋ Feed) : Prop where
  fed : Fed c.inputs slopeCost (q + duration c) u
  low : (view c).Null (c.raw e u).low

omit [Epoch] in
abbrev Sign (s : ℋ ℤ) : Prop := Ev (s = 1 ∨ s = -1)

def OneSided (v : ℋ HTrace) : Prop :=
  ∃ s : ℋ ℤ, Sign s ∧ Positive s v

/-- Enough to continue through any short leg. -/
structure Fires (e : ℋ LF) (c : ℋ Cell) (u : ℋ Feed) : Prop extends
    Trial e c (runCost + 5) u where
  side (i : ℋ Addr) : Ev (i ∈ c.slots) → OneSided (yieldAt e c u i)

/-- Trial along an arc. -/
structure Run (e : ℋ LF) (c : ℋ Cell) (u : ℋ (ℝ → Feed)) : Prop where
  plots : FedPlots c.inputs .arc u
  trial (t : ℋ ℝ) : K.Bd 0 t → Trial e c runCost (u t)

/-- Fires along an arc. -/
structure Burning (e : ℋ LF) (c : ℋ Cell) (u : ℋ (ℝ → Feed)) : Prop where
  plots : FedPlots c.inputs .arc u
  fires (t : ℋ ℝ) : K.Bd 0 t → Fires e c (u t)

section
variable {e : ℋ LF} {c d : ℋ Cell} {u v : ℋ (ℝ → Feed)}

theorem Trial.mono {q q' : ℝ} {f : ℋ Feed}
    (h : Trial e c q f) (le : q' ≤ q) : Trial e c q' f :=
  ⟨h.fed.mono le_rfl (by price), h.low⟩

theorem Burning.run (h : Burning e c u) : Run e c u :=
  ⟨h.plots, fun t ht => (h.fires t ht).toTrial.mono (by price)⟩

theorem duration_eq (eq : Ev (c = d)) : duration c = duration d := by
  apply stdPart_congr
  evt [eq]; rw [eq]

theorem Run.congr (h : Run e c u) (eq : Ev (d = c)) (path : Ev (v = u)) :
    Run e d v := by
  have sub : Ev (d.inputs ⊆ c.inputs) := by evt [eq]; rw [eq]
  constructor
  · intro i hi
    exact (h.plots.subset sub i hi).congr (fun _ _ => by evt [path]; rw [path])
  intro t ht
  constructor
  · rw [duration_eq eq]
    exact ((h.trial _ ht).fed.subset sub).congr (by evt [path]; rw [path])
  · have patch : view d = view c := by
      unfold view Cell.Near
      congr 1
      funext x
      apply propext
      dsimp only
      refine exists_congr fun p => and_congr ?_ (exists_congr fun r => and_congr_right fun _ => ?_)
      all_goals
        apply Ev.iff_iff.mp
        evt [eq]; rw [eq]
    rw [patch]
    exact (h.trial _ ht).low.congr (by evt [eq, path]; rw [eq, path])

variable [BeamOK]

theorem runCost_ge : 20 ≤ runCost := by
  have : Ladder := inferInstance
  price

theorem Run.disk (h : Run e c u) (t : ℋ ℝ) (ht : K.Bd 0 t) :
    disk c slopeCost (u t) :=
  ((h.trial _ ht).mono runCost_ge).fed

theorem Run.zero (he : BeamLF slopeCost e) (hc : Ev c.Ok) : Run e c 0 :=
  ⟨FedPlots.zero, fun _ _ => ⟨.zero, (raw_zero hc he).low⟩⟩

theorem Run.entries (he : BeamLF slopeCost e) (hc : Ev c.Ok) (h : Run e c u) :
    EntryPlots (view c) .arc (fun t => c.raw e (u t)) := by
  apply raw_plots (m := .arc) hc (fun _ _ => he) h.disk _ h.plots
  intro x hx
  exact Plot.const (View.bd_of.mp he.good.bd x (view_sub c x hx).1).modt

theorem Run.output (he : BeamLF slopeCost e) (hc : Ev c.Ok) (h : Run e c u) :
    FedPlots c.slots .arc (fun t => yieldAt e c (u t)) :=
  give_plots hc (h.entries he hc)

/-- Continue through a side leg (or through M). -/
theorem Burning.tail (he : BeamLF slopeCost e) (hc : Ev c.Ok)
    (h : Burning e c u) (hd : Ev d.Ok) (len : duration d = 0)
    (slot : Ev (∃ i ∈ c.slots, d.inputs = {i})) :
    Run e d (fun t => yieldAt e c (u t)) := by
  obtain ⟨i, hi⟩ := Ev.exists_iff.mp slot
  have sub : Ev (d.inputs ⊆ c.slots) := by
    evt [hi]; rw [hi.2]; exact Finset.singleton_subset_iff.mpr hi.1
  refine ⟨(h.run.output he hc).subset sub, fun t ht => ?_⟩
  have x := h.fires t ht
  have sol := raw_cost hc he (by price [runCost_ge]) x.fed
  obtain ⟨s, hs, side⟩ := x.side i (Ev.and_iff.mp hi).1
  have inp : Ev (i ∈ d.inputs) := by evt [hi]; simp [hi.2]
  have u' : Fed d.inputs slopeCost (runCost + duration d) (yieldAt e c (u t)) :=
    (sol.ends.finish.subset sub).mono le_rfl (by price)
  refine ⟨u', (positive_one hd he inp hs runCost_ge (show 0 ≤ runCost by price [runCost_ge])
    u' side ?_ ?_).1⟩
  · rw [add_zero]; exact fun n _ => (u' _ inp).pays n
  · intro j hj hn
    exfalso
    apply (Ev.not_iff.mp hn)
    evt [hi, hj]
    rwa [hi.2, Finset.mem_singleton] at hj

end

/-! ## Internal graph -/

def sigma [Cur] (t : ℝ) : ℂ := Complex.ofReal (t * K.val^(-0.004*b))
/-- We will launch these monochromatic signals, with amplitude linear in `t`. -/
def shot [Cur] (s : ℤ) (v : Profile) (t : ℝ) : Feed := fun _ => pulse s (sigma t • v)

omit [Epoch] in
structure Grid where
  e : LF
  g : Gate
  k : Addr
  n : ℤ
  tag : Bool
  i : Addr
  v : Addr → Profile

namespace Grid
variable [Cur] (w : Grid)

def r := w.g.recipe.row w.k
def o := w.r.out
def G := gate w.g w.n
def P := Cell.print w.tag w.n
def L (j : Addr) := w.G.prev j
def slot (j : Addr) := w.G.prevSlot j
def M := flight (w.g.port w.o) w.n

def launch (j : Addr) : ℝ → Feed := shot (w.r.tone 1 j) (w.v j)

def gateFeed (t : ℝ) : Feed := fun j =>
  if j ∈ w.r.inputs then yieldAt w.e (w.L j) (w.launch j t) (w.slot j) else 0

def midFeed (t : ℝ) : Feed := yieldAt w.e w.G (w.gateFeed t)

def printFeed (t : ℝ) : Feed := fun j =>
  if j = w.i then yieldAt w.e w.M (w.midFeed t) w.o else 0

def exitFeed (t : ℝ) : Feed := yieldAt w.e w.P (w.printFeed t)

structure Good : Prop where
  layout : w.g ∈ layout
  wf : w.r.WF w.g.ins w.g.outs
  outs : w.g.outs = {w.o}
  send : w.g.Prints w.o w.tag
  input : w.i ∈ w.P.inputs
  port : w.P.port w.i = w.g.port w.o

omit [Epoch] [Cur] in
theorem ne : w.G ≠ w.P := fun e => by
  have := congrArg (fun c => c.vertex) e
  contradiction

theorem printOK : w.P.Ok := trivial

namespace Good

variable {w} (h : w.Good) {j : Addr}
include h

theorem gateOK : w.G.Ok := gate_ok h.layout _

theorem ins (hj : j ∈ w.r.inputs) : j ∈ w.g.ins := by
  obtain ⟨_, rfl⟩ := (w.r.mem_inputs j).mp hj
  exact h.wf.in_mem _

theorem shift : w.g.shift w.o = 0 := by rw [Gate.shift, h.send.2]

variable [CellNet] {c : Cell}

theorem inputs : w.G.inputs = w.g.ins := inputs_gate h.layout _

theorem launch (hj : j ∈ w.r.inputs) : Edge (w.L j) (w.slot j) w.G j :=
  h.gateOK.backward (by rw [h.inputs]; exact h.ins hj)

theorem mid : Edge w.G w.o w.M w.o := edge_gate_out h.layout h.send.1 _

theorem printEdge : Edge w.M w.o w.P w.i := by
  have move : board.shift (w.g.port w.o) = 0 :=
    (CellNet.wired.shift h.layout).trans h.shift
  have t := w.printOK.backward h.input
  change Edge (flight (w.P.port _) (w.P.birthEp _)) ((w.P.port _).label) _ _ at t
  rw [h.port, birthEp, move, sub_zero, ite_self] at t
  exact t

theorem shortM : w.M.outEp = w.M.ep := h.printEdge.epoch

/-- All legs rooted at G or P are short; except M they all exit. -/
theorem tail (hc : c.Ok) (hl : c.leg ≠ none) (hr : c.root = w.G ∨ c.root = w.P) :
    c.outEp = c.ep ∧ (¬ c.Exits → c = w.M) := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hl
  by_cases v : c.vertex = p.birth
  · -- Its slot is an output of G.
    rcases hr with g | e
    · have dp := hc.leg hp
      let k := c.slot p
      have hm : k ∈ w.g.ports := by
        have hs : k ∈ w.G.slots := by rw [← g]; exact dp.root.slot
        rwa [G, slots_gate h.layout] at hs
      have hn : k ∉ w.g.ins := by
        rw [← h.inputs, ← g]
        exact fun hk => dp.slot_root_input.mp hk v
      have ho := (Finset.mem_union.mp hm).resolve_left hn
      rw [h.outs, Finset.mem_singleton] at ho
      have isMid : c = w.M := by
        have eq : c = c.root.sail k := Cell.ext rfl (by
          change c.leg = some (c.port (c.slot p))
          rw [dp.port]; exact hp) rfl
        rw [g, ho, G, sail_gate_out h.layout h.send.1] at eq
        exact eq
      rw [isMid]
      exact ⟨h.shortM, fun _ => rfl⟩
    · change c.root.vertex = _ at v
      rw [e] at v
      contradiction
  · have ex : c.Exits := by rw [Exits, Board.exits, hp]; exact Or.inl v
    exact ⟨by rw [outEp, hp]; exact ite_eq_right v, fun nx => (nx ex).elim⟩

end Good

open scoped Classical

abbrev Launch (c : Cell) : Prop := ∃ j ∈ w.r.inputs, c = w.L j

/-- Assign inflows for every cell; for the legs from G or P it's
fine to assign a whole feed even though only one slot is used. -/
def flow (c : Cell) : ℝ → Feed :=
  if c.leg = none then
    if c = w.G then w.gateFeed else if c = w.P then w.printFeed else 0
  else
    if c.root = w.G then w.midFeed
    else if c.root = w.P then w.exitFeed
    else if h : w.Launch c then w.launch h.choose else 0

theorem gate : w.flow w.G = w.gateFeed := by
  rw [flow, ite_eq_left (show w.G.leg = none from rfl), ite_eq_left rfl]
theorem printer : w.flow w.P = w.printFeed := by
  rw [flow, ite_eq_left (show w.P.leg = none from rfl), ite_eq_right w.ne.symm, ite_eq_left rfl]
theorem midFlow : w.flow w.M = w.midFeed := by
  rw [flow, ite_eq_right (by intro h; contradiction), ite_eq_left (show w.M.root = w.G from rfl)]

variable {w} {c d d' : Cell} {i i' j j' : Addr}

theorem unique (hl : c.leg ≠ none) (e : Edge c i d j) (e' : Edge c i' d' j') :
    i = i' ∧ d = d' ∧ j = j' := by
  obtain ⟨_, hp⟩ := Option.ne_none_iff_exists'.mp hl
  have hi := e.slot
  have hi' := e'.slot
  rw [slots_leg hp, Finset.mem_singleton] at hi hi'
  subst i; subst i'
  exact ⟨rfl, e.next.symm.trans e'.next, e.nextSlot.symm.trans e'.nextSlot⟩

namespace Good

variable [CellNet] (h : w.Good)
include h

/-- On every live edge we have a structural identity. The remaining case
(source unlit) includes edges where we want to launch. -/
theorem edge (e : Edge c i d j) (t : ℝ) :
    yieldAt w.e c (w.flow c t) i = w.flow d t j ∨
    (w.flow c = 0 ∧ (w.flow d t j = 0 ∨ w.Launch d)) := by
  by_cases hl : c.leg = none
  · -- interaction → leg
    have hd := e.alternating.mp hl
    have root : d.root = c := by
      rw [← e.next, next, hl]
      exact root_eq hl
    have slot := e.nextSlot
    rw [nextSlot, hl] at slot
    change i = j at slot
    rw [flow, ite_eq_left hl, flow, ite_eq_right hd, root, slot]
    split
    · rename_i eq; rw [eq]; exact .inl rfl
    split
    · rename_i eq; rw [eq]; exact .inl rfl
    refine .inr ⟨rfl, ?_⟩
    split
    · exact .inr ‹_›
    exact .inl rfl
  -- leg → interaction
  by_cases hr : c.root = w.G ∨ c.root = w.P
  · obtain rfl := (h.tail e.src hl hr).2 e.alive
    obtain ⟨rfl, rfl, rfl⟩ := unique hl e h.printEdge
    left
    rw [midFlow, printer, printFeed, ite_eq_left rfl]
  rw [flow, ite_eq_right hl, ite_eq_right (hr ∘ Or.inl), ite_eq_right (hr ∘ Or.inr)]
  split
  · rename_i l
    have spec := l.choose_spec
    generalize l.choose = k at spec ⊢
    obtain ⟨hk, rfl⟩ := spec
    obtain ⟨rfl, rfl, rfl⟩ := unique hl e (h.launch hk)
    left
    rw [gate, gateFeed, ite_eq_left hk]
  rename_i l
  refine .inr ⟨rfl, .inl ?_⟩
  rw [flow, ite_eq_left (not_not.mp (e.alternating.not.mp hl))]
  split
  · subst d
    rw [gateFeed, ite_eq_right]
    exact fun hj => l ⟨j, hj, e.prev.symm⟩
  split
  · subst d
    rw [printFeed, ite_eq_right]
    rintro rfl
    obtain rfl := e.prev.symm.trans h.printEdge.prev
    exact hr (.inl rfl)
  rfl

end Good

/-- Classification for cells. -/
theorem classify (w : Grid) (c : Cell) :
    c = w.G ∨ c = w.P ∨
    (c.leg ≠ none ∧ c.root = w.G ∧ w.flow c = w.midFeed) ∨
    (c.leg ≠ none ∧ c.root = w.P ∧ w.flow c = w.exitFeed) ∨
    (∃ j ∈ w.r.inputs, c = w.L j ∧ w.flow c = w.launch j) ∨
    w.flow c = 0 := by
  refine or_iff_not_imp_left.mpr fun g => or_iff_not_imp_left.mpr fun p => ?_
  rw [flow, ite_eq_right g, ite_eq_right p]
  split
  · exact .inr (.inr (.inr rfl))
  split
  · exact .inl ⟨‹_›, ‹_›, rfl⟩
  right
  split
  · exact .inl ⟨‹_›, ‹_›, rfl⟩
  right
  split
  · rename_i l
    exact .inl ⟨_, l.choose_spec.1, l.choose_spec.2, rfl⟩
  exact .inr rfl

theorem slot_leg {b : Cell} (hc : c.Ok) (hl : c.leg ≠ none)
    (hr : c.root = b) [CellNet] :
    ∃ i ∈ b.slots, c.inputs = {i} := by
  subst b
  obtain ⟨_, hp⟩ := Option.ne_none_iff_exists'.mp hl
  exact ⟨_, hc.slots_sub (hc.leg hp).slot, (inputs_leg hl).trans (slots_leg hp)⟩

end Grid

/-! ## Global splice -/

def Clearance : Prop := ∀ x : ℋ (X 4), Ev (x ∈ readPatch) → ¬ beamActive x

structure Testbed (w : ℋ Grid) : Prop where
  lf : BeamLF slopeCost w.e
  good : Ev w.Good
  launch (j : ℋ Addr) : Ev (j ∈ w.r.inputs) →
    2.02*b ≤ duration (w.L j) ∧ Run w.e (w.L j) (w.launch j)
  gate : Burning w.e w.G w.gateFeed
  printer : Burning w.e w.P w.printFeed

def Grid.entry [Cur] (w : Grid) (t : ℝ) (c : Cell) : Entry :=
  c.raw w.e (w.flow c t)

def Grid.wave [Cur] (w : Grid) (t : ℝ) : CTenF :=
  (pasteEntry (w.entry t)).wave

namespace Testbed

@[price_unfold] abbrev seam : ℝ := 2*b+1000

variable [BeamOK] {w : ℋ Grid} (h : Testbed w)
include h

theorem run {c : ℋ Cell} (hc : Ev c.Ok) : Run w.e c (w.flow c) := by
  have hg := h.good
  have z := Ev.all (w.classify c)
  simp only [Ev.or_iff, Ev.and_iff, Ev.exists_iff] at z
  rcases z with e | e | ⟨l, r, e⟩ | ⟨l, r, e⟩ | ⟨j, hj, e, both⟩ | e
  · exact h.gate.run.congr e (by evt [e]; rw [e, Grid.gate])
  · exact h.printer.run.congr e (by evt [e]; rw [e, Grid.printer])
  · have tail := h.gate.tail h.lf (hg.mono fun g => g.gateOK) hc
      (duration_zero (by evt [cellNet, hg, hc, l, r]; exact (hg.tail hc l (.inl r)).1))
      (by evt [cellNet, hc, l, r]; exact Grid.slot_leg hc l r)
    exact tail.congr (.all rfl) e
  · have tail := h.printer.tail h.lf (.all w.printOK) hc
      (duration_zero (by evt [cellNet, hg, hc, l, r]; exact (hg.tail hc l (.inr r)).1))
      (by evt [cellNet, hc, l, r]; exact Grid.slot_leg hc l r)
    exact tail.congr (.all rfl) e
  · exact (h.launch j hj).2.congr e both
  · exact (Run.zero h.lf hc).congr (.all rfl) e

section
variable {t : ℋ ℝ} (ht : K.Bd 0 t)
include ht

theorem solution {c : ℋ Cell} (hc : Ev c.Ok) :
    RawSolution c slopeCost runCost w.e (w.flow c t) (w.entry t c) :=
  raw_cost hc h.lf runCost_ge ((h.run hc).trial _ ht).fed

theorem gap (c d : ℋ Cell) (i j : ℋ Addr) (e : Ev (Edge c i d j)) :
    K.TrPays seam (c.give (w.entry t c) i - d.take (w.entry t d) j) := by
  have hc : Ev c.Ok := e.mono (·.src)
  have hd : Ev d.Ok := e.mono (·.dst)
  have hj : Ev (j ∈ d.inputs) := e.mono (·.input)
  have start := (h.solution ht hd).ends.start _ hj
  suffices p : K.TrPays seam (yieldAt w.e c (w.flow c t) i - w.flow d t j) by
    change K.TrPays _ (c.give (w.entry t c) i - _) at p
    exact (p.sub (TrVanish.pays start seam)).congr (.all (sub_sub_sub_cancel_right ..))
  have k := (h.good.and (e.and cellNet)).mono (fun ⟨g, E, _⟩ => g.edge E t)
  simp only [Grid.Launch, Ev.or_iff, Ev.and_iff, Ev.exists_iff] at k
  rcases k with eq | ⟨src, dst⟩
  · exact TrPays.zero.congr (by evt [eq]; rw [eq, sub_self])
  have : Ladder := inferInstance
  apply TrPays.sub
  · -- output of dark cell
    have big : Fed c.inputs slopeCost (seam+5 + duration c) (w.flow c t) :=
      Fed.zero.congr (by evt [src]; rw [src]; rfl)
    exact ((raw_cost hc h.lf (by price) big).ends.finish _ (e.mono (·.slot))).pays.mono (by price)
  rcases dst with zero | ⟨l, hl, eq⟩
  · exact TrPays.zero.congr (by evt [zero]; rw [zero])
  -- launch suppressed by duration
  have len := (duration_eq eq).symm ▸ (h.launch l hl).1
  exact (((h.run hd).trial _ ht).fed _ hj).pays.mono (by price)

theorem support :
    ((View.all K (X 4)).restrict fun x => ¬ beamActive x).Null (w.wave t) := by
  apply View.EnvNull.wave
  exact fun q hq => paste_null (u := fun c => w.entry t c q)
    (fun _ hc => (h.solution ht hc).bounds.support _ hq)

theorem quiet [Book] (clear : Clearance) : Quiet w.e (w.wave t) := by
  have : Ladder := inferInstance
  constructor
  · have env := pasteEntry_env (by price) (u := w.entry t)
      (fun _ hc => (h.solution ht hc).bounds.env)
    exact ((env.wave (by price)).restrict allY).mono le_rfl (by norm_num) (by price)
  · intro x hx q
    have a := (h.support ht).band (b := q) (x := 2) (n := 0)
    have s := a.sym (by norm_num) _ ⟨trivial, clear x hx⟩
    simp only [View.restrict, View.all, one_mul] at s
    exact s
  · intro x hx
    have big := raw_paste_gap h.lf (z := w.entry t)
      (fun _ hc => ⟨_, (h.run hc).disk _ ht, Ev.all rfl⟩) (h.gap ht)
    have large : Ev (x ∈ work 30) := by
      evt [hx, Book.rim.deltaPos] with x pos
      exact ⟨x.1, x.2.trans (mul_le_mul_of_nonneg_right (by norm_num) pos.le)⟩
    have bd := View.bd_of.mp big.bd _ large

    have low : K.Negl ((pasteEntry (w.entry t)).low x) := by
      apply paste_negl (u := fun c => (w.entry t c).low)
      intro c hc hv q
      have a := ((h.run hc).trial t ht).low
      have b' := (a 0 q).bd _ hv
      simp only [view, one_mul] at b'
      exact bd_iff_dom.mpr b'
    exact ((bd.sub (low _)).mono (by price)).congr (.all (add_sub_cancel_right ..))

end

theorem plots : Y.Plot .arc w.wave := by
  have p := pasteEntry_plots (u := w.entry) (fun _ hc => (h.run hc).entries h.lf hc)
  exact fun _ _ => p.wave _ trivial

variable {y : ℋ (X 4)}

omit h [BeamOK] in
theorem wave_eq [Cur] {u v : Entry} {x : X 4} (e : ∀ q, u q =ᶠ[nhds x] v q) :
    u.wave =ᶠ[nhds x] v.wave := by
  have hi (q) : u.high q =ᶠ[nhds x] v.high q := by
    unfold Entry.high
    split
    · exact Filter.EventuallyEq.refl _ _
    exact e q
  have all : ∀ᶠ z in nhds x, ∀ q ∈ carrier.charges, u.high q z = v.high q z :=
    (Filter.eventually_all_finset _).mpr (fun q _ => hi q)
  filter_upwards [all] with z hz
  exact Finset.sum_congr rfl (fun q hq => congrArg (_ • ·) (hz q hq))

theorem localize (near : K.Bd (-a) (y - w.P.loc)) (t : ℋ ℝ) :
    Ev (w.wave t =ᶠ[nhds y] (w.P.raw w.e (w.printFeed t)).wave) := by
  have : Ladder := inferInstance
  have port : Ev (w.P.Has (w.P.port w.i)) := by
    evt [cellNet, h.good] with net g
    exact w.printOK.has (w.P.inputs_sub g.input)
  have e : Ev (∀ q, pasteEntry (w.entry t) q =ᶠ[nhds y] w.entry t w.P q) :=
    Ev.forall_iff.mpr fun q => paste_loc (u := fun c => w.entry t c q) port
      (.all rfl) (by price) near
  evt [e]
  rw [← w.printer]
  exact wave_eq e

omit h [BeamOK] in
theorem localSym {q : ℝ} {v : ℋ CTenF} (patch : (view w.P).has y)
    (hv : (view w.P).Band 0 2 q v) : K.Sym 2 q v y := by
  have s := hv.sym (by norm_num) _ patch
  simp only [view, one_mul] at s
  exact s

/-- From a local expansion on P to a global damping test. -/
theorem prism [Book] {u : ℋ CTenF} {ρ : ℝ}
    (clear : Clearance)
    (near : K.Bd (-a) (y - w.P.loc)) (patch : (view w.P).has y)
    (lo : -0.016*b ≤ ρ)
    (hu : (view w.P).Band 0 2 (-ρ) u)
    (expansion : ∀ t : ℋ ℝ, K.Bd (-3*b) t →
      ∀ x : ℋ (X 4), (view w.P).has x →
        K.Bd (-(12*b)) ((w.P.raw w.e (w.printFeed t)).wave x - (t^3*K.val^ρ) • u x)) :
    Prism w.e u y ρ w.wave := by
  refine ⟨lo, localSym patch hu, fun _ ht => h.quiet ht clear, h.plots, fun t ht => ?_⟩
  have : Ladder := inferInstance
  let diff : ℋ CTenF := (w.P.raw w.e (w.printFeed t)).wave - (t^3*K.val^ρ) • u
  have cap : (view w.P).Cap 2 diff := by
    have env := (raw_cost (.all w.printOK) h.lf runCost_ge
      (h.printer.run.trial t (ht.mono (by price))).fed).bounds.env
    exact ((env.wave (by price)).widen (by price)).cap.sub
      (hu.cap.const_smul (((ht.pow 3).mul (K.pow_mag _).bd).modt))

  have bd : (view w.P).Bd (-(12*b)) diff := by
    intro x hx
    simp only [view, one_mul]
    exact (expansion t ht x hx).dom
  have band := ((view_reg _).mono (by price)).renew_bd cap bd
  exact Gauge.Sym.congr (localSym patch band)
    ((h.localize near t).mono fun e => e.sub (.refl ..))

end Testbed

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Damp
