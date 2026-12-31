module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistInvariant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM

/-!
# Events in one cell

Geometry of positions in the cell, perturbations, and charges at those
positions. The key bookkeeping facts: when two charges can merge their
result is determined independently of where in the view the merger
occurs; to get nonzero residual there must be two slots among their
word supports.

Contents:
* events and duct coordinates;
* label toolkit (for use at cells' inputs and outputs, to
  relate `Rule.Trace` to the twist test);
* charge algebra;
* whole support induction `Shade.Ok.script`, including through
  flows and differentiations;
* motion through local operations. In particular
  `Rule.moves_mul`: exact merger phases at joins, with stability
  along the movement, as ensured by support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false -- uniform Kit hypothesis in cell library

open scoped Price

open scoped Accelerate
open Fifth Scale Cell Far

variable [Epoch] [Kit]

variable {c : ℋ Cell} {p p' : ℋ Port} {i : ℋ Addr} {n : ℋ ℤ}
  {x x' : ℋ (X 4)} {w w' : ℋ (X 3)} {s : ℋ ℝ} {d b : ℝ}

/-! ## Events -/

abbrev VertexHas (v : ℋ Vertex) (p : ℋ Port) : Prop := Ev (board.AtVertex v p)

theorem Here.ok (hx : Here c x) : Ev c.Ok := view_ok hx

theorem Here.where (hx : Here c x) : ∃ p : ℋ Port, Has c p :=
  let ⟨p, hp, _⟩ := hx; ⟨p, hp⟩

theorem Here.nudge (hx : Here c x) (hd : a ≤ d) (he : K.Fine d (x' - x)) :
    Here c x' := view_ball hx (he.mono hd).bd

theorem Here.congr (hx : Here c x) (he : Ev (x = x')) :
    Here c x' := hx.nudge le_rfl (Fine.via_eq he).back

theorem Has.vertex (hp : Has c p) : VertexHas c.vertex p := by
  evt [hp]; exact hp.vertex

theorem Has.out (hp : Has c p) : Ev (board.HasOut p) := by evt [hp]; exact hp.out

theorem Has.port (hp : Has c p) : Ev (c.port (c.slot p) = p) := by
  evt [hp, cellNet]; exact hp.port

theorem Has.slot (hp : Has c p) : Ev (c.slot p ∈ c.slots) := by
  evt [hp, cellNet]; exact hp.slot

theorem Has.ok (hp : Has c p) : Ev c.Ok := ok_of_has hp

theorem Has.leg (hp : Has c p) (hp' : Has c p') (hl : Ev (c.leg ≠ none)) : Ev (p = p') := by
  evt [hp, hp', hl]; exact Option.some.inj ((hp.leg hl).symm.trans (hp'.leg hl))

theorem Has.congr (hp : Has c p) (he : Ev (p = p')) : Has c p' := by evt [hp, he]; rwa [← he]

theorem has (hc : Ev c.Ok) (hi : Ev (i ∈ c.slots)) : Has c (c.port i) :=
  slot_has hc hi

theorem input_slot (hi : Ev (i ∈ c.inputs)) : Ev (i ∈ c.slots) := by
  evt [hi]; exact c.inputs_sub hi

theorem name (hc : Ev c.Ok) (hi : Ev (i ∈ c.slots)) : Ev (c.slot (c.port i) = i) := by
  evt [hc, hi, cellNet]; exact hc.slot hi

local macro "fair" : tactic => `(tactic| (have : Ladder := inferInstance; price))

/-! ### Duct positions of events -/

theorem Width.opening (hw : Width w) : Opening w :=
  Cell.opening (by fair) hw

theorem Width.broad (hw : Width w) : K.Bd (-0.998 * a) w :=
  hw.opening.bd'

theorem window_nudge {t : ℋ ℝ} (hs : Window c s) (hd : a ≤ d)
    (he : K.Fine d (t - s)) : Window c t :=
  hs.close (by fair) (he.mono hd).bd

/-- Admissible duct place (corresponding Eulerian point in the view). -/
structure Place (c : ℋ Cell) (p : ℋ Port) (r : ℋ (X 4)) : Prop where
  has : Has c p
  duct : Duct.Here (c.tube p) r
  here : Here c ((c.tube p).emb r)

variable {r r' : ℋ (X 4)}

theorem place_open (hp : Has c p) (hs : Window c s) (hw : Opening w) :
    Place c p (X.cons s w) :=
  ⟨hp, hs.here hp hw.bd', (hs.near hp hw).view hp⟩

theorem place (hp : Has c p) (hs : Window c s) (hw : Width w) :
    Place c p (X.cons s w) := place_open hp hs hw.opening

namespace Here

theorem cell_congr (hx : Here c x) {d : ℋ Cell} (he : Ev (c = d)) : Here d x := by
  obtain ⟨p, hp, r, hr, h⟩ := hx
  exact ⟨p, by evt [hp, he]; rwa [← he], r, hr, by evt [h, he]; rwa [← he]⟩

theorem inside (hx : Here c x) (hp : Has c p) :
    Duct.Inside (c.tube p) x := view_inside hx hp

theorem emb (hx : Here c x) (hp : Has c p) :
    Ev ((c.tube p).emb ((c.tube p).back x) = x) := (hx.inside hp).eq

theorem place (hx : Here c x) (hp : Has c p) :
    Place c p ((c.tube p).back x) :=
  ⟨hp, (hx.inside hp).here, hx.congr ((hx.emb hp).mono Eq.symm)⟩

theorem event (hx : Here c x) (hp : Has c p) :
    Ev ((c.tube p).emb (X.cons ((c.tube p).time x) ((c.tube p).labels x)) = x) := by
  simpa only [Duct.time, Duct.labels, X.cons_tail] using hx.emb hp

theorem window (hx : Here c x) (hp : Has c p) :
    Window c ((c.tube p).time x) := view_window hx hp

theorem fine (hx : Here c x) (hp : Has c p) (hd : a ≤ d) (he : K.Fine d (x' - x)) :
    K.Fine d ((c.tube p).back x' - (c.tube p).back x) := by
  obtain ⟨e, he', hh⟩ := he.exists_bd
  exact (back_close hp (hx.inside hp) (by fair) hh).2.fine (by price)

theorem time (hx : Here c x) (hp : Has c p) (hd : a ≤ d) (he : K.Fine d (x' - x)) :
    K.Fine d ((c.tube p).time x' - (c.tube p).time x) :=
  (hx.fine hp hd he).map (ContinuousLinearMap.proj (φ := fun _ => ℝ) 0)

theorem label (hx : Here c x) (hp : Has c p) (hd : a ≤ d) (he : K.Fine d (x' - x)) :
    K.Fine d ((c.tube p).labels x' - (c.tube p).labels x) :=
  (hx.fine hp hd he).map (X.tailL 3)

end Here

theorem duct_near (hp : Has c p) (hr : Duct.Here (c.tube p) r) (he : K.Bd (-0.998 * a) (r' - r)) :
    Duct.Here (c.tube p) r' :=
  hr.add (he.dom_of_lo ((duct_bounds hp).radius.mono (by fair)))

theorem duct_lip (hp : Has c p) (hr : Duct.Here (c.tube p) r)
    (hr' : Duct.Here (c.tube p) r') (he : K.Bd b (r' - r)) :
    K.Bd b ((c.tube p).emb r' - (c.tube p).emb r) :=
  .of_dom (((clear hp).lip hr hr').trans he.norm.dom)

theorem duct_fine (hp : Has c p) (hr : Duct.Here (c.tube p) r)
    (hd : a ≤ d) (he : K.Fine d (r' - r)) :
    K.Fine d ((c.tube p).emb r' - (c.tube p).emb r) := by
  obtain ⟨_, _, hh⟩ := he.exists_bd
  exact (duct_lip hp hr (duct_near hp hr (hh.mono (by fair))) hh).fine (by price)

namespace Place

theorem nudge (hr : Place c p r) (hd : a ≤ d) (he : K.Fine d (r' - r)) : Place c p r' :=
  ⟨hr.has, duct_near hr.has hr.duct (he.bd.mono (by fair)),
    hr.here.nudge hd (duct_fine hr.has hr.duct hd he)⟩

theorem fine (hr : Place c p r) (hd : a ≤ d) (he : K.Fine d (r' - r)) :
    K.Fine d ((c.tube p).emb r' - (c.tube p).emb r) :=
  duct_fine hr.has hr.duct hd he

theorem back (hr : Place c p r) : Ev ((c.tube p).back ((c.tube p).emb r) = r) :=
  ((clear hr.has).sound hr.duct).back_eq

theorem window (hr : Place c p r) : Window c (r 0) :=
  (hr.here.window hr.has).congr (hr.back.mono (congrArg (fun v : X 4 => v 0)))

theorem time (hr : Place c p (X.cons s w)) :
    Ev ((c.tube p).time ((c.tube p).emb (X.cons s w)) = s) := by
  evt [hr.back] with h
  rw [Duct.time, h, X.cons_zero]

theorem label (hr : Place c p (X.cons s w)) :
    Ev ((c.tube p).labels ((c.tube p).emb (X.cons s w)) = w) := by
  evt [hr.back] with h
  rw [Duct.labels, h, X.tail_cons]

end Place

/-! ## Label conventions and trace tests

A companion toolkit for using the invariants on the edges of
a cell. Work with the port's physical label and local width units
at any vertex.
-/

section

variable {R : Rule} {v : ℋ Vertex} {L : ℋ (Leap (X 3))}

namespace VertexHas

variable (hp : VertexHas v p)
include hp

theorem cong (he : Ev (p = p')) : VertexHas v p' := by evt [hp, he]; rwa [← he]

theorem down_up (w : ℋ (X 3)) : Ev (fromLocal p v (toLocal p v w) = w) :=
  (from_to hp).mono (· _)

theorem up_down (w : ℋ (X 3)) : Ev (toLocal p v (fromLocal p v w) = w) :=
  (to_from hp).mono (· _)

theorem up_down_leap (L : ℋ (Leap (X 3))) :
    Ev ((L.map (fromLocal p v)).map (toLocal p v) = L) := by
  evt [to_from hp] with e
  exact Leap.ext (e _) (funext fun _ => e _)

theorem up (hw : Width w) : K.Bd 0 (toLocal p v w) :=
  (toLocal_bd hp le_rfl hw).mono (by price)

theorem down (hw : K.Bd 0 w) : Width (fromLocal p v w) :=
  (fromLocal_bd hp le_rfl hw).mono (by price)

theorem wander_up (d : ℝ) (w : ℋ (X 3)) :
    K.Wander d (-(d - a)) (toLocal p v) w := by
  rw [neg_sub]
  exact toLocal_drift hp w d

theorem wander_down (d : ℝ) (w : ℋ (X 3)) :
    K.Wander (d - a) (-d) (fromLocal p v) w := by
  have e := fromLocal_drift hp w (d - a)
  rwa [show -a - (d - a) = -d by ring] at e

theorem up_fine (h : K.Fine d (w' - w)) :
    K.Fine (d - a) (toLocal p v w' - toLocal p v w) :=
  wander_fine (fun y _ => hp.wander_up _ y) h

theorem up_bd (h : K.Bd b (w' - w)) :
    K.Bd (b + a) (toLocal p v w' - toLocal p v w) := by
  apply Bd.close
  intro e he
  exact (hp.up_fine (d := -e + a) (h.fine (by price))).bd.mono (by price)

theorem wiggle (hl : Wiggle d L) : Wiggle (d - a) (L.map (toLocal p v)) :=
  hl.map fun w _ => hp.wander_up _ w

theorem wiggle_down (hl : Wiggle (d - a) L) : Wiggle d (L.map (fromLocal p v)) :=
  hl.map fun w _ => hp.wander_down _ w

end VertexHas

namespace Lit

variable {u : ℋ HTrace} {lit : ℋ ℤ → ℋ (X 3) → Prop}

theorem local_label (hu : Lit lit v p u) (hp : VertexHas v p) (hn : Tone n) (hw : K.Bd 0 w)
    (hs : ¬ K.Negl (u n w)) : lit n (fromLocal p v w) :=
  hu n hn _ (hp.down hw) (sig_of_eq ((hp.up_down w).mono (congrArg (u n))) hs)

theorem vanish (hu : K.TrVanish u) : Lit lit v p u :=
  fun n _ _ _ hs => (hs (hu n _)).elim

end Lit

def Tight (u : ℋ HTrace) :=
  ∀ (n : ℋ ℤ) (w : ℋ (X 3)), ¬ K.Negl (u n w) → Tone n ∧ K.Bd 0 w

theorem tight {u : ℋ HTrace} (hu : Safe d b u) : Tight u := by
  intro n w hs
  exact ⟨by_contra fun h => hs (hu.tight n h w),
    by_contra fun h => hs ((hu.rapid n).support w h)⟩

namespace Rule

abbrev LitTrace (R : Rule) (p : ℋ Port) (v : ℋ Vertex) (u : ℋ HTrace) :=
  Lit (fun _ => R.lit p) v p u

/-- Frequency expression in local widths. -/
def Frequency (R : Rule) (p : ℋ Port) (v : ℋ Vertex) (ω : ℋ (X 3 → ℝ)) :=
  Ev (∀ w, R.freq p w = ω (toLocal p v w))

variable {u : ℋ (ℝ → HTrace)} {vel : ℋ (X 3)} {ω : ℋ (X 3 → ℝ)}

/-- A typical entry point: straight twist to trace test
(permitting much more general leaps, within a lane). -/
theorem of_twists (hp : VertexHas v p)
    (hu : ∀ t : ℋ ℝ, dom t → Safe 0.25 b (u t))
    (hl : ∀ t : ℋ ℝ, dom t → R.LitTrace p v (u t))
    (hf : R.Frequency p v ω) (hs : K.StableFreq ω) (hv : K.Modt vel)
    (ht : K.TrTwists vel ω u)
    (lane : ∀ L : ℋ (Leap (X 3)), R.Good p L → Heads 0.25 (L.map (toLocal p v)) vel) :
    R.Trace p v u where
  lit := hl
  mode n hn L hL := by
    refine (lane L hL).modeEval (hp.wiggle hL.wiggle) hv
      (fun t h y => ((hu t h).rapid n).band.all_sym (by norm_num) y) ?_
    intro x hx
    apply Mode.shift_freq (ht n x)
    refine ((hs.fine _ x (hp.up hL.width) hx).smul (tone_bd hn.tight.le)).congr ?_
    evt [hf]
    rw [hf, smul_eq_mul, mul_sub]

/-- A trace conclusion with everything needed to read off twists.
Here `p` is the port used to read the trace (from its own mode data),
`v` is the vertex whose coordinates are used in it. -/
structure Output (R : Rule) (p : ℋ Port) (v : ℋ Vertex) (u : ℋ (ℝ → HTrace)) : Prop
    extends R.Trace p v u where
  rate : a ≤ R.y
  stable : Stable R.lit R.y
  has : VertexHas v p
  tight : ∀ t : ℋ ℝ, dom t → Tight (u t)

/-- Turning the trace condition into a mode test **without** harmonic,
base width or lighting hypotheses. If there's a non-negligible
value on the leap those hypotheses are available. -/
theorem Output.read (hu : R.Output p v u)
    (hl : Wiggle (R.y - a) L) (lane : R.lane p (L.map (fromLocal p v))) (n : ℋ ℤ) :
    K.Mode (fun t => t * (n * R.freq p (fromLocal p v L.x))) (fun t => u t n (L.path t)) := by
  by_cases h : ∀ t : ℋ ℝ, dom t → K.Negl (u t n (L.path t))
  · exact Mode.of_negl h
  push Not at h
  obtain ⟨t, h0, hs⟩ := h
  have hp := hu.has
  obtain ⟨hn, hb⟩ := hu.tight t h0 n _ hs
  have hwig := hp.wiggle_down hl
  have hstep := (hwig.step h0).back
  have hg : R.Good p (L.map (fromLocal p v)) :=
    ⟨(hstep.mono hu.rate).bd.land (hp.down hb),
      hu.stable ((hu.lit t h0).local_label hp hn hb hs) (Ev.all rfl) hstep, hwig, lane⟩
  refine (hu.mode n hn _ hg).congr fun t _ => ?_
  evt [to_from hp] with e
  rw [Leap.map_path, e]

theorem Frequency.get (hf : R.Frequency p v ω) (hp : VertexHas v p) (w : ℋ (X 3)) :
    Ev (R.freq p (fromLocal p v w) = ω w) := by
  evt [hf, hp.up_down w] with h e
  rw [h, e]

theorem Output.twists (hu : R.Output p v u)
    (hv : K.Fine (R.y - a) vel)
    (lane : ∀ x : ℋ (X 3), R.lane p ((Leap.line x vel).map (fromLocal p v)))
    (hf : R.Frequency p v ω) :
    K.TrTwists vel ω u := by
  intro n x
  apply (hu.read (.line x hv) (lane x) n).congr_phase
  intro t _
  evt [hf.get hu.has x] with e
  rw [Leap.line_x, e]

theorem of_safe (hp : VertexHas v p) (hy : a ≤ R.y)
    (hu : ∀ t : ℋ ℝ, dom t → Safe (R.y - a) b (u t))
    (hl : ∀ t : ℋ ℝ, dom t → R.LitTrace p v (u t))
    (ht : K.TrPlots .arc u)
    (hf : Ev (R.freq p = 0)) :
    R.Trace p v u where
  lit := hl
  mode n hn L hL := by
    have h := (hp.wiggle hL.wiggle).eval
      (fun t h y _ => ((hu t h).rapid n).band.all_sym (by price) y)
      (fun y _ => ht n y)
    apply (mode_zero.mpr h).congr_phase
    intro _ _
    evt [hf]; simp [hf]

theorem of_vanish (hv : ∀ t : ℋ ℝ, dom t → K.TrVanish (u t)) : R.Trace p v u where
  lit t ht := Lit.vanish (hv t ht)
  mode n _ _ _ := Mode.of_negl fun t ht => hv t ht n _

theorem of_constant {g : ℋ HTrace} (hp : VertexHas v p) (hy : a ≤ R.y)
    (hg : Safe (R.y - a) b g) (hl : R.LitTrace p v g)
    (hf : Ev (R.freq p = 0)) : R.Trace p v (fun _ => g) := by
  refine of_safe hp hy (fun _ _ => hg) (fun _ _ => hl) ?_ hf
  exact trTwists_zero_zero.mp (hg.trTwists (by price) Fine.zero)

end Rule

end

/-! ## Charges on the view -/

variable {q q₁ q₂ q' : ℋ Charge}

theorem Here.bounds (hx : Here c x) : ChargeBounds c x :=
  charge hx

theorem Token.low : Token .lf :=
  (view_carrier default).low_mem

theorem token_count : K.Bd 0 (carrier.charges.card : ℋ ℝ) :=
  (view_carrier default).count

theorem Merge.result (hm : Merge q₁ q₂ q x) (he : Ev (q = q')) : Merge q₁ q₂ q' x :=
  ⟨hm.left, hm.right, On.congr hm.out he, hm.defect.congr (by evt [he]; rw [he])⟩

namespace Lives

theorem token (hq : Lives q x) : Token q := hq.mem

theorem congr (hq : Lives q x) (he : Ev (q = q')) : Lives q' x := On.congr hq he

theorem harmonic (hq : Lives (.harm p n) x) (hx : Here c x) :
    Has c p ∧ Tone n ∧ Width ((c.tube p).labels x) :=
  let ⟨hp, hn, hw, _⟩ := hx.bounds.harmonic.mp hq
  ⟨hp, hn, hw⟩

theorem nudge (hq : Lives q x) (he : K.Fine a (x' - x)) : Lives q x' :=
  allowed_ball hq he.bd

end Lives

section
variable [Cur]

omit [Kit]
theorem word_lf (c : Cell) : word c .lf = 0 := rfl

theorem word_harm (c : Cell) (p : Port) (n : ℤ) :
    word c (.harm p n) = single (c.slot p) n := rfl

end

theorem support_harm (c : ℋ Cell) (p : ℋ Port) (hn : Tone n) :
    Ev ((word c (.harm p n)).support = {c.slot p}) := by
  evt [hn.nonzero] with h
  rw [word_harm, Finsupp.support_single _ h]

theorem Lives.support (hq : Lives q x) (hx : Here c x) :
    Ev ((word c q).support ⊆ c.slots) :=
  hx.bounds.support hq

theorem Lives.has (hq : Lives q x) (hx : Here c x) (hi : Ev (i ∈ (word c q).support)) :
    Has c (c.port i) := by
  apply Twist.has hx.ok
  evt [hi, hq.support hx] with hi h
  exact h hi

/-! ### Merge algebra

Keys add, words need not. The failure of literal word addition
is called a residual; we show it requires at least two slots
between the sides (`Reads.two_slots`).
-/

section
variable [Cur]

abbrev recipe (c : Cell) := book.recipe c.vertex

/-- A word (on the cell's slots) representing a charge by its key.
For example, the sum of two words represents a charge from their merger. -/
structure Reads (c : Cell) (w : Word) (q : Charge) : Prop where
  ok : c.Ok
  support : w.support ⊆ c.slots
  valid : q.Valid board book
  vertex : q.AtVertex board c.vertex
  proj : (recipe c).proj w = (recipe c).proj (word c q)

namespace Reads

variable {c : Cell} {w : Word} {q : Charge} (h : Reads c w q)
include h
omit [Kit]

theorem kernel : (recipe c).proj (w - word c q) = 0 := by
  rw [Recipe.proj_sub, h.proj, sub_self]

theorem kind :
    word c q = (recipe c).proj w ∨ ∃ (i : Addr) (n : ℤ), n ≠ 0 ∧ word c q = single i n := by
  rw [h.proj]
  cases q with
  | lf =>
    left
    exact (Recipe.proj_zero _).symm
  | harm p n =>
    right
    exact ⟨_, _, h.valid.2, rfl⟩
  | mixed v w =>
    left
    have : v = c.vertex := h.vertex
    subst v
    exact h.valid.2.2.1.symm

variable [CellNet]

theorem eq : q = Charge.ofWord board book c.vertex w :=
  (CellNet.book_ok.ofWord_eq h.ok.vertex
    (h.support.trans h.ok.slots_sub) h.valid h.vertex h.proj).symm

theorem slot {p : Port} (hp : c.Has p) {n : ℤ} (he : w = single (c.slot p) n) :
    q = .harmonic p n := by
  rw [h.eq, he]
  exact CellNet.book_ok.ofWord_slot h.ok.vertex hp.vertex n

theorem two_slots (hne : w ≠ word c q) :
    ∃ i j, i ∈ w.support ∧ j ∈ w.support ∧ i ≠ j := by
  by_contra! he
  apply hne
  rcases Finset.eq_empty_or_nonempty w.support with hw | ⟨i, hi⟩
  · rw [h.eq, Finsupp.support_eq_empty.mp hw, CellNet.book_ok.ofWord_zero h.ok.vertex, word_lf]
  · have hs : w.support ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (he j i hj hi)
    have hi := h.support hi
    rw [← h.ok.slot hi] at hs
    obtain ⟨n, hn⟩ := Finsupp.support_subset_singleton'.mp hs
    rw [h.slot (h.ok.has hi) hn, word, Charge.word_harmonic]
    exact hn

end Reads
end

theorem Lives.reads (hq : Lives q x) (hx : Here c x) : Ev (Reads c (word c q) q) := by
  evt [hx.ok, hq.support hx, hq.token, hx.bounds.atVertex hq] with hc hs hq hv
  exact ⟨hc, hs, (mem_charges.mp hq).1, hv, rfl⟩

namespace Merge

variable (hm : Merge q₁ q₂ q x)
include hm

theorem inl : Lives q₁ x := hm.left

theorem inr : Lives q₂ x := hm.right

theorem res : Lives q x := hm.out

theorem sum (hx : Here c x) : Ev (Reads c (word c q₁ + word c q₂) q) := by
  evt [hm.inl.support hx, hm.inr.support hx, hm.res.reads hx, hx.bounds.key_add hm]
    with hl hr h he
  refine ⟨h.ok, support_add hl hr, h.valid, h.vertex, ?_⟩
  rw [Recipe.proj_add]
  exact he.symm

/-- A merger persists nearby. Use existence of a merger there;
by the key it must be the same. -/
theorem nudge (hx : Here c x) (he : K.Fine a (x' - x)) : Merge q₁ q₂ q x' := by
  have hx' := hx.nudge le_rfl he
  have hl := hm.inl.nudge he
  have hr := hm.inr.nudge he
  obtain ⟨r, H⟩ := (view_carrier c).joins hx' hl hr
  change Merge q₁ q₂ r x' at H
  apply H.result
  evt [cellNet, H.sum hx', hm.sum hx] with net h' h
  exact h'.eq.trans h.eq.symm

end Merge

/-! ### Shades from apertures -/

variable {A : Aperture}

abbrev Glows (c : ℋ Cell) (A : Aperture) (p : ℋ Port) (x : ℋ (X 4)) : Prop :=
  A p ((c.tube p).labels x)

theorem sum_glows (hl : (castShade c A).seen q₁ x) (hr : (castShade c A).seen q₂ x)
    (hi : Ev (i ∈ (word c q₁ + word c q₂).support)) : Glows c A (c.port i) x :=
  (Ev.or_iff.mp (hi.mono fun h => Finset.mem_union.mp (Finsupp.support_add h))).elim (hl i) (hr i)

theorem Stable.congr (ha : Stable A d) (hw : A p w) (he : Ev (p = p')) (h : Ev (w = w')) :
    A p' w' := ha hw he (Fine.via_eq h).back

theorem Glows.port (h : Glows c A p x) (ha : Stable A d) (he : Ev (p = p')) : Glows c A p' x :=
  ha.congr h he (by evt [he]; rw [he])

theorem sees_harm (ha : Stable A d) (hp : Has c p) (hn : Tone n) :
    (castShade c A).seen (.harm p n) x ↔ Glows c A p x := by
  have hs := support_harm c p hn
  constructor
  · intro h
    exact Glows.port (h _ (by evt [hs]; simp [hs])) ha hp.port
  · intro h i hi
    apply h.port ha
    evt [hi, hs, hp.port] with hi hs he
    rw [hs, Finset.mem_singleton] at hi
    rw [hi, he]

theorem cast_ok (hd : a ≤ d) (ha : Stable A d) (hs : Saturated A c) :
    (castShade c A).Ok c d where
  low _ i hi := by
    exfalso
    simp [word_lf, Ev.const_iff] at hi
  cong h he _ hi := h _ (by evt [hi, he]; rwa [he])
  lit_eq h he := ha.congr h (Ev.all rfl) he
  ray hx hq :=
    let ⟨hp, hn, _⟩ := Lives.harmonic hq hx
    sees_harm ha hp hn
  add {q₁ q₂ q x} hx hm hl hr := by
    by_cases he : Ev (residual c q₁ q₂ q = 0)
    · intro i hi
      apply sum_glows hl hr
      evt [he, hi]; rwa [sub_eq_zero.mp he]
    · exact hs ⟨hx, hm, Ev.not_iff.mpr he, hl, hr⟩
  stable hx hq h he _ hi :=
    ha (h _ hi) (Ev.all rfl) (Here.label hx (Lives.has hq hx hi) hd he)

theorem Rule.Works.shade {R : Rule} {P : Policy} (h : R.Works P c) :
    (R.shade c).Ok c R.y := cast_ok h.floor.1 h.stable h.saturated

namespace Spill
variable (hs : Spill c A x q₁ q₂ q)
include hs

local notation "V₁₂" => (word c q₁ + word c q₂)

theorem sum : Ev (Reads c V₁₂ q) := hs.joins.sum hs.here

theorem slot (hi : Ev (i ∈ (V₁₂).support)) : Ev (i ∈ c.slots) := by
  evt [hi, hs.sum] with hi h
  exact h.support hi

theorem port (hi : Ev (i ∈ (V₁₂).support)) : Has c (c.port i) := has hs.here.ok (hs.slot hi)

theorem glows (hi : Ev (i ∈ (V₁₂).support)) : Glows c A (c.port i) x :=
  sum_glows hs.left hs.right hi

theorem two : ∃ p p' : ℋ Port, Has c p ∧ Has c p' ∧ Glows c A p x ∧ Glows c A p' x ∧ Ev (p ≠ p') := by
  have h : Ev (∃ i j, i ∈ (V₁₂).support ∧ j ∈ (V₁₂).support ∧ i ≠ j) := by
    evt [hs.sum, hs.ne, cellNet] with h hr net
    exact h.two_slots (sub_ne_zero.mp hr)
  simp only [Ev.exists_iff, Ev.and_iff] at h
  obtain ⟨i, j, hi, hj, hne⟩ := h
  refine ⟨_, _, hs.port hi, hs.port hj, hs.glows hi, hs.glows hj, ?_⟩
  evt [hne, hs.here.ok, hs.slot hi, hs.slot hj, cellNet] with hne hc hi hj net
  intro e
  apply hne
  rw [← hc.slot hi, ← hc.slot hj, e]

end Spill

/-- No spills: words simply add under all relevant mergers. -/
def Closed (c : ℋ Cell) (A : Aperture) : Prop :=
  ∀ ⦃x : ℋ (X 4)⦄ ⦃q₁ q₂ q : ℋ Charge⦄, ¬ Spill c A x q₁ q₂ q

namespace Closed

theorem saturated (h : Closed c A) : Saturated A c :=
  fun hs => (h hs).elim

theorem print (hv : Ev (∃ k, c.vertex = .print k)) : Closed c A := by
  intro _ _ _ _ hs
  apply Ev.const_iff.mp
  evt [hv, hs.sum, hs.ne] with hv h hn
  obtain ⟨_, he⟩ := hv
  have emp : (recipe c).keys = ∅ := by rw [recipe, he]; rfl
  apply hn
  simpa [residual, Recipe.proj, emp] using h.kernel

theorem one (h : ∀ ⦃x : ℋ (X 4)⦄, Here c x → ∀ ⦃p p' : ℋ Port⦄, Has c p → Has c p' →
      Glows c A p x → Glows c A p' x → Ev (p = p')) : Closed c A := by
  intro _ _ _ _ hs
  obtain ⟨_, _, hp, hp', hl, hl', hne⟩ := hs.two
  exact Ev.not_iff.mp hne (h hs.here hp hp' hl hl')

theorem leg (hl : Ev (c.leg ≠ none)) : Closed c A :=
  one fun _ _ _ _ hp hp' _ _ => hp.leg hp' hl

end Closed

/-! ## Support induction

### Operations at an event

For the shift induction we also want to follow individual terms
in a product, including support information, so we treat the case
of an individual merger among these support lemmas.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℋ Scalar} {S : Shade} {t : ℋ ℝ}

abbrev Rough (c : ℋ Cell) (u : ℋ (Charge → X 4 → E)) :=
  ∃ b, (view c).Env carrier 0.051 b u

theorem rough {u : ℋ (ℝ → Scalar)} (h : Cell.Ready c dom u) (ht : dom t) :
    Rough c (u t) :=
  let ⟨_, h⟩ := h
  ⟨_, h _ ht⟩

namespace Rough
variable {u : ℋ (Charge → X 4 → E)}

theorem lives (h : Rough c u) (hq : Token q) (hx : Here c x) (hs : ¬ K.Negl (u q x)) :
    Lives q x := by
  by_contra ho
  obtain ⟨_, h⟩ := h
  exact hs (env_off h hq hx ho)

theorem modt (h : Rough c u) (hq : Token q) (hx : Here c x) : K.Modt (u q x) :=
  let ⟨_, h⟩ := h
  (env_pin h (by norm_num) hq hx).bd.modt

theorem cont (h : Rough c u) (hq : Token q) (hx : Here c x) :
    Ev (ContinuousAt (u q) x) :=
  let ⟨_, h⟩ := h
  (env_pin h (by norm_num) hq hx).uc.continuous

theorem pi {ι : Type} [Fintype ι] {v : ℋ (Charge → X 4 → ι → E)}
    (h : ∀ i, Rough c (fun q x => v q x i)) : Rough c v := by
  choose b hb using h
  obtain ⟨d, hd⟩ := Finite.exists_le b
  exact ⟨d, .pi fun i => (hb i).mono (hd i)⟩

end Rough

theorem roughEntry {v : ℋ (ℝ → Entry)}
    (h : ∀ i, Cell.Ready c dom (fun t => piece (v t) i)) (ht : dom t) :
    Rough c (v t) :=
  .pi fun i => rough (h i) ht

theorem gentle_modt (hg : Gentle c g) (hq : Token q) (hx : Here c x) :
    K.Modt (g q x) :=
  let ⟨_, h⟩ := hg
  (h q hq x hx).1.modt

namespace Visible

theorem congr (h : Visible S q x) (hs : S.Ok c d) (he : Ev (q = q')) : Visible S q' x :=
  ⟨h.lives.congr he, hs.cong h.seen he⟩

theorem nudge (h : Visible S q x) (hs : S.Ok c d) (hd : a ≤ d) (hx : Here c x)
    (he : K.Fine d (x' - x)) : Visible S q x' :=
  ⟨h.lives.nudge (he.mono hd), hs.stable hx h.lives h.seen he⟩

theorem lit (h : Visible S (.harm p n) x) (hs : S.Ok c d) (hx : Here c x) :
    S.lit p n ((c.tube p).labels x) :=
  (hs.ray hx h.lives).mp h.seen

end Visible

def mergeTerm [Cur] (q₁ q₂ q : Charge) (f g : Scalar) (x : X 4) :=
  carrier.merge K.val q₁ q₂ q x * (f q₁ x * g q₂ x)

/-- The support of an individual merger. -/
theorem merge_support (rf : Rough c f) (rg : Rough c g)
    (hf : S.Allows c f) (hg : S.Allows c g)
    (hl : Token q₁) (hr : Token q₂) (hq : Token q) (hx : Here c x)
    (hs : ¬ K.Negl (mergeTerm q₁ q₂ q f g x)) :
    Visible S q₁ x ∧ Visible S q₂ x ∧ Merge q₁ q₂ q x := by
  have hc := view_carrier c
  have h : ¬ K.Negl (f q₁ x * g q₂ x) :=
    sig_smul ((hc.merge_global hl hr hq).bd.bare_val x hx).modt hs
  have hg' : Visible S q₂ x := hg q₂ hr x hx (sig_smul (rf.modt hl hx) h)
  have hf' : Visible S q₁ x :=
    hf q₁ hl x hx (sig_smul (rg.modt hr hx) (sig_of_eq (Ev.all (mul_comm _ _)) h))
  refine ⟨hf', hg', ?_⟩
  by_contra hm
  apply hs
  apply Negl.zero.congr
  evt [hc.merge_zero hx hf'.lives hg'.lives hq hm] with e
  rw [mergeTerm, e.self_of_nhds, Pi.zero_apply, zero_mul]

namespace Shade.Allows

omit [NormedSpace ℝ E] in
theorem pure (hs : S.Ok c d) (u : ℋ (X 4 → E)) : S.Allows c (carrier.pure u) := by
  intro q hq x hx h
  apply Visible.congr ⟨(view_carrier c).low _ hx, hs.low _⟩ hs
  by_contra he
  apply h
  apply Negl.zero.congr
  evt [Ev.not_iff.mpr he] with hne
  rw [carrier.pure_eq_zero u (Ne.symm hne)]
  rfl

theorem add (hf : S.Allows c f) (hg : S.Allows c g) : S.Allows c (f + g) :=
  fun _ hq _ hx h => (sig_add h).elim (hf _ hq _ hx) (hg _ hq _ hx)

theorem diag (hf : S.Allows c f) (hg : Gentle c g) : S.Allows c (g * f) :=
  fun _ hq _ hx h => hf _ hq _ hx (sig_smul (gentle_modt hg hq hx) h)

theorem mul (hf : S.Allows c f) (hg : S.Allows c g) (hs : S.Ok c d)
    (rf : Rough c f) (rg : Rough c g) :
    S.Allows c (carrier.mul K.val f g) := by
  intro q hq x hx h
  by_contra h0
  apply h
  change K.Negl (∑ i ∈ carrier.charges, ∑ j ∈ carrier.charges, mergeTerm i j q f g x)
  refine Negl.hsum token_count.modt fun i hi => Negl.hsum token_count.modt fun j hj => ?_
  by_contra hn
  have ⟨hl, hr, hm⟩ := merge_support rf rg hf hg hi hj hq hx hn
  exact h0 ⟨hm.res, hs.add hx hm hl.seen hr.seen⟩

theorem pd (hf : S.Allows c f) (hs : S.Ok c d) (hd : a ≤ d) (rf : Rough c f) (i : Fin 4) :
    S.Allows c (fun q => pd i (f q)) := by
  intro q hq x hx h
  obtain ⟨_, env⟩ := rf
  obtain ⟨z, hz, h⟩ := pd_support i
    (fun _ he => env_pin env (by norm_num) hq (hx.nudge hd he)) h
  have here := hx.nudge hd hz
  exact (hf q hq z here h).nudge hs hd here hz.back

theorem approx {u : ℕ → ℋ (ℝ → Scalar)} {v : ℋ (ℝ → Scalar)}
    (hc : ∀ n, Close c dom n (u n) v) (ht : dom t)
    (h : ∀ n, S.Allows c (u n t)) : S.Allows c (v t) := by
  intro q hq x hx hsig
  by_contra hs
  apply hsig
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  have h0 : K.Negl (u n t q x) := by
    by_contra hn
    exact hs (h n q hq x hx hn)
  exact ((hc n t ht q hq x hx).back.mono (by price)).land (h0 b)

end Shade.Allows

/-! ### Support in the flow

We only need symbol or value control on the output piece
as provided by `Cell.Ready`. In particular when such a piece is
significant it is already known that the charge there is allowed.
Thus we can follow an output harmonic backwards on its duct,
using the cell passage rules at labels of cost a.
-/

theorem write_split (c : ℋ Cell) (q : ℋ Charge) :
    Ev (∀ f, c.writeOut f q = 0) ∨ ∃ (p : ℋ Port) (n : ℋ ℤ), Ev (q = .harm p n) := by
  rcases split_charge q with h | h | ⟨_, _, h⟩
  · left; evt [h]; rw [h]; intro; rfl
  · exact .inr h
  · left; evt [h]; rw [h]; intro; rfl

theorem passage_width (hp : Has c p) (hs : Window c s) (hw : Width w) :
    Passage c p s w :=
  ⟨hp, hs, hw.opening⟩

theorem write_harm (hp : Has c p) (hw : Width ((c.tube p).labels x)) :
    Ev (∀ (f : PathData) (n : ℤ), c.writeOut f (.harm p n) x =
      f p n ((c.tube p).time x, (c.tube p).labels x)) := by
  evt [hp, belt_one hw] with hp hb
  simp [writeOut, hp, hb]

section

open ER
open scoped Matrix Matrix.Norms.Elementwise

namespace Shade.Ok

variable (hs : S.Ok c d)
include hs

theorem allows_write {f : ℋ PathData} {i : IdS}
    (hf : ∀ (p : ℋ Port) (n : ℋ ℤ), Has c p → Tone n →
      ∀ (s : ℋ ℝ) (w : ℋ (X 3)), Window c s → Width w →
      ¬ K.Negl (f p n (s, w)) → S.lit p n w)
    (hr : Rough c (piece (c.writeOut f) i)) :
    S.Allows c (piece (c.writeOut f) i) := by
  intro q hq x hx h
  have ho := hr.lives hq hx h
  rcases write_split c q with he | ⟨p, n, he⟩
  · apply (h _).elim
    refine Negl.zero.congr ?_
    evt [he]; rw [piece, he]; rfl
  have hp := ho.congr he
  obtain ⟨has, hn, hw⟩ := hp.harmonic hx
  apply Visible.congr _ hs (he.mono Eq.symm)
  refine ⟨hp, (hs.ray hx hp).mpr ?_⟩
  apply hf p n has hn _ _ (hx.window has) hw
  intro h0
  apply h
  refine (h0.apply i).congr ?_
  evt [he, write_harm has hw] with he h
  rw [he, piece, h]

theorem allows_lift {u : ℋ Feed} {i : IdS}
    (hu : S.Load c u) (hr : Rough c (piece (c.liftIn u) i)) :
    S.Allows c (piece (c.liftIn u) i) := by
  simp only [lift_write] at hr ⊢
  refine hs.allows_write ?_ hr
  intro p n hp hn s w hwin hw h
  by_cases hl : Loaded c p
  · apply hu p hp hl n hn w hw
    intro h0
    apply h
    refine (negl_mv ((passage_width hp hwin hw).sail_in le_rfl).bd h0).congr ?_
    evt [received hl] with e
    rw [e]
  · exact (h (Negl.zero.congr ((dark hl).mono fun e => (e _ _ _).symm))).elim

theorem allows_flow {u : ℋ Entry} {i : IdS}
    (hu : S.Allows c u) (hr : Rough c (piece (c.primitive u) i)) :
    S.Allows c (piece (c.primitive u) i) := by
  simp only [primitive_write] at hr ⊢
  refine hs.allows_write ?_ hr
  intro p n hp hn s w hwin hw h
  by_contra hl
  apply h
  have hps := passage_width hp hwin hw
  apply Negl.intervalIntegral hps.length.modt
  intro r hr
  apply negl_mv ((hps.sail hr le_rfl).bd)
  by_contra hn'
  apply hl
  have hz := place hp (hps.shorter hr).window hw
  have hv := hu _ (hn.mem_harm hp.out) _ hz.here hn'
  exact hs.lit_eq (hv.lit hs hz.here) hz.label

/-- Support induction. -/
theorem script (hy : a ≤ d)
    {f : ℋ (ℝ → LF)} {load : ℋ (ℝ → Feed) → Prop} {via : Tool → Prop}
    {v : ℋ (ℝ → Scalar)}
    (hv : Script c dom f load via @v)
    (hr : Cell.Ready c dom v)
    {t : ℋ ℝ} (ht : dom t) (hl : ∀ u : ℋ (ℝ → Feed), load u → S.Load c (u t)) :
    S.Allows c (v t) := by
  induction hv with
  | one | input | tool => exact Allows.pure hs _
  | feed hu _ => exact hs.allows_lift (hl _ hu) (rough hr ht)
  | add ru rv _ _ iu iv => exact (iu ru).add (iv rv)
  | mul ru rv _ _ iu iv => exact (iu ru).mul (iv rv) hs (rough ru ht) (rough rv ht)
  | diag ru _ hg iu => exact (iu ru).diag hg
  | diff ru _ i iu => exact (iu ru).pd hs hy (rough ru ht) i
  | flow ru _ _ iu =>
      exact hs.allows_flow (Allows.pi fun i => iu i (ru i)) (rough hr ht)
  | approx ru _ hc iu => exact Allows.approx hc ht (fun n => iu n (ru n))

end Shade.Ok

/-! ### Reading out -/

namespace Has

variable (hp : Has c p)
include hp

theorem out_vertex : VertexHas (c.outCut p).vertex p := by
  evt [(has_outCut hp).vertex] with h
  rw [(outCut_eqs c p).1] at h
  exact h

theorem out_tube : Ev ((c.outCut p).tube = c.tube p) := by
  evt [(has_outCut hp).tube] with h
  rw [h, (outCut_eqs c p).1]

theorem give (hn : Tone n) (hw : Width w) :
    Ev (∀ u : Entry, c.give u (c.slot p) n (toLocal p (c.outCut p).vertex w) =
      sailMap (c.tube p) c.hi (c.outCut p).ref w *ᵥ
        u (.harm p n) ((c.tube p).emb (X.cons c.hi w))) := by
  evt [(has_outCut hp).grab hn (hp.out_vertex.up hw), hp.out_tube, hp.port,
    hp.out_vertex.down_up w] with h ht hp he
  intro u
  rw [give_grab, hp, h, RayCut.point, ht, (outCut_eqs c p).1, (outCut_eqs c p).2.2, he]

theorem give_bd (hw : Width w) : K.Bd (2 * z) (sailMap (c.tube p) c.hi (c.outCut p).ref w) := by
  refine ((has_outCut hp).sail le_rfl hw.broad).bd.congr ?_
  evt [hp.out_tube] with h
  rw [h, (outCut_eqs c p).2.2]

end Has

theorem Shade.Allows.give {v : ℋ Entry} (h : S.Allows c v) (ho : S.Ok c d) (hp : Has c p) :
    Lit (S.lit p) (c.outCut p).vertex p (c.give v (c.slot p)) := by
  intro n hn w hw hs
  have hn0 : ¬ K.Negl (v (.harm p n) ((c.tube p).emb (X.cons c.hi w))) := fun hn0 =>
    hs ((negl_mv (hp.give_bd hw) hn0).congr ((hp.give hn hw).mono fun e => (e v).symm))
  have hz := place hp (window_end hp.ok) hw
  have hv := h _ (hn.mem_harm hp.out) _ hz.here hn0
  exact ho.lit_eq (hv.lit ho hz.here) hz.label

end

/-! ## Mode induction for algebra and low tools -/

variable {R : Rule} {P : Policy} {h : ℋ (Leap (X 4))}

theorem Cruise.path (hh : Cruise c d h) (hd : a ≤ d) (ht : dom t) :
    Here c (h.path t) :=
  hh.base.nudge hd (hh.euler.step ht)

namespace Rule

theorem Works.rate (hw : R.Works P c) : a ≤ R.y := hw.floor.1

theorem Move.path (hh : R.Move P c h) (hw : R.Works P c) (ht : dom t) : Here c (h.path t) :=
  hh.toCruise.path hw.rate ht

theorem Move.step (hh : R.Move P c h) (hw : R.Works P c) (ht : dom t) : K.Fine a (h.path t - h.x) :=
  (hh.euler.step ht).mono hw.rate

theorem Move.seen (hh : R.Move P c h) (hw : R.Works P c) (ht : dom t)
    (hs : Visible (R.shade c) q (h.path t)) :
    Visible (R.shade c) q h.x :=
  hs.nudge hw.shade hw.rate (hh.path hw ht) (hh.euler.step ht).back

theorem Move.good (hh : R.Move P c h) (hw : R.Works P c)
    (hs : Visible (R.shade c) (.harm p n) h.x) :
    R.Good p (h.map (c.tube p).labels) := by
  obtain ⟨hp, _, width⟩ := hs.lives.harmonic hh.base
  have lit := hs.lit hw.shade hh.base
  exact ⟨width, lit, hh.label hp, hw.lane hh p hp width lit⟩

section
variable (R)

theorem phase_lf [Cur] (c : Cell) (x : X 4) : R.phase c .lf x = 0 := by
  funext t
  simp [phase, omegaWord, word_lf, eval_zero]

theorem phase_harm (hp : Has c p) (x : ℋ (X 4)) (n : ℋ ℤ) :
    Ev (R.phase c (.harm p n) x =
      fun t => t * (n * R.freq p ((c.tube p).labels x))) := by
  evt [hp.port] with he
  funext t
  rw [phase, omegaWord, word_harm, eval_single, he, zsmul_eq_mul]

end

section

variable [NormedSpace ℂ E]

theorem mode_low {f : ℋ (ℝ → E)} :
    K.Mode (R.phase c .lf x) f ↔ K.Plot .arc f :=
  (mode_phase (Ev.all (R.phase_lf c x))).trans mode_zero

variable {u : ℋ (ℝ → Charge → X 4 → E)}

theorem Pass.change (hu : R.Pass c q h u) (he : Ev (q = q')) : R.Pass c q' h u :=
  (mode_phase (by evt [he]; rw [he])).mp (hu.congr fun _ _ => by evt [he]; rw [he])

theorem Moves.slow (hu : R.Moves P c u) : R.Slow P c (fun t => u t .lf) :=
  fun h hh => mode_low.mp (hu _ Token.low h hh)

theorem moves_of_seen (hw : R.Works P c)
    (ha : ∀ t : ℋ ℝ, dom t → (R.shade c).Allows c (u t))
    (hp : ∀ (q : ℋ Charge) (h : ℋ (Leap (X 4))), R.Move P c h →
      Visible (R.shade c) q h.x → R.Pass c q h u) :
    R.Moves P c u := by
  intro q hq h hh
  by_cases hs : Visible (R.shade c) q h.x
  · exact hp q h hh hs
  refine Mode.of_negl fun t ht => ?_
  by_contra hn
  exact hs (hh.seen hw ht (ha t ht q hq _ (hh.path hw ht) hn))

theorem Slow.pure {v : ℋ (ℝ → X 4 → E)} (hv : R.Slow P c v) :
    R.Moves P c (fun t => carrier.pure (v t)) := by
  intro q hq h hh
  by_cases he : Ev (q = .lf)
  · apply Pass.change _ (he.mono Eq.symm)
    refine mode_low.mpr ((hv h hh).congr fun t ht => ?_)
    evt []
    exact (congrFun (carrier.pure_lf _) _).symm
  · refine Mode.of_negl fun t ht => Negl.zero.congr ?_
    evt [Ev.not_iff.mpr he] with hne
    rw [carrier.pure_eq_zero _ hne]
    rfl

end

variable {u v : ℋ (ℝ → Scalar)}

theorem Moves.add (hu : R.Moves P c u) (hv : R.Moves P c v) :
    R.Moves P c (u + v) :=
  fun q hq h hh => (hu q hq h hh).add (hv q hq h hh)

theorem Moves.tool (hu : R.Moves P c u) (ru : Cell.Ready c dom u) {T : Tool} (hv : R.Via P c T) :
    R.Moves P c (fun t => carrier.pure (T (u t .lf))) :=
  (hv (fun t => u t .lf) (fun _ ht _ hx => (rough ru ht).cont Token.low hx) hu.slow).pure

theorem Moves.approx (hw : R.Works P c)
    {u : ℕ → ℋ (ℝ → Scalar)} (hc : ∀ n, Close c dom n (u n) v)
    (hu : ∀ n, R.Moves P c (u n)) :
    R.Moves P c v := by
  intro q hq h hh
  apply Mode.of_approx
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  exact ⟨_, hu n q hq h hh,
    fun t ht => (hc n t ht q hq _ (hh.path hw ht)).mono (by price)⟩

/-! ### Exact merger phase accounting -/

open Carrier (cis)

theorem adjusted_zero [Cur] (R : Rule) (c : Cell) (h : Leap (X 4)) (t : ℝ) :
    R.adjusted c h 0 t = 0 := by simp [adjusted, omegaWord, eval_zero]

theorem adjusted_merge (hx : Here c (h.path t)) (hm : Merge q₁ q₂ q (h.path t)) :
    Ev (cis (R.adjusted c h (residual c q₁ q₂ q) t) =
      carrier.merge K.val q₁ q₂ q (h.path t) *
      cis (R.phase c q₁ h.x t + R.phase c q₂ h.x t - R.phase c q h.x t)) := by
  evt [(view_carrier c).merge_eq hx hm, hx.bounds.phase_word hm.left,
    hx.bounds.phase_word hm.right, hx.bounds.phase_word hm.out] with hm hl hr ho
  rw [hm.self_of_nhds, Carrier.twist, ← Carrier.cis_add,
    hl.self_of_nhds, hr.self_of_nhds, ho.self_of_nhds]
  rw [adjusted, phase, phase, phase, residual]
  unfold omegaWord
  rw [eval_sub, eval_sub, eval_add, eval_add, mul_sub, mul_add]
  rfl

theorem plot_adjusted (hw : R.Works P c) (hh : R.Move P c h) (hm : Merge q₁ q₂ q h.x)
    (hl : Visible (R.shade c) q₁ h.x) (hr : Visible (R.shade c) q₂ h.x) :
    K.Plot .arc (fun t => cis (R.adjusted c h (residual c q₁ q₂ q) t)) := by
  by_cases he : Ev (residual c q₁ q₂ q = 0)
  · refine (K.plot_const _ (cis 0)).congr fun t ht => ?_
    evt [he]; rw [he, adjusted_zero]
  exact hw.merger hh ⟨hh.base, hm, Ev.not_iff.mpr he, hl.seen, hr.seen⟩

private theorem cis_prod {a b c : ℝ} {z u v : ℂ} :
    z * cis (a + b - c) * ((cis (-a) * u) * (cis (-b) * v)) =
      cis (-c) * (z * (u * v)) := by
  rw [show -c = a + b - c + -a + -b by ring, Carrier.cis_add, Carrier.cis_add]
  ring

theorem merge_pass (hw : R.Works P c) (hh : R.Move P c h)
    (hu : R.Pass c q₁ h u) (hv : R.Pass c q₂ h v)
    (hm : Merge q₁ q₂ q h.x)
    (hl : Visible (R.shade c) q₁ h.x) (hr : Visible (R.shade c) q₂ h.x) :
    K.Mode (R.phase c q h.x)
      (fun t => mergeTerm q₁ q₂ q (u t) (v t) (h.path t)) := by
  refine ((plot_adjusted hw hh hm hl hr).mul (Plot.mul hu hv)).congr fun t ht => ?_
  have hm' : Merge q₁ q₂ q (h.path t) :=
    hm.nudge hh.base (hh.step hw ht)
  evt [adjusted_merge (R := R) (hh.path hw ht) hm'] with he
  rw [he]
  exact cis_prod

theorem moves_mul (hw : R.Works P c)
    (hu : R.Preserved P c u) (hv : R.Preserved P c v)
    (ru : Cell.Ready c dom u) (rv : Cell.Ready c dom v) :
    R.Moves P c (fun t => carrier.mul K.val (u t) (v t)) := by
  intro q hq h hh
  change K.Mode _ (fun t => ∑ i ∈ carrier.charges, ∑ j ∈ carrier.charges,
    mergeTerm i j q (u t) (v t) (h.path t))
  refine Mode.hsum token_count fun i hi => Mode.hsum token_count fun j hj => ?_
  by_cases hsig : ∀ t : ℋ ℝ, dom t → K.Negl (mergeTerm i j q (u t) (v t) (h.path t))
  · exact Mode.of_negl hsig
  push Not at hsig
  obtain ⟨t, ht, hsig⟩ := hsig
  obtain ⟨hl, hr, hm⟩ := merge_support (rough ru ht) (rough rv ht) (hu.allows ht)
    (hv.allows ht) hi hj hq (hh.path hw ht) hsig
  have hl := hh.seen hw ht hl
  have hr := hh.seen hw ht hr
  exact merge_pass hw hh (hu.moves i hi h hh) (hv.moves j hj h hh)
    (hm.nudge (hh.path hw ht) (hh.step hw ht).back) hl hr

end Rule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
