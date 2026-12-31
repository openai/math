module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunBoard
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunScan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RaysTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

/-!
# Many-choice trick: bin sorting

Construct a sorter, as required by `Board` (theorem `sorting`). This is
the geometric part of stepping, corresponding to ERun.2, with exact
disjointness across bins **after** the local transfer. Three parts:

* Routing and recovery from Exit markers.
* Buckets (for input nodes or marker labels) with clearance tests.
* Construction of the bins; decoding and disjointness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section
open scoped Dominance EvRW Price Tactic.Generic

/-!
## Routing at a bin exit

Consequences of the allowed move from input marker p to output marker q.

* It controls course change and frequencies as required for a path step.
* In a true crossing, end away from rulings. In a free step, accurately recover
  the input by flowing from output back to input time.
* Additionally, in a true crossing, we can also recover the *input marker
  label* from that backward ray. In fact any nearby ray yields such a marker.
-/

section
namespace Run

open Scan Seam
open Ep (K)

variable [Epoch]

/-- All legitimate bin exits (using true decks for nonfree bins)
satisfy the one-step reach requirement. -/
def Routed : Prop :=
  ∀ {R : Region} {c : Clock} {b : ℋ (Bin R)} {m : ℝ}, Bin.Valid c m b →
    (Ev (b.free = false) → ∃ l : ℋ Ruling, Axis R c b.deck l b.s) →
    ∀ i : ℋ R.Tile, Ev (i ∈ b.tiles) →
      ∀ {e : ℋ Bool} {j : ℋ R.Tile} {q : ℋ Spot}, Ev (b.Exit c.S e i j q) →
        Ev (stepReach c R e (pose b.s i) (pose b.t j))

namespace Bin.Valid

variable {R : Region} {c : Clock} {m : ℝ} {b : ℋ (Bin R)}
    {i j : ℋ R.Tile} {q : ℋ Spot} {e : ℋ Bool}
    (h : Valid c m b) (hi : Ev (i ∈ b.tiles))
    (hq : Ev (b.Exit c.S e i j q))
include h hi hq

local notation "X₀" => pose b.s i
local notation "Y₀" => pose b.t j
local notation "P" => b.spot i
local notation "B" => b.deck.host

theorem backward_ok : Ev (flow R.geo b.s (pose b.t j)).ok :=
  (((h.there hi hq).follows.change h.section_ok h.left).node h.section_ok).ok

theorem away (hc : Ev (Clear R c (pose b.s i) b.t))
    (hw : Ev (b.free = false) → ∃ l : ℋ Ruling, Axis R c b.deck l b.s) :
    Ev (Away R.rulings (c.d^8) (pose b.t j).pt) := by
  have self : Ev (flow R.geo b.t Y₀ = Y₀) := .all (flow_refl (x := Y₀))
  by_cases f : Ev b.free
  · have a := h.free_aligned f hi hq h.right
    evrw [self] at a
    have d := h.clock.drop a.pt (by price only [slope_pos]) (-8)
    exact shift_away hc (by dominance only [d, c.mag, c.eventual])
  obtain ⟨l, w⟩ := hw ((Ev.not_iff.mpr f).mono Bool.eq_false_iff.mpr)
  have y := h.there hi hq
  by_contra n
  have d := w.snap_bd (y.follows.node h.section_ok) (Around.sep h.sep)
    (by norm_num : (-8 : ℝ) ≤ -2) (by dominance only [c.mag]) (Ev.not_iff.mpr n)
  have g : c.D.g.Dom (b.t-q.time B) ((B).inv (flow R.geo b.t Y₀).pt 0-q.x 0) :=
    y.follows.span h.section_ok h.clock.s_le y.sharp h.right
  evrw [self] at g
  have a := Scale.Bd.of_dom (g.trans (d.sub
    (h.clock.drop y.cut (neg_neg_of_pos slope_pos) _)).dom)
  have e : Ev (c.d^5/2 ≤ b.t-q.time B) := (h.gap y.inner).mono fun g => le_sub_comm.mp g.2
  dominance only [a, e, c.mag, c.eventual]

theorem backward (hf : Ev b.free) :
    Aligned K (-0.27*slope) (flow R.geo b.s (pose b.t j)) (pose b.s i) := by
  have self : Ev (flow R.geo b.s X₀ = X₀) := .all (flow_refl (x := X₀))
  evrw [←self]
  exact (h.free_aligned hf hi hq h.left).symm

theorem recover {x : ℋ Node} (hx : Ev x.ok) (ht : Ev (x.t = b.s))
    (hd : Aligned K (-0.27*slope) (flow R.geo b.s (pose b.t j)) x) :
    ∃ p : ℋ Spot, Ev (Entry R c x b.deck p) ∧ Sharp K p ∧
      Like K (-0.27*slope) (b.spot i) p ∧ Ev (p.time b.deck.host ≤ b.t) := by
  have le : -slope ≤ -0.27*slope := by price only [slope_pos]
  have y := h.there hi hq
  obtain ⟨p, en, k, buf, _, sp⟩ := h.eye.seek le (by price only [slope_pos])
    (by price only [slope_pos]) (y.follows.change h.section_ok h.left)
    (h.clock.dk.dom y.sharp) y.center (y.cut.mono le) h.sep h.home (h.buffer y.inner)
    (show 0 < (1/4 : ℝ) by norm_num) (by norm_num) hx (ht.mono Eq.symm) hd
  exact ⟨p, en, sp, (h.like_out hi hq).trans k, (buf.window (by norm_num)).mono (·.2)⟩

/-! ### Course change -/

local notation "U" => Spot.state (b.spot i) b.deck.host
local notation "V" => q.state b.deck.host

omit hi hq in
private theorem fly {x y : ℋ Node} (hx : OpenNode (b.slab c.d) x)
    (hy : OpenNode (b.slab c.d) y) (ht : Ev (x.t ≤ y.t))
    (a : Aligned K (-0.27*slope) (flow R.geo y.t x) y) :
    Ev (Glide R.scene fuzz x y) := by
  have safe : Ev (R.safeAt (0.8*c.δ) x.pt) := by
    evt [h.safe, core_zone h.rich.toShort hx.core] with s z
    exact s _ z
  refine glide h.clock (h.clock.mono safe (by norm_num)) hx.ok hy.ok ?_
    (a.mono (by price only [slope_pos])) (.all le_rfl) ?_
  · evt [hx.time, hy.time] with hx hy
    change _ ∈ Set.Ioo (b.home 0 - 10*c.d) (b.home 0 + 10*c.d) at hx hy
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  · evt [ht, fuzz.pos] with ht p
    exact (neg_nonpos.mpr p.le).trans (sub_nonneg.mpr ht)

theorem legs :
    Ev (Glide R.scene fuzz X₀ U) ∧ Ev (Glide R.scene fuzz V Y₀) := by
  have a := (h.here hi).follows
  have g := (h.there hi hq).follows
  refine ⟨h.fly (a.node h.section_ok) (a.state h.section_ok)
    ((h.window (h.here hi).inner).mono (·.1)) ?_,
    h.fly (g.state h.section_ok) (g.node h.section_ok)
      ((h.window (h.there hi hq).inner).mono (·.2)) ?_⟩
  · have e : Ev (flow R.geo (U).t X₀ = U) := a.at_spot h.section_ok
    evrw [e]
    exact .refl
  · have e : Ev (flow R.geo (Y₀).t V = Y₀) := g.back
    evrw [e]
    exact .refl

theorem direct (hd : Ev (dist q.ξ (P).ξ ≤ Spot.error * |(P).τ|)) :
    Ev (Glide R.scene fuzz X₀ Y₀) := by
  refine h.fly ((h.here hi).follows.node h.section_ok)
    ((h.there hi hq).follows.node h.section_ok) ?_ ?_
  · exact h.sep.mono fun g => le_of_sub_nonneg (show 0 ≤ b.t-b.s by linarith only [g.1, g.2])
  · have self : Ev (flow R.geo b.t Y₀ = Y₀) := .all (flow_refl (x := Y₀))
    have a := h.straight hi hq hd h.right
    evrw [self] at a
    exact a

omit hq in
theorem thresholds :
    (Ev (b.deck.ℓ ^ (-1.3199 : ℝ) ≤ |(P).τ|) →
      Ev (Ep.H.val ^ (1.0558 : ℝ) ≤ (U).freq)) ∧
    (Ev (|(P).τ| ≤ b.deck.ℓ ^ (-1.004 : ℝ)) →
      Ev ((U).freq ≤ Ep.H.val ^ (0.99 : ℝ))) := by
  have p := h.here hi
  obtain ⟨l, r⟩ := p.follows.sharp_ratio h.section_ok h.clock.sk_le (h.clock.dk.dom p.sharp)
  have pos : Ev (0 < (U).freq) := (p.follows.state h.section_ok).ok
  constructor
  · intro g
    rcases Ev.or_iff.mp h.stage.light with e | e <;>
      evrw [e] at g <;> dominance only [g, l, pos]
  · intro g
    rcases Ev.or_iff.mp h.stage.light with e | e <;>
      evrw [e] at g <;> dominance only [g, r, pos]

/-! #### Grazing loss in the broad case

Put A = angle to generator at incoming marker; B at outgoing marker.
Both lower-bounded at scale D by sharpness.
The line angles A', B' are as good since the markers are near a common
spoke (errors power small even in K). Thus comparable also at scale S,
without requiring D subpower in S.
Writing F, G for frequencies, up to S losses we have

    A² F ∼ |τ| ∼ B² G
    G ≲ ‖ξ_out‖² / |τ| ≲ S^.02 F² / |τ|

exhibiting the fixed polynomial costs in input incidence.
-/

omit hi hq in
private theorem angle_equiv {z : ℋ Node} {p : ℋ Spot} {v : ℋ (X 3)}
    (hp : Arm c b z p)
    (d : K.Bd (-0.1*slope) ((B).genDir p.x - v)) :
    c.S.g.Dom (p.gap B) (dist (p.state B).dir v) ∧
    c.S.g.Dom (dist (p.state B).dir v) (p.gap B) := by
  let x : ℋ (X 3) := (p.state B).dir
  let u : ℋ (X 3) := (B).genDir p.x
  have a : K.Lo 0 (dist x u) :=
    (hp.follows.sharp_iff h.section_ok h.clock.sk_le).mp (h.clock.dk.dom hp.sharp)
  change K.Bd _ (u-v) at d
  change c.S.g.Dom (dist x u) (dist x v) ∧ c.S.g.Dom (dist x v) (dist x u)
  have near : Ev (|dist x u - dist x v| ≤ ‖u - v‖) := by
    evt []
    rw [dist_comm x u, dist_comm x v, ← dist_eq_norm]
    exact abs_dist_sub_le u v x
  constructor <;> apply Gauge.Dom.of_ordinary <;> dominance only [a, d, near, slope_pos]

private theorem graze {v : ℋ (X 3)}
    (dp : K.Bd (-0.1*slope) ((B).genDir (P).x - v))
    (dq : K.Bd (-0.1*slope) ((B).genDir q.x - v)) :
    Ev (∀ ζ ∈ Set.Ioc 0 1, ζ ≤ dist (U).dir v →
      (grazing c.S ζ)⁻¹ ≤ dist (V).dir v ∧
      (V).freq ≤ grazing c.S ζ * (U).freq ∧
      (U).freq ≤ grazing c.S ζ * (V).freq) := by
  have a := h.here hi
  have g := h.there hi hq
  obtain ⟨inLow, _, _, inAngle⟩ := a.follows.angle h.section_ok
  obtain ⟨outLow, outInv, outAngle, _⟩ := g.follows.angle h.section_ok
  have eqA := (h.angle_equiv a dp).2
  have eqB := (h.angle_equiv g dq).1
  have t : c.S.g.Dom (P).τ q.τ := by
    apply Gauge.Dom.of_ordinary
    dominance only [error_mag, hq.mono (fun g => g.2.close.2), slope_pos]
  have f : Ev (0 < (U).freq) := (a.follows.state h.section_ok).ok
  have k : Ev (0 < (V).freq) := (g.follows.state h.section_ok).ok
  refine Ev.forall_iff.mpr fun ζ => Ev.imp_iff.mpr fun z => Ev.imp_iff.mpr fun d => ?_
  have pos := z.mono (·.1)
  have top := z.mono (·.2)
  have m : c.S.g.Dom (ζ^2 * (U).freq) q.τ := by
    dominance only [pos, d, eqA, inAngle, t]
  have high : c.S.g.Dom (V).freq (c.S.val ^ (0.02 : ℝ) * (U).freq / ζ^2) := by
    dominance only [m, inLow, outInv, f, pos, hq.mono (fun g => g.2.ratio)]
  have n : Ev (0 ≤ dist (V).dir v) := .all dist_nonneg
  unfold grazing
  refine Ev.and ?_ (Ev.and ?_ ?_)
  · dominance only [m, outAngle, eqB, high, pos, top, f, n]
  · dominance only [high, pos, top, f]
  · dominance only [m, outLow, tau_dom c.S q, pos, top, k]

theorem broad {l : ℋ Ruling} (w : Axis R c b.deck l b.s) :
    Ev (Broad R.rulings (grazing c.S) fuzz U V) := by
  have a := h.here hi
  have g := h.there hi hq
  let t : ℋ ℝ := (P).time B
  have s : Ev (t ∈ l.times) :=
    (w.covers.and a.follows.optical.core.1).mono fun z => z.1 z.2
  obtain ⟨x, y⟩ := w.cone a.follows.optical a.center.u a.center.y
  have d : K.Bd (-0.1*slope) (q.x - (P).x) :=
    (h.like_out hi hq).symm.pos.mono (by price only [slope_pos])
  have dp := h.clock.sk.dom (h.section_ok.y_lip g.follows.optical.dom a.follows.optical.dom)
  have dq := h.clock.sk.dom (h.section_ok.gen_lip g.follows.optical a.follows.optical)
  have x' := (Scale.Bd.of_dom (dp.trans d.norm.dom)).run_chain x
  have y' := (Scale.Bd.of_dom (dq.trans d.norm.dom)).run_chain y
  have price := h.graze hi hq (v := l.dir t) y y'
  have small {z : ℋ Node} (d : K.Bd (-0.1*slope) (z.pt - l.pt t)) :
      Ev (dist z.pt (l.pt t) ≤ fuzz) := by
    simp only [dist_eq_norm]
    dominance only [d, fuzz.pos, fuzz_mag, slope_pos]
  have p := small (z := U) (by simp only [Spot.state, Node.pt_mk]; exact x)
  have v := small (z := V) (by simp only [Spot.state, Node.pt_mk]; exact x')
  evt [w.rule, s, p, v, price] with rule s p v cost
  exact ⟨l, rule, t, s, p, v, cost⟩

end Bin.Valid

omit [Epoch] in
theorem routed : Usually Routed := by
  generic e =>
    intro R c b m h hw i hi g j q hq
    rcases Ev.or_iff.mp (hq.mono (fun a => a.2.turn)) with d | d
    · exact (h.direct hi hq d).mono Or.inl
    obtain ⟨n, t⟩ := Ev.and_iff.mp d
    have a := h.here hi
    obtain ⟨l, w⟩ := hw n
    obtain ⟨left, right⟩ := h.legs hi hq
    rcases Ev.or_iff.mp t with th | tl
    · obtain ⟨fp, th⟩ := Ev.and_iff.mp th
      obtain ⟨fq, high⟩ := Ev.and_iff.mp th
      -- `Spot.node` there is our `Spot.state`.
      have turn := (demand% fan_turn) h n a.inner a.follows.neg
        (hq.mono (fun a => a.2.close)) fp fq
      have u := (h.thresholds hi).1 high
      evt [left, right, turn, u]
      obtain ⟨k, bend⟩ := turn
      exact Or.inr ⟨_, _, left, right, Or.inl ⟨k, bend, u⟩⟩
    · obtain ⟨spill, low⟩ := Ev.and_iff.mp tl
      have broad := h.broad hi hq w
      have u := (h.thresholds hi).2 low
      evt [left, right, spill, broad, u]
      exact Or.inr ⟨_, _, left, right, Or.inr ⟨spill, u, broad⟩⟩

/-!
## Bucket assignment of nodes

For each candidate step time, we classify would-be input nodes according
to crossing hits (see `Scan`). Each gets a code determining its bin,
trashed if certain features are near cell boundaries or a clearance
condition fails.

For winners, codes are robust: among free nodes the bin is determined by
the input pose up to a tolerance. In the crossing case any input node has
that same code if it would hit in the step with the same ruling and nearly
the same label (with a sharpness hypothesis).
-/

namespace Bucket

abbrev Keys := Fin 4 ⊕ Fin 3 ⊕ Unit
abbrev Features := Keys → ℝ

def coords (p : X 4) (d : X 3) (f : ℝ) : Features :=
  Sum.elim p (Sum.elim d (fun _ => f))

def start (x : Node) : Features := coords x.pt x.dir x.lf
def label (p : Spot) : Features := coords p.x 0 (Real.log p.τ)

/-- Free: ruling absent, cell of start data. Crossing: ruling and cell of marker label. -/
structure Code where
  ruling : Option Ruling
  cell : Keys → ℤ

/-- Central cell for both screen coordinates. -/
def Middle (z : Keys → ℤ) : Prop :=
  ∀ i : Fin 2, z (.inl i.succ.succ) = 0

section
variable [Cur]

def width : ℝ := Ep.shutter ^ (0.13 : ℝ)

def hop (c : Clock) := (4*(count c : ℝ))⁻¹

def scale (c : Clock) (h : ℕ) (x : ℝ) : ℝ :=
  x / width - h * hop c + 1/2

def grid (c : Clock) (h : ℕ) (v : Features) (i : Keys) : ℤ :=
  ⌊scale c h (v i)⌋

/-- Avoid cell boundaries in all coordinates. -/
def Trim (c : Clock) (h : ℕ) (v : Features) : Prop :=
  ∀ i (n : ℤ), hop c / 4 ≤ |scale c h (v i) - n|

/-- A choice of hit in the whole window if any exists. -/
def tag (R : Region) (c : Clock) (a : Atlas) (x : Node) : Ruling × Spot :=
  Classical.epsilon fun k => Hit R c a x k.1 k.2

end

/-- Candidate time choice. -/
structure Slot (R : Region) (c : Clock) where
  h : ℕ
  t : ℝ
  a : Atlas

variable {R : Region} {c : Clock}

section
variable [Cur]

namespace Slot
variable (s : Slot R c)

def Win (x : Node) : Prop :=
  Clear R c x s.t ∧ Trim c s.h (start x) ∧ Trim c s.h (label (tag R c s.a x).2)

def spot (x : Node) : Spot := (tag R c s.a x).2

def Cross (x : Node) : Prop :=
  let k := tag R c s.a x
  Hit R c s.a x k.1 k.2 ∧
    k.2.time (s.a.cross k.1 x.t).host ≤ s.t ∧
    Middle (grid c s.h (label k.2))

open Classical in
def code (x : Node) : Code :=
  if s.Cross x then
    ⟨(tag R c s.a x).1, grid c s.h (label (s.spot x))⟩
  else
    ⟨none, grid c s.h (start x)⟩

end Slot

def slot (c : Clock) (a : Atlas) (p : Board R) (h : ℕ) : Slot R c := ⟨h, p.t h, a⟩

open Classical in
def winners (c : Clock) (a : Atlas) (p : Board R) (h : ℕ) : Finset R.Tile :=
  {i ∈ p.tiles | (slot c a p h).Win (pose p.s i)}

/-! ### Exclusions -/

theorem width_pos : 0 < width := Real.rpow_pos_of_pos shutter_pos _

omit [Epoch] in
theorem count_one (c : Clock) : (1 : ℝ) ≤ count c :=
  (one_le_pow₀ c.D.one_lt.le).trans (Nat.le_ceil _)

omit [Epoch] in
theorem hop_range (c : Clock) :
    0 < hop c ∧ hop c ≤ 1/4 ∧ count c * hop c = 1/4 := by
  unfold hop
  price only [count_one c]

omit [Epoch] in
theorem shift_bounds {h : ℕ} (hh : h ∈ options c) :
    0 ≤ h * hop c ∧ h * hop c ≤ 1/4 := by
  obtain ⟨p, _, e⟩ := hop_range c
  refine ⟨mul_nonneg (Nat.cast_nonneg _) p.le,
    le_trans (mul_le_mul_of_nonneg_right ?_ p.le) e.le⟩
  exact Nat.cast_le.mpr (Finset.mem_range.mp hh).le

def Edge (c : Clock) (h : ℕ) (x : ℝ) : Prop :=
  ∃ n : ℤ, |scale c h x - n| < hop c / 4

theorem edge_sep {x : ℝ} {h j : ℕ} (hh : h ∈ options c) (hj : j ∈ options c)
    (eh : Edge c h x) (ej : Edge c j x) : h = j := by
  obtain ⟨n, hn⟩ := eh
  obtain ⟨m, hm⟩ := ej
  unfold scale at hn hm
  have e : n = m := by price only [hn, hm, hop_range c, shift_bounds hh, shift_bounds hj]
  subst m
  price only [hn, hm, hop_range c]

abbrev Cues := Option (Keys ⊕ Keys)

variable (p : Board R) (a : Atlas) (i : R.Tile)

def Loss (c : Clock) (p : Board R) (a : Atlas) (x : Node) (h : ℕ) : Cues → Prop
  | none => ¬ Clear R c x (p.t h)
  | some (.inl j) => Edge c h (start x j)
  | some (.inr j) => Edge c h (label (tag R c a x).2 j)

theorem lost {h : ℕ} (hi : i ∈ p.tiles) (hn : i ∉ winners c a p h) :
    ∃ cue, Loss c p a (pose p.s i) h cue := by
  classical
  have u : ¬(slot c a p h).Win (pose p.s i) :=
    fun w => hn (Finset.mem_filter.mpr ⟨hi, w⟩)
  rcases not_and_or.mp u with e | e
  · exact ⟨none, e⟩
  rcases not_and_or.mp e with t | t <;> unfold Trim at t <;> push Not at t <;>
    obtain ⟨j, e⟩ := t
  · exact ⟨some (.inl j), e⟩
  · exact ⟨some (.inr j), e⟩

/-- Each reason for exclusion costs at most one slot. -/
theorem many (hi : i ∈ p.tiles)
    (hc : ∀ h ∈ options c, ∀ j ∈ options c, h ≠ j →
        Clear R c (pose p.s i) (p.t h) ∨ Clear R c (pose p.s i) (p.t j)) :
    count c ≤ ({h ∈ options c | i ∈ winners c a p h}).card + 20 := by
  classical
  let f (h : ℕ) := Classical.epsilon (Loss c p a (pose p.s i) h)
  have k := Finset.card_filter_add_card_filter_not (s := options c)
    (fun h => i ∈ winners c a p h)
  have n : (options c).card = count c := Finset.card_range _
  rw [← n, ← k]
  refine Nat.add_le_add_left ?_ _
  have z : (Finset.univ (α := Cues)).card ≤ 20 := by simp [Cues, Keys]
  refine le_trans (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_) z
  intro h hh j hj e
  obtain ⟨hh, hn⟩ := Finset.mem_filter.mp hh
  obtain ⟨hj, jn⟩ := Finset.mem_filter.mp hj
  have u : Loss c p a (pose p.s i) h (f h) :=
    Classical.epsilon_spec (lost p a i hi hn)
  have v : Loss c p a (pose p.s i) j (f j) :=
    Classical.epsilon_spec (lost p a i hi jn)
  rw [e] at u
  generalize f j = cue at u v
  rcases cue with _ | (_ | _)
  · by_contra ne
    exact (hc h hh j hj ne).elim u v
  · exact edge_sep hh hj u v
  · exact edge_sep hh hj u v

end

theorem coverage {f : ℝ} {a : ℋ Atlas} (v : Vista R c a) {p : ℋ (Board R)}
    (hp : Board.Valid c f p) :
    Ev (p.Coverage c (winners c a p)) := by
  have g : Ev (∀ i ∈ p.tiles, ∀ h ∈ options c, ∀ j ∈ options c, h ≠ j →
      Clear R c (pose p.s i) (p.t h) ∨ Clear R c (pose p.s i) (p.t j)) := by
    simp only [Ev.forall_dep, Ev.imp_iff]
    intro i hi h hh j hj n
    apply v.clear_sep (hp.setup i hi)
    · exact (hp.grid.and hh).mono fun g => g.1.sep _ g.2
    · exact (hp.grid.and hj).mono fun g => g.1.sep _ g.2
    · evt [hp.grid, hh, hj, Ev.imp_iff.mpr n] with r hh hj n
      exact r.space _ hh _ hj n
  evt [g]
  classical
  exact ⟨fun _ _ => Finset.filter_subset .., fun i hi => many p a i hi (g i hi)⟩

/-! ### Bucket geometry -/

section
variable [Cur] {h : ℕ} {x y : ℝ}

theorem same_ball (e : ⌊scale c h x⌋ = ⌊scale c h y⌋) :
    |x-y| ≤ width := by
  have a := Int.floor_eq_iff.mp e
  have b := Int.floor_eq_iff.mp (show ⌊scale c h y⌋ = _ from rfl)
  unfold scale at a b
  price only [a, b, width_pos]

theorem robust (t : ∀ n : ℤ, hop c / 4 ≤ |scale c h x - n|)
    (d : |x-y| < hop c / 4 * width) :
    ⌊scale c h x⌋ = ⌊scale c h y⌋ := by
  let n := ⌊scale c h x⌋
  have a := Int.floor_eq_iff.mp (show ⌊scale c h x⌋ = n from rfl)
  have b := t n
  have e := t (n+1)
  symm
  apply (Int.floor_eq_iff (z := n)).mpr
  unfold scale at a b e ⊢
  price only [a, b, e, d, width_pos]

theorem middle (hh : h ∈ options c) (d : |x| ≤ width/8) : ⌊scale c h x⌋ = 0 := by
  apply Int.floor_eq_iff.mpr
  unfold scale
  price only [width_pos, d, shift_bounds hh]

end

omit [Epoch] in
theorem coords_norm (x y : X 4) (p q : X 3) (a b : ℝ) :
    ‖coords x p a - coords y q b‖ = max ‖x-y‖ (max ‖p-q‖ ‖a-b‖) := by
  have iff (r : ℝ) (hr : 0 ≤ r) :
      ‖coords x p a - coords y q b‖ ≤ r ↔ max ‖x-y‖ (max ‖p-q‖ ‖a-b‖) ≤ r := by
    simp only [max_le_iff, pi_norm_le_iff_of_nonneg hr, Sum.forall]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩
  exact le_antisymm ((iff _ (by positivity)).mpr le_rfl)
    ((iff _ (by positivity)).mp le_rfl)

omit [Epoch] in
theorem start_norm (x y : Node) :
    ‖start x - start y‖ = ‖x.log - y.log‖ :=
  coords_norm ..

omit [Epoch] in
theorem label_norm (p q : Spot) :
    ‖label p-label q‖ = ‖p.label-q.label‖ := by
  rw [label, label, coords_norm, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  rfl

omit [Epoch] in
theorem align {x y : ℋ Node} {b : ℝ} :
    Aligned K b x y ↔ K.Bd b (start x - start y) := by
  simp only [aligned_log, Scale.Bd, start_norm]

omit [Epoch] in
theorem like {p q : ℋ Spot} {b : ℝ} :
    Like K b p q ↔ K.Bd b (label p - label q) := by
  simp only [Like, Scale.Bd, label_norm]

theorem width_mag : K.Mag (-0.13*slope) width := by
  unfold width
  dominance only [slope_mag, shutter_good]

theorem hop_mag (g : c.Good R) : K.Mag 0 (hop c) := by
  have u : Ev ((count c : ℝ) < c.D.val^2 + 1) :=
    .all (Nat.ceil_lt_add_one (sq_nonneg _))
  have l : Ev ((1 : ℝ) ≤ count c) := .all (count_one c)
  unfold hop
  dominance only [u, l, g.sub]

variable {u v : ℋ Features} {h : ℋ ℕ}

theorem grid_bd (e : Ev (grid c h u = grid c h v)) :
    K.Bd (-0.13*slope) (u-v) := by
  have d : Ev (‖u-v‖ ≤ width) := by
    evt [e]
    exact (pi_norm_le_iff_of_nonneg width_pos.le).mpr fun i =>
      same_ball (c := c) (h := h) (congrFun e i)
  dominance only [d, width_mag]

theorem grid_lock (g : c.Good R) (t : Ev (Trim c h u)) (d : K.Bd (-0.27*slope) (u-v)) :
    Ev (grid c h u = grid c h v) := by
  have p : Ev (0 < hop c / 4 * width) :=
    .all (mul_pos (div_pos (hop_range c).1 (by norm_num)) width_pos)
  have r : Ev (‖u-v‖ < hop c / 4 * width) := by
    dominance only [d, width_mag, hop_mag g, slope_pos, p]
  evt [t, r]
  exact funext fun i => robust (t i) ((norm_le_pi_norm (u-v) i).trans_lt r)

variable {p : ℋ Spot}

theorem middle_of (hh : Ev (h ∈ options c)) (d : K.Bd (-0.2*slope) (screen p.x)) :
    Ev (Middle (grid c h (label p))) := by
  have r : Ev (‖screen p.x‖ ≤ width/8) := by
    have w : Ev (0 < width) := .all width_pos
    dominance only [d, w, width_mag, slope_pos]
  evt [hh, r]
  exact fun i => middle hh ((norm_le_pi_norm (screen p.x) i).trans r)

theorem screen_bd (hh : Ev (h ∈ options c)) (m : Ev (Middle (grid c h (label p)))) :
    K.Bd (-0.13*slope) (screen p.x) := by
  have d : Ev (‖screen p.x‖ ≤ width) := by
    evt [hh, m]
    refine (pi_norm_le_iff_of_nonneg width_pos.le).mpr fun i => ?_
    have e := middle hh (x := 0) (by rw [abs_zero]; exact div_nonneg width_pos.le (by norm_num))
    have f : |screen p.x i-0| ≤ width := same_ball ((m i).trans e.symm)
    rw [sub_zero] at f
    exact f
  dominance only [d, width_mag]

/-! ### Coding -/

section
variable {s : ℋ (Slot R c)} {x : ℋ Node} {l : ℋ Ruling}

theorem none_eq (e : Ev ((s.code x).ruling = none)) :
    Ev (s.code x = ⟨none, grid c s.h (start x)⟩) := by
  evt [e]
  unfold Slot.code at e ⊢
  split at e
  · contradiction
  · rename_i g
    rw [ite_eq_right g]

theorem some_eq (e : Ev ((s.code x).ruling = some l)) :
    Ev (s.code x = ⟨some l, grid c s.h (label (s.spot x))⟩) ∧
    Ev (Hit R c s.a x l (s.spot x)) ∧
    Ev ((s.spot x).time (s.a.cross l x.t).host ≤ s.t) ∧
    Ev (Middle (grid c s.h (label (s.spot x)))) := by
  simp only [← Ev.and_iff]
  evt [e]
  unfold Slot.code at e ⊢
  split at e
  · rename_i g
    rw [← Option.some.inj e, ite_eq_left g]
    exact ⟨rfl, g⟩
  · contradiction

theorem hit_code (v : Vista R c s.a) (hp : Ev (Hit R c s.a x l p))
    (sp : Sharp K p) (ht : Ev (p.time (s.a.cross l x.t).host ≤ s.t))
    (m : Ev (Middle (grid c s.h (label p)))) :
    Ev (s.code x = ⟨some l, grid c s.h (label p)⟩) := by
  have t : Ev (Hit R c s.a x (tag R c s.a x).1 (s.spot x)) := by
    evt [hp]
    exact Classical.epsilon_spec
      (show ∃ k : Ruling × Spot, Hit R c s.a x k.1 k.2 from ⟨(l, p), hp⟩)
  have e := v.unique hp sp t
  evt [e, t, ht, m]
  rw [e.1, e.2] at ht ⊢
  rw [e.2] at m
  rw [Slot.code, ite_eq_left (show s.Cross x from ⟨t, ht, m⟩)]

end

structure Winner (s : ℋ (Slot R c)) (x : ℋ Node) : Prop where
  vista : Vista R c s.a
  member : Ev (s.h ∈ options c)
  setup : SetUp R c x
  sep : Ev (Sep c.d x.t s.t)
  win : Ev (s.Win x)

namespace Winner

variable {s : ℋ (Slot R c)} {x y : ℋ Node}
variable (hx : Winner s x)
include hx

section Free
variable (hn : Ev ((s.code x).ruling = none))
include hn

theorem clear {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc x.t s.t)) :
    Ev (Away R.rulings (Ep.shutter ^ (0.2 : ℝ)) (flow R.geo t x).pt) := by
  by_contra n
  obtain ⟨l, p, hp, d, g⟩ := hx.vista.encounter hx.setup hx.sep (hx.win.mono (·.1))
    ht (Ev.not_iff.mpr n)
  have e := hit_code hx.vista hp
    (hx.setup.good.dk.dom (hx.vista.sharp hx.setup hp)) g (middle_of hx.member d)
  exact Ev.not_iff.mp (e.mono fun e => by rw [e]; simp) hn

omit hx in
theorem near_start (he : Ev (s.code x = s.code y)) :
    Aligned K (-0.13*slope) x y := by
  have e := none_eq (s := s) (x := y) (by evrw [←he]; exact hn)
  evrw [none_eq hn, e] at he
  exact align.mpr (grid_bd (he.mono (congrArg Code.cell)))

theorem agree (hy : Ev ((s.code y).ruling = none))
    (hd : Aligned K (-0.27*slope) x y) :
    Ev (s.code x = s.code y) := by
  evrw [none_eq hn, none_eq hy,
    grid_lock hx.setup.good (hx.win.mono (·.2.1)) (align.mp hd)]
  exact .all rfl

end Free

section Crossing
variable {l : ℋ Ruling} (hn : Ev ((s.code x).ruling = some l))
include hn

omit hx in
theorem hit : Ev (Hit R c s.a x l (s.spot x)) := (some_eq hn).2.1

theorem inside : Ev (Inside R c x (s.a.cross l x.t) (s.spot x) s.t) :=
  hx.vista.inside hx.setup hx.sep (hx.win.mono (·.1)) (hit hn)
    (screen_bd hx.member (some_eq hn).2.2.2) (some_eq hn).2.2.1

omit hx in
theorem near_label (he : Ev (s.code x = s.code y)) :
    Like K (-0.13*slope) (s.spot x) (s.spot y) := by
  have e := some_eq (s := s) (x := y) (l := l) (by evrw [←he]; exact hn)
  evrw [(some_eq hn).1, e.1] at he
  exact like.mpr (grid_bd (he.mono (congrArg Code.cell)))

/-- Any other node which hits near this label has the same code. -/
theorem lock {p : ℋ Spot} (hp : Ev (Hit R c s.a y l p)) (sp : Sharp K p)
    (ht : Ev (p.time (s.a.cross l y.t).host ≤ s.t))
    (hd : Like K (-0.27*slope) (s.spot x) p) :
    Ev (s.code x = s.code y) := by
  have t : Ev (Trim c s.h (label (s.spot x))) := hx.win.mono (·.2.2)
  have e := grid_lock hx.setup.good t (like.mp hd)
  have m := (some_eq hn).2.2.2
  evrw [e] at m
  evrw [(some_eq hn).1, hit_code hx.vista hp sp ht m, e]
  exact .all rfl

end Crossing
end Winner
end Bucket

end Run
end

/-!
## Bin sorting

For the pool at each candidate step, make a bin for each code present.
Inside each bin the markers are close as required. Across bins, we show
exit tiles never coincide by decoding, either in the original pose grid
(in case of free bins) or via recovery on nearby rays (in case of
crossings).
-/

/-! ### Eventual congruence for bin validity -/

section
namespace Opt
derive_ev Slow, Envelope, Low, Pair, Rated, Leading, Regular, Elliptic, Fast
derive_ev Table, MacroBounds

@[ev_congr] theorem registered_congr [Epoch] {R : Region} {l l' : ℋ Ruling} {d d' : ℋ Deck}
    (hl : Ev (l = l')) (hd : Ev (d = d')) :
    Registered R l d ↔ Registered R l' d' := by
  rw [registered_iff, registered_iff]
  evrw [hl, hd]
  rfl
end Opt

derive_ev Deck.Easy, Deck.Stage
derive_ev Run.Bin.Valid

end

namespace Run
open Scan Bucket
open Ep (K)

derive_ev Opt.Tracks, Eye, Axis

variable [Epoch] {R : Region} {c : Clock}

/-! ### Preparing a bin -/

namespace Bin

variable {b : ℋ (Bin R)}

/-- All markers enter well and are quantitatively transverse. -/
structure Placed (c : Clock) (b : ℋ (Bin R)) : Prop where
  eye : Eye R c b.free b.deck
  time : Ev (|pole b.deck 0 - b.s| ≤ 2*c.d)
  rep : Ev (b.rep ∈ b.tiles)
  inside (i : ℋ R.Tile) (hi : Ev (i ∈ b.tiles)) :
    Ev (Inside R c (pose b.s i) b.deck (b.spot i) b.t) ∧
      Sharp c.D (b.spot i) ∧ Like K (-0.13*slope) (b.spot b.rep) (b.spot i)

namespace Placed
variable (h : Placed c b)
include h

variable {i : ℋ R.Tile}

theorem neg (hi : Ev (i ∈ b.tiles)) : Ev ((b.spot i).τ < 0) :=
  (h.inside _ hi).1.mono fun hh => hh.neg

theorem close (hi : Ev (i ∈ b.tiles)) :
    Ev (Spot.Close (Ep.shutter ^ (0.1 : ℝ)) (b.spot b.rep) (b.spot i)) := by
  refine (h.inside i hi).2.2.close ?_ (h.neg h.rep) (h.neg hi)
    (Ev.all (Real.rpow_pos_of_pos shutter_pos _)) ?_
  · price only [slope_pos]
  · dominance only [shutter_good, slope_mag, slope_pos]

theorem ratio (hi : Ev (i ∈ b.tiles)) :
    c.D.g.Dom (b.spot i).τ b.M ∧ c.D.g.Dom b.M (b.spot i).τ := by
  unfold Bin.M
  constructor <;> apply Gauge.Dom.of_ordinary <;>
    dominance only [slope_mag, shutter_good, slope_pos, (h.close hi).mono And.right]

theorem freq (hi : Ev (i ∈ b.tiles)) {m : ℝ} :
    K.Mag m (pose b.s i).freq ↔ K.Mag m b.M := by
  have ent := h.eye.entry (x := pose b.s i) h.time
    ((h.inside i hi).1.mono fun e => e.toEntry)
  obtain ⟨toFreq, fromFreq⟩ := ent.ratio h.eye.sec h.eye.good.s_le (h.inside i hi).2.1
  obtain ⟨toM, fromM⟩ := h.ratio hi
  have lift := h.eye.good.dk
  have a := lift.dom (fromFreq.trans toM)
  have g := lift.dom (fromM.trans toFreq)
  constructor <;> intro mag <;> dominance only [a, g, mag]

theorem valid {m : ℝ} (freq : K.Mag m b.M) (sep : Ev (Sep c.d b.s b.t))
    (clear : Ev (b.free → ∀ i ∈ b.tiles, ∀ t ∈ Set.Icc b.s b.t,
      Away R.rulings (Ep.shutter ^ (0.2 : ℝ)) (flow R.geo t (pose b.s i)).pt)) :
    Valid c m b := by
  refine ⟨h.eye.good, h.eye.ready, ?_, freq, fun i hi =>
    (h.inside i hi).2.1.trans (h.ratio hi).1⟩
  have all : Ev (∀ i ∈ b.tiles, Inside R c (pose b.s i) b.deck (b.spot i) b.t ∧
      Spot.Close (Ep.shutter ^ (0.1 : ℝ)) (b.spot b.rep) (b.spot i)) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi =>
      (h.inside i hi).1.and (h.close hi)
  evt [sep, h.eye.safe, h.time, h.rep, all, clear] with sep safe time rep all clear
  exact ⟨sep, safe, time, rep,
    fun i hi => let e := (all i hi).1; ⟨e.cut, e.neg, e.trace⟩,
    fun i hi => (all i hi).1.small, fun i hi => (all i hi).1.screen,
    fun i hi => (all i hi).1.within, fun i hi => (all i hi).2, clear⟩

end Placed
end Bin

/-! ### Partition for one candidate step -/

/-- Fixed candidate step: for a pool of winners, produce a bin per key present. -/
structure Table [Cur] (R : Region) (c : Clock) where
  s : ℝ
  slot : Bucket.Slot R c
  pool : Finset R.Tile

namespace Table

open Classical

section
variable [Cur] (p : Table R c)

abbrev t := p.slot.t
abbrev atlas := p.slot.a

def key (i : R.Tile) : Code := p.slot.code (pose p.s i)

def keys := p.pool.image p.key

variable (k : Code)

def tiles := {i ∈ p.pool | p.key i = k}
def rep : R.Tile := Classical.epsilon (· ∈ p.tiles k)

def deck : Deck :=
  match k.ruling with
  | none => dummy R p.atlas (pose p.s (p.rep k)) p.t
  | some l => p.atlas.cross l p.s

def bin : Bin R :=
  ⟨p.s, p.t, p.tiles k, k.ruling.isNone, p.deck k,
    (match k.ruling with
    | none => fun i => dummySpot R c (p.deck k) (pose p.s i)
    | some _ => fun i => p.slot.spot (pose p.s i)), p.rep k⟩

def bins := p.keys.image p.bin

variable {p k}

theorem rep_mem (hk : k ∈ p.keys) : p.rep k ∈ p.tiles k := by
  obtain ⟨i, hi⟩ := Finset.mem_image.mp hk
  exact Classical.epsilon_spec (p := (· ∈ p.tiles k)) ⟨i, Finset.mem_filter.mpr hi⟩

theorem domain (p : Table R c) : Sorter.domain p.bins = p.pool := by
  ext i
  constructor
  · intro h
    obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hi).1
  · intro h
    have hk : p.key i ∈ p.keys := Finset.mem_image_of_mem _ h
    have hb : p.bin (p.key i) ∈ p.bins := Finset.mem_image_of_mem _ hk
    exact Finset.mem_biUnion.mpr ⟨_, hb, Finset.mem_filter.mpr ⟨h, rfl⟩⟩

end

/-- A pool of winners. -/
structure Good (f : ℝ) (p : ℋ (Table R c)) : Prop where
  sep : Ev (Sep c.d p.s p.t)
  winner (i : ℋ R.Tile) (hi : Ev (i ∈ p.pool)) : Winner p.slot (pose p.s i)
  freq (i : ℋ R.Tile) (hi : Ev (i ∈ p.pool)) :
    ∃ m ∈ Set.Icc (R.base / 2) f, K.Mag m (pose p.s i).freq

variable {p : ℋ (Table R c)} {f : ℝ} {k : ℋ Code} {l : ℋ Ruling} {i : ℋ R.Tile}

abbrev Plays (p : ℋ (Table R c)) (k : ℋ Code) (i : ℋ R.Tile) :=
  Ev (i ∈ p.tiles k)

namespace Plays
variable (hi : Plays p k i)
include hi

theorem mem : Ev (i ∈ p.pool) :=
  hi.mono fun h => (Finset.mem_filter.mp h).1

theorem code : Ev (p.slot.code (pose p.s i) = k) :=
  hi.mono fun h => (Finset.mem_filter.mp h).2

theorem rule {r : ℋ (Option Ruling)} (hr : Ev (k.ruling = r)) :
    Ev ((p.slot.code (pose p.s i)).ruling = r) := by evrw [hi.code]; exact hr

theorem same {j : ℋ R.Tile} (hj : Plays p k j) :
    Ev (p.slot.code (pose p.s i) = p.slot.code (pose p.s j)) := by
  evt [hi.code, hj.code] with hi hj
  exact hi.trans hj.symm

theorem win (g : Good f p) : Winner p.slot (pose p.s i) := g.winner _ hi.mem

theorem hit (hl : Ev (k.ruling = some l)) :
    Ev (Hit R c p.atlas (pose p.s i) l (p.slot.spot (pose p.s i))) :=
  Winner.hit (hi.rule hl)

end Plays

theorem plays (hk : Ev (k ∈ p.keys)) : Plays p k (p.rep k) :=
  hk.mono rep_mem

theorem free_iff : Ev (p.bin k).free ↔ Ev (k.ruling = none) :=
  ⟨fun h => h.mono (fun f => Option.isNone_iff_eq_none.mp f),
    fun h => h.mono (fun f => Option.isNone_iff_eq_none.mpr f)⟩

omit [Epoch] in
theorem cases_key (k : ℋ Code) :
    Ev (k.ruling = none) ∨ ∃ l : ℋ Ruling, Ev (k.ruling = some l) := by
  suffices Ev (k.ruling = none ∨ ∃ l, k.ruling = some l) by
    exact (Ev.or_iff.mp this).imp_right Ev.exists_iff.mp
  evt []
  cases k.ruling with
  | none => exact Or.inl rfl
  | some l => exact Or.inr ⟨l, rfl⟩

theorem cross_deck (p : ℋ (Table R c)) (hl : Ev (k.ruling = some l)) :
    Ev ((p.bin k).deck = p.atlas.cross l p.s) := by
  evt [hl]
  change p.deck k = _
  rw [deck, hl]

theorem cross_spot (p : ℋ (Table R c)) (hl : Ev (k.ruling = some l)) (i : ℋ R.Tile) :
    Ev ((p.bin k).spot i = p.slot.spot (pose p.s i)) := by
  evt [hl]
  rw [bin, hl]

theorem cross_flag (p : ℋ (Table R c)) (hl : Ev (k.ruling = some l)) :
    Ev ((p.bin k).free = false) := by
  evt [hl]
  rw [bin, hl]
  rfl

namespace Good

variable (g : Good f p) (hk : Ev (k ∈ p.keys))
include g hk

omit g in
theorem line (hl : Ev (k.ruling = some l)) : Ev (LineAt R c l p.s) :=
  ((plays hk).hit hl).mono And.left

theorem axis (hl : Ev (k.ruling = some l)) :
    Axis R c (p.bin k).deck l (p.bin k).s := by
  evrw [cross_deck p hl]
  exact ((plays hk).win g).vista.axis (line hk hl)

theorem true_deck (h : Ev ((p.bin k).free = false)) :
    ∃ l : ℋ Ruling, Axis R c (p.bin k).deck l (p.bin k).s := by
  rcases cases_key k with hn | ⟨l, hl⟩
  · have no : ¬ Ev (p.bin k).free := Ev.not_iff.mp (h.mono Bool.eq_false_iff.mp)
    exact (no (free_iff.mpr hn)).elim
  exact ⟨l, g.axis hk hl⟩

/-- In both cases all the markers are well placed in a common chart. -/
theorem placed : Bin.Placed c (p.bin k) := by
  have rep := plays hk
  have wr := rep.win g
  rcases cases_key k with hn | ⟨l, hl⟩
  · -- Free bin, dummy deck around the representative.
    let w : ℋ Deck := dummy R p.atlas (pose p.s (p.rep k)) p.t
    obtain ⟨eye, time, dummy⟩ := wr.vista.free wr.setup g.sep
    have hw : Ev ((p.bin k).deck = w) := by
      evt [hn]; change p.deck k = _; rw [deck, hn]
    have hs (i : ℋ R.Tile) : Ev ((p.bin k).spot i = dummySpot R c w (pose p.s i)) := by
      evt [hn, hw]
      change p.deck k = w at hw
      rw [bin, hn, hw]
    have hf : Ev (p.bin k).free := free_iff.mpr hn
    refine ⟨?_, ?_, rep, fun i hi => ?_⟩
    · evrw [hf, hw]; exact eye
    · evrw [hw]; exact time
    change Plays p k i at hi
    evrw [hs i, hs (p.bin k).rep, hw]
    exact dummy _ (hi.win g).setup.ok (Ev.all rfl) (Winner.near_start (rep.rule hn) (rep.same hi))
  · -- Crossing.
    have a := g.axis hk hl
    refine ⟨?_, ?_, rep, fun i hi => ?_⟩
    · evrw [cross_flag p hl]; exact a.eye
    · evt [a.time] with ht
      rw [ht, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (inv_nonneg.mpr c.D.pos.le)
    change Plays p k i at hi
    have wi := hi.win g
    evrw [cross_spot p hl i, cross_spot p hl (p.bin k).rep, cross_deck p hl]
    exact ⟨wi.inside (hi.rule hl), wi.vista.sharp wi.setup (hi.hit hl),
      Winner.near_label (rep.rule hl) (rep.same hi)⟩

theorem valid :
    ∃ m ∈ Set.Icc (R.base / 2) f, Bin.Valid c m (p.bin k) ∧
      ∀ i : ℋ R.Tile, Ev (i ∈ (p.bin k).tiles) → K.Mag m (pose p.s i).freq := by
  obtain ⟨m, hf, hz⟩ := g.freq _ (plays hk).mem
  have h := g.placed hk
  have hm := (h.freq h.rep).mp hz
  refine ⟨m, hf, h.valid hm g.sep ?_, fun i hi => (h.freq hi).mpr hm⟩
  refine Ev.imp_iff.mpr fun hn => Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
  change Plays p k i at hi
  exact Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht =>
    (hi.win g).clear (hi.rule (free_iff.mp hn)) ht

theorem accepts (hr : Routed) (hi : Plays p k i)
    {j : ℋ R.Tile} {q : ℋ Spot} {e : ℋ Bool}
    (hq : Ev ((p.bin k).Exit c.S e i j q)) :
    Ev (Accepts R c.d (stepReach c R) e (pose p.s i) (pose p.t j)) := by
  obtain ⟨_, -, hb, -⟩ := g.valid hk
  exact (hr hb (g.true_deck hk) i hi hq).and
    (hb.away hi hq ((hi.win g).win.mono And.left) (g.true_deck hk))

end Good

/-! ### Decoding the bucket -/

/-- To decode from backward ray y at p.s: take **any** nearby node;
but prefer a free code if available. (External; not used for construction.)
-/
structure Reading (p : ℋ (Table R c)) (y x : ℋ (Ray.Phase 3)) : Prop where
  ok : Ev (Node.ok (p.s, x))
  near : Aligned K (-0.27*slope) (p.s, y) (p.s, x)
  prefers (z : ℋ (Ray.Phase 3)) :
    Ev (Node.ok (p.s, z)) → Aligned K (-0.27*slope) (p.s, y) (p.s, z) →
    Ev ((p.slot.code (p.s, z)).ruling = none) →
      Ev ((p.slot.code (p.s, x)).ruling = none)

theorem reading {y : ℋ (Ray.Phase 3)} (hy : Ev (Node.ok (p.s, y))) :
    ∃ x : ℋ (Ray.Phase 3), Reading p y x := by
  by_cases h : ∃ z : ℋ (Ray.Phase 3), Ev (Node.ok (p.s, z)) ∧
    Aligned K (-0.27*slope) (p.s, y) (p.s, z) ∧ Ev ((p.slot.code (p.s, z)).ruling = none)
  · obtain ⟨z, ok, near, n⟩ := h
    exact ⟨z, ok, near, fun _ _ _ _ => n⟩
  · exact ⟨y, hy, .refl, fun z a b c => (h ⟨z, a, b, c⟩).elim⟩

namespace Good
variable (g : Good f p)
include g

theorem decode (hk : Ev (k ∈ p.keys)) (hi : Plays p k i)
    {j : ℋ R.Tile} {q : ℋ Spot} {e : ℋ Bool}
    (hq : Ev ((p.bin k).Exit c.S e i j q)) :
    Ev (flow R.geo p.s (pose p.t j)).ok ∧
    ∀ x : ℋ (Ray.Phase 3), Reading p (flow R.geo p.s (pose p.t j)).z x →
      Ev (k = p.slot.code (p.s, x)) := by
  obtain ⟨_, -, hb, -⟩ := g.valid hk
  refine ⟨hb.backward_ok hi hq, fun x read => ?_⟩
  evrw [← hi.code]
  have w := hi.win g
  rcases cases_key k with hn | ⟨l, hl⟩
  · have d := hb.backward hi hq (free_iff.mpr hn)
    exact w.agree (hi.rule hn) (read.prefers _ w.setup.ok d (hi.rule hn))
      (d.symm.trans read.near)
  · obtain ⟨z, hz⟩ := hb.recover hi hq read.ok (Ev.all rfl) read.near
    evrw [cross_deck p hl, cross_spot p hl i] at hz
    obtain ⟨ent, sharp, like, time⟩ := hz
    exact w.lock (hi.rule hl) ((line hk hl).and ent) sharp time like

theorem must_free (k : ℋ Code) (hi : Plays p k i)
    (ha : Ev (Away R.rulings (c.d ^ (0.2 : ℝ)) (pose p.s i).pt)) :
    Ev (p.bin k).free := by
  rcases cases_key k with hn | ⟨_, hl⟩
  · exact free_iff.mpr hn
  · exact ((Ev.not_iff.mp ((hi.win g).vista.near (hi.hit hl))) ha).elim

end Good

/-! ### Verifying sorter specification -/

theorem Good.works (g : Good f p) (r : Routed) :
    Ev (Sorter.Works c (stepReach c R) p.s p.t p.bins) := by
  -- Lift the constructor; verify per key, at sequence level.
  have build := Ev.all (Sorter.Works.mk (c := c) (reach := stepReach c R)
    (s := p.s) (t := p.t) (part := p.bins))
  simp only [bins, Finset.forall_mem_image, Ev.forall_iff, Ev.forall_dep, Ev.imp_iff] at build
  apply build
  · exact fun _ _ => .all ⟨rfl, rfl⟩
  · exact fun k _ _ hi ha => g.must_free k hi ha
  · intro k hk k' hk' i hi hi'
    evrw [← Plays.code hi, ← Plays.code hi']
    exact .all rfl
  · exact fun _ hk _ hi _ _ _ h => g.accepts hk r hi h
  · intro k hk k' hk' i hi i' hi' e j q q' h h'
    obtain ⟨ok, first⟩ := g.decode hk hi h
    obtain ⟨x, hx⟩ := reading ok
    evrw [first x hx, (g.decode hk' hi' h').2 x hx]
    exact .all rfl

theorem Good.valid_bin (g : Good f p) {b : ℋ (Bin R)} (hb : Ev (b ∈ p.bins)) :
    ∃ m ∈ Set.Icc (R.base / 2) f, Bin.Valid c m b ∧
      ∀ i : ℋ R.Tile, Ev (i ∈ b.tiles) → K.Mag m (pose p.s i).freq := by
  have ex : Ev (∃ k ∈ p.keys, p.bin k = b) := hb.mono Finset.mem_image.mp
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp ex
  obtain ⟨hk, e⟩ := Ev.and_iff.mp hk
  evrw [← e]
  exact g.valid hk

end Table

/-! ### Sorting -/

def table [Cur] (c : Clock) (a : Atlas) (p : Board R) (h : ℕ) : Table R c :=
  ⟨p.s, slot c a p h, winners c a p h⟩

def sorter [Cur] (c : Clock) (a : Atlas) : Sorter R :=
  fun p h => (table c a p h).bins

theorem fit (hr : Routed) {x : ℝ} {a : ℋ Atlas} (v : Vista R c a)
    (p : ℋ (Board R)) (hp : Board.Valid c x p) :
    Sorter.Fit c (stepReach c R) x p (sorter c a) := by
  classical
  have good (h : ℋ ℕ) (hh : Ev (h ∈ options c)) :
      Table.Good x (table c a p h) := by
    have sep : Ev (Sep c.d p.s (p.t h)) := by
      evt [hp.grid, hh] with hg hh; exact hg.sep _ hh
    constructor
    · exact sep
    · intro i hi
      have hic := Ev.and_iff.mp (hi.mono Finset.mem_filter.mp)
      exact ⟨v, hh, hp.setup i hic.1, sep, hic.2⟩
    · exact fun i hi => hp.freq i (hi.mono fun hh => (Finset.mem_filter.mp hh).1)
  constructor
  · simp only [sorter, Table.domain]
    exact coverage v hp
  · exact Ev.forall_iff.mpr fun h => Ev.imp_iff.mpr fun hh => (good h hh).works hr
  · exact fun h hh _ hb => (good h hh).valid_bin hb

omit [Epoch] in
/-- Existence of an internal sorting rule. -/
public theorem sorting : Usually (∀ (R : Region) (c : Clock) (x : ℝ),
    c.Good R → Sorting R c (stepReach c R) x) := by
  generic e =>
    intro R c x hc
    obtain ⟨a, ha⟩ := Forecast.atlas hc.report
    exact ⟨sorter c a, fit @(demand% routed) ⟨hc, ha⟩⟩

end Run

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
