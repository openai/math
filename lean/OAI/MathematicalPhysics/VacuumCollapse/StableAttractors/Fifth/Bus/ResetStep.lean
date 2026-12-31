module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.ResetResponse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat.BusBeatOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetControl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Sharp estimates and delta-mask smoothing blocks (Bus.4–5)

The weighted comparison and single-color rule give tight
propagation through selected broad (flat) or screen beats. The helical
gain off the positive channel is essential for the rank iteration.

The main estimates are `Brush` (triple, flat), `Block` (screen
followed by a brush), at nominal LF zero:

- `Brush.cap` drops the cap directly from the top to 0 using pitch
  detection along event paths in the triple.
- As in Bus.5 we use masks with vanishing higher moments; thus a
  smoothing kernel integrates against the mask by evaluation. We give
  this kernel argument in contour form (successive integration,
  see Contour), for pinned profiles. It handles positive amplitudes
  propagated by scalar collision kernels only to a certain accuracy.
- `Block.spot` gives the one-dimensional estimate on tight data at
  cap zero: if recentered (positive component zero at center), then
  one block improves the bound by χ/4.
- `Brush.quench` is exact in powers (used for the detector first
  variation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

-- Many results use only some of the standing hypotheses (Ladder,
-- Standing); keep them uniform throughout these internal proofs.

set_option linter.unusedSectionVars false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price VDom

open scoped Accelerate FastAdditive
open Ep (K χ q qbar)

local notation "top" => (0.051 - Ep.a)
local notation "dt" => (X.cons 1 0 : X 4)

variable [Epoch]

/-- Outer-epoch standing facts in the Reset proof. -/
class Standing : Prop where
  design : Ep.Designed
  ops : Beat.Operations
  scatter : ScatterLaw
  split : Ep.SplitGood
  twist : Ep.BareTwist
  active (t : ℋ Token) : Token.Valid t → Installed t.layout → Token.Active t

namespace Standing

attribute [scoped instance] design ops scatter split twist

end Standing

variable [Ladder] [Standing]
open scoped Standing

/-! ## Single-beat transport

The `Load` estimate on payloads supports rough and tight estimates on
profiles at the input sockets (`Load.input`). `Load.ready` packages all
three input estimates for `Good.clean`, our main transport lemma. -/

namespace Beat

/-- Three input estimates at a chosen row. Upper bound on the label cap,
total cost, and optionally "bright": positive-sign leaves have the extra
wrong-helicity suppression of the best tokens/pumps. -/
structure Ready (g : ℋ Beat) (d c : ℝ) (bright : Bool)
    (u : ℋ (Addr → Profile)) : Prop where
  lo : 0 ≤ d
  hi : d ≤ 2*q
  row : RowCost g.row c (fun i p =>
    Tight (g.gate.consumes i) d p (u i) ∧
    (bright = true → Ev (0 < g.row.tone 1 i) →
       K.Pays (p+0.95) ((g.gate.consumes i).neg (u i))))

/-- Positive scalar approximation, already adjusted for gain. -/
def approx [Cur] (g : Beat) (screen : Bool) (u : Addr → Profile) : X 3 → ℂ :=
  if screen then g.gate.spot g.key dt (g.gate.color g.key) (g.gate.readPos u)
  else g.gate.scalar g.key (g.gate.color g.key) (g.gate.readPos u)

/-- Good step output. At cost through gain χ/2 we have the positive
approximation; if bright then through the same gain there's no
leakage into the other (more heavily shifted) channels. -/
structure Clean (g : ℋ Beat) (d c : ℝ) (bright screen : Bool)
    (u : ℋ (Addr → Profile)) (v : ℋ Profile) : Prop where
  tight : Tight g.output d c v
  accuracy : K.Pays (c+χ/2) (g.output.pos v - g.approx screen u)
  improve : bright = true → ∀ c', c' ≤ c+χ/2 → K.Pays c' (g.output.pos v) →
    Tight g.output d c' v

variable {g : ℋ Beat} {sig : Option (Fin 3)} {screen bright : Bool}
variable {d c : ℝ} {u : ℋ (Addr → Profile)} {v : ℋ Profile}

lemma Good.law (hg : Good g sig screen) : BareLaw g.gate g.key :=
  ScatterLaw.link hg.onBoard hg.key hg.link

lemma Good.twist (hg : Good g sig screen) (j : ℋ ℤ) :
    Ep.BareLaws false g.gate g.key Ep.a g.tx.A.mv g.tx.back
      (fun f => g.gate.bare f j g.key) :=
  Ep.BareTwist.bare hg.onBoard hg.key j (.link hg.link)

lemma Good.valid (hg : Good g sig screen) : GateValid g.gate :=
  hg.onBoard.valid

lemma Good.screenOK (hg : Good g sig screen) : ScreenOK g.gate (fun [_] => dt) :=
  hg.valid.screenOK

lemma Good.glide (hg : Good g sig screen) : GlideRow 0 g.gate g.key (fun [_] => dt) := by
  cases screen
  · exact (hg.flat rfl).slow.glideRow hg.screenOK
  · exact (hg.screened rfl).glideRow

lemma Good.collision (hg : Good g sig screen) : Collision.Reg K g.collision :=
  hg.valid.clear.collision (leaf := g.leaf) (out := g.out) hg.key (Ev.all rfl)

lemma Good.tx (hg : Good g sig screen) : Tx.Reg K g.tx :=
  let t := hg.valid.tx _ hg.link
  ⟨t.ok, t.linear, t.inverse, t.offset⟩

lemma Good.gainEq (hg : Good g sig screen) :
    Ev (g.gate.gain g.key = if screen then K.val ^ (χ/2) else 1) := by
  evt [hg.gain] with h
  rw [Gate.gain, h]
  split <;> simp

lemma Good.gainBd (hg : Good g sig screen) : K.Bd 1 (g.gate.gain g.key) :=
  Operations.gainBd hg

lemma Good.bare_rough (hg : Good g sig screen)
    {f : ℋ LF} (hf : Ep.LFGood 0.051 1.001 f) (j : ℋ ℤ)
    (hu : RowCost g.row c (fun i p => K.Rapid top p (u i))) :
    K.Rapid top (c-2) (g.bare f j u) :=
  ((hg.law.bare.rough hf j hu).smul hg.gainBd).mono le_rfl (by price)

lemma row_rapid (hc : Fin 3 → ℝ)
    (hr : ∀ i : Fin 3, K.Rapid d (hc i) (u (g.leaf i))) :
    RowCost g.row (hc 0 + hc 1 + hc 2) (fun j p => K.Rapid d p (u j)) := by
  simpa only [Fin.sum_univ_three] using
    (rowCost (b := g) (P := fun j p => K.Rapid d p (u j)) hc fun i j he =>
      (hr i).congr (he.mono (fun he => congrArg _ he)))

lemma Good.bare_cap (hg : Good g sig screen) (hd : 0 ≤ d) (hd' : d ≤ top)
    (hu : Ep.LeafOK g.gate g.key d u) :
    ∃ c : ℝ, ∀ {f : ℋ LF}, Ep.LFGood (d + Ep.a) 1.001 f →
      ∀ j : ℋ ℤ, K.Rapid d c (g.bare f j u) := by
  choose p hp using fun i : Fin 3 => hu (g.leaf i) (Ev.all (leaf_mem g i))
  refine ⟨p 0 + p 1 + p 2 - 2, fun {_} hf j => ?_⟩
  have r := hg.law.bare.rough (hf.mono le_rfl (by price) le_rfl) j
    (row_rapid p (fun i => (hp i).mono hd' le_rfl))
  have cap := (hg.twist j).cap (y := d + Ep.a) ⟨by price, by price⟩
    (hg.glide.mono (by price)) hf (by simpa only [add_sub_cancel_right]) r
  rw [add_sub_cancel_right] at cap
  exact (cap.smul hg.gainBd).mono le_rfl (by price)

lemma Ready.leafOK (h : Ready g d c bright u) : Ep.LeafOK g.gate g.key d u := by
  intro i hi
  obtain ⟨_, _, hp⟩ := h.row
  obtain ⟨p, _, k, _⟩ := hp i hi
  exact ⟨_, k.rapid⟩

private lemma sharp (hd : d ≤ 2*q) : SharpAt 0.91 0 d :=
  ⟨by price, by price, by price, by price, .inr ⟨by price, by price⟩⟩

lemma Ready.color (h : Ready g d c bright u) :
    ColorInput g.row c d (if bright then 0.95 else 0.91) (g.gate.reads u) := by
  refine h.row.map (fun i hi p k => ⟨?_, ?_⟩)
  · exact (k.1.rapid.read (g.gate.consumes i)).renew (k.1.read (by price))
  intro hz
  cases bright
  · exact k.1.neg
  · exact k.2 rfl hz

private lemma clean_of {w z : ℋ (X 3 → Amp)} {v' : ℋ Profile} {err r : ℝ}
    (he : χ/2 ≤ err) (h : RowComparison g.output 0.91 c err v' w z)
    (hc : ScalarComparison c (if bright then 0.95 else 0.91) w (g.approx screen u))
    (hr : K.Rapid d r v) (hh : Ev (v' = v)) :
    Clean g d c bright screen u v := by
  have hβ : χ/2 ≤ if bright then 0.95 else 0.91 := by split <;> price
  have hw : Split g.output 0.91 (c + err) (v - g.output.mount w) :=
    h.weighted.congr (by evt [hh]; rw [hh])
  obtain ⟨p, n, b⟩ := hw
  simp only [map_sub, Socket.pos_mount, Socket.neg_mount, Socket.debris_mount, sub_zero] at p n b
  refine ⟨Fit.of_split (h.split.congr hh) (by price) hr, ?_, ?_⟩
  · have cp : K.Pays (c+χ/2) ((fun y => w y .pos) - g.approx screen u) :=
      fun y => ((hc.2 y).coord .pos).mono (by price)
    simpa only [sub_add_sub_cancel] using
      (p.mono (by price : c + χ/2 ≤ c + err)).add cp
  · rintro rfl c' hc' hp
    refine Fit.of_split ⟨hp, ?_, b.mono (by price)⟩ (by price) hr
    have cn : K.Pays (c'+0.91) ((fun y => w y .neg) - 0) :=
      fun y => ((hc.2 y).coord .neg).mono (by simp only [↓reduceIte]; price)
    simpa only [sub_add_cancel, sub_zero] using
      (n.mono (by price : c'+0.91 ≤ c + err + 0.91)).add cn

lemma Good.clean (hg : Good g sig screen) (h : Ready g d c bright u) (j : ℋ ℤ) :
    Clean g d c bright screen u (g.bare 0 j u) := by
  have hi := h.hi
  obtain ⟨r, hr⟩ := hg.bare_cap h.lo (by price) h.leafOK
  have hr := hr .zero j
  cases screen
  · refine clean_of ?_ (hg.law.sharp_zero (sharp hi) j
      (h.row.map fun _ _ _ k => k.1)) (hg.law.color_weighted h.color) hr ?_
    · price
    · evt [hg.gainEq] with he
      rw [bare, he, ite_eq_right (by decide), one_smul]
  · refine clean_of le_rfl (hg.law.screen (sharp hi) (by price)
      ((hg.screened rfl).mono (by price)) .zero j (h.row.map fun _ _ _ k => k.1))
      (hg.law.color_weightedScreen hg.screenOK h.color) hr ?_
    evt [hg.gainEq] with he
    rw [bare, he, ite_eq_left rfl]
    rfl

/-! ### Loads -/

/-- On all nonsignal slots, a target supported within the delivery radius. -/
structure Load (g : ℋ Beat) (sig : Option (Fin 3)) (d c : ℝ) (P : ℋ Payload) : Prop where
  lo : 0 ≤ d
  hi : d ≤ 1.5*q
  cost : -1 ≤ c
  target {i : Fin 3} : some i ≠ sig → Token.Target d c (P (g.leaf i))
  small {i : Fin 3} : some i ≠ sig → Token.Local (g.tok (g.leaf i)) (P (g.leaf i))

variable {P : ℋ Payload}

lemma Good.active (hg : Good g sig screen) {i : Fin 3} (hi : some i ≠ sig) :
    Token.Active (g.tok (g.leaf i)) :=
  Standing.active _ (hg.token _ hi).1 (hg.token _ hi).2.1

lemma Good.unit (hg : Good g sig screen) : Load g sig 0 0 g.unitPay :=
  ⟨le_rfl, by price, by price, fun hi => (hg.active hi).mask, fun hi => (hg.active hi).support⟩

namespace Load

variable (hl : Load g sig d c P)
include hl

lemma band : d ≤ Token.band := hl.hi.trans (by price)

lemma allows : Allowed g sig P :=
  fun _ hi => (hl.target hi).mono hl.hi ((by price : -(10^8 : ℝ) ≤ -1).trans hl.cost)

lemma pos (hg : Good g sig screen) (n : ℋ ℤ) {i : Fin 3} (hi : some i ≠ sig) :
    K.Similar ((g.input i).pos (g.inputs 0 n P (g.leaf i))) (P (g.leaf i)) := by
  refine ((hg.active hi).nominal_local n ((hl.target hi).mono hl.band le_rfl)
    (hl.small hi)).congr ?_ (Ev.all rfl)
  evt [(hg.token _ hi).2.2] with h
  rw [h]
  rfl

lemma input (hg : Good g sig screen) {f : ℋ LF} {d' : ℝ} (hd : d ≤ d') (hd' : d' ≤ 4*q)
    (hf : Dac.SharpLF d' f) (n : ℋ ℤ) {i : Fin 3} (hi : some i ≠ sig) :
    Fit (g.input i) 0.95 d' c (g.inputs f n P (g.leaf i)) :=
  (((hg.active hi).linear.fit ⟨hl.lo.trans hd, by price⟩ hf n hl.lo hl.band
    (hl.target hi)).congr_socket (hg.token _ hi).2.2).mono (max_le hd le_rfl) (by price)

end Load

variable {j : Fin 3}

lemma row_one {R : (ℋ Addr) → ℝ → Prop} {C : ℝ}
    (h : ∀ a : ℋ Addr, Ev (g.leaf j = a) → R a c)
    (k : ∀ i : Fin 3, i ≠ j → ∀ a : ℋ Addr, Ev (g.leaf i = a) → R a C) :
    RowCost g.row (c+C+C) R := by
  let cost (i : Fin 3) := if i = j then c else C
  have he : ∑ i, cost i = c+C+C := by
    fin_cases j <;> simp [Fin.sum_univ_three, cost] <;> ring
  rw [← he]
  refine rowCost cost (fun i a ha => ?_)
  dsimp only [cost]
  split
  · subst i
    exact h a ha
  · exact k i ‹_› a ha

lemma Load.ready (hl : Load g (some j) d c P) (hg : Good g (some j) screen)
    (n : ℋ ℤ) {d' C : ℝ} (hd : d ≤ d') (hd' : d' ≤ 2*q)
    (hv : Tight (g.input j) d' C v) :
    Ready g d' (C+c+c) (j == 2) (g.feed 0 n P j v) := by
  refine ⟨hl.lo.trans hd, hd', ?_⟩
  refine row_one (j := j) (fun a ha => ⟨?_, ?_⟩) (fun i hi a ha => ?_)
  · refine (hv.congr_socket ?_).congr ?_
    · evt [ha]; rw [← ha]; rfl
    · evt [ha]; rw [← ha, feed_hit]
  · intro he ht
    rw [beq_iff_eq] at he
    subst j
    refine (Ev.not_iff.mp ?_ ht).elim
    evt [ha]
    rw [← ha, tone_leaf]
    decide
  · have k : Fit (g.gate.consumes a) 0.95 d' c (g.feed 0 n P j v a) := by
      refine ((hl.input hg hd (by price) .zero n (fun e => hi (Option.some.inj e))).congr_socket
        ?_).congr ?_
      · evt [ha]; rw [← ha]; rfl
      · evt [ha]; rw [← ha, feed_miss _ _ _ _ _ hi]; rfl
    exact ⟨k.mono_shift le_rfl le_rfl (by price), fun _ _ => k.neg⟩

lemma Good.clean_unit (hg : Good g (some j) screen) (n : ℋ ℤ)
    (hd : 0 ≤ d) (hd' : d ≤ 2*q)
    (hv : Tight (g.input j) d c v) :
    Clean g d c (j == 2) screen (g.feed 0 n g.unitPay j v)
      (g.run 0 n g.unitPay j v) := by
  exact hg.clean (by simpa only [add_zero] using hg.unit.ready hg n hd hd' hv) n

variable {f : ℋ LF}

lemma Load.input_top (hl : Load g sig d c P) (hg : Good g sig screen)
    (hf : Ep.LFGood (4*q) 1.008 f) (n : ℋ ℤ)
    {i : Fin 3} (hi : some i ≠ sig) :
    K.Rapid top (-2) (g.inputs f n P (g.leaf i)) := by
  refine (hl.input hg (d' := 4*q) (hl.hi.trans (by price)) le_rfl
    (hf.mono le_rfl (by price) le_rfl) n hi).rapid.mono (by price) ?_
  price only [hl.cost]

lemma Load.rough (hl : Load g (some j) d c P) (hg : Good g (some j) screen)
    (hf : Ep.LFGood (4*q) 1.008 f) (n : ℋ ℤ) {C : ℝ} (hv : K.Rapid top C v) :
    K.Rapid top (C-6) (g.run f n P j v) := by
  rw [show C-6 = C + -2 + -2 - 2 by ring]
  refine hg.bare_rough (u := g.feed f n P j v) (hf.mono le_rfl (by price) (by price)) n
    (row_one (j := j) (fun a ha => hv.congr ?_) (fun i hi a ha => ?_))
  · evt [ha]; rw [← ha, feed_hit]
  · refine (hl.input_top hg hf n (fun e => hi (Option.some.inj e))).congr ?_
    evt [ha]
    rw [← ha, feed_miss _ _ _ _ _ hi]

lemma Load.runLaw (hl : Load g (some j) d c P) (hg : Good g (some j) screen) :
    RunLaw g j P := Operations.run hg hl.allows

/-! ### Positive comparison in beat coordinates -/

def color [Cur] (g : Beat) := g.gate.color g.key

lemma Good.color (hg : Good g sig screen) :
    (View.all K (X 4)).Band 0 0 0 g.color :=
  hg.law.weight (fun _ => .pos) .pos

lemma Good.color_mag (hg : Good g sig screen) (x : ℋ (X 4)) :
    K.Mag 0 (g.color x) := by
  let t : ℋ ℂ := g.tx.coeff .pos
  let c : ℋ ℂ := g.collision.coeff (fun _ => .pos) .pos
  have ht : K.Mag 0 t := hg.tx.coeff_mag .pos
  have hc : K.Mag 0 c := hg.collision.coeff_cubic_mag .pos
  have e : K.Bd (-(0.0001 * Ep.a)) (g.color x - t*c) :=
    hg.law.weight_close (fun _ => .pos) .pos x
  dominance only [e, ht, hc]

lemma Good.factor (hg : Good g sig screen) : K.Mag 0 g.factor :=
  hg.color_mag 0

/-! We display scalar formulas in terms of projected positive-mode input
fields (`field` on labels, `hit` on spacetime). The flat formula integrates
the signal on a line; the screen formula samples it on a wall, with an
extra coefficient `front`. -/

def projection (g : Beat) (i : Fin 3) : Mat 3 4 := (g.collision.leaf i).proj

def field [Cur] (g : Beat) (u : Addr → Profile) (i : Fin 3) : X 3 → ℂ :=
  (g.input i).pos (u (g.leaf i))

def hit [Cur] (g : Beat) (u : Addr → Profile) (i : Fin 3) (x : X 4) : ℂ :=
  g.field u i ((g.projection i).mv x)

def cis (g : Beat) (x : X 4) : ℂ :=
  Complex.exp (Complex.I * g.gate.mismatch g.key x)

def front (g : Beat) := g.collision.out.screenCoeff dt

def wall (g : Beat) (y : X 3) := (g.collision.out.screen dt).mv (g.tx.back y)

def line (g : Beat) (y : X 3) := g.collision.out.rayAt (g.tx.back y)

def signal [Cur] (g : Beat) (u : Addr → Profile) (x : X 4) :=
  g.color x * g.cis x * (g.hit u 0 x * g.hit u 1 x * star (g.hit u 2 x))

lemma signal_eq [Cur] (g : Beat) (u : Addr → Profile) :
    g.gate.integrand g.key g.color (g.gate.readPos u) = g.signal u := by
  funext x
  change g.color x * g.cis x * ∏ i, Far.signAct i (g.hit u i x) = _
  rw [Fin.prod_univ_three]
  rfl

lemma approx_wall [Cur] (g : Beat) (u : Addr → Profile) (y : X 3) :
    g.approx true u y = g.front * g.signal u (g.wall y) := by
  rw [← signal_eq]
  rfl

open MeasureTheory in
lemma approx_line [Cur] (g : Beat) (u : Addr → Profile) (y : X 3) :
    g.approx false u y = ∫ t, g.signal u (g.line y t) := by
  rw [← signal_eq]
  rfl

lemma cis_mag (x : ℋ (X 4)) : K.Mag 0 (g.cis x) := by
  have h : Ev (‖g.cis x‖ = 1) :=
    Ev.all (by intro; rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I])
  dominance only [h]

lemma dt_mag {l : ℋ Label} (h : Label.Reg K l) : K.Mag 0 (dotProduct dt l.ray) := by
  refine h.freq.congr (Ev.all ?_)
  intro
  rw [← Label.ray_zero]
  simp [dotProduct, Fin.sum_univ_succ, X.cons]

lemma Good.front (hg : Good g sig screen) : K.Mag 0 g.front := by
  exact Label.screenCoeff_mag (dt_mag hg.collision.out)

lemma Good.wall_zero (hg : Good g sig screen) : Ev (g.wall 0 = 0) := by
  evt [hg.center] with h
  rw [wall, Tx.back, h, sub_self, Mat.mv_zero, Mat.mv_zero]

lemma field_hit [Cur] (g : Beat) (f : LF) (n : ℤ) (P : Payload) (j : Fin 3) (v : Profile) :
    g.field (g.feed f n P j v) j = (g.input j).pos v := by rw [field, feed_hit]

lemma Load.field (hl : Load g (some j) d c P) (hg : Good g (some j) screen)
    (n : ℋ ℤ) (v : ℋ Profile) {i : Fin 3} (hi : i ≠ j) :
    K.Similar (g.field (g.feed 0 n P j v) i) (P (g.leaf i)) := by
  refine (hl.pos hg n (fun e => hi (Option.some.inj e))).congr (Ev.all ?_) (Ev.all rfl)
  intro
  rw [Beat.field, feed_miss _ _ _ _ _ hi]

lemma Good.unit_zero (hg : Good g sig screen) {i : Fin 3} (hi : some i ≠ sig) :
    Ev (g.unitPay (g.leaf i) 0 = 1) := by
  have h := hg.active hi
  evt [h.one, h.positive] with one pos
  exact one _ (by rw [norm_zero]; exact (half_pos pos).le)

/-- Screened beat carries tips to tips. -/
lemma Good.tip (hg : Good g (some j) true) (n : ℋ ℤ)
    (hv : Tip (g.input j) v) : Tip g.output (g.run 0 n g.unitPay j v) := by
  have k := hg.clean_unit n le_rfl (by price) hv.tight
  refine ⟨k.tight, ?_⟩
  let u : ℋ (Addr → Profile) := g.feed 0 n g.unitPay j v
  have h (i : Fin 3) : K.Lo 0 (g.hit u i 0) := by
    simp only [hit, Mat.mv_zero]
    by_cases hi : i = j
    · subst i
      simp only [u, field_hit]
      exact hv.unit
    · have he : K.Negl (g.field u i 0 - g.unitPay (g.leaf i) 0) :=
        hg.unit.field hg n v hi 0
      dominance only [he, hg.unit_zero (fun e => hi (Option.some.inj e))]
  have h' : K.Lo 0 (g.approx true u 0) := by
    have he : Ev (g.approx true u 0 = g.front * g.signal u 0) := by
      evt [hg.wall_zero] with hw
      rw [approx_wall, hw]
    simp only [signal] at he
    refine Scale.Lo.congr ?_ (he.mono Eq.symm)
    dominance! only [hg.front, hg.color_mag 0, cis_mag (g := g) 0, h 0, h 1, h 2]
  have err := k.accuracy 0
  rw [zero_add] at err
  simp only [Pi.sub_apply] at err
  dominance! only [err, h']

end Beat

/-! ## Flat brush: oscillation and smoothing -/

/-- Single-pitch twist on a fixed input (or output) profile. -/
abbrev Chirrs (y : ℋ (X 3)) (k : ℋ ℝ) (v : ℋ Profile) :=
  K.Twists y (fun _ => k) (fun _ => v)

lemma chirrs_zero {c d : ℝ} {v : ℋ Profile} (hv : K.Rapid d c v) : Chirrs 0 0 v :=
  Scale.twists_zero_zero.mpr (.const hv.pays)

lemma Chirrs.kill {c d : ℝ} {v : ℋ Profile} (hv : K.Rapid d c v)
    {k : ℋ ℝ} (hk : K.Lo 0 k) (h : Chirrs 0 k v) : K.Vanish v := by
  intro y
  have hy := h y
  simp only [smul_zero, add_zero] at hy
  by_contra h0
  exact hy.rigid_plain (.const_bd (hv.pays y)) h0 (by simpa using hk)

lemma plotLF {f : ℋ LF} {c d : ℝ} (hf : Ep.LFGood d c f) {k : PlotKind} :
    Ep.lfView.Plot k (fun _ => f) :=
  fun y hy => .const_bd (hf.bd.of_val y hy)

namespace Beat

variable {g : ℋ Beat} {sig : Option (Fin 3)}

def velocity (g : Beat) (x : X 4) : X 3 := g.tx.A.mv (g.collision.out.proj.mv x)

def pitch (g : Beat) (s : Fin 3 → ℝ) (k : ℝ) : Addr → ℝ :=
  Function.extend g.leaf s (fun _ => k)

lemma pitch_leaf (g : Beat) (s : Fin 3 → ℝ) (k : ℝ) (i : Fin 3) :
    g.pitch s k (g.leaf i) = s i := g.leaf_inj.extend_apply _ _ _

lemma pitch_out (g : Beat) (s : Fin 3 → ℝ) (k : ℝ) :
    g.pitch s k g.out = k :=
  Function.extend_apply' _ _ _ (not_exists.mpr (fun _ => g.shape.leaf_ne_out))

/-- Compatibility for twists with constant pitches. -/
abbrev Tune (g : ℋ Beat) (x : ℋ (X 4)) (s : ℋ (Fin 3 → ℝ)) (k : ℋ ℝ) :=
  ShiftRow g.gate g.key x (fun i _ => g.pitch s k i)

variable {x : ℋ (X 4)} {s : ℋ (Fin 3 → ℝ)} {k : ℋ ℝ}

lemma Good.tune (hg : Good g sig false) (x : ℋ (X 4))
    (hs : ∀ i : Fin 3, K.Modt (s i)) (hk : K.Modt k)
    (he : Ev ((∑ i, Far.sign i • s i) = k)) : Tune g x s k := by
  constructor
  · intro y hy t ht
    refine Scale.Fine.zero.congr ?_
    evt [hg.flat rfl, he] with h he
    change 0 = g.gate.mismatch _ _ - g.gate.mismatch _ _ +
      _ * ((∑ i : Fin 3, Far.sign i • g.pitch s k (g.leaf i)) - g.pitch s k g.out)
    simp only [pitch_leaf, pitch_out, h, Pi.zero_apply, he, sub_self, mul_zero, add_zero]
  · intro a _
    refine .const ?_
    by_cases ha : Ev (a ∈ g.row.inputs)
    · obtain ⟨i, hi⟩ := leaf_cases ha
      exact (hs i).congr (by evt [hi]; rw [← hi, pitch_leaf])
    · refine hk.congr ?_
      evt [Ev.not_iff.mpr ha] with ha
      symm
      exact Function.extend_apply' _ _ _ (by rintro ⟨i, h⟩; exact ha (h ▸ leaf_mem g i))

variable {u : ℋ (Addr → Profile)}

lemma leafOK_of {d : ℝ} (h : ∀ i : Fin 3, ∃ c : ℝ, K.Rapid d c (u (g.leaf i))) :
    Ep.LeafOK g.gate g.key d u := by
  intro a ha
  obtain ⟨i, hi⟩ := leaf_cases (b := g) ha
  obtain ⟨c, hc⟩ := h i
  exact ⟨c, hc.congr (hi.mono fun e => congrArg _ e)⟩

/-- Pitches realized on all three input profiles. -/
def Chorus (g : ℋ Beat) (x : ℋ (X 4)) (s : ℋ (Fin 3 → ℝ)) (u : ℋ (Addr → Profile)) :=
  ∀ i : Fin 3, Chirrs ((g.projection i).mv x) (s i) (u (g.leaf i))

lemma Chorus.pitch (h : Chorus g x s u) (k : ℋ ℝ)
    (a : ℋ Addr) (ha : Ev (a ∈ g.row.inputs)) :
    Chirrs ((g.gate.label a).proj.mv x) (g.pitch s k a) (u a) := by
  obtain ⟨i, hi⟩ := leaf_cases ha
  refine (((h i).vel ?_).freq ?_).congr ?_
  · evt [hi]; rw [← hi]; rfl
  · evt [hi]; rw [← hi, pitch_leaf]
  · exact fun _ _ => hi.mono fun e => congrArg _ e

/-- Transfer compatible pitches through a flat beat. -/
lemma Good.sing (hg : Good g sig false)
    {d : ℝ} (hd : Ep.a ≤ d ∧ d ≤ 0.051)
    {f : ℋ LF} (hf : Ep.LFGood d 1.001 f) (m : ℋ ℤ)
    (hu : Ep.LeafOK g.gate g.key top u) (hx : K.Fine (d - Ep.a) x)
    (ht : Tune g x s k) (hn : Chorus g x s u) :
    Chirrs (g.velocity x) k (g.bare f m u) := by
  have h := (hg.twist m).twist (u := fun _ => u) hd (fun _ _ => hf)
    (plotLF hf) hx ht (fun _ _ => hu) (hn.pitch k)
  exact (h.freq (Ev.all (funext (fun _ => pitch_out g s k)))).smul (hg.gainBd.modt)

lemma Good.projection {screen} (hg : Good g sig screen) (i : Fin 3) :
    K.Bd 0 (g.projection i) := (hg.collision.leaf i).proj

/-- Nominal broad step with unit payload. -/
abbrev wide [Cur] (g : Beat) := g.single 0 0 g.unitPay

variable {c : ℝ} {v : ℋ Profile}

lemma Good.wide_rapid (hg : Good g (some 2) false) (hv : K.Rapid top c v) :
    K.Rapid top (c - 6) (g.wide v) :=
  hg.unit.rough hg .zero 0 hv

lemma Good.wide_chirrs (hg : Good g (some 2) false) (hv : K.Rapid top c v)
    (hx : K.Fine 0 x) (hk : K.Modt k)
    (h : Chirrs ((g.projection 2).mv x) k v) :
    Chirrs (g.velocity x) (-k) (g.wide v) := by
  let s : ℋ (Fin 3 → ℝ) := fun i => if i = 2 then k else 0
  let u : ℋ (Addr → Profile) := g.feed 0 0 g.unitPay 2 v
  have ent (i : Fin 3) : (∃ c : ℝ, K.Rapid top c (u (g.leaf i))) ∧
      Chirrs ((g.projection i).mv x) (s i) (u (g.leaf i)) := by
    simp only [u, s]
    split
    · subst i
      simp only [feed_hit]
      exact ⟨⟨_, hv⟩, h⟩
    · rename_i hi
      simp (disch := assumption) only [feed_miss]
      have t := (hg.unit.input hg le_rfl (by price) .zero 0
        (fun e => hi (Option.some.inj e))).rapid
      exact ⟨⟨_, t.mono (by price) le_rfl⟩, t.twists le_rfl ((hg.projection _).mvFine hx)⟩
  refine hg.sing (u := u) (s := s) ⟨le_rfl, by price⟩ .zero 0
    (leafOK_of (fun i => (ent i).1)) (by simpa) (hg.tune x ?_ hk.neg ?_)
    (fun i => (ent i).2)
  · intro i
    simp only [s]
    split
    · exact hk
    · dominance
  · refine .all ?_
    intro
    norm_num [Fin.sum_univ_three, s, Far.sign]

lemma Good.step (hg : Good g sig false) : Far.Step.Reg K g.step :=
  ⟨hg.collision.leaf 2, hg.collision.out, hg.collision.sep (some 2) none (by decide)⟩

def pre (g : Beat) (y : X 3) (t : ℝ) := g.step.back (g.tx.A.inv.mv y) t

lemma Good.ride (hg : Good g (some 2) false) (hv : K.Rapid top c v)
    (hk : K.Modt k) {e : ℝ} (he : e > 0) {y : ℋ (X 3)} (hy : K.Bd (-e) y)
    {t : ℋ ℝ} (ht : K.Bd (-e) t) :
    K.Bd (-e) (g.pre y t) ∧
    (Chirrs (g.pre y t) k v → Chirrs y (-k) (g.wide v)) := by
  let x : ℋ (X 4) := g.collision.out.rayAt (g.tx.A.inv.mv y) t
  have hx : K.Bd (-e) x := hg.collision.out.rayAt (hg.tx.inverse.mv₀ hy) ht
  refine ⟨(hg.projection 2).mv₀ hx, fun h =>
    (hg.wide_chirrs hv (Scale.fine_iff.mpr ⟨_, he, hx⟩) hk h).vel ?_⟩
  evt [hg.collision.out.ok, hg.tx.ok] with ho ht
  rw [velocity, ho.proj_rayAt, Mat.mv_inv_mv ht.det_ne]

end Beat

namespace Reset

structure Leg (r : ℋ Reset) (n : ℕ) (screen : Bool) : Prop where
  good : Beat.Good (r.beat n) (some 2) screen
  input : Ev (r.slot n = (r.beat n).input 2)
  output : Ev ((r.beat n).output = r.slot (n+1))

/-- The three unchirped beats of a brush, with the strong
transversality condition on event paths. -/
structure Brush (r : ℋ Reset) (n : ℕ) : Prop where
  a : Leg r n false
  b : Leg r (n+1) false
  c : Leg r (n+2) false
  triple : Far.Triple.Reg K (r.triple n)

variable {r : ℋ Reset} {n l u : ℕ} {c : ℝ} {v : ℋ Profile}

lemma PathGood.leg (h : PathGood r l u) (hn : l ≤ n ∧ n < u)
    {screen : Bool} (hs : (n%4 = 0) ↔ screen = true) : Leg r n screen := by
  have e : (n%4 == 0) = screen := by cases screen <;> simpa using hs
  subst screen
  exact ⟨h.good n hn, (h.step n hn).mono (fun p => p.1.symm),
    (h.step n hn).mono (fun p => p.2)⟩

lemma PathGood.brush (h : PathGood r l u) (hn : l ≤ n ∧ n+2 < u) (hm : n%4 = 1) :
    Brush r n := by
  have a : Leg r n false := h.leg (by omega) (by simp; omega)
  have b : Leg r (n+1) false := h.leg (by omega) (by simp; omega)
  have c : Leg r (n+2) false := h.leg (by omega) (by simp; omega)
  exact ⟨a, b, c, a.good.step, b.good.step, c.good.step,
    a.good.tx, b.good.tx, h.det n (by omega) hm⟩

lemma Brush.rough (h : Brush r n) (hv : K.Rapid top c v) :
    K.Rapid top (c-18) (r.brush n v) :=
  (h.c.good.wide_rapid (h.b.good.wide_rapid (h.a.good.wide_rapid hv))).mono le_rfl (by price)

/-- Thread an oscillation through the three broad gates. Can prescribe
both first and last transverse velocity thanks to triple transversality. -/
lemma Brush.thread (h : Brush r n) (hv : K.Rapid top c v)
    {x y : ℋ (X 3)} (hx : K.Fine 0 x) (hy : K.Fine 0 y)
    {k : ℋ ℝ} (hk : K.Modt k) (ht : Chirrs x k v) :
    Chirrs y (-k) (r.brush n v) := by
  obtain ⟨e, he, hx, hy⟩ : ∃ e > (0 : ℝ), K.Bd (-e) x ∧ K.Bd (-e) y := by
    obtain ⟨a, ha, hx⟩ := Scale.fine_iff.mp hx
    obtain ⟨b, hb, hy⟩ := Scale.fine_iff.mp hy
    exact ⟨min a b, lt_min ha hb, hx.mono (by price), hy.mono (by price)⟩
  let T : ℋ Far.Triple := r.triple n
  let z : ℋ (X 3) := (r.beat (n+2)).tx.A.inv.mv y
  let t : ℋ (X 3) := T.B.inv.mv (x - T.A.mv z)
  have ht' : K.Bd (-e) t := h.triple.invB.mv₀
    (hx.sub (h.triple.A.mv₀ (h.c.good.tx.inverse.mv₀ hy)))
  have av := h.a.good.wide_rapid hv
  have r3 := h.c.good.ride (h.b.good.wide_rapid av) hk.neg.neg he hy (ht'.coord 2)
  have r2 := h.b.good.ride av hk.neg he r3.1 (ht'.coord 1)
  have r1 := h.a.good.ride hv hk he r2.1 (ht'.coord 0)
  refine (r3.2 (r2.2 (r1.2 (ht.vel ?_)))).freq (by simp)
  evt [h.triple.ok] with ho
  refine Eq.trans ?_ (T.linear_back z t).symm
  rw [Mat.mv_inv_mv ho.det_ne, add_sub_cancel]

/-- Exact cap drop in width units, even from top-cap input. -/
lemma Brush.cap (h : Brush r n) (hv : K.Rapid top c v) :
    K.Rapid 0 (c-18) (r.brush n v) := by
  refine (h.rough hv).of_twists le_rfl (fun y hy => ?_)
  exact (h.thread hv .zero hy (by dominance) (chirrs_zero hv)).freq
    (Ev.all (by intro; funext; simp))

lemma Brush.quench (h : Brush r n) (hv : K.Rapid top c v)
    {x : ℋ (X 3)} (hx : K.Fine 0 x) {k : ℋ ℝ} (hk : K.Mag 0 k)
    (ht : Chirrs x k v) :
    K.Vanish (r.brush n v) :=
  Chirrs.kill (h.rough hv) hk.neg.lo (h.thread hv hx .zero hk.bd.modt ht)

end Reset

/-! ## Flat brush: contour and pinned data -/

lemma feathery {c : ℝ} {f : ℋ (ℝ → ℂ)} (h : K.Tails c f) : K.Feathery f := by
  refine ⟨h.integrable, fun t s ht hs => ?_⟩
  have hm := h.tail (s+t) (by vdom [ht, hs]) 2
  dominance only [ht, hs, hm]

/-- Scalar replacement modulo negligible errors; includes
moderateness for ease of product estimates. -/
structure Echo (u v : ℋ ℂ) : Prop where
  negl : K.Negl (u - v)
  right : K.Modt v

namespace Echo

variable {x y z w : ℋ ℂ}

lemma left (h : Echo x y) : K.Modt x := by dominance only [h.negl, h.right]

lemma mul (h : Echo x y) (g : Echo z w) : Echo (x*z) (y*w) := by
  refine ⟨((h.negl.mul_modt g.left).add (g.negl.mul_modt h.right)).congr ?_, h.right.mul g.right⟩
  evt []; ring

lemma eq (hy : K.Modt y) (e : Ev (x = y)) : Echo x y :=
  ⟨fun _ => (Scale.Fx.eq e).bd, hy⟩

lemma refl (hy : K.Modt y) : Echo y y := .eq hy (Ev.all rfl)

lemma fx (h : Echo x y) {c : ℝ} : K.Fx c x y := h.negl _

lemma star (h : Echo x y) : Echo (star x) (star y) := by
  obtain ⟨d, hd⟩ := h.right
  exact ⟨fun _ => h.fx.star.bd, d, hd.mono_left (by evt []; rw [norm_star])⟩

end Echo

lemma mag_star {c : ℝ} {z : ℋ ℂ} (hz : K.Mag c z) : K.Mag c (star z) := by
  dominance only [hz]

lemma mag_mul {z w : ℋ ℂ} (hz : K.Mag 0 z) (hw : K.Mag 0 w) : K.Mag 0 (z*w) := by
  simpa only [add_zero] using hz.mul hw

namespace Beat

variable {g : ℋ Beat} {sig : Option (Fin 3)} {screen : Bool} {c d ρ : ℝ}

lemma Good.drizzle_color (hg : Good g sig screen) (hρ : 0 < ρ) :
    K.Drizzle ρ g.color :=
  .of_sym (fun x _ => hg.color.all_sym le_rfl x) le_rfl hρ

lemma Good.cont_color (hg : Good g sig screen) : Ev (Continuous g.color) := by
  simp only [continuous_iff_continuousAt, Ev.forall_iff]
  intro x
  exact ((hg.color.all_sym le_rfl x).uc 0 le_top).mono (fun h => h.continuousAt)

lemma Good.integrand (hg : Good g sig screen)
    {u : ℋ (Addr → Profile)} {bright : Bool} (hu : Ready g d c bright u)
    {w : ℋ (X 4 → ℂ)} {p : ℝ} (hw : K.Pays p w) (hc : Ev (Continuous w)) :
    K.Tails (c+p) (g.gate.integrand g.key w (g.gate.readPos u)) :=
  hg.valid.integrand hg.key hw hc (hu.row.map fun _ _ _ h => h.1.rapid_pos.tails)

lemma Good.tails (hg : Good g sig screen)
    {u : ℋ (Addr → Profile)} {bright : Bool} (hu : Ready g d c bright u) :
    K.Tails c (g.signal u) := by
  simp only [← signal_eq]
  have p : K.Pays 0 g.color := fun x => by simpa using (hg.color_mag x).bd
  simpa only [add_zero] using hg.integrand hu p hg.cont_color

/-- Payload leaf weight at the interaction. -/
def lit (g : Beat) (P : Payload) (i : Fin 3) (x : X 4) : ℂ :=
  P (g.leaf i) ((g.projection i).mv x)

/-- The signal's smooth weight in a broad unit-token step. -/
def ink [Cur] (g : Beat) (x : X 4) : ℂ :=
  g.color x * (g.lit g.unitPay 0 x * g.lit g.unitPay 1 x)

variable {P : ℋ Payload} {v : ℋ Profile}

lemma Load.lit (hl : Load g sig d c P)
    {i : Fin 3} (hi : some i ≠ sig) (x : ℋ (X 4)) :
    K.Bd (-c) (g.lit P i x) :=
  (hl.target hi).pays _

/-- In the signal we can replace the first two input fields by payloads. -/
lemma Load.echo (hl : Load g (some 2) d c P) (hg : Good g (some 2) screen)
    {d' C : ℝ} (hv : Tight (g.input 2) d' C v) (x : ℋ (X 4)) :
    Echo (g.signal (g.feed 0 0 P 2 v) x)
      (g.color x * g.cis x * (g.lit P 0 x * g.lit P 1 x *
        star ((g.input 2).pos v ((g.projection 2).mv x)))) := by
  have M (i : Fin 3) (hi : i ≠ 2) :
      Echo (g.hit (g.feed 0 0 P 2 v) i x) (g.lit P i x) :=
    ⟨hl.field hg 0 v hi _, (hl.lit (fun e => hi (Option.some.inj e)) x).modt⟩
  refine ((Echo.refl (hg.color_mag x).bd.modt).mul
    (Echo.refl (cis_mag x).bd.modt)).mul
      (((M 0 (by decide)).mul (M 1 (by decide))).mul
        (Echo.eq (hv.pos _).modt (Ev.all ?_)).star)
  intro; rw [hit, field_hit]

lemma Good.ink_zero (hg : Good g (some 2) screen) : Ev (g.ink 0 = g.factor) := by
  evt [hg.unit_zero (i := 0) (by decide), hg.unit_zero (i := 1) (by decide)] with a b
  simp only [ink, lit, Mat.mv_zero, a, b, mul_one]
  rfl

lemma Good.drizzle_unit (hg : Good g sig screen) (hρ : 0 < ρ)
    {i : Fin 3} (hi : some i ≠ sig) : K.Drizzle ρ (g.lit g.unitPay i) := by
  intro p hp
  exact Scale.Drizzle.of_sym (fun x _ => hg.unit.target hi x) le_rfl hρ
    (hp.mv (hg.projection i))

lemma Good.drizzle_ink (hg : Good g (some 2) screen) (hρ : 0 < ρ) : K.Drizzle ρ g.ink := by
  intro p hp
  exact (hg.drizzle_color hρ hp).mul
    ((hg.drizzle_unit hρ (by decide) hp).mul (hg.drizzle_unit hρ (by decide) hp))

lemma Good.bd_ink (hg : Good g (some 2) screen) (x : ℋ (X 4)) : K.Bd 0 (g.ink x) := by
  have a := hg.unit.lit (i := 0) (by decide) x
  have b := hg.unit.lit (i := 1) (by decide) x
  exact ((hg.color_mag x).bd.mul (a.mul b)).mono (by simp)

lemma Good.cis_one (hg : Good g sig false) : Ev (∀ x, g.cis x = 1) := by
  evt [hg.flat rfl] with e
  simp [cis, e]

end Beat

namespace Reset

variable {r : ℋ Reset} {n : ℕ} {d c ρ D : ℝ} {v : ℋ Profile}

abbrev pos [Cur] (r : Reset) (n : ℕ) (v : Profile) := (r.slot n).pos v

lemma Leg.tight (h : Leg r n false) (hd : 0 ≤ d) (hd' : d ≤ 2*q)
    (hv : Tight (r.slot n) d c v) :
    Tight (r.slot (n+1)) d c ((r.beat n).wide v) :=
  (h.good.clean_unit 0 hd hd' (hv.congr_socket h.input)).tight.congr_socket h.output

/-- One broad step realizes a scalar sweep. -/
lemma Leg.sweep (h : Leg r n false) (hρ : 0 < ρ)
    (hd : 0 ≤ d) (hd' : d ≤ 2*q) (hv : Tight (r.slot n) d c v) (hD : D ≤ c+χ/2) :
    Contour.Sweep (-D) ρ (r.beat n).step (r.beat n).tx (r.beat n).ink
      (r.pos n v) (r.pos (n+1) ((r.beat n).wide v)) := by
  let g : ℋ Beat := r.beat n
  have hg : Beat.Good g (some 2) false := h.good
  refine ⟨hg.step, hg.tx, ?_, hg.drizzle_ink hρ, fun x _ => hg.bd_ink x, ?_⟩
  · evt [h.good.center] with e
    simp [Tx.back, e]
  intro y _
  have ht : Tight (g.input 2) d c v := hv.congr_socket h.input
  have tails := hg.tails (hg.unit.ready hg 0 hd hd' ht)
  let u : ℋ (Addr → Profile) := g.feed 0 0 g.unitPay 2 v
  refine ⟨fun t => g.signal u (g.line y t),
    feathery (hg.valid.ray hg.key tails (g.tx.back y)), ?_, ?_⟩
  · have k : K.Fx (-D) (g.output.pos (g.wide v) y) (g.approx false u y) :=
      (hg.clean_unit 0 hd hd' ht).accuracy.mono hD y
    refine (k.rew (Ev.all (g.approx_line ..))).rew_left ?_
    evt [h.output] with e
    rw [pos, ← e]
  · intro t _
    refine (hg.unit.echo hg ht (g.line y t)).fx.rew ?_
    evt [hg.cis_one, h.input] with a b
    rw [a, mul_one, Contour.tip, pos, b, ← mul_assoc]
    rfl

lemma Brush.factor (h : Brush r n) : K.Mag 0 (r.brushFactor n) :=
  mag_mul (mag_mul h.c.good.factor (mag_star h.b.good.factor)) h.a.good.factor

abbrev dot [Cur] (r : Reset) (n : ℕ) (v : Profile) := r.pos n v 0

/-- Center and size statement, with the same error budget.
In particular a weak or vanishing center yields full-profile
improvement. -/
structure Spot (r : ℋ Reset) (n : ℕ) (v : ℋ Profile) (D : ℝ) (z : ℋ ℂ) : Prop where
  at_zero : K.Fx (-D) (r.dot n v) z
  tight {c : ℝ} (hc : c ≤ D) (hz : K.Bd (-c) z) : Tight (r.slot n) 0 c v

lemma Spot.change {z z' : ℋ ℂ} (h : Spot r n v D z) (he : K.Fx (-D) z z') :
    Spot r n v D z' :=
  ⟨h.at_zero.trans he, fun hc hz => h.tight hc ((he.mono (neg_le_neg hc)).bound hz)⟩

lemma Brush.tight (h : Brush r n) (hd : 0 ≤ d) (hd' : d ≤ 2*q)
    (hv : Tight (r.slot n) d c v) :
    Tight (r.slot (n+3)) 0 c (r.brush n v) :=
  Fit.of_split (h.c.tight hd hd' (h.b.tight hd hd' (h.a.tight hd hd' hv))).toSplit
    (by price) (h.cap (hv.rapid.mono (by price) le_rfl))

/-- Triple contour collapse, lifted to full-profile bounds with zero label cap. -/
lemma Brush.focus (h : Brush r n) (hd : 0 ≤ d) (hd' : d ≤ 2*q)
    (hv : Tight (r.slot n) d c v) {A : ℋ Contour.Scalar} (hρ : 0 < ρ)
    (hD : D ≤ c+χ/2)
    (ha : Contour.Pinned (-D) ρ (r.triple n) (r.pos n v) A) :
    Spot r (n+3) (r.brush n v) D (r.brushFactor n * star (A 0)) := by
  have v₁ := h.a.tight hd hd' hv
  have v₂ := h.b.tight hd hd' v₁
  have arr := Contour.collapse (T := r.triple n)
    (h.a.sweep hρ hd hd' hv hD)
    (h.b.sweep hρ hd hd' v₁ hD)
    (h.c.sweep hρ hd hd' v₂ hD)
    hρ.le h.triple ha
  constructor
  · refine arr.at_zero.rew ?_
    evt [h.a.good.ink_zero, h.b.good.ink_zero, h.c.good.ink_zero] with a b c
    rw [a, b, c]
    rfl
  · intro e he hz
    have p : K.Pays e (r.pos (n+3) (r.brush n v)) := by
      intro y
      by_cases hy : K.Bd 0 y
      · refine arr.bd (neg_le_neg he) ?_ y hy
        dominance only [hz, h.factor]
      · exact (h.c.tight hd hd' v₂).rapid_pos.tails.negl y hy _
    have tx : Tight (r.slot (n+3)) d e (r.brush n v) := by
      refine ((h.c.good.clean_unit 0 hd hd' (v₂.congr_socket h.c.input)).improve
        rfl _ (he.trans hD) (p.congr ?_)).congr_socket h.c.output
      evt [h.c.output] with t
      rw [t]
      rfl
    exact Fit.of_split tx.toSplit (by price) (h.cap (hv.rapid.mono (by price) le_rfl))

end Reset

/-! ## Screen with delta mask -/

local notation "σ" => Imprint.mask

namespace Beat

variable {g : ℋ Beat} {t : ℋ Far.Triple}

/-- Mask multipliers on the leaf profiles. -/
def stencil [Cur] (g : Beat) (t : Far.Triple) (i : Fin 3) (y : X 3) :=
  if i = 0 then Imprint.factor g.collision g.tx dt t σ y else 1

lemma mask_leaf [Cur] (g : Beat) (t : Far.Triple) (i : Fin 3) :
    mask g t (g.leaf i) = fun y => g.stencil t i y • g.unitPay (g.leaf i) y := by
  funext y
  simp only [mask, stencil, g.leaf_inj.eq_iff]
  split <;> simp

lemma Good.sym_stencil (hg : Good g (some 2) true) (ht : Far.Triple.Reg K t)
    (i : Fin 3) (y : ℋ (X 3)) : K.Sym σ (3*σ) (g.stencil t i) y := by
  unfold stencil
  by_cases h : i = 0
  · simp only [ite_eq_left h]
    exact Imprint.sym_factor hg.collision hg.tx ht (K.const_bd dt)
      (dt_mag (hg.collision.leaf 0)).lo (by price) y
  · simp only [ite_eq_right h]
    exact Gauge.Sym.kconst ((K.const_bd (1 : ℝ)).mono (by price))

lemma Good.mask_load (hg : Good g (some 2) true) (ht : Far.Triple.Reg K t) :
    Load g (some 2) σ (-(3*σ)) (mask g t) := by
  refine ⟨by price, by price, by price, ?_, ?_⟩
  · intro i hi
    simp only [mask_leaf]
    intro y
    exact ((hg.sym_stencil ht i y).ksmul
      (((hg.unit.target hi).mono (by price) le_rfl) y)).kmono (by price)
  · intro i hi
    simp only [mask_leaf]
    intro y hy
    dominance only [hg.unit.small hi y hy, (hg.sym_stencil ht i y).kval]

/-- Would-be positive output amplitude without the pin factor. -/
def scene [Cur] (g : Beat) (v : Profile) (y : X 3) : ℂ :=
  let x := g.wall y
  g.front * g.ink x * g.cis x * star ((g.input 2).pos v ((g.projection 2).mv x))

lemma Good.drizzle_cis (hg : Good g (some 2) true) :
    K.Drizzle σ (fun y => g.cis (g.wall y)) := by
  obtain ⟨a, b, hb, h⟩ := (hg.screened rfl).mismatch
  have ho := (dt_mag hg.collision.out).lo
  refine Scale.Drizzle.of_sym (b := 0) ?_ le_rfl (by price)
  intro y _
  have d : K.Wander 0 0 (fun z => dotProduct b (g.wall z)) y :=
    ((((Gauge.Drift.kid y).kback hg.tx).kmv₀
      (hg.collision.out.screen_bd (K.const_bd dt) ho)).kdot hb).kmono (by simp)
  refine ((Gauge.Drift.const a).add d).kcis.congr ?_
  evt [h, ho.ne_zero] with h ne
  exact Filter.Eventually.of_forall (fun z => by
    simp [cis, h, wall, Label.dot_screen ne])

variable {v : ℋ Profile} {c : ℝ}

lemma Good.drizzle_scene (hg : Good g (some 2) true) (hv : Tight (g.input 2) 0 c v) :
    K.Drizzle σ (g.scene v) := by
  intro p hp
  have hw : K.Wisp σ (fun t => g.wall (p t)) :=
    (hp.back hg.tx).mv (hg.collision.out.screen_bd (K.const_bd dt) (dt_mag hg.collision.out).lo)
  have hv' : K.Drizzle σ ((g.input 2).pos v) :=
    .of_sym (fun y _ => hv.rapid_pos.band.all_sym le_rfl y) le_rfl (by price)
  exact (((Scale.Plot.const_bd hg.front.bd).mul
    (hg.drizzle_ink (by price) hw)).mul (hg.drizzle_cis hp)).mul
      (hv' (hw.mv (hg.projection 2))).star

def span [Cur] (g : Beat) : ℂ := g.front * g.factor * g.cis 0

abbrev stamp [Cur] (g : Beat) (t : Far.Triple) := g.single 0 0 (mask g t)

lemma Good.span (hg : Good g (some 2) true) : K.Mag 0 g.span :=
  mag_mul (mag_mul hg.front hg.factor) (cis_mag 0)

lemma Good.scene_zero (hg : Good g (some 2) true) (v : ℋ Profile) :
    Ev (g.scene v 0 = g.span * star ((g.input 2).pos v 0)) := by
  evt [hg.wall_zero, hg.ink_zero] with h a
  simp [scene, h, a, Beat.span]

lemma Good.mask_lit (hg : Good g (some 2) true)
    (t : ℋ Far.Triple) (y : ℋ (X 3)) :
    Ev (g.lit (mask g t) 0 (g.wall y) = Imprint.pin σ t y • g.lit g.unitPay 0 (g.wall y) ∧
        g.lit (mask g t) 1 (g.wall y) = g.lit g.unitPay 1 (g.wall y)) := by
  evt [hg.collision.ok, hg.tx.ok, (dt_mag hg.collision.out).lo.ne_zero,
       (dt_mag (hg.collision.leaf 0)).lo.ne_zero] with hc hm ho hl
  simp [lit, mask_leaf, stencil, Beat.projection, wall,
    Imprint.factor_screen hc hm ho hl]

/-- The mask produces pinned data. -/
lemma Good.stamp (hg : Good g (some 2) true) (ht : Far.Triple.Reg K t)
    (hv : Tight (g.input 2) 0 c v) {s : ℋ Socket} (hs : Ev (g.output = s)) :
    Tight s σ (c-6*σ) (g.stamp t v) ∧
    Contour.Pinned (-(c+χ/4)) σ t (s.pos (g.stamp t v)) (g.scene v) := by
  have l := hg.mask_load ht
  have k := hg.clean (l.ready hg 0 le_rfl (by price) (hv.mono (by price) le_rfl)) 0
  refine ⟨(k.tight.mono le_rfl (by price)).congr_socket hs, hg.drizzle_scene hv, fun y _ => ?_⟩
  let u : ℋ (Addr → Profile) := g.feed 0 0 (mask g t) 2 v
  have h : K.Fx (-(c+χ/4)) (g.output.pos (g.stamp t v) y) (g.approx true u y) :=
    k.accuracy.mono (by price) y
  refine (((h.rew (Ev.all (g.approx_wall u y))).trans
    ((l.echo hg hv (g.wall y)).fx.mul₀ hg.front.bd)).rew ?_).rew_left ?_
  · evt [hg.mask_lit t y] with h
    rw [h.1, h.2]
    simp only [scene, ink, Complex.real_smul]
    ac_rfl
  · evt [hs]; rw [hs]

end Beat

/-! ## Reset block -/

namespace Reset

/-- One delta localization block. -/
structure Block (r : ℋ Reset) (n : ℕ) : Prop where
  leg : Leg r n true
  brush : Brush r (n+1)

def block [Cur] (r : Reset) (n : ℕ) (v : Profile) :=
  r.brush (n+1) ((r.beat n).stamp (r.triple (n+1)) v)

def blockFactor [Cur] (r : Reset) (n : ℕ) : ℂ :=
  r.brushFactor (n+1) * star (r.beat n).span

variable {r : ℋ Reset} {l u n : ℕ} {c : ℝ} {v : ℋ Profile}

lemma PathGood.block (h : PathGood r l u) (hn : l ≤ n ∧ n+3 < u) (hm : n%4 = 0) :
    Block r n :=
  ⟨h.leg (by omega) (by simp [hm]), h.brush (by omega) (by omega)⟩

namespace Block

variable (h : Block r n)
include h

lemma load : Beat.Load (r.beat n) (some 2) σ (-(3*σ)) (mask (r.beat n) (r.triple (n+1))) :=
  h.leg.good.mask_load h.brush.triple

lemma factor : K.Mag 0 (r.blockFactor n) :=
  mag_mul h.brush.factor (mag_star h.leg.good.span)

lemma rough (hv : K.Rapid top c v) : Tight (r.slot (n+4)) 0 (c-30) (r.block n v) :=
  Fit.of_rapid (h.brush.cap (h.load.rough h.leg.good .zero 0 hv)) (by price) (by price)

lemma spot (hv : Tight (r.slot n) 0 c v) :
    Spot r (n+4) (r.block n v) (c+χ/4) (r.blockFactor n * r.dot n v) := by
  obtain ⟨ht, ha⟩ := h.leg.good.stamp h.brush.triple (hv.congr_socket h.leg.input) h.leg.output
  refine (h.brush.focus (by price) (by price) ht (by price) (by price) ha).change (.eq ?_)
  evt [h.leg.good.scene_zero v, h.leg.input] with he hi
  rw [he, star_mul', star_star, blockFactor, ← hi, ← mul_assoc]

lemma improve (hv : Tight (r.slot n) 0 c v) {d : ℝ}
    (hd : d ≤ c+χ/4) (hz : K.Bd (-d) (r.dot n v)) :
    Tight (r.slot (n+4)) 0 d (r.block n v) :=
  (h.spot hv).tight hd ((h.factor.bd.mul hz).mono (by simp))

lemma tight (hv : Tight (r.slot n) 0 c v) :
    Tight (r.slot (n+4)) 0 c (r.block n v) :=
  h.improve hv (by price) (hv.pos 0)

lemma tip (hv : Tip (r.slot n) v) : Tip (r.slot (n+4)) (r.block n v) := by
  refine ⟨h.tight hv.tight, ?_⟩
  have hz : K.Lo 0 (r.dot n v) := hv.unit
  change K.Lo 0 (r.dot (n+4) (r.block n v))
  dominance only [hz, h.factor, (h.spot hv.tight).at_zero.bd]

end Block
end Reset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
