module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthHenselFit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

/-!
# Full solution underlying the master pump contract

Master.5. We assume the blueprint and use a bank ball of traces,
price-shifted at mounts per the contract. Estimates are independent of
epoch count and obey prefix semantics.

* One-step analysis (`Link`): a rated link takes the unit ball to
  itself, agrees with the central step to the comparison margin,
  and propagates errors losslessly (plot Lipschitz).
* Compare through the bank by induction along central derivations
  (`Emits`). At unit cut inputs, whenever central predictions run
  from their exact fundamental reads, we have agreement to margin.
  This uses no smoothing. Also propagate unit bounds without requiring
  matching central predictions, and a separate high-mode bonus.
* Return on the cut sockets: `echo`. Uses actual execution in the install.
  Thus inherits plots and sync; bounds and comparisons as above.
* Gain: on a ball of small radius around the pilot,
  compare with the central return. Transfer central
  estimates (pilot, linearization, inverse, Taylor; see `Norm`)
  set up in X₀ at ordinary scale;
  respect even the shifted polarization prices. The
  bridge uses `Pair`: two-scale X₀ bounds (strictly below prices)
  comparing an object with a pure companion. Chord regularity handles
  subtraction after Taylor expansion with product gain.
  Result: Hensel hypotheses (`Setup.hensel`), and tracking of the
  goal on the final delivery wire.
* Solve (Hensel) the full equations up to negligible errors; deduce
  sync, plug stability by prefix Hensel uniqueness, high-mode bounds
  by fixed-point bootstrap. Conclusion in `Setup.solution`.

Implementation detail: `Cuts` uses all sockets to avoid dependent types.
Inactive slots of `echo` are zero as in the central return. Epochs also
in the index type, allowing use of the Hensel prefix lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Price

section

open Ep (K LFGood Feed Safe)

variable [Epoch]
section

/-- External laws used to control actual and central evolution. -/
class Physics : Prop extends Ep.Designed, Pricing, ScatterLaw, Ep.GateTwist,
  Ep.SplitGood, Firing

/-- Comparison margin in powers. -/
@[price_unfold] def margin := 0.0001 * Ep.a
/-- Ball radius in powers: positive, well below comparison margin. -/
@[price_unfold] def radius := 0.00001 * Ep.a
@[price_unfold] def roof := 0.051 - Ep.a

/-- Read fundamental TT. -/
def strip [Cur] (s : Socket) : HTrace →ₗ[ℝ] Signal :=
  (s.read.restrictScalars ℝ).comp (LinearMap.proj 1)

/-- Lift fundamental TT. -/
def pack [Cur] (s : Socket) : Signal →ₗ[ℝ] HTrace :=
  fundamentalLin.comp (s.mount.restrictScalars ℝ)

theorem strip_pack [Cur] (s : Socket) (u : Signal) : strip s (pack s u) = u := by
  change s.read (fundamental (s.mount u) 1) = u
  rw [fundamental_one, Socket.read_mount]

/-- Extra smallness in the higher harmonics, up to price/3. -/
def Bonus (s : ℋ Socket) (P : ℝ) (v : ℋ HTrace) : Prop :=
  ∀ (p : ℝ), p ≤ P → Ev (p ≤ s.price / 3) →
    ∀ n : ℋ ℤ, Ev (n ≠ 1 ∧ n ≠ -1) → K.Pays p (v n)

/-- Comparison at the receiving section. -/
structure Close (s : ℋ Socket) (δ d : ℝ) (v : ℋ HTrace) (y : ℋ Signal) : Prop where
  fit : FitTrace s δ d 0 v
  error : FitTrace s δ d margin (v - pack s y)

variable {s : ℋ Socket} {v w : ℋ HTrace} {δ d c P : ℝ} {y : ℋ Signal}

omit [Epoch] in
theorem Bonus.mono (h : Bonus s P v) {p} (hp : p ≤ P) : Bonus s p v :=
  fun _ a => h _ (a.trans hp)

omit [Epoch] in
theorem Bonus.pass (h : Bonus s P v) (he : K.TrSimilar v w) : Bonus s P w :=
  fun p a b n hn => (h p a b n hn).of_similar (he n)

omit [Epoch] in
theorem Bonus.congr (h : Bonus s P v) {t : ℋ Socket} (he : Ev (s = t ∧ v = w)) :
    Bonus t P w := by
  intro p h₁ h₂ n hn
  refine (h p h₁ ?_ n hn).congr ?_
  · evt [he, h₂]
    exact he.1 ▸ h₂
  · evt [he]; exact congrFun he.2 _

theorem Close.congr (h : Close s δ d v y) {t : ℋ Socket} {z : ℋ Signal}
    (he : Ev (s = t ∧ v = w ∧ y = z)) :
    Close t δ d w z := by
  have ht := he.mono fun a => a.1
  exact ⟨(h.fit.congr_socket ht).congr (he.mono fun a => a.2.1),
    (h.error.congr_socket ht).congr (by evt [he]; rw [he.1, he.2.1, he.2.2])⟩

theorem Close.target [Ladder] (h : Close s δ d v y) : FitTrace s δ d 0 (pack s y) :=
  (h.fit.sub (h.error.mono le_rfl (by price))).congr (by evt []; rw [sub_sub_cancel])

theorem Close.transfer [Ladder] (h : Close s δ d v y) (he : FitTrace s δ d margin (w - v)) :
    Close s δ d w y :=
  { fit := ((he.mono le_rfl (by price)).add h.fit).congr (by evt []; rw [sub_add_cancel])
    error := (he.add h.error).congr (by evt []; rw [sub_add_sub_cancel]) }

private theorem diff_fit [Physics] (h : FitTrace s δ d 0 v) {a}
    (hw : TraceOK 0.051 a w) (he : K.TrSimilar v w) :
    FitTrace s δ d c (w - v) := by
  have hsafe := h.safe.of_similar hw.safe he
  exact ⟨SplitTrace.of_vanish he.symm,
    (hsafe.sub h.safe).renew (fun n => (he.symm n).pays _),
    hw.real.sub h.real⟩

theorem Close.pass [Ladder] [Physics] (h : Close s δ d v y) {a}
    (hw : TraceOK 0.051 a w) (he : K.TrSimilar v w) :
    Close s δ d w y :=
  h.transfer (diff_fit h.fit hw he)

namespace Allowed

theorem fine (h : Allowed δ d) : FineCap (d + Ep.a) :=
  ⟨by price only [h.1], h.2.1⟩

theorem width (h : Allowed δ d) : d ≤ roof := by price only [h.2.1]

theorem shift (h : Allowed δ d) : 0 ≤ δ := by price only [h.2.2]

theorem sharp [Ladder] (h : Allowed δ d) : SharpAt δ (d + Ep.a) d where
  nonneg := h.shift
  le := by price only [h.2.2]
  lf := h.2.1
  width := h.width
  low := by
    rcases h.2.2 with e | e
    · exact .inl e
    · exact .inr ⟨by price, by price⟩

theorem zero {d : ℝ} (h : FineCap (d + Ep.a)) : Allowed 0 d :=
  ⟨by price only [h.1], h.2, .inl rfl⟩

theorem top [Ladder] : Allowed 0 roof :=
  zero ⟨by price, by price⟩

end Allowed

/-- LF and caps of the day. -/
structure Day (δ d : ℝ) (f : ℋ LF) : Prop where
  range : Allowed δ d
  lf : LFGood (d + Ep.a) 1.005 f

variable {f : ℋ LF}

theorem Day.good (h : Day δ d f) : Zone.bank.Good f :=
  h.lf.mono le_rfl h.range.2.1 le_rfl

theorem roof_add : roof + Ep.a = 0.051 := sub_add_cancel ..

theorem Day.top [Ladder] (hf : Zone.bank.Good f) : Day 0 roof f :=
  ⟨.top, by rw [roof_add]; exact hf⟩

theorem Day.const (h : Day δ d f) (m : PlotKind) : Ep.lfView.Plot m (fun _ => f) :=
  fun x hx => .const_bd (h.lf.bd.of_val x hx)

/-! ## One-step comparison -/

/-- A rated link in the installed bank. -/
structure Link (g : ℋ Gate) (b : ℋ Addr) : Prop extends Rated g b where
  board : OnBoard g
  dst : Ev (b ∈ g.links)
  zone : Ev (g.zone = .bank)

/-- Gate inputs drawn from the unit box. -/
structure Prepared (g : ℋ Gate) (δ d : ℝ) (f : ℋ LF) (u : ℋ Feed) : Prop extends Day δ d f where
  fit {i : ℋ Addr} : Ev (i ∈ g.ins) → FitTrace (g.consumes i) δ d 0 (u i)

theorem rapid_strip [Physics] (hv : FitTrace s δ d c v) (hδ : 0 ≤ δ) :
    K.Rapid d c (strip s v) :=
  (hv.one.rapid.read s).renew (hv.plus.read hδ)

namespace Link

variable {g : ℋ Gate} {b : ℋ Addr} {u : ℋ Feed}
variable (l : Link g b) (h : Prepared g δ d f u)

include l h in
private theorem data [Ladder] : StepData (d + Ep.a) (-rowSlack) g f u where
  gate := l.board
  cap := h.range.2.1
  size := by price
  lf := h.lf.mono le_rfl le_rfl (by price)
  input hi := (h.fit hi).safe.mono (by price) (by price)

variable [Physics]

include l in
private theorem rule (j : ℋ ℤ) : StepRule g j b :=
  Pricing.step l.board j l.dst

include l in
private theorem lower : Ev (Ep.b ≤ (g.sends b).price) := by
  have hd := l.board.valid.discipline
  have hb := l.dst
  evt [hd, hb]
  exact (hd.output _ hb).lower

variable {k : ℋ Addr}

omit [Epoch] [Physics] in
private theorem row_mem (hk : Ev (k ∈ keys g b)) :
    Ev (k ∈ g.recipe.keys) :=
  hk.mono fun e => (Finset.mem_filter.mp e).1

omit [Epoch] [Physics] in
private theorem row_eq (hk : Ev (k ∈ keys g b)) :
    Ev ((g.recipe.row k).out = b) :=
  hk.mono fun e => (Finset.mem_filter.mp e).2

include l

private theorem row_ins (hk : Ev (k ∈ keys g b)) {i : ℋ Addr}
    (hi : Ev (i ∈ (g.recipe.row k).inputs)) : Ev (i ∈ g.ins) := by
  evt [l.board.valid.clear.wf, row_mem hk, hi] with hw he hi
  exact (hw.row _ he).inputs_subset hi

private theorem law (hk : Ev (k ∈ keys g b)) : BareLaw g k := by
  apply ScatterLaw.link l.board (row_mem hk)
  have he := row_eq hk
  have hb := l.dst
  evt [he, hb]
  rwa [he]

private theorem count : K.Bd 0 ((keys g b).card : ℋ ℝ) := by
  apply l.board.valid.keys.mono_left
  evt []
  simpa [keys] using Finset.card_filter_le _ _

include h
variable [Ladder]

private theorem safe (j : ℋ ℤ) : Safe d (8 * -rowSlack) (g.step f j u b) := by
  have data' : StepData 0.051 (-rowSlack) g f u :=
    { l.data h with
      cap := le_rfl
      lf := h.lf.mono le_rfl h.range.2.1 (by price)
      input := fun hi => (h.fit hi).safe.mono h.range.width (by price) }
  have hcoarse := (l.rule j).safe data' ⟨by price, le_rfl⟩ le_rfl
  have hr : Ep.TwistRange g (d + Ep.a) :=
    ⟨h.range.fine.1, .inr (l.zone.mono fun hz => Or.inl hz)⟩
  have ht := (l.board.valid.glide_bank l.zone).mono (y := d + Ep.a - Ep.a)
    (by price only [h.range.1])
  simpa only [add_sub_cancel_right] using
    (Ep.GateTwist.cap (l.data h) hr ht j).cap_priced l.dst hcoarse

private theorem real (j : ℋ ℤ) : K.TrReal (g.step f j u b) :=
  (l.rule j).real (l.data h) fun _ hi => (h.fit hi).real

private theorem bare (j : ℋ ℤ) (hp : Ev (c ≤ (g.sends b).price / 3)) {n : ℋ ℤ}
    (hn : Ep.Tone n) :
    K.Pays c (g.step f j u b n - g.bareSum f j u b n) := by
  refine ((l.rule j).bare (l.data h) (p := c + stepLoss) ?_ ?_ hn).mono (by price)
  · have hr := l.price
    evt [hr, hp]
    intro a ha
    price only [hr a ha, hp]
  · have hl := l.lower
    evt [hl, hp]
    price

omit l [Physics] [Ladder] in
private theorem hf_coarse : LFGood 0.051 1.001 f :=
  h.lf.mono le_rfl h.range.2.1 (by price)

/-- Doubling of high-mode bonus, until the cap price/3.

Through that price, suffice to analyze bare evolution
(`StepRule.bare`). For bonus p on high mode n,
each leg likewise reads a high mode; give it bonus
`max 0 (p/3 + 0.001)`. Enough because ≥3 legs;
input price cap suffices by rating. -/
theorem bonus (hp : 0.05 ≤ P)
    (hb : ∀ i : ℋ Addr, Ev (i ∈ g.ins) → Bonus (g.consumes i) P (u i))
    (j : ℋ ℤ) :
    Bonus (g.sends b) (2*P) (g.step f j u b) := by
  intro p hp₁ hp₂ n hm
  by_cases hn : Ep.Tone n
  swap
  · exact ((l.safe h j).tight n hn).pays p
  refine ((l.bare h j hp₂ hn).add ?_).congr (by evt []; rw [sub_add_cancel])
  unfold Gate.bareSum
  apply Scale.Pays.hsum_zero l.count
  intro k hk
  let a := max 0 (p / 3 + 0.001)
  refine (((l.law hk).rough (hf_coarse h) j hn
    (RowCost.three (p := a) (le_max_left ..) ?_)).pays.smul_zero (l.gain k hk)).mono
      (by unfold a; price)
  intro i hi
  have hi' := l.row_ins hk hi
  let n' : ℋ ℤ := (g.recipe.row k).tone n i
  refine (((h.fit hi').safe.rapid n').renew (hb i hi' a (by unfold a; price) ?_ n' ?_)).mono
    h.range.width le_rfl
  · have hw := l.price
    have hl := l.lower
    evt [hw, hl, hi', hp₂]
    unfold a; price only [hw i hi', hp₂, hl]
  · have hw := l.board.valid.clear.wf
    have hk' := row_mem hk
    unfold n'
    evt [hw, hk', hi, hm]
    have := (hw.row _ hk').tone_cases hi n
    omega

private theorem high (j : ℋ ℤ) (n : ℋ ℤ) (hm : Ev (n ≠ 1 ∧ n ≠ -1)) :
    K.Pays (margin + δ + 0.05) (g.step f j u b n) := by
  have hs := h.range.sharp
  refine l.bonus h (P := 0 + δ + 0.05) (by price only [hs.nonneg]) ?_ j _
    (by price only [hs.nonneg]) ?_ n hm
  · exact fun i hi _ hp _ n hn => ((h.fit hi).high n hn).mono hp
  · have hl := l.lower
    have hs' := hs.le
    evt [hl]
    price

omit l h [Physics] [Ladder] in
/-- What the central step predicts from the fundamental reads. -/
def guess [Cur] (g : Gate) (b : Addr) (u : Feed) : Signal :=
  applyStep g b fun a => strip (g.consumes a) (u a)

private theorem pair_row (j : ℋ ℤ) (hk : Ev (k ∈ keys g b)) :
    let x : ℋ Profile := g.rawBare f j k 1 ((g.recipe.row k).read 1 u)
    let s' : ℋ Socket := g.sends b
    Split s' δ 0 x ∧ Split s' δ margin
      (x - s'.mount (g.central k (g.reads (fun a => u a 1)))) := by
  have hs := (l.law hk).sharp h.range.sharp (h.lf.mono le_rfl le_rfl (by price))
    j (u := fun a => u a 1) (RowCost.zero fun i hi => (h.fit (l.row_ins hk hi)).one)
  have he := (l.law hk).raw_to_bare_real (hf_coarse h) j (u := @u)
    fun i hi =>
      let hy := h.fit (l.row_ins hk hi)
      ⟨_, hy.safe.mono h.range.width le_rfl, hy.real⟩
  intro x s'
  have e : Ev (g.receiver k = s') := (row_eq hk).mono fun e => congrArg g.sends e
  refine ⟨(hs.split.congr_socket e).of_similar he.symm, ?_⟩
  refine (((hs.central.congr_socket e).mono_cost (zero_add _).symm.le).congr ?_).of_similar
    (he.symm.sub .refl)
  evt [e]
  rw [e]

private theorem fundamental_pair (j : ℋ ℤ) :
    Split (g.sends b) δ 0 (g.step f j u b 1) ∧
    Split (g.sends b) δ margin (g.step f j u b 1 - (g.sends b).mount (guess g b u)) := by
  have hdiff : Split (g.sends b) δ margin (g.step f j u b 1 - g.bareSum f j u b 1) := by
    have hs := h.range.sharp.le
    refine Split.of_pays (l.bare h j (c := 2) ?_ .one) (by price) (by price)
    have hl := l.lower
    evt [hl]
    price
  constructor
  · refine ((hdiff.mono_cost (by price)).add ?_).congr (by evt []; rw [sub_add_cancel])
    exact Split.hsum_zero l.count fun k hk => (l.pair_row h j hk).1.smul_zero (l.gain k hk)
  refine (hdiff.add ?_).congr (by evt []; rw [sub_add_sub_cancel])
  simp only [guess, applyStep, map_sum, Gate.bareSum]
  simp only [Gate.rowsFor, keys, ← Finset.sum_sub_distrib, LinearMap.map_smul_of_tower,
    ← smul_sub]
  exact Split.hsum_zero l.count fun k hk => (l.pair_row h j hk).2.smul_zero (l.gain k hk)

omit l h [Ladder] in
private theorem fit_of {a} (hv : Safe d a v) (hr : K.TrReal v) (hδ : 0 ≤ δ)
    (h₁ : Split s δ c (v 1))
    (h₂ : ∀ n : ℋ ℤ, Ev (n ≠ 1 ∧ n ≠ -1) → K.Pays (c + δ + 0.05) (v n)) :
    FitTrace s δ d c v :=
  .of_split ⟨h₁, h₁.of_similar (hr 1), h₂⟩ hδ hv hr

theorem fit (j : ℋ ℤ) : FitTrace (g.sends b) δ d 0 (g.step f j u b) :=
  fit_of (l.safe h j) (l.real h j) h.range.shift (l.fundamental_pair h j).1
    fun n hn => (l.high h j n hn).mono (by price)

omit [Ladder] in
private theorem rapid : K.Rapid d 0 (guess g b u) :=
  l.step h.range.1 _ fun _ hi => rapid_strip (h.fit hi) h.range.shift

/-- One-step comparison. -/
theorem compare (j : ℋ ℤ) : Close (g.sends b) δ d (g.step f j u b) (guess g b u) := by
  have hf := l.fit h j
  refine ⟨hf, ?_⟩
  change FitTrace _ _ _ _ (_ - fundamental ((g.sends b).mount (guess g b u)))
  refine fit_of (hf.safe.sub (safe_fundamental
    (((l.rapid h).mount _).mono le_rfl (by price)))) (hf.real.sub (K.trReal_fundamental _))
    h.range.shift ?_ ?_
  · simpa only [Pi.sub_apply, fundamental_one] using (l.fundamental_pair h j).2
  · intro n hn
    refine (l.high h j n hn).congr ?_
    evt [hn]
    rw [Pi.sub_apply, fundamental_of_ne _ hn.1 hn.2, sub_zero]

/-! ### Lipschitz consequence by plot -/

/-- Propagate differences of any size in the unit box without loss:
apply plot Lipschitz to an input line through both points. -/
theorem lip (j : ℋ ℤ) (hc : 0 ≤ c) {z : ℋ Feed}
    (hz : ∀ i : ℋ Addr, Ev (i ∈ g.ins) → FitTrace (g.consumes i) δ d c (z i - u i)) :
    FitTrace (g.sends b) δ d c (g.step f j z b - g.step f j u b) := by
  let a : ℋ Feed := K.val ^ c • (z - u)
  let W : ℋ (ℝ → Feed) := fun t => u + t • a
  let F : ℋ (ℝ → HTrace) := fun t => g.step f j (W t) b
  have ha (i : ℋ Addr) (hi : Ev (i ∈ g.ins)) : FitTrace (g.consumes i) δ d 0 (a i) := by
    have h₁ := (hz i hi).smul (K.pow_mag c).bd
    rw [sub_self] at h₁
    exact h₁
  have hw (t : ℋ ℝ) (ht : K.PlotDom .arc t) : Prepared g δ d f (W t) :=
    ⟨h.toDay, fun hi => (h.fit hi).add ((ha _ hi).smul_zero ht)⟩
  have hp : (FitTrace.ball (g.sends b) δ d).Plot .arc F := by
    apply FitTrace.plot (fun t ht => l.fit (hw t ht) j)
    exact (l.rule j).plot (fun t ht => l.data (hw t ht))
      (h.toDay.const _)
      fun i hi => .add (.const (h.fit hi).pays) (.smul (.const (ha i hi).pays) (K.plot_id _))
  have hτ := (K.pow_mag (-c)).bd
  have he := hp.lip (fun t ht => FitTrace.bd_zero.mpr (l.fit (hw t ht) j))
    (hτ.mono (by price)) (Scale.Bd.zero) (hτ.sub .zero)
  rw [zero_add] at he
  refine (FitTrace.of_bd he).congr ?_
  unfold F W a
  evt []
  rw [smul_smul, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_smul,
    add_sub_cancel, zero_smul, add_zero]

end Link

/-! ## Induction through the bank -/

variable {l : ℋ Layout} {x : ℋ Sheet} {i : ℋ ℤ} {r : ℋ Run}

/-- A closed, installed bank. -/
structure Assembly (l : ℋ Layout) : Prop where
  installed : Installed l
  scope {g : ℋ Gate} : Ev (g ∈ l) → Ev (g.zone.Sub .bank)
  cut {s : ℋ Socket} : Boundary l s → Ev (Active l s)

theorem Assembly.of_build [Physics] (hi : Installed l)
    {r : ℋ Addr} {ys : ℋ (Multiset Socket)} {d : ℋ ℕ} (h : Build .bank r 0 ys d l) :
    Assembly l :=
  ⟨hi, fun hg => (h.scope.and hg).mono fun ⟨hb, hg⟩ => hb _ hg, fun hs => hs.bank hi h⟩

theorem Assembly.bank (h : Assembly l) {g : ℋ Gate} (hg : Ev (g ∈ l)) : Ev (g.zone = .bank) :=
  have claim : ∀ z : Zone, z.Sub .bank → z = .bank := by
    intro z; cases z <;> simp [Zone.Sub]
  (h.scope hg).mono fun hz => claim _ hz

theorem Emits.gives (h : Emits l x @s @i @y) : Ev (s ∈ l.gives) := by
  induction h with
  | gate g b j u mem link =>
    evt [mem, link]
    exact Layout.sends_mem mem link
  | congr _ eq ih =>
    evt [eq, ih]
    rwa [← eq.1]

/-- In the unit box, with bonus. -/
structure Stage (s : ℋ Socket) (δ d P : ℝ) (v : ℋ HTrace) : Prop where
  fit : FitTrace s δ d 0 v
  bonus : Bonus s P v

theorem Stage.start (hδ : 0 ≤ δ) (hv : FitTrace s δ d 0 v) : Stage s δ d 0.05 v :=
  ⟨hv, fun _ _ _ n hn => (hv.high n hn).mono (by price)⟩

theorem Stage.half (h : Stage s δ d (2*P) v) (hp : 0.05 ≤ P) : Stage s δ d P v :=
  ⟨h.fit, h.bonus.mono (by price)⟩

theorem Stage.congr (h : Stage s δ d P v) {t : ℋ Socket} (he : Ev (s = t ∧ v = w)) :
    Stage t δ d P w :=
  ⟨(h.fit.congr_socket (he.mono fun e => e.1)).congr (he.mono fun e => e.2), h.bonus.congr he⟩

variable [Physics]

theorem Stage.pass (h : Stage s δ d P v) {a}
    (hw : TraceOK 0.051 a w) (he : K.TrSimilar v w) :
    Stage s δ d P w :=
  ⟨((diff_fit h.fit hw he).add h.fit).congr (.all (sub_add_cancel ..)), h.bonus.pass he⟩

namespace Emits

variable {g : ℋ Gate} {a : ℋ Addr}

private theorem wired (hr : Exec 0.051 r) (hg : OnBoard g) (hz : Ev (g.zone = .bank))
    (ha : Ev (a ∈ g.ins)) (hc : Ev ((g.consumes a).cut = false)) (i : ℋ ℤ) :
    K.TrSimilar (r.give (g.consumes a) i) (r.input g i a) := by
  refine (hr.join (hg.consumes ha) ?_ i).symm
  have e := hg.recv ha
  evt [e, hz, hc]
  simp [Socket.Open, e, hz, hc]

omit [Physics] in
private theorem active (hl : Assembly l) (hg : Ev (g ∈ l)) (ha : Ev (a ∈ g.ins))
    (hc : Ev (g.consumes a).cut) : Ev (Active l (g.consumes a)) :=
  hl.cut ⟨(hg.and ha).mono fun e => Layout.consumes_mem e.1 e.2,
    hc.mono fun h => .inr (.inl h)⟩

variable [Ladder]

/-- Propagate stages from cuts and improve bonus.
Only the derivation tree (with rated links) matters. -/
theorem stage (he : Emits l x @s @i @y)
    (hl : Assembly l) (hr : Exec 0.051 r) (hf : Day δ d r.lf)
    (hp : 0.05 ≤ P)
    (hv : ∀ a : ℋ Socket, Ev (Active l a) → ∀ n : ℋ ℤ, Stage a δ d P (r.take a n))
    (n : ℋ ℤ) :
    Stage s δ d (2*P) (r.give s n) := by
  induction he generalizing n with
  | congr _ eq ih =>
    refine (ih n).congr ?_
    evt [eq]
    rw [eq.1]; exact ⟨rfl, rfl⟩
  | gate g b i u mem link rated cut join ih =>
    have k : Link g b := ⟨rated, hl.installed.member mem, link, hl.bank mem⟩
    let j : ℋ ℤ := n - g.shift b
    have hi (a : ℋ Addr) (ha : Ev (a ∈ g.ins)) :
        Stage (g.consumes a) δ d P (r.input g j a) := by
      by_cases h : Ev (g.consumes a).cut
      · exact hv _ (active hl mem ha h) j
      have h' : Ev ((g.consumes a).cut = false) := by simpa using Ev.not_iff.mpr h
      exact ((ih a (ha.and h') j).half hp).pass (hr.take (k.board.consumes ha) j)
        (wired hr k.board k.zone ha h' j)
    have hp' : Prepared g δ d r.lf (r.input g j) := ⟨hf, fun ha => (hi _ ha).fit⟩
    refine Stage.pass ⟨k.fit hp' j, k.bonus hp' hp (fun a ha => (hi a ha).bonus) j⟩
      (hr.give (k.board.sends link) n) ?_
    simpa only [Run.output, j, sub_add_cancel] using (hr.eqn k.board j link).symm

/-- Compare with the central prediction. At the original cut
inputs, we needn't charge an error for the part outside
fundamental TT: one-step comparison already handles this! -/
theorem close (he : Emits l x @s @i @y)
    (hl : Assembly l) (hr : Exec 0.051 r) (hf : Day δ d r.lf)
    (n : ℋ ℤ)
    (hv : ∀ a : ℋ Socket, Ev (Active l a) →
      FitTrace a δ d 0 (r.take a n) ∧ Ev (strip a (r.take a n) = x a)) :
    Close s δ d (r.give s (n + i)) y := by
  induction he with
  | congr _ eq ih =>
    refine ih.congr ?_
    evt [eq]
    rw [eq.1, eq.2.1, eq.2.2]; exact ⟨rfl, rfl, rfl⟩
  | gate g b i u mem link rated cut join ih =>
    have k : Link g b := ⟨rated, hl.installed.member mem, link, hl.bank mem⟩
    let j : ℋ ℤ := n + i
    -- Shadow input: cuts unchanged; joined wires set to prediction.
    let z : ℋ Feed := fun a =>
      if a ∈ g.ins ∧ (g.consumes a).cut then r.take (g.consumes a) n
      else pack (g.consumes a) (u a)
    -- Actual input agrees to margin.
    have hi (a : ℋ Addr) (ha : Ev (a ∈ g.ins)) :
        FitTrace (g.consumes a) δ d 0 (z a) ∧
        FitTrace (g.consumes a) δ d margin (r.input g j a - z a) := by
      by_cases h : Ev (g.consumes a).cut
      · have hh := ha.and h
        have he := cut a hh
        exact ⟨(hv _ (active hl mem ha h)).1.congr (hh.mono fun e => (ite_eq_left e).symm),
          .congr .zero (by
            unfold Run.input j z
            evt [hh, he]; rw [ite_eq_left hh, he.1, add_zero, sub_self])⟩
      have h' : Ev ((g.consumes a).cut = false) := by simpa using Ev.not_iff.mpr h
      have e : Ev (pack (g.consumes a) (u a) = z a) := by
        unfold z; evt [h']; simp [h']
      have hc : Close (g.consumes a) δ d (r.input g j a) (u a) :=
        (ih a (ha.and h')).pass (hr.take (k.board.consumes ha) j)
          (wired hr k.board k.zone ha h' j)
      exact ⟨hc.target.congr e, hc.error.congr (e.mono fun e => congrArg (_ - ·) e)⟩
    -- Reads are correct even at cuts.
    have e : Ev ((fun a => strip (g.consumes a) (z a)) = u) := by
      have ew : Ev (∀ a, strip (g.consumes a) (z a) = u a) := by
        refine Ev.forall_iff.mpr fun a => ?_
        by_cases h : Ev (a ∈ g.ins ∧ (g.consumes a).cut)
        · have he := cut a h
          have hh := (hv _ (active hl mem (h.mono fun e => e.1) (h.mono fun e => e.2))).2
          unfold z
          evt [h, he, hh]; rw [ite_eq_left h, hh, he.2]
        · exact (Ev.not_iff.mpr h).mono fun e => by unfold z; rw [ite_eq_right e, strip_pack]
      exact ew.mono fun h => funext h
    -- Compare step on shadow input with prediction. Transfer by Lipschitz.
    have hp : Prepared g δ d r.lf z := ⟨hf, fun ha => (hi _ ha).1⟩
    have hs : Close _ _ _ (g.step r.lf j (r.input g j) b) _ :=
      (k.compare hp j).transfer (k.lip hp j (by price) fun a ha => (hi a ha).2)
    refine (hs.pass (hr.give (k.board.sends link) _) (hr.eqn k.board j link).symm).congr ?_
    evt [e]
    exact ⟨rfl, by rw [← add_assoc], congrArg (applyStep _ _) e⟩

end Emits
end

/-! ## Cut-space return -/

abbrev Index := Socket × ℤ
abbrev Cuts := Index → HTrace

abbrev ball (δ d : ℝ) : PowerBall K Cuts := FitTrace.piBall Prod.fst δ d

/-- Run with cuts provided by the trial input. -/
def perform [Cur] (f : LF) (x : Cuts) : Run :=
  Ep.fire f (fun s i => x (s, i))

open scoped Classical in
/-- Return from that run, masked to active slots of this layout. -/
def echo [Cur] (l : Layout) (f : LF) (x : Cuts) : Cuts :=
  fun j => if Active l j.1 then (perform f x).give j.1 j.2 else 0

/-- Cut reads at one epoch. -/
def slice [Cur] (x : Cuts) (i : ℤ) : Sheet :=
  fun s => strip s (x (s, i))

variable {δ d : ℝ} {f f' : ℋ LF} {l : ℋ Layout} {x x' : ℋ Cuts} {s : ℋ Socket}

def UnitBox (δ d : ℝ) (x : ℋ Cuts) := (ball δ d).Bd 0 x

theorem unit_iff :
    UnitBox δ d x ↔ ∀ j : ℋ Index, FitTrace j.1 δ d 0 (x j) := by
  change (∀ j : ℋ Index, FitTrace j.1 δ d (-0) (x j)) ↔ _
  rw [neg_zero]

theorem UnitBox.fit (hx : UnitBox δ d x) : ∀ j : ℋ Index, FitTrace j.1 δ d 0 (x j) :=
  unit_iff.mp hx

theorem take_eq (hs : Ev (Active l s)) : Ev ((perform f x).take s = fun i => x (s, i)) :=
  hs.mono fun hs => Ep.take_fire _ _ _ (.inl hs.2.1)

theorem echo_on {j : ℋ Index} (h : Ev (Active l j.1)) :
    Ev (echo l f x j = (perform f x).give j.1 j.2) :=
  h.mono fun h => ite_eq_left h

theorem echo_off {j : ℋ Index} (h : ¬Ev (Active l j.1)) :
    Ev (echo l f x j = 0) :=
  (Ev.not_iff.mpr h).mono fun h => ite_eq_right h

variable [Ladder]

theorem Day.input (hf : Day δ d f) (hx : UnitBox δ d x) :
    InputOK 0.051 f (fun s i => x (s, i)) where
  cap := ⟨by price, le_rfl⟩
  good := hf.lf.mono le_rfl hf.range.2.1 (by price)
  ok {s} _ i := ⟨(hx.fit (s, i)).safe.mono hf.range.width (by price), (hx.fit (s, i)).real⟩

variable [Physics]

theorem Day.exec (hf : Day δ d f) (hx : UnitBox δ d x) :
    Exec 0.051 (perform f x) :=
  Firing.exec (hf.input hx)

theorem perform_plots {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Day δ d (f t))
    (hp : Ep.lfView.Plot m f) {x : ℋ (ℝ → Cuts)}
    (hx : (ball δ d).Plot m x) (hu : ∀ t : ℋ ℝ, K.PlotDom m t → UnitBox δ d (x t)) :
    RunPlots m (fun t => perform (f t) (x t)) :=
  Firing.fire_plots (fun t ht => (hf t ht).input (hu t ht)) hp fun s _ i =>
    FitTrace.pi_plots hx (s, i)

theorem Assembly.perform_sync (hl : Assembly l)
    (hf : Day δ d f) (hf' : Day δ d f')
    (τ : Ep.RefTime) (hh : Zone.bank.Agrees τ f f')
    (hx : UnitBox δ d x) (hx' : UnitBox δ d x')
    (he : ∀ a : ℋ Socket, Ev (Active l a) →
      τ.TSync (fun i => x (a, i)) (fun i => x' (a, i)))
    (hs : Ev (s ∈ l.gives)) :
    τ.TSync ((perform f x).give s) ((perform f' x').give s) :=
  (Firing.sync hl.installed (hf.exec hx) (hf'.exec hx')
    (fun g hg => hh g (hl.installed.member hg) (hl.scope hg))
    (fun a ha => (he a (hl.cut ha)).congr ((take_eq (hl.cut ha)).mono fun e => e.symm)
      ((take_eq (hl.cut ha)).mono fun e => e.symm))).2 s hs

theorem Assembly.perform_through (hl : Assembly l)
    {r : ℋ Run} (hr : Exec 0.051 r)
    (hf : Day δ d r.lf) (hx : UnitBox δ d x)
    {n : ℋ ℤ} (he : ∀ a : ℋ Socket, Ev (Active l a) →
      K.TThrough n (fun i => x (a, i)) (r.take a))
    (hs : Ev (s ∈ l.gives)) :
    K.TThrough n ((perform r.lf x).give s) (r.give s) :=
  (Firing.through hl.installed (hf.exec hx) hr (.all rfl) (fun a ha i hi =>
    (he a (hl.cut ha) i hi).congr
      ((take_eq (hl.cut ha)).mono fun e => congrFun e.symm _) (.all rfl))).2 s hs

def early (n : ℤ) (j : Index) := j.2 ≤ n

theorem Assembly.respects (hl : Assembly l) (hf : Day δ d f) (n : ℋ ℤ) :
    FitTrace.respects Prod.fst δ d (early n) (echo l f) := by
  intro x x' hx hx' he j hj
  by_cases ha : Ev (Active l j.1)
  · exact (hl.perform_through (hf.exec hx') hf hx
      (fun a h i hi => (he (a, i) hi).congr (.all rfl)
        ((take_eq h).mono fun e => congrFun e.symm _))
      (ha.mono fun e => e.1) j.2 hj).congr
      ((echo_on ha).mono fun e => e.symm) ((echo_on ha).mono fun e => e.symm)
  · exact .of_eq (((echo_off ha).and (echo_off ha)).mono fun e => e.1.trans e.2.symm)

theorem Emits.result_stage {i : ℋ ℤ} {y : ℋ Signal} {P : ℝ}
    (he : Emits l 0 s i y) (hl : Assembly l) (hf : Day δ d f) (hx : UnitBox δ d x)
    (hp : 0.05 ≤ P)
    (hv : ∀ a : ℋ Socket, Ev (Active l a) → ∀ n : ℋ ℤ, Bonus a P (x (a, n)))
    (n : ℋ ℤ) :
    Stage s δ d (2*P) ((perform f x).give s n) :=
  he.stage hl (hf.exec hx) hf hp (fun a ha j =>
    Stage.congr ⟨hx.fit (a, j), hv a ha j⟩
      ((take_eq ha).mono fun e => ⟨rfl, congrFun e.symm _⟩)) n

theorem Emits.result {i : ℋ ℤ} {y : ℋ Signal}
    (he : Emits l 0 s i y) (hl : Assembly l) (hf : Day δ d f) (hx : UnitBox δ d x) :
    FitTape s δ d 0 ((perform f x).give s) :=
  fun n => (he.result_stage hl hf hx le_rfl
    (fun a _ j => (Stage.start hf.range.shift (hx.fit (a, j))).bonus) n).fit

theorem Emits.predict {i n : ℋ ℤ} {y : ℋ Signal}
    (he : Emits l (slice x (n-i)) s i y)
    (hl : Assembly l) (hf : Day δ d f) (hx : UnitBox δ d x) :
    Close s δ d ((perform f x).give s n) y := by
  simpa only [sub_add_cancel] using he.close hl (hf.exec hx) hf (n-i) fun a ha =>
    ⟨(hx.fit (a, _)).congr ((take_eq ha).mono fun e => congrFun e.symm _),
      (take_eq ha).mono fun e => congrArg (strip a) (congrFun e _)⟩

/-- Correct central design and installed. -/
structure Setup (r : ℋ Addr) (s : ℋ Socket) (t : ℋ (X 3 → ℂ)) (M : ℋ Machine) : Prop
    extends Reliable r s t M where
  valid : Valid s t
  installed : Installed M.board

variable {r : ℋ Addr} {t : ℋ (X 3 → ℂ)} {M : ℋ Machine}

namespace Setup

variable (h : Setup r s t M)
include h

omit [Ladder] in
theorem bank : Assembly M.board := .of_build h.installed h.build

omit [Ladder] [Physics] in
theorem gives : Ev (s ∈ M.board.gives) :=
  (h.sends _ .zero).gives

theorem unit (hf : Day δ d f) (hx : UnitBox δ d x) :
    UnitBox δ d (echo M.board f x) := by
  rw [unit_iff]
  intro j
  by_cases ha : Ev (Active M.board j.1)
  · exact ((h.returns _ .zero _ ha).result h.bank hf hx j.2).congr
      ((echo_on ha).mono fun e => e.symm)
  · exact .congr .zero ((echo_off ha).mono fun e => e.symm)

/-- Return agrees with the central prediction. -/
theorem loop_close (hf : Day δ d f) (hx : UnitBox δ d x)
    (hv : ∀ i : ℋ ℤ, (Xall 0).O (slice x i) 1) (j : ℋ Index) :
    Close j.1 δ d (echo M.board f x j) (M.loop.f (slice x (j.2 - M.lag)) j.1) := by
  by_cases ha : Ev (Active M.board j.1)
  · exact ((h.returns _ (hv _) _ ha).predict h.bank hf hx).congr
      ((echo_on ha).mono fun e => ⟨rfl, e.symm, rfl⟩)
  · refine ⟨(h.unit hf hx).fit j, .congr .zero ?_⟩
    apply ((echo_off ha).and (h.off.and (Ev.not_iff.mpr ha))).mono
    rintro _ ⟨he, hoff, hn⟩
    rw [he, hoff _ hn, map_zero, sub_self]

/-- Final delivery agrees with the central prediction. -/
theorem send_close (hf : Day δ d f) (hx : UnitBox δ d x)
    (hv : ∀ i : ℋ ℤ, (Xall 0).O (slice x i) 1) (i : ℋ ℤ) :
    Close s δ d ((perform f x).give s i) (M.send.f (slice x (i - M.sendLag))) :=
  (h.sends _ (hv _)).predict h.bank hf hx

theorem plot {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Day δ d (f t))
    (hp : Ep.lfView.Plot m f) (x : ℋ (ℝ → Cuts))
    (hx : (ball δ d).Plot m x) (hu : ∀ t : ℋ ℝ, K.PlotDom m t → UnitBox δ d (x t)) :
    (ball δ d).Plot m (fun t => echo M.board (f t) (x t)) := by
  refine FitTrace.pi_plot (a := 0) (fun t ht => h.unit (hf t ht) (hu t ht)) ?_
  intro j
  by_cases ha : Ev (Active M.board j.1)
  · exact ((perform_plots hf hp hx hu).give
      (h.installed.gives (ha.mono fun h => h.1)) j.2).congr
      fun _ _ => (echo_on ha).mono fun e => e.symm
  · exact .congr .zero fun _ _ => (echo_off ha).mono fun e => e.symm

end Setup

end

open Ep (K)

/-! ## Two polarization rates -/

def decay [Cur] (q : ℝ) := K.val ^ (-q)

theorem decay_pos [Cur] (q : ℝ) : 0 < decay q :=
  Real.rpow_pos_of_pos K.pos _

theorem decay_ne (q : ℝ) : Ev (decay q ≠ 0) := .all (decay_pos q).ne'

theorem decay_dom {q p : ℝ} (h : p ≤ q) : ordinary.Dom (decay q) (decay p) :=
  dom_nn (.all (decay_pos q).le) (.all (Real.rpow_le_rpow_of_exponent_le
    K.one_lt.le (neg_le_neg h)))

theorem decay_small {q : ℝ} (h : 0 ≤ q) : ordinary.Dom (decay q) 1 := by
  simpa only [decay, neg_zero, Real.rpow_zero] using decay_dom h

theorem decay_mul [Cur] (q p : ℝ) : decay q * decay p = decay (q+p) := by
  rw [decay, decay, decay, ← Real.rpow_add K.pos, neg_add]

theorem decay_bd (q : ℝ) : K.Bd (-q) (decay q) :=
  (K.pow_mag _).bd

variable {δ d c q : ℝ}

section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
  {A : Disc E} {B : Disc F} {T : ℋ (Op E F)} {x v u : ℋ E}

/-- At price q, agreement with a companion through price q+δ
(here in disc estimates). By pairing with a pure companion, we can
control negative helicity at higher precision throughout. -/
structure Pair (A : Disc E) (δ q : ℝ) (v u : ℋ E) : Prop where
  first : A.O v (decay q)
  diff : A.O (v - u) (decay (q+δ))

namespace Pair

theorem eval {ι : Type} {v u : ℋ (ι → E)} (h : Pair (A.pi ι) δ q v u) (i : ℋ ι) :
    Pair A δ q (v i) (u i) :=
  ⟨h.first.eval i, h.diff.eval i⟩

theorem other (h : Pair A δ q v u) (hδ : 0 ≤ δ) : A.O u (decay q) :=
  (h.first.sub (h.diff.trans (decay_dom (by price)))).congr (.all (sub_sub_cancel ..))

theorem lip (h : Pair A δ q v u) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hT : Op.Regular A B T) (hx : A.O x 1) :
    Pair B δ q (T.f (x+v) - T.f x) (T.f (x+u) - T.f x) := by
  constructor
  · exact Op.Regular.lip hT hx (h.first.congr (.all (add_sub_cancel_left ..).symm))
      (decay_small hq) (decay_ne _)
  · simp only [sub_sub_sub_cancel_right]
    apply Op.Regular.lip hT (hx.add ((h.other hδ).trans (decay_small hq))) _
      (decay_small (by price)) (decay_ne _)
    simp only [add_sub_add_left_eq_sub]
    exact h.diff

/-- Pair accuracy for the Taylor remainder: gain q also on the
*difference* of remainders by the chord inequality. -/
theorem taylor (h : Pair A δ q v u) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hT : Op.Regular A B T) (hx : A.O x 1) :
    Pair B δ (q+q) (T.f (x+v) - T.f x - T.d x v) (T.f (x+u) - T.f x - T.d x u) := by
  constructor
  · exact (Op.Regular.taylor hT hx h.first (decay_small hq) (decay_ne _)).congr_right
      (.all (decay_mul ..))
  · have hc : A.Chord (decay q) (decay (q+δ))⁻¹ x
        ((decay (q+δ))⁻¹ • (v-u)) (x+u) (x+v) :=
      ⟨hx, h.diff.normalize (decay_ne _), (h.other hδ).congr (.all (add_sub_cancel_left ..).symm),
        h.first.congr (.all (add_sub_cancel_left ..).symm),
        .congr .zero (by evt []; rw [add_sub_add_left_eq_sub, sub_self])⟩
    have hz := (hT (decay_small hq) (decay_ne _) hc).delta
    refine ((hz.smul (c := decay (q+δ)) .refl).congr_right ?_).congr ?_
    · evt []; rw [decay_mul]; congr 1; ring
    · evt []
      rw [map_smul, ← smul_sub, smul_inv_smul₀ (decay_pos _).ne', map_sub]
      abel

end Pair
end

theorem Pure.sub {u v : Signal} (hu : Pure u) (hv : Pure v) : Pure (u-v) := by
  intro y
  simp only [Pi.sub_apply, hu y, hv y, sub_self]

def wash (f : Signal) : Signal :=
  fun y => f y - ContinuousLinearMap.single ℝ (fun _ : Hel => ℂ) .neg (f y .neg)

theorem wash_pure (f : Signal) : Pure (wash f) := by
  intro y
  simp [wash]

theorem Disc.O.pays_decay {v : ℋ Signal} (h : (Xm 0).O v (Master.decay q)) : K.Pays q v :=
  fun y => .of_dom (h.point y).of_ordinary

variable [Epoch] {s : ℋ Socket}

theorem Pair.split {u v : ℋ Signal} (h : Pair (Xm 0) δ q v u) (hu : Ev (Pure u)) :
    SplitTrace s δ q (pack s v) := by
  apply Split.fundamental
  apply Split.mount
  · exact h.first.pays_decay.clm (.proj .pos)
  · refine (h.diff.pays_decay.clm (.proj .neg)).congr ?_
    evt [hu]
    funext y
    simp [hu y]

variable {x y : ℋ Cuts}

/-- Extract TT fundamental from cuts (`slice` as a linear map). -/
def decompose [Cur] : Cuts →ₗ[ℝ] Reel :=
  LinearMap.pi fun i => LinearMap.pi fun s => (strip s).comp (LinearMap.proj (s, i))

/-- Weave back as full cut traces. -/
def weave [Cur] : Reel →ₗ[ℝ] Cuts :=
  LinearMap.pi fun j =>
    (pack j.1).comp ((LinearMap.proj j.1 : Sheet →ₗ[ℝ] Signal).comp (LinearMap.proj j.2))

theorem decompose_weave [Cur] (v : Reel) : decompose (weave v) = v :=
  funext fun _ => funext fun _ => strip_pack ..

/-- Companion to the extracted TT. -/
def plain [Cur] (x : Cuts) : Reel :=
  fun i s => wash (decompose x i s)

theorem plain_pure [Cur] (x : Cuts) : PureReel (plain x) :=
  fun _ _ => wash_pure _

variable {L : ℋ (Reel →ₗ[ℝ] Reel)}

/-- Price ball → pair, at any strictly lower price, in X₀. -/
theorem Allowed.input_pair [Physics] (h : Allowed δ d) (hx : (ball δ d).Bd c x) (hq : q < -c) :
    Pair Xzero δ q (decompose x) (plain x) := by
  constructor
  · exact .pi fun i => .pi fun s => rapid_xzero h.1 (rapid_strip (hx (s, i)) h.shift) hq
  · refine .pi fun i => .pi fun s => ?_
    have hi := ((hx (s, i)).one.rapid_neg).clm
      (ContinuousLinearMap.single ℝ (fun _ : Hel => ℂ) .neg)
    apply (rapid_xzero h.1 hi (add_lt_add_left hq δ)).congr
    evt []
    funext y
    exact (sub_sub_cancel (decompose x i s y) _).symm

def Refresh.lift [Cur] (L : Reel →ₗ[ℝ] Reel) : Cuts →ₗ[ℝ] Cuts :=
  weave.comp (L.comp decompose)

omit [Epoch] in
theorem Refresh.decays (h : Refresh L) {v : ℋ Reel} (hv : Xzero.O v (decay q))
    (i : ℋ ℤ) (s : ℋ Socket) (m : ℕ) :
    (Xm m).O (L v i s) (decay q) := by
  apply Disc.O.denormalize _ (decay_ne q)
  exact ((h.smooth (hv.normalize (decay_ne q)) i s).xm m).congr (by evt []; rw [map_smul]; rfl)

theorem pair_pack [Physics] {u v : ℋ Signal}
    (h : Pair (Xm 0) δ q v u) (hu : Ev (Pure u))
    (hv : ∀ m, (Xm m).O v (decay q)) (hd : Allowed δ d) :
    FitTrace s δ d q (pack s v) :=
  .of_split (h.split hu) hd.shift
    (safe_fundamental (((rapid_ordinary (rapid_xm.mpr hv) (decay_bd q)).mount s).mono hd.1 le_rfl))
    (K.trReal_fundamental _)

/-- Lift of a refreshing map (e.g. central slope or correction).
Any strictly lower price is preserved via pairs and smoothing, hence
no loss at all by closure. -/
theorem Refresh.noLoss [Physics] (h : Refresh L) (hd : Allowed δ d) :
    (ball δ d).NoLoss (lift L) := by
  intro c x hx j
  refine FitTrace.close fun q hq => ?_
  have hv := hd.input_pair hx hq
  have hv₀ := h.decays hv.first j.2 j.1
  have hv₁ : Pair (Xm 0) δ q (L (decompose x) j.2 j.1) (L (plain x) j.2 j.1) :=
    ⟨hv₀ 0, (h.decays hv.diff j.2 j.1 0).congr (by evt []; rw [map_sub]; rfl)⟩
  exact pair_pack hv₁ (h.clean.mono fun hc => hc _ (plain_pure x) j.2 j.1) hv₀ hd

theorem Disc.O.packed_vanish [Physics] {v : ℋ Signal} {a : ℋ ℝ}
    (h : (Xm 0).O v a) (ha : K.Negl a) :
    K.TrVanish (pack s v) :=
  have hv : K.Vanish v := fun y b =>
    .of_dom ((h.point y).of_ordinary.trans (ha b).dom)
  (hv.mount s).fundamental

theorem Disc.O.weave_vanish [Physics] {v : ℋ Reel} {a : ℋ ℝ}
    (h : Xzero.O v a) (j : ℋ Index) (ha : K.Negl a) :
    K.TrVanish (weave v j) :=
  ((h.eval j.2).eval j.1).packed_vanish ha

theorem Schwartz.fit [Physics] {v : ℋ Signal} (hv : Schwartz v)
    (hp : Ev (Pure v)) (hd : Allowed δ d) :
    FitTrace s δ d 0 (pack s v) := by
  refine pair_pack ⟨?_, .congr .zero (.all (sub_self _).symm)⟩ hp ?_ hd
  · simpa only [decay, neg_zero, Real.rpow_zero] using hv.xm 0
  · intro m
    simpa only [decay, neg_zero, Real.rpow_zero] using hv.xm m

/-! ## Hensel gain on the pilot ball -/

open Neumann

namespace Machine

/-- Central linearization. -/
def linear [Cur] (M : Machine) : Cuts →ₗ[ℝ] Cuts := Refresh.lift M.slope

/-- Initial value for Hensel: lifted pilot. -/
def start [Cur] (M : Machine) : Cuts := fun j => pack j.1 (M.pilot j.1)

/-- Inverse (in powers) of Id minus central linearization. -/
def newton [Cur] (M : Machine) : Cuts →ₗ[ℝ] Cuts :=
  neumann M.linear (orderN + 1)

/-- Positive powers are just lifted positive powers. -/
theorem corr_eq [Cur] (M : Machine) (n : ℕ) :
    corr M.linear n = Refresh.lift (corr M.slope n) :=
  corr_lift M.slope weave decompose decompose_weave n

theorem slice_eq [Cur] (M : Machine) (x : Cuts) (i : ℤ) :
    slice (M.start + x) i = M.pilot + decompose x i := by
  funext s
  change strip s (pack s (M.pilot s) + _) = _ + _
  rw [map_add, strip_pack]
  rfl

end Machine

namespace Setup

variable [Physics] {f : ℋ LF} {r : ℋ Addr} {t : ℋ (X 3 → ℂ)} {M : ℋ Machine}
variable (h : Setup r s t M)
include h

theorem start (hd : Allowed δ d) : UnitBox δ d M.start :=
  unit_iff.mpr fun j => (h.pilot j.1).fit (h.pilot_pure.mono fun e => e _) hd

theorem linear (hd : Allowed δ d) : (ball δ d).NoLoss M.linear :=
  h.slope.noLoss hd

theorem corr_noLoss (hd : Allowed δ d) :
    (ball δ d).NoLoss (corr M.linear orderN) := by
  simp only [Machine.corr_eq]
  exact h.correction.noLoss hd

/-- Next power negligible, by the residual estimate in X₀. -/
theorem corr_err (hd : Allowed δ d) (hx : UnitBox δ d x) :
    (ball δ d).Negl (corr M.linear (orderN + 1) x - corr M.linear orderN x) := by
  intro c j
  have hn := h.corr_noLoss hd 0 x hx
  have hn' : UnitBox δ d (corr M.linear (orderN + 1) x) :=
    h.linear hd 0 _ ((ball δ d).add hx hn)
  refine ((hn' j).sub (hn j)).negl_iff.mpr ?_ c
  have hv := (hd.input_pair hx (q := -1) (by price)).first
  change K.TrVanish ((corr M.linear (orderN + 1) x - corr M.linear orderN x) j)
  simp only [Machine.corr_eq, Refresh.lift, LinearMap.comp_apply, ← map_sub]
  exact (h.residual hv (decay_ne _)).weave_vanish j
    ((negl_rate.mul_modt (decay_bd (-1)).modt).congr (.all (mul_comm ..)))

theorem trial (hd : Allowed δ d) (hx : (ball δ d).Bd (-radius) x) :
    UnitBox δ d (M.start + x) :=
  (ball δ d).add (h.start hd) ((ball δ d).mono hx (by price [Ep.a_pos]))

theorem trial_slice (hd : Allowed δ d) (hx : (ball δ d).Bd (-radius) x) (i : ℋ ℤ) :
    (Xall 0).O (slice (M.start + x) i) 1 := by
  have h₀ := (hd.input_pair hx (q := 0) (by price [Ep.a_pos])).first.eval i
  simp only [Machine.slice_eq]
  exact (h.pilot.xall _).add (h₀.trans (decay_small le_rfl))

/-- Taylor remainder, via pair estimates at strictly lower prices. -/
theorem slope_error (hd : Allowed δ d) (hx : (ball δ d).Bd (-radius) x)
    (i : ℋ ℤ) (z : ℋ Socket) :
    SplitTrace z δ (2 * radius) (pack z
      ((M.loop.f (M.pilot + decompose x i) - M.loop.f M.pilot -
        M.loop.d M.pilot (decompose x i)) z)) := by
  refine SplitTrace.close fun b hb => ?_
  obtain ⟨q, hq₀, hq⟩ := exists_between (show max 0 (b/2) < radius by price [Ep.a_pos])
  have ht := ((hd.input_pair hx (q := q) (by price)).eval i).taylor hd.shift (by price)
    (h.loop_reg 0) (h.pilot.xall 0)
  refine ((ht.eval z).split ?_).mono_cost (by price)
  evt [h.loop_pure, h.pilot_pure] with hp h₀
  have hu := plain_pure x i
  exact (((hp _ (h₀.add hu)).1 z).sub ((hp _ h₀).1 z)).sub ((hp _ h₀).2 _ hu z)

variable [Ladder]

/-- On the pilot ball the central linearization approximates the
full return, with error costing at least twice `radius`:
* comparison with central return;
* Taylor remainder;
* residual of pilot. -/
theorem approx (hf : Day δ d f) (hx : (ball δ d).Bd (-radius) x) :
    (ball δ d).Bd (-(2 * radius)) (echo M.board f (M.start + x) -
      M.start - M.linear x) := by
  intro j
  have hd := hf.range
  have hc := h.loop_close hf (h.trial hd hx) (h.trial_slice hd hx) j
  have hx₀ := (ball δ d).mono hx (show -radius ≤ 0 by price)
  rw [neg_neg]
  apply ((hc.fit.sub ((h.start hd).fit j)).sub
    (unit_iff.mp (h.linear hd 0 _ hx₀) j)).renew hd.shift
  simp only [Machine.slice_eq] at hc
  have hp : SplitTrace j.1 δ (2 * radius) (pack j.1 ((M.loop.f M.pilot - M.pilot) j.1)) :=
    .of_vanish (((h.pilot_bounds 0).2.eval j.1).packed_vanish negl_rate)
  refine (((hc.error.toSplitTrace.mono_cost (by price)).add
    (h.slope_error hd hx (j.2 - M.lag) j.1)).add hp).congr ?_
  evt []
  change _ = _ - pack _ (M.pilot _) - pack _ ((M.loop.d M.pilot
    (decompose x (j.2 - M.lag))) _)
  simp only [Pi.sub_apply, map_sub]
  abel

/-- Throughout that ball we deliver a close match to the goal. -/
theorem tracks (hf : Day δ d f) (hx : (ball δ d).Bd (-radius) x) (i : ℋ ℤ) :
    FitTrace s δ d radius ((perform f (M.start + x)).give s i -
      fundamental (s.liftPos M.goal)) := by
  have hg : Ev (pack s (M.send.f M.pilot) = fundamental (s.liftPos M.goal)) := by
    evt [h.planned_pure] with hp
    apply congrArg fundamental
    apply congrArg s.mount
    funext y k
    cases k with
    | pos => rfl
    | neg => exact hp y
  refine FitTrace.congr ?_ (hg.mono fun e => congrArg (_ - ·) e)
  have hd := hf.range
  have hc := h.send_close hf (h.trial hd hx) (h.trial_slice hd hx) i
  apply (hc.fit.sub (h.planned.fit h.planned_pure hd)).renew hd.shift
  simp only [Machine.slice_eq] at hc
  refine ((hc.error.toSplitTrace.mono_cost (by price)).add ?_).congr
    (by evt []; rw [sub_add_sub_cancel])
  refine SplitTrace.close fun b hb => ?_
  obtain ⟨q, hq₀, hq⟩ := exists_between (show max 0 b < radius by price)
  have ht := ((hd.input_pair hx (q := q) (by price)).eval (i - M.sendLag)).lip hd.shift
    (by price) (h.send_reg 0) (h.pilot.xall 0)
  simp only [← map_sub]
  refine (ht.split ?_).mono_cost (by price)
  evt [h.send_pure, h.pilot_pure] with hp h₀
  exact (hp _ (h₀.add (plain_pure x _))).sub (hp _ h₀)

/-- Hensel hypotheses with the central preconditioner. -/
theorem hensel (hf : Day δ d f) :
    (ball δ d).Hensel radius M.start (echo M.board f) M.newton :=
  PowerBall.Hensel.of_neumann M.linear orderN (by price) (h.start hf.range)
    (fun _ => h.unit hf) (h.plot (fun _ _ => hf) (hf.const _))
    (h.linear hf.range) (h.corr_noLoss hf.range)
    (fun _ => h.corr_err hf.range) (fun _ => h.approx hf)

omit [Physics] [Ladder] in
theorem respects (n : ℋ ℤ) : PowerBall.MaskCausal (early n) M.newton := by
  apply PowerBall.MaskCausal.neumann
  evt [h.lag] with hl
  intro x y he j hj
  have eq : decompose x (j.2-M.lag) = decompose y (j.2-M.lag) :=
    funext fun s => congrArg (strip s) (he (s, _) ((sub_le_self _ hl).trans hj))
  exact congrArg (fun z => pack j.1 (M.loop.d M.pilot z j.1)) eq

end Setup

/-! ## Solving, and contract -/

/-- Solve the cut-space equation. -/
def root [Cur] (M : Machine) (f : LF) : Cuts :=
  (ball 0 roof).henselSolve radius 2 M.start (echo M.board f) M.newton

/-- Read off the witness and delivery. -/
def answer [Cur] (M : Machine) (s : Socket) : Supply where
  witness f a i := root M f (a, i)
  output f := (perform f (root M f)).give s
  goal := M.goal

namespace Setup

variable [Physics] [Ladder] {f f' : ℋ LF} {r : ℋ Addr} {t : ℋ (X 3 → ℂ)} {M : ℋ Machine}
variable (h : Setup r s t M)
include h

theorem solves (hf : Day δ d f) :
    (ball δ d).Solves radius M.start (echo M.board f) (root M f) :=
  (h.hensel hf).solves_fit _ hf.range.width

theorem root_unit (hf : Day δ d f) : UnitBox δ d (root M f) :=
  (h.hensel hf).near_bd (h.solves hf).near

/-- Fixed point including inactive slots, in powers. -/
theorem root_echo (hf : Zone.bank.Good f) (j : ℋ Index) :
    K.TrSimilar (root M f j) (echo M.board f (root M f) j) := by
  have hd := Day.top hf
  have hx := h.root_unit hd
  exact (FitTrace.negl_sub_iff (hx.fit j) ((h.unit hd hx).fit j)).mp
    fun a => (h.solves hd).residual a j

theorem fixed (hf : Zone.bank.Good f) {a : ℋ Socket} (ha : Ev (Active M.board a)) :
    K.TSimilar (fun i => root M f (a, i)) ((perform f (root M f)).give a) :=
  fun i => (h.root_echo hf (a, i)).congr (.all rfl) (echo_on (j := (a, i)) ha)

theorem plots {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Zone.bank.Good (f t)) (hp : Ep.lfView.Plot m f) :
    (ball 0 roof).Plot m (fun t => root M (f t)) :=
  PowerBall.Hensel.plot (fun t ht => h.hensel (.top (hf t ht)))
    (h.plot (fun t ht => .top (hf t ht)) hp)
    (fun t ht => h.solves (.top (hf t ht)))

/-- High mode bonus bootstraps to arbitrary prices up to the delivery cap. -/
theorem high (hf : Zone.bank.Good f) (P : ℝ) (i : ℋ ℤ) :
    Bonus s P ((perform f (root M f)).give s i) := by
  have hd := Day.top hf
  have hx := h.root_unit hd
  let b (n : ℕ) : ℝ := 0.05 * (n + 1)
  have blo (n : ℕ) : 0.05 ≤ b n := by unfold b; price
  have aux (n : ℕ) (a : ℋ Socket) (ha : Ev (Active M.board a)) (j : ℋ ℤ) :
      Bonus a (b n) (root M f (a, j)) := by
    induction n generalizing a j with
    | zero => exact (Stage.start le_rfl (hx.fit (a, j))).bonus.mono (by simp [b])
    | succ n ih =>
      have himp := (h.returns _ .zero _ ha).result_stage h.bank hd hx (blo n) ih j
      exact (himp.bonus.pass ((h.fixed hf ha) j).symm).mono (by unfold b; price)
  obtain ⟨n, hn⟩ := exists_nat_gt (10*P)
  exact ((h.sends _ .zero).result_stage h.bank hd hx (blo n) (aux n) i).bonus.mono
    (by unfold b; price)

/-- Sync follows by trying the translated solution. The pilot is
constant across epochs. The trial is in the pilot ball and has negligible
residual at least through the requested time, so Hensel identifies
it with the unshifted solution through that time. -/
theorem sync (hf : Zone.bank.Good f) (hf' : Zone.bank.Good f')
    (τ : Ep.RefTime) (he : Zone.bank.Agrees τ f f') (a : ℋ Socket) :
    τ.TSync (fun i => root M f (a, i)) (fun i => root M f' (a, i)) := by
  intro i hi
  have hd := Day.top hf
  have hd' := Day.top hf'
  let y : ℋ Cuts := fun j => root M f' (j.1, j.2 + τ.epochs)
  have hy : (ball 0 roof).Near radius M.start y :=
    fun j => (h.solves hd').near (j.1, j.2 + τ.epochs)
  have sync := fun (z : ℋ Socket) =>
    h.bank.perform_sync hd hd' τ he
      ((h.hensel hd).near_bd hy) (h.root_unit hd') (fun _ _ _ _ => .refl) (s := @z)
  have err : FitTrace.same (early i) y (echo M.board f y) := by
    intro j hj
    let j' : ℋ Index := (j.1, j.2 + τ.epochs)
    refine (h.root_echo hf' j').trans (Scale.TrSimilar.symm ?_)
    by_cases ha : Ev (Active M.board j.1)
    · exact (sync _ (ha.mono fun e => e.1) _ (hi.epoch hj)).congr
        ((echo_on ha).mono fun e => e.symm) ((echo_on (j := @j') ha).mono fun e => e.symm)
    · exact .of_eq (((echo_off ha).and (echo_off (j := @j') ha)).mono
        fun e => e.1.trans e.2.symm)
  exact ((h.hensel hd).stable_same _ (h.bank.respects hd i) (h.respects i)
    (by price) hy (h.solves hd) err (a, i) (.all le_rfl)).symm

/-- Runs with witness cuts give the predicted signals. -/
theorem gives_eq {u : ℋ Run} (hu : HasBank M.board (answer M s).witness u)
    {a : ℋ Socket} (ha : Ev (a ∈ M.board.gives)) :
    K.TSimilar (u.give a) ((perform u.lf (root M u.lf)).give a) :=
  have hd := Day.top hu.good
  fun i => (h.bank.perform_through hu.exec hd (h.root_unit hd) (n := i)
    (fun z hz j _ => (hu.plugged z hz j).symm) ha i (.all le_rfl)).symm

/-- Oscillator certificate. The key stability test is a direct
consequence of prefix Hensel stability. -/
theorem bank_cert : PlugCert .bank M.board (answer M s).witness where
  ok {x} {f} hx hf a _ i := by
    have hd : Day 0 (x - Ep.a) f := ⟨.zero (by rwa [sub_add_cancel]), by rwa [sub_add_cancel]⟩
    have hy := (h.root_unit hd).fit (a, i)
    exact ⟨hy.safe.mono le_rfl (by price), hy.real⟩
  plots good plots a _ i := FitTrace.pi_plots (h.plots good plots) (a, i)
  sync hf hf' τ _ he a _ := h.sync hf hf' τ he a
  closes hu a ha :=
    (hu.plugged a ha).trans ((h.fixed hu.good ha).trans
      (h.gives_eq hu (ha.mono fun e => e.1)).symm)
  stable {u} hu near n d _ mismatch := by
    classical
    have hd := Day.top hu.good
    -- Trial: actual takes, zero on inactive slots.
    let x : ℋ Cuts := fun j => if Active M.board j.1 then u.take j.1 j.2 else 0
    have hok (j : ℋ Index) : TraceOK 0.051 (-runBudget) (x j) := by
      by_cases ha : Ev (Active M.board j.1)
      · exact (hu.exec.take (h.installed.gives (ha.mono fun e => e.1)) j.2).congr
          (ha.mono fun e => (ite_eq_left e).symm)
      · exact .congr .zero ((Ev.not_iff.mpr ha).mono fun e => (ite_eq_right e).symm)
    -- Near condition on the run implies we're in the pilot ball.
    have hx : (ball 0 roof).Near radius M.start x := by
      refine (h.hensel hd).near_of_safe (by price) (h.solves hd)
        (fun j => ⟨(hok j).safe, (hok j).real⟩) ?_
      intro j
      by_cases ha : Ev (Active M.board j.1)
      · exact ((near _ ha j.2).mono (by price)).congr
          (ha.mono fun e => congrArg (· - root M u.lf j) (ite_eq_left e).symm)
      · have he : K.TrSimilar (x j) (root M u.lf j) :=
          (h.root_echo hu.good j).symm.congr (((echo_off ha).and (Ev.not_iff.mpr ha)).mono
            fun e => e.1.trans (ite_eq_right e.2).symm) (.all rfl)
        exact Scale.TrVanish.pays he _
    have hxu := (h.hensel hd).near_bd hx
    -- Run semantics turn take/give mismatch into trial residual.
    have herr (j : ℋ Index) (hj : Ev (early n j)) :
        K.TrPays d (x j - echo M.board u.lf x j) := by
      by_cases ha : Ev (Active M.board j.1)
      · have e := h.bank.perform_through hu.exec hd hxu
          (fun a ha i _ => .of_eq (ha.mono fun e => ite_eq_left e))
          (ha.mono fun e => e.1) _ hj
        exact (mismatch _ ha _ hj).of_similar
          ((Scale.TrSimilar.of_eq (ha.mono fun e => (ite_eq_left e).symm)).sub
            (e.symm.congr (.all rfl) ((echo_on ha).mono fun e => e.symm)))
      · exact .congr .zero (((Ev.not_iff.mpr ha).and (echo_off ha)).mono fun e =>
          (sub_eq_zero.mpr ((ite_eq_right e.1).trans e.2.symm)).symm)
    -- Stability upgrade through requested time.
    intro a ha i hi
    have hv := (h.hensel hd).stable_pays _ (h.bank.respects hd n) (h.respects n)
      (by price) hx (h.solves hd) herr (a, i) hi
    exact (hv.mono (by price)).congr (ha.mono fun e => congrArg (· - _) (ite_eq_left e))

omit [Ladder] in
theorem no_dac {a : ℋ Socket} (ha : CutOf .dac M.board a) : False := by
  have hw : Boundary M.board a := by
    refine ⟨?_, ha.mono fun e => .inr (.inl e.2.1)⟩
    evt [ha, h.build.wiring, h.valid.cut] with ha w hs
    rw [w.gives, Multiset.mem_add, Multiset.mem_singleton] at ha
    rw [w.takes, add_zero]
    refine ha.1.resolve_right fun e => ?_
    exact Bool.false_ne_true (hs.symm.trans (e ▸ ha.2.1))
  apply Ev.const_iff.mp
  evt [ha, h.bank.cut hw] with ha he
  cases ha.2.2.symm.trans he.2.2

theorem cert : Cert M.board (answer M s).witness where
  bank := h.bank_cert
  dac := {
    ok := fun _ _ _ ha => (h.no_dac ha).elim
    plots := fun _ _ _ ha => (h.no_dac ha).elim
    sync := fun _ _ _ _ _ _ ha => (h.no_dac ha).elim
    closes := fun _ _ ha => (h.no_dac ha).elim
    stable := fun _ _ _ _ _ _ _ ha => (h.no_dac ha).elim }

/-- The contract. -/
theorem solution : Provides M.board s t (answer M s) where
  cert := h.cert
  delivers hu := h.gives_eq hu h.gives
  plots good plots :=
    (perform_plots (fun z hz => Day.top (good z hz)) plots (h.plots good plots)
      (fun z hz => h.root_unit (.top (good z hz)))).give (h.installed.gives h.gives)
  sync hf hf' τ he :=
    h.bank.perform_sync (.top hf) (.top hf') τ he
      (h.root_unit (.top hf)) (h.root_unit (.top hf'))
      (fun a _ => h.sync hf hf' τ he a) h.gives
  rapid := h.goal_rapid
  approx := h.goal_approx h.valid
  fit hd hf := (h.sends _ .zero).result h.bank ⟨hd, hf⟩ (h.root_unit ⟨hd, hf⟩)
  error hd hf i := by
    simpa only [add_sub_cancel] using! h.tracks ⟨hd, hf⟩ (h.solves ⟨hd, hf⟩).near.bd i
  high hf c hc i := h.high hf c i c le_rfl hc

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
