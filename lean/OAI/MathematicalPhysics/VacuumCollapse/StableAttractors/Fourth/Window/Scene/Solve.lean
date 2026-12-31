module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.Costs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadSolver
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.OnModes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Feedback iteration and convergence

Assuming a coefficient supply and a source splitter with their
specified estimates, iterate to correct the residual. Terms decay
in valuation as the index (an ordinary natural) tends to infinity.

The coefficient table, packet geometry and generator estimates are
now behind us; here we use:

* Reference evolution `evolve` with its specification `Evolved`.
* `Kit` with specification `Fit`, in particular estimates for
  `check` (the axial equation operator) on each channel of response.
* Linear wave restrictions (`Law` from `Laws`) and L² estimates
  (`Costs`).

`Fit.solved` gives a linear solution operator with the specification
of `Contract`.

* Iteration: response to a trace and source, residual passed in
  again as the next source. `Enter`: single-step estimates.
  `Funded`: input trace with chosen block levels; we control
  each iterative term.
* In valuation, consider any accumulation point of partial sums.
  `Stage`, `equation`, `solves`: check all the required assertions
  about such a point.
* `Clip`: producing such a sum by an honest linear operator defined
  at the ordinary level. The care required here (versus just convergence
  in a quotient) is because this solver will itself be used in long runs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene

set_option autoImplicit false

open StableAttractors StableAttractors.Torus
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open scoped StableAttractors.Dominance StableAttractors.Price
open Axial

/-! ## The iteration -/

variable {k : Shape}

section

/-- The deterministic coefficient/coupling/splitter package. -/
public structure Kit (w : Window) (k : Shape) where
  supply : Supply w
  wire : Wire k
  split : Splitter

/-- Desired trace, source. -/
abbrev Request (k : Shape) := Data k × Signals k

namespace Kit
variable {w : Window} (m : Kit w k)

/-- Source passed into radiative solver. -/
def send (r : Request k) : Signals k :=
  fun b i => m.split.1 (r.2 b i)

/-- Radiative response. -/
def rad (r : Request k) : Signals k :=
  fun b i => w.evolve m.supply.R (r.1 b i, m.send r b i)

/-- Elliptic response. -/
def ell (r : Request k) : Signals k :=
  fun b i => m.split.2 (r.2 b i)

/-- Next residual; used as source term of the next request (zero trace).
Adjusted by radiative equation error (negligible in phases) for
global estimates. -/
def rem (r : Request k) : Signals k :=
  r.2 - check m.supply m.wire (m.rad r + m.ell r) +
  ((fun b i => Dop 0 (m.rad r b i) - stream w m.supply.R (m.rad r b i)) - m.send r)

/-- Initial request followed by residual requests. -/
def queue : ℕ → Data k → Request k
  | 0 => fun d => (d, 0)
  | n+1 => fun d => (0, m.rem (queue n d))

lemma term_lin (n : ℕ) :
    Lin ℂ (fun d => m.rad (m.queue n d) + m.ell (m.queue n d)) :=
  have split (L : Signal →ₗ[ℂ] Signal) : Lin ℂ (fun q : Request k => fun b i => L (q.2 b i)) :=
    .pi fun b => .pi fun i => (lm_lin _).comp ((Lin.snd.app b).app i)
  have hs : Lin ℂ m.send := split _
  have he : Lin ℂ m.ell := split _
  have hr : Lin ℂ m.rad :=
    .pi fun b => .pi fun i => (lm_lin _).comp <|
      .pair ((Lin.fst.app b).app i) ((hs.app b).app i)
  have step : Lin ℂ m.rem :=
    .add_fn
      (.sub_fn .snd ((check_lin _ _).comp (hr.add_fn he)))
      (.sub_fn (.pi fun b => .pi fun i =>
        ((Dop_lin _).sub_fn (stream_lin _ _)).comp ((hr.app b).app i)) hs)
  have q : Lin ℂ (m.queue n) := by
    induction n with
    | zero => rw [queue]; exact .pair .id .zero_fn
    | succ n ih => rw [queue]; exact .pair .zero_fn (step.comp ih)
  (hr.add_fn he).comp q

/-- Response at term n, as linear operator on the original trace data. -/
public def term (n : ℕ) : Data k →ₗ[ℂ] Signals k :=
  (m.term_lin n).lm

lemma term_apply (n) (d : Data k) :
    m.term n d = m.rad (m.queue n d) + m.ell (m.queue n d) := rfl

lemma leading (d : Data k) (b i) :
    m.term 0 d b i = w.evolve m.supply.R (d b i, 0) := by
  simp [term_apply, rad, send, ell, queue]

end Kit

variable {W : ℋ Window} (s : Scene W)

/-- Hypotheses on a kit. -/
public structure Fit (m : ℋ (Kit W k)) : Prop where
  v : s.Synced m.supply
  l : s.Linked m.wire
  splits : s.Splits m.supply m.split

lemma coin_pos : 0 < s.coin := by unfold coin; wp s

def Cash (r : k.Pair → ℝ) (d : ℋ (Data k)) :=
  ∀ b i, s.K.L2T (r b) (d b i)

variable {s} {m : ℋ (Kit W k)} (fit : s.Fit m) {r : k.Pair → ℝ}

/-- Iteration invariant for a request at block levels r.
See `Funded.enters` for the induction with decreasing levels. -/
structure Enter (l : s.Lens) (r : k.Pair → ℝ) (q : ℋ (Request k)) : Prop where
  lights : l.Lights q.1
  cash : s.Cash r q.1
  law (b i) : Law l.broad (q.2 b i)
  bill : s.Bill r q.2
  ramp : s.Ramp r

namespace Enter

variable {l : s.Lens} {q : ℋ (Request k)} (h : Enter l r q)

include fit h

lemma split (b i) :
    Split m.supply l (r b) (q.2 b i) (m.send q b i) (m.ell q b i) :=
  fit.splits _ _ _ (h.law b i) (h.bill b i)

lemma ev (b i) :
    s.Evolved (q.1 b i) (m.send q b i) m.supply.R (m.rad q b i) :=
  fit.v.model.solve (h.lights b i).inlet (h.split fit b i).rad.radiative

lemma served (b i) :
    s.Served m.supply (r b-s.δ/2) (m.rad q b i) :=
  fit.v.served (h.ev fit b i) (h.cash b i) (h.split fit b i).cost.l2

lemma out_bill : s.Bill r (m.rad q + m.ell q) :=
  fun b i => ((h.served fit b i).budget.val.pay (by wp s)).add
    ((h.split fit b i).budget.val.pay (by unfold fee coin; wp s))

lemma rad_law (b i) : Law l.broad (m.rad q b i) :=
  ((h.ev fit b i).law fit.v (h.lights b i) (h.split fit b i).rad).widen

lemma out_law (b i) :
    Law l.broad ((m.rad q + m.ell q) b i) :=
  (h.rad_law fit b i).add (h.split fit b i).wave

lemma rem_law (b i) : Law l.broad (m.rem q b i) := by
  have w := h.rad_law fit b i
  exact ((h.law b i).sub (l.firm.check fit.v fit.l (h.out_law fit) b i)).add
    (((w.dop 0).sub (l.firm.stream fit.v w)).sub (h.split fit b i).rad.widen)

/-- The key gain of a `coin` in the residual. -/
lemma rem_cost (b i) : s.Cost (r b - s.coin) (m.rem q b i) := by
  have splitter := (h.split fit b i).error
  have ell := fit.v.swift_err ((design k).diag b.2) (fun j => (h.split fit b j).budget) i
  have rad := fit.v.stream_err ((design k).diag b.2) (h.served fit b) i
  have cross := fit.v.cross_cost fit.l h.ramp (h.out_bill fit) b i
  refine (((splitter.add (ell.pay (by unfold fee coin; wp s))).add
    (rad.pay (by unfold coin; wp s))).add (cross.pay (by unfold coin; wp s))).congr ?_
  -- The new residual is the sum of these four errors.
  evt []
  simp only [Kit.rem, check, defect, Pi.add_apply, Pi.sub_apply, map_add,
    (side_lin _ _).add]
  abel

lemma slice (b i) {t : ℋ ℝ} (ht : Ev (t ∈ W.buffers)) :
    Ev (atU t ((m.rad q + m.ell q) b i) = atU t (m.rad q b i)) := by
  evt [(h.split fit b i).buffer t ht] with hz
  change atU t (m.rad q b i) + atU t (m.ell q b i) = _
  rw [hz, add_zero]

lemma equation (b i) (x : ℋ (X 4)) (hx : Ev (x 0 ∈ W.phases)) :
    s.K.Negl (check m.supply m.wire (m.rad q + m.ell q) b i x +
      m.rem q b i x - q.2 b i x) := by
  apply ((h.ev fit b i).eqn x hx).congr
  have t := (h.rad_law fit b i).reg
  evt [dop_eq t 0, stream_eq m.supply.R t] with hpd hst
  rw [← hpd, hst]
  simp only [Kit.rem, Pi.sub_apply, Pi.add_apply]
  abel

end Enter

lemma cash_zero (s : Scene W) (r : k.Pair → ℝ) : s.Cash r 0 :=
  fun _ _ => Scale.SupT.l2 fun _ => .zero

lemma of_slack {K : Scale} {a : ℝ} {x y : ℋ ℝ} (hx : Ev (0 ≤ x))
    (h : K.Bd a (max 0 (x-y))) (hy : K.Bd a y) : K.Bd a x :=
  (h.add hy).mono_left (by evt [hx]; price)

lemma Evolved.slice_l2 {d₀ f P} {u : ℋ Signal} {a} (e : s.Evolved d₀ f P u)
    (hd : s.K.L2T a d₀) (hf : s.K.L2T a f) (t : ℋ ℝ) :
    s.K.L2T a (atU t u) := by
  unfold Scale.L2T
  refine of_slack (Ev.all (norm2_nonneg _ _)) (e.energy t a) ?_
  dominance only [hd.bd, hf.bd, s.pos]

/-! ### The sequence of responses -/

def rank (b : k.Pair) : ℕ := (Set.Iio b).ncard

/-- Example ramp; also use this to track term decay for clipping. -/
def ladder (s : Scene W) (b : k.Pair) : ℝ :=
  rank b * (fund * (s.m + s.c))

lemma ladder_ramp (s : Scene W) : s.Ramp (k := k) s.ladder := by
  intro a b h
  have h' : rank a < rank b := Set.ncard_lt_ncard (Set.Iio_ssubset_Iio h)
  have le : (rank a : ℝ) + 1 ≤ rank b := by exact_mod_cast h'
  unfold ladder
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right le (mul_nonneg (by price [fund_one]) (by wp s))

lemma ladder_nonneg (s : Scene W) (b : k.Pair) : 0 ≤ s.ladder b := by
  unfold ladder
  price [fund_one, s.mpos, s.cpos]

/-- Input with a ramp of L² levels for costs and energy estimates. -/
structure Funded (s : Scene W) (r : k.Pair → ℝ) (d : ℋ (Data k)) : Prop where
  ready : s.Ready d
  cash : s.Cash r d
  ramp : s.Ramp r

variable {d : ℋ (Data k)}

lemma Ready.exists_funded (hd : s.Ready d) : ∃ r, s.Funded r d := by
  choose a ha using fun i : Σ b : k.Pair, Fin (k.dim b.2) => (hd i.1 i.2).reg.exists_sup
  obtain ⟨p, hp⟩ := Finite.exists_le a
  refine ⟨_, hd, fun b i => ?_, s.ladder_ramp.add p⟩
  exact (ha ⟨b, i⟩).l2.mono ((hp _).trans (le_add_of_nonneg_left (s.ladder_nonneg b)))

/-- Levels through the iteration. -/
def rates (s : Scene W) (r : k.Pair → ℝ) (n : ℕ) (b : k.Pair) :=
  r b - n*s.coin

namespace Funded
variable (hd : s.Funded r d)
include fit hd

lemma enters (l : s.Lens) (lit : l.Lights d) (n : ℕ) :
    Enter l (s.rates r n) (m.queue n d) := by
  induction n with
  | zero =>
    simp only [Kit.queue]
    rw [show s.rates r 0 = r by funext b; simp [rates]]
    exact ⟨lit, hd.cash, fun _ _ => .zero, fun _ _ => .zero, hd.ramp⟩
  | succ n ih =>
    simp only [Kit.queue]
    refine ⟨fun _ _ => l.lit_zero, cash_zero _ _, ih.rem_law fit, fun b i => ?_, hd.ramp.sub _⟩
    exact (ih.rem_cost fit b i).pay (by unfold rates; push_cast; price)

lemma enters_plain (n : ℕ) : Enter s.plain (s.rates r n) (m.queue n d) :=
  hd.enters fit _ hd.ready.plain_lights n

lemma bill (n : ℕ) : s.Bill (s.rates r n) (m.term n d) :=
  (hd.enters_plain fit n).out_bill fit

lemma row (n : ℕ) (b i) (t : ℋ ℝ) (ht : Ev (t ∈ W.buffers)) :
    s.K.L2T (s.rates r n b) (atU t (m.term n d b i)) := by
  have h := hd.enters_plain fit n
  exact ((h.ev fit b i).slice_l2 (h.cash b i) (h.split fit b i).cost.l2 t).congr
    ((h.slice fit b i ht).mono Eq.symm)

end Funded

include fit

lemma Ready.guide (hd : s.Ready d) (n : ℕ) : s.Guided d (m.term n d) := by
  obtain ⟨r, h⟩ := hd.exists_funded
  exact fun l lit b i => (h.enters fit l lit n).out_law fit b i

lemma Ready.zero_term (hd : s.Ready d) (b i) :
    s.Evolved (d b i) 0 m.supply.R (m.term 0 d b i) := by
  simp only [Kit.leading]
  exact fit.v.model.solve (hd b i) (burst_iff.mp .zero)

omit fit

/-! ## Properties of the sum -/

/-- Finite sums of responses, through term `n-1`. -/
def Kit.partialSum {w : Window} (m : Kit w k) (n : ℕ) (d : Data k) :=
  ∑ i ∈ Finset.range n, m.term i d

lemma step {w : Window} (m : Kit w k) (n : ℕ) (d : Data k) :
    m.partialSum (n+1) d = m.partialSum n d + m.term n d :=
  Finset.sum_range_succ _ _

lemma first {w : Window} (m : Kit w k) (d : Data k) :
    m.partialSum (0+1) d = m.term 0 d := by
  simp [Kit.partialSum]

/-- Approximable in valuation by nonempty partial sums, reaching at
least term N. The leading part has this property for N = 0.
Taking all N gives convergence to a solution. -/
structure Stage (s : Scene W) (m : ℋ (Kit W k)) (d : ℋ (Data k))
    (u : ℋ (Signals k)) (N : ℕ) : Prop where
  ready : s.Ready d
  reg (b i) : s.K.RegT (u b i)
  close (a : ℝ) :
    ∃ n ≥ N, ∀ b i, s.K.SupT a (u b i - m.partialSum (n+1) d b i)

include fit

lemma Ready.partialSum (hd : s.Ready d) (n : ℕ) : s.Guided d (m.partialSum n d) := by
  intro l lit b i
  simp only [Kit.partialSum, Finset.sum_apply]
  exact Law.finsetSum _ (fun j => hd.guide fit j l lit b i)

lemma Funded.total (h : s.Funded r d) (n : ℕ) :
    s.Bill r (m.partialSum n d) := by
  induction n with
  | zero => simp only [Kit.partialSum, Finset.range_zero, Finset.sum_empty]; exact fun _ _ => .zero
  | succ n ih =>
    simp only [step]
    exact fun b i => (ih b i).add ((h.bill fit n b i).pay (by unfold rates; price [s.coin_pos]))

/-- The partial sum solves up to the next request. -/
lemma Funded.telescope (h : s.Funded r d) (x : ℋ (X 4)) (hx : Ev (x 0 ∈ W.phases)) (b i) (n : ℕ) :
    s.K.Negl (check m.supply m.wire (m.partialSum n d) b i x + (m.queue n d).2 b i x) := by
  induction n with
  | zero =>
    have hz : Ev (check m.supply m.wire (m.partialSum 0 d) b i x + (m.queue 0 d).2 b i x = 0) := by
      evt []
      simp [Kit.partialSum, Kit.queue, (check_lin m.supply m.wire).zero]
    exact Scale.Negl.zero.congr (hz.mono Eq.symm)
  | succ n ih =>
    apply (ih.add ((h.enters_plain fit n).equation fit b i x hx)).congr
    evt []
    rw [step, (check_lin m.supply m.wire).add (m.partialSum n d), Kit.queue, Kit.term_apply]
    simp only [Pi.add_apply]
    abel

lemma Ready.trace (hd : s.Ready d) (b i) (n : ℕ) :
    s.K.VanishT (atU W.start (m.partialSum (n+1) d b i) - d b i) := by
  induction n with
  | zero =>
    simpa only [first] using (hd.zero_term fit b i).trace
  | succ n ih =>
    obtain ⟨r, h⟩ := hd.exists_funded
    have t := h.enters_plain fit (n+1)
    intro x
    apply ((ih x).add ((t.ev fit b i).trace x)).congr
    evt [t.slice fit b i s.entry] with he
    rw [← he, step _ (n+1), Kit.term_apply]
    simp only [Kit.queue, atU, Pi.add_apply, Pi.zero_apply, Pi.sub_apply]
    abel

variable {u : ℋ (Signals k)}

namespace Stage
variable (z : Stage s m d u 0)
include z

lemma guided : s.Guided d u := by
  intro l lit b i
  apply Law.limit (z.reg b i)
  intro a
  obtain ⟨n, _, t⟩ := z.close a
  exact ⟨_, z.ready.partialSum fit (n+1) l lit b i, t b i⟩

lemma band (b i) : s.strip.Band (u b i) :=
  (z.guided fit _ z.ready.plain_lights b i).band

lemma trace (b i) : s.K.VanishT (atU W.start (u b i) - d b i) := by
  intro x a
  obtain ⟨n, _, t⟩ := z.close a
  apply ((t b i (X.cons W.start x)).add (z.ready.trace fit b i n x a)).congr
  evt []
  simp only [atU, Pi.sub_apply, sub_add_sub_cancel]

lemma bill (h : s.Funded r d) : s.Bill r u := by
  intro b i
  obtain ⟨n, _, t⟩ := z.close (r b)
  have w := h.total fit (n+1) b i
  have c : s.Cost (r b) (u b i - m.partialSum (n+1) d b i) :=
    ⟨(z.band fit _ _).sub w.band, (t b i).l2⟩
  exact (c.add w).congr (Ev.all (sub_add_cancel _ _))

end Stage

/-- Passing this equation to the limit. For exponent a, use sufficiently
many terms (so next source is small enough), also approximating
sufficiently well (so applying `check` to the difference is small
enough, using a low ramp). -/
lemma equation (all : ∀ N, Stage s m d u N)
    (b i) (x : ℋ (X 4)) (hx : Ev (x 0 ∈ W.phases)) :
    s.K.Negl (check m.supply m.wire u b i x) := by
  intro a
  have z := all 0
  obtain ⟨r, h⟩ := z.ready.exists_funded
  let l := a - 4*(s.m+s.c) - s.ladder b
  obtain ⟨N, hN⟩ := exists_nat_gt ((r b + 2*(s.m+s.c) - a)/s.coin)
  obtain ⟨n, hn, t⟩ := (all N).close l
  let j := n+1
  have cash : s.Bill (fun b => s.ladder b + l) (u - m.partialSum j d) :=
    fun b i => ⟨(z.band fit b i).sub (h.total fit j b i).band,
      (t b i).l2.mono (by price [s.ladder_nonneg b])⟩
  have t₁ : s.K.Bd a (check m.supply m.wire (u - m.partialSum j d) b i x) :=
    ((fit.v.check_bill fit.l (s.ladder_ramp.add l) cash b i).sup x).mono (by price!)
  have t₂ : s.K.Bd a ((m.queue j d).2 b i x) :=
    (((h.enters_plain fit j).bill b i).sup x).mono (by
      unfold rates; price only [show N ≤ j by omega, s.coin_pos, hN])
  apply ((t₁.add (h.telescope fit x hx b i j a)).sub t₂).congr
  evt []
  rw [(check_lin m.supply m.wire).sub]
  simp only [Pi.sub_apply]
  abel

omit fit

/-! ## Energy and leading term -/

namespace Inlet
variable {p q : ℋ (X 3 → ℂ)}

lemma sub (hp : s.Inlet p) (hq : s.Inlet q) : s.Inlet (p-q) :=
  ⟨hp.reg.sub hq.reg, fun k hk =>
    (hk.of_sub hp.reg hq.reg).elim (hp.spec k) (hq.spec k)⟩

lemma proj (hp : s.Inlet p) (L : ℋ (Set (Z 3))) : s.Inlet (project L p) :=
  ⟨hp.reg.project _, fun u hu => hp.spec u ((Scale.spec_project_iff _ hp.reg).mp hu).1⟩

end Inlet

/-- Cost for slices on buffers. -/
structure Load (s : Scene W) (a : ℝ) (p : ℋ (X 3 → ℂ)) : Prop extends s.Inlet p where
  l2 : s.K.L2T a p

namespace Load
open scoped StableAttractors.Est
variable {a : ℝ} {p q : ℋ (X 3 → ℂ)}

lemma add (hp : s.Load a p) (hq : s.Load a q) : s.Load a (p+q) :=
  ⟨⟨hp.reg.add hq.reg, fun k hk =>
    (hk.of_add hp.reg hq.reg).elim (hp.spec k) (hq.spec k)⟩,
    hp.l2.add hq.l2 hp.reg hq.reg⟩

lemma sub (hp : s.Load a p) (hq : s.Load a q) : s.Load a (p-q) :=
  ⟨hp.toInlet.sub hq.toInlet, hp.l2.sub hq.l2 hp.reg hq.reg⟩

lemma zero : s.Load a 0 :=
  ⟨s.plain.lit_zero.inlet, Scale.SupT.l2 (fun _ => .zero)⟩

lemma smul (hp : s.Load a p) {z : ℋ ℂ} (hz : s.K.Bd 0 z) : s.Load a (z • p) :=
  ⟨⟨hp.reg.csmul hz.modt, fun k hk => hp.spec k (hk.of_csmul hz.modt)⟩,
    (hp.l2.smul hz).mono (by price)⟩

lemma combo {n : ℕ} {z : ℋ (Fin n → ℂ)} (hz : s.K.Bd 0 z)
    {p : ℋ (Fin n → X 3 → ℂ)} (hp : ∀ i, s.Load a (p i)) :
    s.Load a (∑ i, z i • p i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (s.Load a) (fun _ _ => add) zero
    (fun i _ => (hp i).smul (by est))

end Load

private lemma clamp {K : Scale} {a : ℝ} {x y : ℋ ℝ}
    (h : Ev (0 ≤ x ∧ x ≤ y)) (hy : K.Bd a y) : K.Bd a x :=
  hy.mono_left (by evt [h]; price)

/-- Energy of the front permits small perturbations at an output slice. -/
lemma Evolved.excess {p q : ℋ (X 3 → ℂ)} {a : ℝ} {f : ℋ Signal} {P : ℋ Principal}
    (e : s.Evolved p 0 P f) (hp : s.K.L2T a p) (t : ℋ ℝ)
    (rq : s.K.RegT q) (hq : s.K.L2T (a-s.coin) q) :
    s.K.Bd (a-s.coin) (max 0 (n2t (atU t f + q) - n2t p)) := by
  have E : s.K.Bd (a-s.coin) (s.K.val ^ (-0.7*s.δ) * n2t p) := by
    unfold coin
    exact ((s.K.pow_mag _).bd.mul hp.bd).mono (by wp s)
  refine clamp ?_ (((e.energy t _).add E).add hq.bd)
  evt [(e.rad.band.reg.atU t).continuous_cplx, rq.continuous_cplx] with hf hq
  have h : 0 ≤ s.K.val ^ (-0.7*s.δ) * n2t p :=
    mul_nonneg (Real.rpow_nonneg s.K.pos.le _) (norm2_nonneg _ _)
  have h' := norm2_add_le (memLp_μ hf 2) (memLp_μ hq 2)
  have hn : 0 ≤ n2t q := norm2_nonneg _ _
  rw [show n2t (0 : Signal) = 0 from norm2_zero _]
  unfold n2t at *
  price!

include fit

lemma Funded.front_tail (h : s.Funded r d) (b i) (t : ℋ ℝ)
    (ht : Ev (t ∈ W.buffers)) (n : ℕ) :
    s.Load (r b - s.coin) (atU t (m.partialSum (n+1) d b i) - atU t (m.term 0 d b i)) := by
  induction n with
  | zero =>
    simp only [first, sub_self]
    exact .zero
  | succ n ih =>
    have t₁ := h.row fit (n+1) b i t ht
    have p : s.rates r (n+1) b ≤ r b - s.coin := by
      unfold rates
      push_cast
      price [s.coin_pos]
    simp only [step _ (n+1)]
    change s.Load _ ((atU t (m.partialSum (n+1) d b i) + atU t (m.term (n+1) d b i)) - _)
    simp only [← sub_add_eq_add_sub]
    exact ih.add ⟨((h.ready.guide fit _).bounds h.ready).inlet b i t ht, t₁.mono p⟩

namespace Stage

/-- Buffer energy is small except for term zero. -/
lemma spill (res : Stage s m d u 0) (h : s.Funded r d) (t : ℋ ℝ)
    (ht : Ev (t ∈ W.buffers)) (b i) :
    s.Load (r b - s.coin) (atU t (u b i) - atU t (m.term 0 d b i)) := by
  obtain ⟨n, _, close⟩ := res.close (r b - s.coin)
  have a : s.K.L2T (r b - s.coin)
      (atU t (u b i) - atU t (m.partialSum (n+1) d b i)) :=
    Scale.SupT.l2 (fun x => close b i (X.cons t x))
  have diff := (((res.guided fit).bounds h.ready).inlet b i t ht).sub
    (((h.ready.partialSum fit (n+1)).bounds h.ready).inlet b i t ht)
  simpa only [sub_add_sub_cancel] using
    Load.add ⟨diff, a⟩ (h.front_tail fit b i t ht n)

/-- Sharp energy estimate for linear combinations on a block. -/
lemma sharp (res : Stage s m d u 0) (h : s.Funded r d) (t : ℋ ℝ)
    (ht : Ev (t ∈ W.buffers)) (b)
    (z : ℋ (Fin (k.dim b.2) → ℂ)) (hz : s.K.Bd 0 z) :
    s.K.Bd (r b - s.coin)
      (max 0 (n2t (∑ i, z i • atU t (u b i)) - n2t (∑ i, z i • d b i))) := by
  -- Input combination.
  have data := Load.combo hz (fun i => ⟨h.ready b i, h.cash b i⟩)
  have front := fit.v.model.solve data.toInlet (burst_iff.mp .zero)
  -- Output perturbation (terms after term zero).
  have error := Load.combo hz (res.spill fit h t ht b)
  apply (front.excess data.l2 t error.reg error.l2).congr
  -- Linearity of scalar evolution.
  evt []
  have he : W.evolve m.supply.R ((∑ i, z i • d b i), 0) =
      ∑ i, z i • (m.term 0 d b i) := by
    simp only [Kit.leading, ← map_smul, ← map_sum]
    congr 1
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have ha : atU t (∑ i, z i • m.term 0 d b i) = ∑ i, z i • atU t (m.term 0 d b i) := by
    funext x
    simp [atU, Finset.sum_apply]
  rw [he, ha]
  simp only [smul_sub, Finset.sum_sub_distrib, add_sub_cancel]

omit fit in
lemma congr {v : ℋ (Signals k)} (h : Stage s m d u 0) (he : Ev (u = v)) :
    Stage s m d v 0 := by
  refine ⟨h.ready, fun b i => (h.reg b i).congr (by evt [he] with e; rw [e]), fun a => ?_⟩
  obtain ⟨n, hn, t⟩ := h.close a
  exact ⟨n, hn, fun b i x => (t b i x).congr (by evt [he] with e; rw [e])⟩

lemma zero_term (hd : s.Ready d) : Stage s m d (m.term 0 d) 0 := by
  refine ⟨hd, fun b i => (hd.zero_term fit b i).rad.band.reg, fun a => ⟨0, le_rfl, ?_⟩⟩
  simp only [first, sub_self]
  exact fun _ _ _ => .zero

end Stage

/-- Results of the iteration. We leave the leading part abstract:
lead with term zero in Born (to track momentum), everything in thick. -/
lemma solves (all : ∀ N, Stage s m d u N) (sm : Ev (∀ b i, Test (u b i)))
    {v : ℋ (Signals k)}
    (thick : Ev (¬ W.Born → u = v)) (born : Ev (W.Born → m.term 0 d = v)) :
    s.Solved fund m.supply.M m.wire d u v := by
  have alt : Ev (m.term 0 d = v) ∨ Ev (¬ W.Born) ∧ Ev (u = v) := by
    by_cases h : Ev W.Born
    · exact .inl (Ev.imp_iff.mp born h)
    · exact .inr ⟨Ev.not_iff.mpr h, Ev.imp_iff.mp thick (Ev.not_iff.mpr h)⟩
  have res := all 0
  have rd := res.ready
  have lead : Stage s m d v 0 := alt.elim (Stage.zero_term fit rd).congr (fun h => res.congr h.2)
  have gu := res.guided fit
  have gv := lead.guided fit
  refine
    { smooth := sm
      equation := fun b i x hx ht => fit.v.equation b i x hx (equation fit all b i x ht)
      trace := res.trace fit
      lead_trace := lead.trace fit
      thick := thick
      full := gu.bounds rd
      lead := gv.bounds rd
      turns := ?_
      energy := ?_ }
  · intro pos p st hx hp b i
    rcases alt with h | ⟨t, _⟩
    · intro U hU k hk
      apply (rd.zero_term fit b i).leading st (hx b i) (hp b i) U hU k
      exact hk.congr (by evt [h] with h; rw [h]) (Ev.all rfl)
    · exact gv.turns rd t pos p st hx hp b i
  · intro r hr hd
    have h : s.Funded r d := ⟨rd, hd, hr⟩
    have gap (b) : r b - s.coin ≤ r b - s.δ/100000 := by unfold coin; wp s
    refine ⟨fun b i => (res.bill fit h b i).l2,
      fun t ht b z hz => (lead.sharp fit h t ht b z hz).mono (gap b), ?_⟩
    intro t ht b i
    have w := (res.spill fit h t ht b i).sub (lead.spill fit h t ht b i)
    apply (w.l2.mono (gap b)).congr
    exact Ev.all (sub_sub_sub_cancel_right ..)

end

/-! ## A deterministic linear representative of the convergent series

Clip each term with inlet and outlet frequency projections. Select
the inlet frequencies by an operator norm test on their score sublevel set.
At every standard term the domain includes all the significant frequencies,
so the term is unchanged in valuation. At infinite indices the test ensures
negligibility. Sum to an arbitrary polynomially growing cutoff.
-/

namespace Clip

variable (w : Window)

/-- Physical number of order m+c. -/
def base := |w.τ| * |w.cost|

def maxN := ⌊base w⌋₊

def stepFactor := |w.deck.w| ^ (1/1000 : ℝ)

/-- Frequency score defining the Inlet inequalities in valuation. -/
def score (u : Z 3) :=
  |lat u 0 - w.τ| + |w.deck.w| ^ (1/100 : ℝ) * ‖lat u‖

def box {D : ℕ} : Set (Z D) := {u | ‖lat u‖ ≤ base w ^ 2}

lemma box_finite {D : ℕ} : (box (D := D) w).Finite := by
  simpa only [sub_zero, box] using finite_lat (d := D) (base w ^ 2) 0

/-- Target operator norm cap for term n. -/
def cap (n : ℕ) (b : k.Pair) :=
  base w ^ (rank b * fund + 3) * stepFactor w ^ n

def proj {D : ℕ} (L : Set (Z D)) :
    Ax2 k (X D → ℂ) →ₗ[ℂ] Ax2 k (X D → ℂ) :=
  Lin.lm (f := fun d b i => project L (d b i))
    (.pi fun b => .pi fun i => (lm_lin _).comp ((Lin.id.app b).app i))

variable {w} (m : Kit w k) (n : ℕ)

/-- Term with coarse post-projection. -/
def filtered : Data k →ₗ[ℂ] Signals k :=
  proj (box w) ∘ₗ m.term n

/-- Test on the post-projected operator restricted to a set of input frequencies. -/
def Passes (L : Set (Z 3)) : Prop :=
  ∀ d : Data k,
    (∀ b i, OnModes L (d b i) ∧ ∀ x, ‖d b i x‖ ≤ 1) →
    ∀ b i x, ‖filtered m n d b i x‖ ≤ cap w n b

/-- In the coarse box, admit all input frequencies whose entire score
sublevel set passes. -/
def zone : Set (Z 3) :=
  {u | u ∈ box w ∧ Passes m n {v | score w v ≤ score w u}}

/-- Clipped term. -/
def cut : Data k →ₗ[ℂ] Signals k :=
  filtered m n ∘ₗ proj (zone m n)

lemma base_nn (w) : 0 ≤ base w := by unfold base; positivity

lemma step_nn (w) : 0 ≤ stepFactor w := by unfold stepFactor; positivity

lemma cap_nn (w n) (b : k.Pair) : 0 ≤ cap w n b := by
  have := base_nn w
  have := step_nn w
  unfold cap; positivity

lemma cut_boxed (d) (b i) : OnModes (box w) (cut m n d b i) :=
  OnModes.proj (box_finite w) _

lemma zone_finite : (zone m n).Finite :=
  (box_finite w).subset (fun _ h => h.1)

lemma passes_zone : Passes m n (zone m n) := by
  intro d hd
  by_cases h : (zone m n).Nonempty
  · obtain ⟨u, hu, le⟩ := Set.exists_max_image _ (score w) (zone_finite m n) h
    exact hu.2 d (fun b i => ⟨⟨(hd b i).1.smooth, fun v hv =>
      le v ((hd b i).1.supp hv)⟩, (hd b i).2⟩)
  have : d = 0 := funext fun b => funext fun i =>
    (hd b i).1.ext_zero (fun v hv => (h ⟨v, hv⟩).elim)
  rw [this, LinearMap.map_zero]
  simp [cap_nn]

end Clip
open Clip

/-- Deterministic solution, finite sum of the clipped terms. -/
public def Kit.limit {w : Window} (m : Kit w k) : Data k →ₗ[ℂ] Signals k :=
  ∑ j ∈ Finset.range (maxN w), cut m j

namespace Clip
variable {W : ℋ Window} (s : Scene W)

lemma base_mag : s.K.Mag (s.m+s.c) (base W) := by unfold base; dominance only [s.carrier, s.cost]

lemma step_mag : s.K.Mag (-s.coin) (stepFactor W) := by
  unfold stepFactor coin; dominance only [s.shutter]

lemma cap_mag (n : ℕ) (b : k.Pair) :
    s.K.Mag (s.rates s.ladder n b + 3*(s.m+s.c)) (cap W n b) := by
  unfold cap rates ladder
  dominance only [base_mag s, step_mag s, Ev.all (base_nn W)]

lemma mc_pos : 0 < s.m + s.c := by wp s

lemma count_mag : s.K.Mag (s.m+s.c) (Nat.cast (R := ℝ) (maxN W)) := by
  unfold maxN
  have h : Ev (|Nat.cast ⌊base W⌋₊ - base W| ≤ 1) := by
    apply Ev.all; intro; price [base_nn W]
  dominance only [h, mc_pos s, base_mag s]

/-! ### Standard indices -/

variable {s}

/-- Inlet frequencies form a score downset. -/
lemma down {j : ℋ ℝ} (hj : s.K.Bd (s.m - s.δ/100) j)
    {u : ℋ (Z 3)} (hu : Ev (score W u ≤ j)) :
    s.K.Bd (s.m - s.δ/100) (lat u 0 - W.τ) ∧ s.K.Bd s.m (lat u) := by
  unfold score at hu
  constructor <;> dominance! only [hu, hj, s.shutter]

lemma box_cut {f : ℋ Signal} (hf : s.strip.Band f) :
    s.K.VanishT (project (box W) f - f) := by
  apply Scale.RegT.vanish_project hf.reg
  intro u hu
  change Ev (‖lat u‖ ≤ _)
  have h : s.K.Bd (s.m+s.c) (lat u) := (hf.on_spec hu).cap.mono (by wp s)
  dominance only [h, base_mag s, mc_pos s]

variable {m : ℋ (Kit W k)} (fit : s.Fit m)
include fit

/-- At standard indices every inlet-sized sublevel passes. The cap pays
ample fixed costs on top of the ladder; its geometric decay matches the
per-step coin gain. -/
lemma passes {j : ℋ ℝ} (hj : s.K.Bd (s.m - s.δ/100) j) (n : ℕ) :
    Ev (Passes m n {u | score W u ≤ j}) := by
  refine Ev.forall_iff.mpr fun d => Ev.imp_iff.mpr fun h => ?_
  have hsup (b i) : s.K.SupT 0 (d b i) := by
    intro x; apply Scale.Bd.of_le
    evt [h] with h
    simpa using (h b i).2 x
  have hr (b i) : s.Inlet (d b i) := by
    have hb := h.mono fun h => (h b i).1
    refine ⟨OnModes.reg hb (fun k => ((hsup b i).fc k).modt) ?_, fun u hu => down hj ?_⟩
    · exact fun _ hu => (down hj hu).2.modt
    evt [hb, hu.ne_zero] with hb hu
    exact hb.supp hu
  have fund : s.Funded s.ladder d :=
    ⟨hr, fun b i => (hsup b i).l2.mono (ladder_nonneg s b), ladder_ramp s⟩
  refine Ev.forall_finite.mpr fun b => Ev.forall_finite.mpr fun i => ?_
  have c := fund.bill fit n b i
  refine Ev.forall_iff.mpr fun x => ?_
  change Ev (‖project (box W) (m.term n d b i) x‖ ≤ _)
  have e : s.K.Negl (project (box W) (m.term n d b i) x - m.term n d b i x) :=
    box_cut c.band x
  dominance only [c.sup x, e, cap_mag s n b, mc_pos s, Ev.all (cap_nn W n b)]

lemma zone_full (n : ℕ) {p : ℋ (X 3 → ℂ)} (hp : s.Inlet p) (u : ℋ (Z 3))
    (hu : s.K.Spec p u) : Ev (u ∈ zone m n) := by
  obtain ⟨ht, h⟩ := hp.spec u hu
  refine Ev.and ?_ (passes fit (j := score W u) ?_ n)
  · change Ev (‖lat u‖ ≤ _)
    dominance only [h, base_mag s, mc_pos s, s.cpos]
  · unfold score
    dominance! only [ht, h, s.shutter]

variable {d : ℋ (Data k)}

/-- At standard indices, clipping leaves the term unchanged in valuation. -/
lemma exact_clip (hd : s.Ready d) (n : ℕ) (b i) :
    s.K.VanishT (cut m n d b i - m.term n d b i) := by
  let p : ℋ (Data k) := proj (zone m n) d
  have hr : s.Ready p := fun b i => (hd b i).proj _
  -- Pre-projection only removes insignificant frequencies. Fund the
  -- difference at any level, for continuity of the term.
  have funds (a) : s.Funded (fun b => s.ladder b + a) (p - d) :=
    ⟨fun b i => (hr b i).sub (hd b i), fun b i => Scale.SupT.l2 fun x =>
      (hd b i).reg.vanish_project _ (zone_full fit n (hd b i)) x _, (ladder_ramp s).add _⟩
  have low : s.K.VanishT (m.term n (p - d) b i) := by
    intro x a
    have h := ((funds (a - s.ladder b + n*s.coin - 2*(s.m+s.c))).bill fit n b i).sup x
    exact h.mono (by unfold rates; price)
  -- Post-projection.
  have band := (hr.guide fit n _ hr.plain_lights b i).band
  intro x
  apply ((box_cut band x).add (low x)).congr
  evt []
  simp only [map_sub, Pi.sub_apply, sub_add_sub_cancel]
  rfl

omit fit

/-! ### Decay at all indices -/

lemma projected_input (hd : s.Ready d) :
    ∃ a, ∀ L : ℋ (Set (Z 3)), ∀ b i, s.K.SupT a (project L (d b i)) := by
  obtain ⟨r, hr⟩ := hd.exists_funded
  obtain ⟨p, hp⟩ := Finite.exists_le r
  refine ⟨p + 0 + (3 : ℕ) * s.m / 2, fun L b i => ?_⟩
  have h := hd b i
  have q := h.proj L
  refine Scale.L2T.sup ?_ q.reg s.mpos.le fun u hu => (q.spec u hu).2
  refine ((hr.cash b i).mono (hp b)).mult h.reg (Scale.fPoly_indicator L) (fun u _ => ?_)
  apply Scale.Bd.of_le
  evt []
  exact (norm_indicator_le_norm_self _ _).trans (by simp)

def Decay (s : Scene W) (m : ℋ (Kit W k)) (d : ℋ (Data k)) (a : ℝ) :=
  ∀ (j : ℕ) (n : ℋ ℕ), Ev (j ≤ n) → ∀ b i, s.K.SupT (a - j*s.coin) (cut m n d b i)

/-- Even for nonstandard n we can test on the data scaled down into
the unit ball, using a scaling factor independent of n. -/
lemma decay (hd : s.Ready d) (m : ℋ (Kit W k)) :
    ∃ a, Decay s m d a := by
  obtain ⟨p, hp⟩ := projected_input hd
  obtain ⟨l, hl⟩ := Finite.exists_le (s.ladder (k := k))
  refine ⟨p + 1 + l + 3*(s.m+s.c), fun j n hn b i x => ?_⟩
  let z : ℋ ℂ := Complex.ofReal (s.K.val ^ (-p-1))
  have hz : s.K.Mag (-p-1) z := by unfold z; dominance only
  have test : Ev (∀ b i, ∀ y, ‖proj (zone m n) (z • d) b i y‖ ≤ 1) := by
    refine Ev.forall_finite.mpr fun b => Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun y => ?_
    simp only [map_smul, Pi.smul_apply]
    change Ev (‖z • project _ _ _‖ ≤ 1)
    dominance only [hz, hp (zone m n) b i y]
  have hs : Ev (stepFactor W ≤ 1) := by dominance only [step_mag s, s.coin_pos]
  have pass : Ev (‖z • cut m n d b i x‖ ≤ cap W j b) := by
    evt [test, hn, hs] with t hn hs
    calc
      _ = ‖cut m n (z • d) b i x‖ := by rw [map_smul]; rfl
      _ ≤ cap W n b := passes_zone m n _ (fun b i =>
        ⟨OnModes.proj (zone_finite m n) _, t b i⟩) b i x
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (step_nn W) hs hn)
        (Real.rpow_nonneg (base_nn W) _)
  have mag := cap_mag s j b
  unfold rates at mag
  dominance only [mag, hz, pass, hl b]

/-! ### Summing -/

lemma expand {w : Window} (m : Kit w k) (d : Data k) (b i) :
    m.limit d b i = fun x => ∑ j ∈ Finset.range (maxN w), cut m j d b i x := by
  funext x
  simp only [Kit.limit, LinearMap.sum_apply, Finset.sum_apply]

lemma box_bdd (s : Scene W) (j : ℋ (Z 4)) (hj : Ev (j ∈ box W)) :
    s.K.Modt (lat j) := by
  change Ev (‖lat j‖ ≤ base W ^ 2) at hj
  dominance only [hj, base_mag s]

include fit in
lemma approx (hd : s.Ready d) {p} (hp : Decay s m d p) (J : ℕ) (b i) :
    s.K.SupT (s.m+s.c + (p - J*s.coin))
      (m.limit d b i - m.partialSum J d b i) := by
  have count : s.K.Bd (s.m+s.c) (Nat.cast (R := ℝ) (Finset.Ico J (maxN W)).card) := by
    simp only [Nat.card_Ico]
    apply clamp _ (count_mag s).1
    apply Ev.all; intro; price
  have enough : Ev (J ≤ maxN W) := by
    have : Ev ((J:ℝ) ≤ maxN W) := by
      dominance! only [count_mag s, mc_pos s, Ev.all (Nat.cast_nonneg (α := ℝ) (maxN W))]
    evt [this] with h; exact_mod_cast h
  intro x
  let a := s.m+s.c + (p - J*s.coin)
  have h : s.K.Bd a (∑ j ∈ Finset.range J, (cut m j d b i x - m.term j d b i x)) :=
    Scale.Bd.sum _ fun j _ => exact_clip fit hd j b i x a
  have t : s.K.Bd a (∑ j ∈ Finset.Ico J (maxN W), cut m j d b i x) :=
    count.hsum fun j hj => hp J j (hj.mono fun h => (Finset.mem_Ico.mp h).1) b i x
  apply (h.add t).congr
  evt [enough] with he
  simp only [Kit.partialSum, expand, Pi.sub_apply,
    Finset.sum_apply, Finset.sum_sub_distrib]
  rw [← Finset.sum_range_add_sum_Ico _ he]
  abel

end Clip

/-- If the component solvers and coefficients satisfy the required
hypotheses, we have a solution. -/
public theorem Fit.solved {W : ℋ Window} {s : Scene W} {m : ℋ (Kit W k)}
    (fit : s.Fit m) {d : ℋ (Data k)} (hd : s.Ready d) {v : ℋ (Signals k)}
    (thick : Ev (¬ W.Born → m.limit d = v)) (born : Ev (W.Born → m.term 0 d = v)) :
    s.Solved fund m.supply.M m.wire d (m.limit d) v := by
  obtain ⟨p, hp⟩ := decay hd m
  have sm : Ev (∀ b i, Test (m.limit d b i)) := by
    apply Ev.all
    intro _ b i
    rw [expand]
    exact Test.sum _ fun j _ => (cut_boxed ..).smooth
  refine solves fit (fun N => ⟨hd, ?_, ?_⟩) sm thick born
  · intro b i
    simp only [expand]
    refine Scale.RegT.finsetSum ?_ fun n _ =>
      OnModes.reg (Ev.all (cut_boxed ..))
        (fun k => ((hp 0 n (Ev.all (Nat.zero_le n)) b i).fc k).modt) (box_bdd s)
    simpa using (count_mag s).1.modt
  · intro a
    obtain ⟨j, hj⟩ := exists_nat_gt (max (N:ℝ) ((p+(s.m+s.c)-a)/s.coin))
    exact ⟨j, by price, fun b i => (approx fit hd hp (j+1) b i).mono (by price [s.coin_pos])⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene
