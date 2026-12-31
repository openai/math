module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePlant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantJournal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamAcc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPasteAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitCommands
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotNodes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPurifyTheorem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpaceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch

/-!
# From the beam plant to the machine

A certified oscillator program, without any further hypothesis on
the chosen tapes, gives a machine for the open-cut circuit. We give
it an arbitrary noise function (which does not enter here). This is
the rough part of the plant reduction: equations, regularity, and
the linear necessity test.

First we prove a **propagation** theorem. This is specific to the
circuit and is upstream of the full necessity test. The latter
is near the end of this file; it combines the propagation
(`AffineAppeal.take`, `AffineAppeal.cuts`) with a test high arc
derived by purification, using law/beam compatibility.

Then we build the **machine** and its regularity on the rough box
(`reg_bound`, `reg_metric`, `reg_outputs`). Its book, obtained
by pasting the plant journal, hosts entries with the bound correction
(low), the strong comparison part and remainder of the residual
source, and the actual high wave. All are regular. We restore the law
(all these entries are real; the metric corrections are invisible in
the patch readings used in the law). This gives the residual formula
`Ready.closed` when the external cuts too are solved.

Finally we prove **necessity**, again restoring the law, now using a
candidate high arc. The
conclusion of all these arguments is `machine_works`.

See Plant.2 (here e.g. no Floquet); sharper estimates when programming a
particular emission, reply etc. are done separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps

set_option autoImplicit false
noncomputable section
open scoped Accelerate FastAdditive

/-!
## Propagating a first-order test

Responsibility of the circuit in recovering necessity. The raw
first-order test from Beam is phrased as a cell-by-cell propagation;
here we use it on oscillator zones to show the test propagates across
oscillator cuts.

Main theorem here: `Appeal.follow`. Given a successful competing
high test (`BeamTest`) for a plant journal arc, suppose (cuts here
at live sockets):

* on open sockets, competitor incoming traces give admissible cut
  input arcs, agreeing at parameter zero with the actual inputs there;
* on external cuts they even match the actual inputs through first
  order in the past.

Then the take tests against the competitor hold on all cells (in
past). And cut returns match cut inputs through first order on the
past. Proof:

* Trial: given through-first-order match at inputs on open sockets,
  propagate.
* Appeal: do this in the supply zones with a second run entirely
  fed by the competitor on open sockets. By oscillator stability,
  therefore, actual bank cut inputs would also match. Repeat with
  bank actually plugged, to get DAC cuts too.
* Thus propagate on the original run.

We also develop the external-arc interface for an affine competitor;
in that case it is enough to check the pricing of its slope and the
external slope data, if the plant at the base is solved and competitor
there is its high field.
-/

open scoped CircuitArithmetic

section
open Fifth

/-! ## Through-first-order matching of traces -/

def LinEq (u v : ℋ (ℝ → HTrace)) : Prop :=
  ∀ i ∈ ({0, 1} : Set ℤ), K.TrSimilar (K.pcoeff .arc u i) (K.pcoeff .arc v i)

namespace LinEq

variable {u v w : ℋ (ℝ → HTrace)}

theorem symm (h : LinEq u v) : LinEq v u := fun _ hi => (h _ hi).symm
theorem trans (h : LinEq u v) (k : LinEq v w) : LinEq u w :=
  fun _ hi => (h _ hi).trans (k _ hi)

theorem of_similar (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.TrSimilar (u t) (v t)) :
    LinEq u v := fun _ _ => .pcoeff (m := .arc) (u := u) (v := v) h _

theorem of_eq (h : Ev (u = v)) : LinEq u v :=
  of_similar fun _ _ => .of_eq (h.mono fun h => congrFun h _)

theorem congr {u' v' : ℋ (ℝ → HTrace)} (h : LinEq u v)
    (hu : Ev (u = u')) (hv : Ev (v = v')) : LinEq u' v' :=
  (of_eq hu).symm.trans (h.trans (of_eq hv))

theorem smul (h : LinEq u v) {x : ℋ ℝ} (hx : K.Modt x) :
    LinEq (fun t => x • u t) (fun t => x • v t) := by
  intro i hi
  simp only [Scale.pcoeff_smul]
  exact (h _ hi).smul hx

theorem coeff_base (hu : K.TrPlots .arc u) :
    K.TrSimilar (K.pcoeff .arc u 0) (u 0) := fun n x => by
  simp only [Pi.sub_apply, Scale.pcoeff_apply]
  exact (hu n x).pcoeff_zero

variable {a c : ℝ} {t : ℋ ℝ}
  (plot : K.TrPlots .arc (fun t => u t - v t))
  (size : ∀ t : ℋ ℝ, K.Bd 0 t → K.TrPays c (u t - v t))

include plot

theorem zero_iff : K.TrSimilar (K.pcoeff .arc u 0) (K.pcoeff .arc v 0) ↔
    K.TrSimilar (u 0) (v 0) := by
  have q := coeff_base plot
  simp only [Scale.pcoeff_sub] at q
  exact ⟨fun h => h.vanish.of_similar q, fun h => h.vanish.of_similar q.symm⟩

section
include size

theorem small (base : K.TrSimilar (u 0) (v 0))
    (ha : a ≤ 0) (ht : K.Bd a t) : K.TrPays (c-a) (u t - v t) := by
  have k : K.TrPays (c-a) (u t - v t - (u 0 - v 0)) := fun n x => by
    rw [neg_sub, sub_eq_neg_add]
    exact (plot n x).lip (fun s hs => size s hs n x)
      (ht.mono ha) Scale.Bd.zero (by simpa only [sub_zero])
  simpa only [sub_add_cancel] using k.add (base.vanish.pays _)

theorem quadratic (h : LinEq u v) (ha : a ≤ 0) (ht : K.Bd a t) :
    K.TrPays (c-2*a) (u t - v t) := by
  have h0 := ((zero_iff plot).mp (h _ (Set.mem_insert _ _))).vanish
  have h1 : K.TrVanish (K.pcoeff .arc (fun t => u t - v t) 1) := by
    simp only [Scale.pcoeff_sub]
    exact (h _ (by simp)).vanish
  have k : K.TrPays (c-2*a)
      (u t - v t - (u 0 - v 0) - t • K.pcoeff .arc (fun t => u t - v t) 1) := fun n x => by
    rw [neg_sub, sub_eq_neg_add]
    simp only [Pi.sub_apply, Pi.smul_apply, Scale.pcoeff_apply]
    exact (plot n x).linear (fun s hs => size s hs n x) ht ha
  simpa only [sub_add_cancel] using
    (k.add ((h1.smul ht.modt).pays _)).add (h0.pays _)
end

theorem of_quadratic (base : K.TrSimilar (u 0) (v 0)) (a c : ℝ)
    (q : ∀ r ≤ a, K.TrPays (c-2*r) (u (K.val ^ r) - v (K.val ^ r))) :
    LinEq u v := by
  rintro i (rfl | hi)
  · exact (zero_iff plot).mpr base
  obtain rfl := Set.mem_singleton_iff.mp hi
  suffices h : K.TrVanish (K.pcoeff .arc (fun t => u t - v t) 1) by
    simp only [Scale.pcoeff_sub] at h
    exact h
  intro n x
  have k := (plot n x).pcoeff_one_of_linear (x := 0) a (-c) fun r hr => by
    simp only [smul_zero, sub_zero]
    rw [← sub_eq_neg_add, ← neg_sub]
    exact ((q r hr).sub (base.vanish.pays _)) n x
  simp only [sub_zero] at k
  simp only [Scale.pcoeff_apply]
  exact k

end LinEq

variable [Epoch]

/-- Trace arcs agree through first order on epochs in the past. -/
def Follows (u v : ℋ (ℝ → Fifth.Tape)) : Prop :=
  ∀ n : ℋ ℤ, K.Past (mark n) → LinEq (fun t => u t n) (fun t => v t n)

namespace Follows
variable {u v w : ℋ (ℝ → Fifth.Tape)}

theorem symm (h : Follows u v) : Follows v u := fun n p => (h n p).symm
theorem trans (h : Follows u v) (k : Follows v w) : Follows u w :=
  fun n p => (h n p).trans (k n p)

theorem of_similar (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.TSimilar (u t) (v t)) :
    Follows u v := fun n _ => .of_similar fun t ht => h t ht n

theorem of_eq (h : Ev (u = v)) : Follows u v :=
  of_similar fun _ _ => .of_eq (h.mono fun h => congrFun h _)

theorem congr {u' v' : ℋ (ℝ → Fifth.Tape)} (h : Follows u v)
    (hu : Ev (u = u')) (hv : Ev (v = v')) : Follows u' v' :=
  (of_eq hu).symm.trans (h.trans (of_eq hv))

end Follows

private theorem wc_top [Ladder] (z : Zone) : z.wcap 0.051 := by
  have a : FineCap 0.051 := ⟨by shop, le_rfl⟩
  have b : BeamCap 0.051 := ⟨by shop, le_rfl⟩
  cases z <;> assumption

private theorem back {n i : ℋ ℤ} (pn : K.Past (mark n)) (hi : Ev (i ≤ n)) :
    K.Past (mark i) := by
  obtain ⟨c, hc, hn⟩ := pn
  exact ⟨c, hc, (hi.and hn).mono fun ⟨h, k⟩ => (mark_strictMono.monotone h).trans k⟩

/-- Use stability to first order, for a plotted family of executions.

Across the oscillator cuts assume mismatch vanishes through first
order on the past, i.e. we `stitch`. Deduce the same for the
discrepancy with W. Test on tiny arc inputs and use `cert.stable`:
close globally and mismatch quadratically small through any past
epoch, hence discrepancy also quadratically small there.
-/
theorem stable_arc [Ladder] {z : Zone} {W : ℋ Witness} {r : ℋ (ℝ → Run)}
    (cert : PlugCert z layout W)
    (e : ∀ t : ℋ ℝ, K.Bd 0 t → PrePlug z layout W (r t))
    (p : RunPlots .arc r)
    (base : Plugged z layout W (r 0))
    (stitch : ∀ s : ℋ Socket, CutOf z layout s →
      Follows (fun t => (r t).take s) (fun t => (r t).give s))
    {s : ℋ Socket} (hs : CutOf z layout s) :
    Follows (fun t => (r t).take s) (fun t => W (r t).lf s) := by
  have plot (s : ℋ Socket) (hs : CutOf z layout s) :
      K.TPlots .arc (fun t => (r t).take s - W (r t).lf s) :=
    (p.take hs.gives).sub (cert.plots (m := .arc) (fun t ht => (e t ht).good) p.lf s hs)
  intro n pn
  refine LinEq.of_quadratic (plot s hs n) (base s hs n) (-2*b) (-runBudget-b) ?_
  intro a ha
  have ha0 : a ≤ 0 := by shop [ha]
  have ht := (K.pow_mag a).1
  rw [sub_right_comm _ b]
  refine cert.stable (e _ (ht.mono ha0)) ?_ n _ (by shop [ha]) ?_ s hs n (Ev.all le_rfl)
  · intro u hu i
    have sz (t : ℋ ℝ) (ht : K.Bd 0 t) :=
      ((e t ht).exec.take hu.gives).pays.sub
        ((cert.ok (wc_top z) (e t ht).good u hu).pays.mono (by shop))
    exact (LinEq.small (u := fun t => (r t).take u i) (v := fun t => W (r t).lf u i)
      (plot u hu i) (fun t k => sz t k i) (base u hu i) ha0 ht).mono (by shop [ha])
  · intro u hu i hi
    refine LinEq.quadratic (u := fun t => (r t).take u i) (v := fun t => (r t).give u i)
      (((p.take hu.gives).sub (p.give hu.gives)) i) ?_ (stitch u hu i (back pn hi)) ha0 ht
    intro t k
    have E := (e t k).exec
    exact ((E.take hu.gives).pays.sub (E.give hu.gives).pays) i

/-! ## Tracing through a test on a group of zones -/

/-- Reading off incoming tape of a competitor. -/
def wanted [Cur] (s : Socket) (e : Entry) : Fifth.Tape := fun n =>
  s.priced ((Cell.gate (layout.recv s).1 n).take e (layout.recv s).2)

/-- A run arc with through-first-order transport against competitor h
on each (non-exit) cell in zones P. -/
structure Trial (P : Zone → Prop) (r : ℋ (ℝ → Run))
    (h : ℋ (ℝ → Entry)) : Prop where
  exec (t : ℋ ℝ) : K.Bd 0 t → Exec 0.051 (r t)
  step (c : ℋ Cell) : Ev c.Ok → Ev (P c.zone) → Ev (¬ c.Exits) → K.Past (mark c.outEp) →
    Cell.TakeTest c (fun t => (r t).journal c .act) h →
    Cell.GiveTest c (fun t => (r t).journal c .act) h

omit [Epoch] in
private theorem trace_coeff [Cur] (L : Entry → Feed) (hl : IsLinearMap ℂ L)
    (i : Addr) (u : ℝ → Entry) (k : ℤ) :
    L (K.pcoeff .arc u k) i = K.pcoeff .arc (fun t => L (u t) i) k := by
  have a : K.pcoeff .arc (fun t => L (u t)) k = L (K.pcoeff .arc u k) :=
    K.pcoeff_map _ _ _ ((hl.mk' _).restrictScalars ℝ)
  rw [← a, Scale.pcoeff_apply]

def Reads (r : ℋ (ℝ → Run)) (h : ℋ (ℝ → Entry)) (c : ℋ Cell) : Prop :=
  K.Past (mark c.ep) → ∀ i : ℋ Addr, Ev (i ∈ c.inputs) →
    LinEq (fun t => c.take ((r t).journal c .act) i) (fun t => c.take (h t) i)

namespace Trial
variable {P : Zone → Prop} {r : ℋ (ℝ → Run)} {h : ℋ (ℝ → Entry)}
    {c d : ℋ Cell} {i j : ℋ Addr} {g : ℋ Gate}
    (q : Trial P r h)

theorem test (a : Reads r h c) (hp : K.Past (mark c.ep)) :
    Cell.TakeTest c (fun t => (r t).journal c .act) h :=
  fun _ hk i hi =>
    (a hp i hi _ hk).congr
      (Ev.all (trace_coeff _ (Cell.take_linear _) _ _ _).symm)
      (Ev.all (trace_coeff _ (Cell.take_linear _) _ _ _).symm)

private theorem congr (a : Reads r h c) (e : Ev (c = d)) : Reads r h d := by
  intro hp i hi
  have hp' : K.Past (mark c.ep) := back hp (e.mono fun h => by rw [h])
  have hi' : Ev (i ∈ c.inputs) := by evt [e, hi]; rwa [e]
  refine (a hp' i hi').congr ?_ ?_ <;> evt [e] <;> rw [e]

variable [Powered]
include q

theorem edge (a : Reads r h c) (z : Ev (P c.zone))
    (e : Ev (c.Edge i d j)) (hp : K.Past (mark d.ep)) :
    LinEq (fun t => c.give ((r t).journal c .act) i) (fun t => d.take (h t) j) := by
  have hc := e.mono fun e => e.src
  have he := e.mono fun e => e.alive
  have hi := e.mono fun e => e.slot
  have hp' : K.Past (mark c.outEp) := back hp (e.mono fun e => e.epoch.le)
  have k := q.step c hc z he hp' (test a (Cell.earlier_epoch hc .test (fun _ => hp') rfl))
  have k' : LinEq (fun t => c.give ((r t).journal c .act) i) (fun t => c.give (h t) i) :=
    fun _ hm => (k _ hm i hi).congr
      (Ev.all (trace_coeff _ (Cell.give_linear _) _ _ _))
      (Ev.all (trace_coeff _ (Cell.give_linear _) _ _ _))
  refine k'.congr (Ev.all rfl) ?_
  have G := Cell.give_next hc he hi
  evt [G, e]
  funext
  rw [G, e.next, e.nextSlot]

theorem leg (hc : Ev c.Ok) (z : Ev (P c.zone)) (a : Reads r h c.root) :
    Reads r h c := by
  by_cases hl : Ev (c.leg = none)
  · exact congr a (hl.mono Cell.root_eq)
  replace hl : Ev (c.leg ≠ none) := Ev.not_iff.mpr hl
  intro hp i hi
  refine LinEq.trans ?_ (q.edge a z (Cell.edge_root hc hl hi) hp)
  exact .of_similar fun t ht => (((q.exec t ht).journal_leg hc hl).1 i hi).symm

theorem gate (hg : OnBoard g)
    (take : ∀ i : ℋ Addr, Ev (i ∈ g.ins) →
      Follows (fun t => (r t).take (g.consumes i))
        (fun t => wanted (g.consumes i) (h t))) (n : ℋ ℤ) :
    Reads r h (Cell.gate g n) := by
  intro hp i hi
  have hi' : Ev (i ∈ g.ins) := by
    evt [hi, (over_gate hg n).inputs] with hi e
    rwa [← e]
  have raw := (hg.consumes hi').core_raw
  refine LinEq.trans (v := fun t => (g.consumes i).raw ((r t).take (g.consumes i) n)) ?_ ?_
  · exact .of_similar fun t ht => (q.exec t ht).journal_socket_take hg hi' n
  refine ((take i hi' n hp).smul raw.modt).congr (Ev.all rfl) ?_
  evt [hg.recv hi'] with e
  funext t
  change (g.consumes i).raw (wanted (g.consumes i) (h t) n) = _
  rw [wanted, Socket.core_raw_priced, e]

private theorem flight (hg : OnBoard g) (z : Ev (P g.zone)) (n : ℋ ℤ)
    (a : Reads r h (Cell.gate g n)) (hi : Ev (i ∈ g.outs))
    (e : Ev ((Cell.flight (g.port i) n).Edge i d j)) (hp : K.Past (mark d.ep)) :
    LinEq (fun t => (Cell.flight (g.port i) n).give
      ((r t).journal (Cell.flight (g.port i) n) .act) i) (fun t => d.take (h t) j) := by
  have o := over_flight hg hi n
  have z' : Ev (P (Cell.flight (g.port i) n).zone) := by
    evt [z, o.zone] with z eq
    rwa [eq]
  exact q.edge (q.leg o.ok z' a) z' e hp

theorem link (hg : OnBoard g) (z : Ev (P g.zone))
    (a : ∀ n : ℋ ℤ, Reads r h (Cell.gate g n))
    (hi : Ev (i ∈ g.links)) :
    Follows (fun t => (r t).give (g.sends i)) (fun t => wanted (g.sends i) (h t)) := by
  have hs := hg.sends hi
  obtain ⟨hg', hj, e⟩ := hs.recv
  have ho : Ev (i ∈ g.outs) := hi.mono fun h => (Finset.mem_filter.mp h).1
  intro m hp
  let n : ℋ ℤ := m - g.shift i
  have edge : Ev ((Cell.flight (g.port i) n).Edge i
      (Cell.gate (layout.recv (g.sends i)).1 m) (layout.recv (g.sends i)).2) := by
    convert edge_link hg hi hg' hj (e.mono Eq.symm) n using 1
    simp only [n, sub_add_cancel]
  have k := (q.flight hg z n (a n) ho edge hp).smul hs.core_priced.modt
  refine LinEq.trans ?_ k
  refine .of_similar fun t ht => ?_
  have x := hs.core_sim_priced ((q.exec t ht).journal_socket_give hg hi n)
  simp only [Socket.core_priced_raw, n, sub_add_cancel] at x
  exact x.symm

/-- In an initial segment of zones, propagate matches with the
competitor from open-socket takes to all takes and gives. -/
theorem across (init : Initial P)
    (openCuts : ∀ s : ℋ Socket, OpenSocket s →
      Follows (fun t => (r t).take s) (fun t => wanted s (h t))) :
    ∀ s : ℋ Socket, Live s → Ev (P s.zone) →
      Follows (fun t => (r t).take s) (fun t => wanted s (h t)) ∧
      Follows (fun t => (r t).give s) (fun t => wanted s (h t)) := by
  refine propagate init
    (fun s => Follows (fun t => (r t).take s) (fun t => wanted s (h t)))
    (fun s => Follows (fun t => (r t).give s) (fun t => wanted s (h t)))
    ?_ (fun s _ ho => openCuts s ho) ?_ ?_
  · intro s s' a e
    refine a.congr ?_ ?_ <;> evt [e] <;> rw [e]
  · intro g z hg take i hi
    exact q.link hg z (q.gate hg take) hi
  · intro s hs closed a
    refine Follows.trans ?_ a
    exact .of_similar fun t ht => (q.exec t ht).join hs closed

omit q in
theorem takeTest (q : Trial (fun _ => True) r h)
    (take : ∀ s : ℋ Socket, Live s →
      Follows (fun t => (r t).take s) (fun t => wanted s (h t)))
    (c : ℋ Cell) (hc : Ev c.Ok) (hp : K.Past (mark c.ep)) :
    Cell.TakeTest c (fun t => (r t).journal c .act) h := by
  have gate {g : ℋ Gate} (hg : OnBoard g) :=
    q.gate hg fun i hi => take _ (hg.consumes hi)
  refine test (q.leg hc (Ev.all trivial) ?_) hp
  rcases over_cases hc with ⟨g, hg⟩ | ⟨k, hk⟩
  · exact congr (gate hg.gate _) (hg.root_eq.mono Eq.symm)
  · refine congr ?_ (hk.root_eq.mono Eq.symm)
    intro _ j hj
    have hj' : Ev (j ∈ c.root.inputs) := by
      evt [hk.root_eq, hj] with e hj
      rwa [e]
    obtain ⟨g, i, p⟩ := hk.printer hj'
    refine LinEq.trans ?_ (q.flight p.gate (Ev.all trivial) _ (gate p.gate _)
      p.output (p.edge _) hp)
    exact .of_similar fun t ht => ((q.exec t ht).journal_print p _).symm

end Trial

/-! ## Alternate runs at the supplies -/

/-- Admissible input arc at a socket: admissible tape values, plot,
actual input as base, agreement through first order in the past with
the competitor's trace. -/
structure Faithful (r : ℋ Run) (h : ℋ (ℝ → Entry)) (s : ℋ Socket)
    (u : ℋ (ℝ → Fifth.Tape)) : Prop where
  ok (t : ℋ ℝ) : K.Bd 0 t → TapeOK 0.051 (-cutBudget) (u t)
  plot : K.TPlots .arc u
  base : K.TSimilar (u 0) (r.take s)
  follows : Follows u (fun t => wanted s (h t))

/-- Competitor passing `BeamTest` against a plant journal.
The wanted arcs themselves must be admissible as inputs at open sockets,
with base match. -/
structure Appeal (W : ℋ Witness) (f : ℋ (ℝ → LF))
    (d : ℋ (ℝ → Cuts)) (h : ℋ (ℝ → Entry)) : Prop where
  disk (t : ℋ ℝ) : K.Bd 0 t → PlantOK 0.051 W (f t) (d t)
  test : BeamTest 0.051 f (fun t => (plantRun W (f t) (d t)).journal) h
  controls (s : ℋ Socket) : OpenSocket s →
    Faithful (plantRun W (f 0) (d 0)) h s (fun t => wanted s (h t))

private theorem Faithful.congr {r : ℋ Run} {g : ℋ (ℝ → Entry)} {s : ℋ Socket}
    {u u' : ℋ (ℝ → Fifth.Tape)} (h : Faithful r g s u) (e : Ev (u = u')) :
    Faithful r g s u' where
  ok t ht := (h.ok t ht).congr (e.mono fun e => congrFun e _)
  plot := h.plot.congr fun _ _ => e.mono fun e => congrFun e _
  base := h.base.congr (e.mono fun e => congrFun e _) (Ev.all rfl)
  follows := h.follows.congr e (Ev.all rfl)

namespace Appeal

variable [Powered] {z : Zone} {W : ℋ Witness} {f : ℋ (ℝ → LF)}
    {d : ℋ (ℝ → Cuts)} {h : ℋ (ℝ → Entry)}
    {s : ℋ Socket} (a : Appeal W f d h)
include a

/-- At one oscillator stage: if we can inject faithful arcs, respecting
lower supply plugs exactly, the actual witness follows too. -/
private theorem stage (hz : z.Supply) (cut : ℋ (ℝ → Socket → Fifth.Tape))
    (good : ∀ s : ℋ Socket, OpenSocket s →
      Faithful (plantRun W (f 0) (d 0)) h s (fun t => cut t s))
    (lower : z = .dac → ∀ s : ℋ Socket, CutOf .bank layout s →
      Ev (∀ t, cut t s = W (f t) s)) (hs : CutOf z layout s) :
    Follows (fun t => W (f t) s) (fun t => wanted s (h t)) := by
  let r : ℋ (ℝ → Run) := fun t => fire (f t) (cut t)
  have inp (t : ℋ ℝ) (ht : K.Bd 0 t) : InputOK 0.051 (f t) (cut t) :=
    ⟨(a.disk t ht).cap, (a.disk t ht).disk_input.good, fun ho => (good _ ho).ok t ht⟩
  have exec (t : ℋ ℝ) (ht : K.Bd 0 t) : Exec 0.051 (r t) :=
    Firing.exec (inp t ht)
  have take (s : ℋ Socket) (ho : OpenSocket s) : Ev (∀ t, (r t).take s = cut t s) :=
    ho.2.mono fun ho _ => take_fire _ _ _ ho
  have faithful (s : ℋ Socket) (ho : OpenSocket s) :
      Faithful (plantRun W (f 0) (d 0)) h s (fun t => (r t).take s) :=
    (good _ ho).congr ((take _ ho).mono fun e => (funext e).symm)
  have plot : RunPlots .arc r :=
    Firing.fire_plots (m := .arc) inp a.test.plot fun _ ho => (good _ ho).plot

  -- Propagate on both bank and DAC.
  have q : Trial Zone.Supply r h :=
    ⟨exec, fun c hc z he hp => a.test.give_supply hc he hp z
      (z := fun t => (r t).journal c)
      ⟨fun t ht => (exec t ht).computed hc, plot.journal_cell exec hc⟩⟩
  have stitch (s : ℋ Socket) (hs : CutOf z layout s) :
      Follows (fun t => (r t).take s) (fun t => (r t).give s) := by
    have both := q.across .supply (fun _ ho => (faithful _ ho).follows)
      s hs.gives (Ev.mono hs fun e => e.2.2.symm ▸ hz)
    exact both.1.trans both.2.symm

  -- Apply stability.
  suffices back : Follows (fun t => (r t).take s) (fun t => W (f t) s) from
    back.symm.trans (faithful _ (hs.openSocket .all)).follows
  refine stable_arc (W := W) (z := z) (r := r) ?_ ?_ plot ?_ stitch hs
  · have c := (a.disk 0 .zero).cert
    rcases hz with rfl | rfl
    · exact c.bank
    · exact c.dac
  · intro t ht
    refine ⟨exec t ht, ?_, fun d s hs => Scale.TSimilar.of_eq ?_⟩
    · rcases hz with rfl | rfl
      · exact (a.disk t ht).disk_bank
      · exact (a.disk t ht).disk_dac
    · evt [take _ (hs.openSocket .all), lower d _ hs] with e l
      exact (e _).trans (l _)
  · exact fun s hs => (faithful _ (hs.openSocket .all)).base.trans
      (.of_eq ((take_plug hz hs).mono fun e => e _ _ _))

/-- Through bank, then through DAC. -/
theorem supplies (hz : z.Supply) (hs : CutOf z layout s) :
    Follows (fun t => (plantRun W (f t) (d t)).take s) (fun t => wanted s (h t)) := by
  refine Follows.trans (.of_eq ((take_plug hz hs).mono fun e => funext fun _ => e _ _ _)) ?_
  have lower (s : ℋ Socket) (hs : CutOf .bank layout s) :
      Follows (fun t => W (f t) s) (fun t => wanted s (h t)) :=
    a.stage (.inl rfl) (fun t s => wanted s (h t)) a.controls (by simp) hs
  -- Now repeat with bank plugged.
  refine a.stage hz (fun t s => if s.zone = .bank then W (f t) s else wanted s (h t))
    ?_ (fun _ _ hs => Ev.mono hs fun hs _ => ite_eq_left hs.2.2) hs
  intro s ho
  by_cases e : Ev (s.zone = .bank)
  case neg =>
    exact (a.controls s ho).congr ((Ev.not_iff.mpr e).mono fun ne =>
      funext fun _ => (ite_eq_right ne).symm)
  have cut : CutOf .bank layout s := by
    evt [e, ho.1, ho.2] with e l o
    exact ⟨l, o.resolve_right (by rw [e]; simp), e⟩
  refine Faithful.congr (u := fun t => W (f t) s) ?_
    (e.mono fun e => funext fun _ => (ite_eq_left e).symm)
  have lf := fun t ht => (a.disk t ht).disk_bank
  have cert := (a.disk 0 .zero).cert.bank
  exact
    { ok := fun t ht => (cert.ok (wc_top _) (lf t ht) _ cut).mono le_rfl (by shop)
      plot := cert.plots (m := .arc) lf a.test.plot _ cut
      base := .of_eq ((take_plug (.inl rfl) cut).mono fun e => (e _ _ _).symm)
      follows := lower _ cut }

/-- Revisiting all cells on the actual arc. -/
theorem follow
    (jack_in : ∀ i : ℋ Bus.Out, Ev (used i) →
      Follows (fun t => (plantRun W (f t) (d t)).take (jack i))
        (fun t => wanted (jack i) (h t))) :
    (∀ c : ℋ Cell, Ev c.Ok → K.Past (mark c.ep) →
      Cell.TakeTest c (fun t => (plantRun W (f t) (d t)).journal c .act) h) ∧
    (∀ s : ℋ Socket, Live s →
      Follows (fun t => (plantRun W (f t) (d t)).take s)
        (fun t => (plantRun W (f t) (d t)).give s)) := by
  have q : Trial (fun _ => True) (fun t => plantRun W (f t) (d t)) h :=
    ⟨fun t ht => (a.disk t ht).disk_exec, fun _ hc _ => a.test.give hc⟩
  have base (s : ℋ Socket) (ho : OpenSocket s) :
      Follows (fun t => (plantRun W (f t) (d t)).take s) (fun t => wanted s (h t)) := by
    rcases open_cases ho with b | d | ⟨i, hi, e⟩
    · exact a.supplies (.inl rfl) b
    · exact a.supplies (.inr rfl) d
    · refine (jack_in i hi).congr ?_ ?_ <;> evt [e] <;> rw [e]
  have both (s : ℋ Socket) (hs : Live s) :=
    q.across .all base s hs (Ev.all trivial)
  exact ⟨q.takeTest (fun s hs => (both s hs).1),
    fun s hs => (both s hs).1.trans (both s hs).2.symm⟩

end Appeal

/-! ## The solved base point -/

variable [Powered]

theorem joined {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts}
    (ok : PlantOK x W f d) (solve : Cuts.Similar d (plantRun W f d).reply) :
    Matches (fun c => (plantRun W f d).journal c .act) := by
  apply ok.disk_exec.journal_matches
  intro s hs
  by_cases p : Ev (∃ i, used i ∧ s = jack i)
  · obtain ⟨i, h⟩ := Ev.exists_iff.mp p
    obtain ⟨hi, e⟩ := Ev.and_iff.mp h
    refine ((solve i).smul (K.pow_mag (-derating)).1.modt).congr ?_ ?_
    · evt [take_jack hi, e] with h e
      rw [e, h]
    · evt [hi, e]
      rw [e, Run.reply, ite_eq_left hi, circuit_cancel]
  · exact ok.disk_join hs (Ev.not_iff.mpr p)

private theorem recv_inputs {s : ℋ Socket} (hs : Live s) (n : ℋ ℤ) :
    Ev (Cell.gate (layout.recv s).1 n).Ok ∧
    Ev ((layout.recv s).2 ∈ (Cell.gate (layout.recv s).1 n).slots) := by
  obtain ⟨hg, hi, -⟩ := hs.recv
  refine ⟨(over_gate hg n).ok, ?_⟩
  evt [hi, (over_gate hg n).inputs] with hi e
  apply Cell.inputs_sub
  rwa [← e] at hi

theorem solved_wanted {x : ℝ} {r : ℋ Run} {s : ℋ Socket}
    (ex : Exec x r) (m : Matches (fun c => r.journal c .act)) (hs : Live s) :
    K.TSimilar (r.take s) (wanted s (pastePage r.journal .act)) := by
  intro n
  obtain ⟨hc, hi⟩ := recv_inputs hs n
  obtain ⟨hg, hj, e⟩ := hs.recv
  refine hs.core_bridge.mp ?_
  refine Scale.TrSimilar.trans ?_ (ex.logged.take m hc _ hi).symm
  refine (ex.journal_socket_take hg hj n).symm.congr ?_ (Ev.all rfl)
  evt [e]
  rw [e]

/-! ## Affine competitor -/

open scoped Classical

/-- External-trace vector of an entry (in external prices). -/
def external [Cur] (e : Entry) : Cuts := fun i =>
  if used i then K.val ^ derating • wanted (jack i) e else 0

omit [Powered] in
private theorem wanted_affine [Cur] (s : Socket) (e w : Entry) (t r : ℝ) :
    wanted s (e + t • r • w) = wanted s e + t • r • wanted s w := by
  funext n
  let c := Cell.gate (layout.recv s).1 n
  let L := (c.take_linear.mk' _).restrictScalars ℝ
  have m : c.take (e + t • r • w) = c.take e + t • r • c.take w :=
    show L _ = L e + t • r • L w from by rw [map_add, map_smul, map_smul]
  dsimp only [c] at m
  simp only [wanted, Socket.priced, m, Pi.add_apply, Pi.smul_apply, smul_add]
  rw [smul_comm (K.val ^ s.price) t, smul_comm (K.val ^ s.price) r]

def Receivable (x c : ℝ) (e : ℋ Entry) : Prop :=
  ∀ s : ℋ Socket, Live s → TapeOK x c (wanted s e)

theorem Receivable.of_env {x b : ℝ} {e : ℋ Entry} (hx : BeamCap x)
    (env : (workV 20).Env carrier x b e) (real : EntryReal (workV 20) e) :
    Receivable x (-b-0.001-s^2) e := by
  intro s hs n
  obtain ⟨hc, hi⟩ := recv_inputs hs n
  exact (TraceOK.smul ⟨Cell.take_safe20 hc hx env _ hi, Cell.take_real20 hc real _ hi⟩
    hs.core_priced)

theorem Receivable.external_ok {x c : ℝ} {e : ℋ Entry} (h : Receivable x c e) :
    Cuts.OK x (c-derating) (external e) := by
  intro i
  by_cases hi : Ev (used i)
  · refine ((h _ (open_jack hi).1).smul (K.pow_mag derating).1).congr ?_
    evt [hi]
    rw [external, ite_eq_left hi]
  · refine TapeOK.zero.congr ?_
    evt [Ev.not_iff.mpr hi] with hi
    rw [external, ite_eq_right hi]

/-- Setup for the propagation test with solved base point and affine
competitor. For appeal conditions on cuts it suffices to know:

* base and slope traces admissible (slope within cost-zero bound);
* tangent at external cuts agrees with competitor slope, i.e. cuts d
  vary as the competitor says they should.
-/
structure AffineAppeal (W : ℋ Witness) (f : ℋ (ℝ → LF))
    (d : ℋ (ℝ → Cuts)) (h : ℋ (ℝ → Entry)) (w : ℋ Entry) (r : ℋ ℝ) : Prop where
  disk (t : ℋ ℝ) : K.Bd 0 t → PlantOK 0.051 W (f t) (d t)
  solve : Cuts.Similar (d 0) (plantRun W (f 0) (d 0)).reply
  plots : Cuts.Plots d
  test : BeamTest 0.051 f (fun t => (plantRun W (f t) (d t)).journal) h
  based : Ev (h 0 = pastePage (plantRun W (f 0) (d 0)).journal .act)
  seed : ∃ c, Receivable 0.051 c (h 0)
  slope (s : ℋ Socket) : Live s → TapeOK 0.051 0 (r • wanted s w)
  affine : Ev (∀ t, h t = h 0 + t • r • w)
  tangent : Cuts.Sync .here (K.pcoeff .arc d 1) (r • external w)

namespace AffineAppeal

variable {W : ℋ Witness} {f : ℋ (ℝ → LF)}
    {d : ℋ (ℝ → Cuts)} {h : ℋ (ℝ → Entry)} {w : ℋ Entry} {r : ℋ ℝ}
    {s : ℋ Socket} (a : AffineAppeal W f d h w r)
include a

private theorem start (hs : Live s) :
    K.TSimilar ((plantRun W (f 0) (d 0)).take s) (wanted s (h 0)) := by
  have ok := a.disk 0 .zero
  refine (solved_wanted ok.disk_exec (joined ok a.solve) hs).congr (Ev.all rfl) ?_
  evt [a.based] with b
  rw [b]

omit [Powered] in
private theorem line (s : ℋ Socket) :
    Ev (∀ t, wanted s (h t) = wanted s (h 0) + t • r • wanted s w) := by
  evt [a.affine] with e
  intro t
  rw [e t, wanted_affine]

omit [Powered] in
private theorem plot (hs : Live s) :
    K.TPlots .arc (fun t => wanted s (h t)) := by
  obtain ⟨_, seed⟩ := a.seed
  refine ((Scale.TPlots.const (seed _ hs).pays).add
    ((Scale.TPlots.const (a.slope _ hs).pays).smul (K.plot_id .arc))).congr fun t _ => ?_
  exact (a.line s).mono fun e => (e _).symm

theorem appeal : Appeal W f d h := by
  refine ⟨a.disk, a.test, ?_⟩
  intro s ho
  refine ⟨?_, a.plot ho.1, (a.start ho.1).symm, .of_eq (Ev.all rfl)⟩
  obtain ⟨_, seed⟩ := a.seed
  have take : TapeOK 0.051 (-cutBudget) ((plantRun W (f 0) (d 0)).take s) := by
    refine ((a.disk 0 .zero).disk_input.ok ho).congr ?_
    evt [ho.2] with ho
    rw [plantRun, take_fire _ _ _ ho]
  -- Re-price base traces, since competitor base matches takes.
  have base := take.of_similar (seed _ ho.1) (a.start ho.1)
  intro t ht
  refine (base.add (((a.slope _ ho.1).smul_zero ht).mono le_rfl (by shop))).congr ?_
  exact (a.line s).mono fun e => (e _).symm

omit [Powered] in
private theorem tangent_i (i : ℋ Bus.Out) (n : ℋ ℤ) :
    K.TrSimilar (K.pcoeff .arc (fun t => d t i n) 1) (r • external w i n) := by
  have k := a.tangent i n (RefTime.here_has _)
  simpa only [RefTime.here, add_zero, Pi.smul_apply, Scale.pcoeff_apply] using k

/-- Given tangent agreement, get through-first-order match at external takes. -/
private theorem input (i : ℋ Bus.Out) (hi : Ev (used i)) :
    Follows (fun t => (plantRun W (f t) (d t)).take (jack i))
      (fun t => wanted (jack i) (h t)) := by
  have hs := (open_jack hi).1
  have e := take_jack hi
  have b := (K.pow_mag (-derating)).1
  refine Follows.trans (v := fun t => K.val ^ (-derating) • d t i) ?_ ?_
  · exact .of_eq (e.mono fun e => funext fun _ => e _ _ _)
  rintro n _ j (rfl | hj)
  · apply (LinEq.zero_iff (((a.plots i).smul (.const_bd b) n).sub (a.plot hs n))).mpr
    exact ((a.start hs).congr (e.mono fun e => e _ _ _) (Ev.all rfl)) n
  obtain rfl := Set.mem_singleton_iff.mp hj
  refine ((a.tangent_i i n).smul b.modt).congr ?_ ?_
  · simp only [Pi.smul_apply, Scale.pcoeff_smul]
    exact Ev.all trivial
  · evt [a.line (jack i), hi] with l hi
    rw [external, ite_eq_left hi, Pi.smul_apply, smul_comm (K.val ^ (-derating)) r,
      circuit_cancel]
    have eq : (fun t => wanted (jack i) (h t) n) =
        (fun t => wanted (jack i) (h 0) n + t • r • wanted (jack i) w n) :=
      funext fun t => congrFun (l t) n
    rw [eq, Scale.pcoeff_add, Scale.pcoeff_const, Scale.pcoeff_arc_smul]
    simp

/-- Propagation result: take tests everywhere in past. -/
theorem take : ∀ c : ℋ Cell, Ev c.Ok → K.Past (mark c.ep) →
    Cell.TakeTest c (fun t => (plantRun W (f t) (d t)).journal c .act) h :=
  (a.appeal.follow a.input).1

private theorem thru (i : ℋ Bus.Out) (n : ℋ ℤ) (hn : K.Past (mark n)) :
    K.TrSimilar (K.pcoeff .arc (fun t => d t i n) 1)
      (K.pcoeff .arc (fun t => (plantRun W (f t) (d t)).reply i n) 1) := by
  by_cases hi : Ev (used i)
  · have hs := (open_jack hi).1
    have k := (a.appeal.follow a.input).2 _ hs n hn
    have g : LinEq (fun t => d t i n) (fun t => (plantRun W (f t) (d t)).reply i n) := by
      refine (k.smul (K.pow_mag derating).1.modt).congr ?_ ?_
      · evt [take_jack hi] with e
        funext t
        rw [e, Pi.smul_apply, circuit_cancel']
      · evt [hi]
        funext t
        rw [Run.reply, ite_eq_left hi, Pi.smul_apply]
    exact g 1 (by simp)
  · refine (a.tangent_i i n).congr (Ev.all rfl) ?_
    evt [Ev.not_iff.mpr hi] with hi
    simp only [external, Run.reply, ite_eq_right hi, Pi.zero_apply, smul_zero, Scale.pcoeff_zero]

/-- Propagation result: external mismatch has zero tangent in past. -/
theorem cuts : Cuts.Sync .test
    (K.pcoeff .arc (fun t => d t - (plantRun W (f t) (d t)).reply) 1) 0 := by
  intro i n hn
  simp only [Scale.pcoeff_sub, Pi.sub_apply, Scale.pcoeff_apply, Pi.zero_apply,
    Scale.TrSimilar, sub_zero]
  exact (a.thru i n (hn rfl)).vanish

end AffineAppeal

end

/-! ## Machine proper -/

open scoped Tactic.Generic
open Fifth ER
open scoped CircuitArithmetic

local notation "Ω" => (workV 20)
local notation "Ω₊" => (workV 25)
local notation "Ωₛ" => (workV 55)
local notation "patch" => (View.of K readPatch)

@[expose] public section
variable [Epoch]

/-- Data available to the machine construction. -/
class WiredUp : Prop extends Powered, LFKit where
  rules : LawKit
  room : (patch).Sub Ω
  inactive (x : ℋ (X 4)) : Ev (x ∈ readPatch) → ¬ beamActive x

variable [Cur]

def play (W : Witness) (p : Desk) : Run :=
  plantRun W (fullLF p.1) p.2

/-- Paste the journal, whether or not cuts match. -/
def book (W : Witness) (p : Desk) : Page :=
  pastePage (play W p).journal

def lowPage (W : Witness) (p : Desk) (tag : FieldTag) : TenF :=
  unC (book W p tag).low

/-- Metric increment above gStar, including bound correction and
using y for high. -/
def changePage (W : Witness) (p : Desk) (y : Entry) : TenF :=
  (p.1 + lowPage W p .bound) + unC y.wave

def actual (W : Witness) (p : Desk) : TenF :=
  gStar + changePage W p (book W p .act)

def output (W : Witness) (p : Desk) : TenF :=
  law.F (gStar + p.1) - lowPage W p .cmp - lowPage W p .rem

/-- The machine offered to Close. W: oscillator program for all of layout. -/
def machine (W : Witness) (noise : TenF → TenF) : Machine where
  bound p := lowPage W p .bound
  residual := output W
  metric := actual W
  reply p := (play W p).reply
  noise := noise

end

/-! ## Standing data -/

public theorem wiredUp : Usually WiredUp := by
  generic e =>
    refine { (demand% powered), (demand% lfKit) with
      rules := demand% lawKit
      room := ?_
      inactive := demand% read_inactive }
    intro x hx
    refine ⟨?_, .refl⟩
    evt [hx, demand% work_readPatch] with hx h
    exact h _ (levN 20) hx

variable [Epoch]

/-! ## Realizing the high field -/

def realizeLM [Cur] : Entry →ₗ[ℝ] CTenF :=
  let f : Entry →ₗ[ℂ] CTenF := {
    toFun := carrier.realize
    map_add' := carrier.realize_add
    map_smul' := fun a u => carrier.realize_smul u a
  }
  f.restrictScalars ℝ

section
variable {d : View K (X 4)} {z z' : ℋ Entry} {x c : ℝ}

section
variable [BeamOK]

theorem wave_real (hz : EntryReal d z) : d.Null (z.wave - star z.wave) := by
  have C := BeamOK.carrier d
  have h : d.EnvNull carrier (z.high - carrier.rev z.high) := by
    intro q hq
    by_cases e : Ev (q = .lf)
    · refine View.Null.zero.congr ?_
      evt [e]
      rw [Pi.sub_apply, e]
      exact (sub_eq_zero.mpr (star_zero _).symm).symm
    · have flip := C.flip q hq
      refine (hz q hq).congr ?_
      evt [Ev.not_iff.mpr e, flip] with e flip
      have n : carrier.flip q ≠ Far.Charge.lf :=
        fun a => e ((flip.2.1).symm.trans (show _ from congrArg carrier.flip a))
      change z q - z.flip q = z.high q - star (z.high (carrier.flip q))
      rw [Entry.high, ite_eq_right e, Entry.high, ite_eq_right n]
      rfl
  refine (h.realize C).congr ?_
  evt [C.realize_rev z.high] with e
  rw [Carrier.realize_sub, e]; rfl

theorem wave_support (hz : d.Env carrier x c z) :
    (d.restrict fun y => ¬ beamActive y).Null z.wave := by
  refine View.EnvNull.realize (u := z.high) ?_ (BeamOK.carrier _)
  intro q hq
  by_cases e : Ev (q = .lf)
  · refine View.Null.zero.congr ?_
    evt [e]
    rw [e]; rfl
  · refine (hz.high.support q hq).restrict fun _ hy => ?_
    exact ⟨⟨hy.1, fun h => hy.2 ⟨q, Ev.not_iff.mpr e, h⟩⟩, .refl⟩

omit [BeamOK] in
private theorem amp (q : ℋ Far.Charge) (y : ℋ (X 4)) : K.Bd 0 (carrier.wave q y) :=
  (K.const_bd (1 : ℝ)).mono_left (Ev.all (by simp [Carrier.norm_wave]))

theorem wave_agrees {τ : RefTime} (h : EntrySync d τ z z') :
    τ.Agrees d z.wave z'.wave := by
  intro y hy ht
  simp only [Entry.wave, Carrier.realize, ← Finset.sum_sub_distrib]
  refine Scale.Negl.hsum (BeamOK.carrier d).count.modt fun q hq => ?_
  by_cases e : Ev (q = .lf)
  · refine Scale.Negl.zero.congr ?_
    evt [e]; simp [e, Entry.high]
  have k : K.Negl (carrier.wave q y • (z q y - z' q (y + τ.offset))) :=
    fun b => ((amp q y).smul (h q hq y hy ht b)).mono (by rw [zero_add])
  apply k.congr
  evt [Ev.not_iff.mpr e] with e
  have eq : carrier.wave q (y + τ.offset) = carrier.wave q y :=
    congrArg Carrier.cis (carrierPeriodic.phase τ.epochs q y)
  rw [Entry.high, ite_eq_right e, Entry.high, ite_eq_right e, eq, smul_sub]

end

def reLM : CTenF →ₗ[ℝ] TenF where
  toFun := unC
  map_add' _ _ := rfl
  map_smul' _ _ := funext fun _ => reCL.map_smul _ _

def cxLM : TenF →ₗ[ℝ] CTenF where
  toFun := toC
  map_add' _ _ := funext fun _ => map_add cxCL _ _
  map_smul' _ _ := funext fun _ => cxCL.map_smul _ _

omit [Epoch] in
theorem real_proj {z : ℋ CTenF} (h : d.Null (z - star z)) :
    d.Null (z - toC (unC z)) := by
  refine (h.const_smul (K.const_bd (2:ℂ)⁻¹).modt).congr ?_
  evt []
  funext y i
  change 2⁻¹ * (z y i - (starRingEnd ℂ) (z y i)) = z y i - ↑(z y i).re
  rw [Complex.re_eq_add_conj]
  ring

public theorem agree_map {τ : RefTime}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ℋ (X 4 → E)} (L : E →L[ℝ] F) (h : τ.Agrees d u v) :
    τ.Agrees d (fun x => L (u x)) (fun x => L (v x)) := by
  intro x hx t b
  simp only [← map_sub]
  refine (((K.const_bd ‖L‖).mul (h x hx t b).norm).mono (by rw [zero_add])).mono_left ?_
  exact Ev.all ((L.le_opNorm _).trans (le_abs_self _))

end

/-! ## The machine on its input box

Prove size, causality/sync, plot preservation via
`Ready`, `Twin`, `Walk` (respectively).
-/

@[expose] public section

structure Ready (W : ℋ Witness) (x : ℝ) (p : ℋ Desk) : Prop where
  cert : Cert layout W
  close : Closing x
  good : (Machine.box x).good p

end

variable [WiredUp] {W : ℋ Witness} {x : ℝ} {p p' : ℋ Desk} {τ : RefTime}

private theorem work_20 : (Ω).Sub Ωₛ := BeamOK.rim.work_sub (by norm_num)
private theorem work_25 : (Ω₊).Sub Ωₛ := BeamOK.rim.work_sub (by norm_num)

omit [WiredUp] in
theorem metric_at [Cur] (v h : TenF) :
    metric (atLF ((gStar - g0) + v) h) = gStar + v := by
  change g0 + ((gStar - g0) + v) = _
  rw [← add_assoc, add_sub_cancel]

private theorem g0_band : (Ωₛ).Band 0 1 0 g0 := by
  have : LowBook := BeamOK.book
  exact (LowBook.cap.widen (by shop)).restrict View.of_sub_all

private theorem g0_agree : τ.Agrees Ωₛ g0 g0 := by
  have : LowBook := BeamOK.book
  intro y _ _
  refine Scale.Negl.zero.congr ?_
  evt [LowBook.periodic] with h
  have eq : τ.offset = τ.epochs • (X.cons Δ 0 : X 4) := by
    ext i
    cases i using Fin.cases <;> simp [RefTime.offset, RefTime.seconds, mark, X.cons]
  rw [eq, h.zsmul, sub_self]

private theorem full_disk (hx : Closing x) {v : ℋ TenF}
    (hv : (Ωₛ).Band 0 x (-b) v) :
    LFGood x (0.01*b) (fullLF v) := by
  have hx' := hx.2.trans (by norm_num : (0.05 : ℝ) ≤ 1)
  exact (LFKit.fullLF_band hv hx.1 hx' (by shop) (by shop)).grow (by shop)

private theorem closing_end : Closing eps0 := ⟨le_rfl, by shop⟩

omit [WiredUp] in
private theorem star_id [Cur] :
    gStar = g0 + fun y => (fullLF 0 y).1 := by
  exact ((metric_at 0 0).trans (add_zero _)).symm

private theorem star_band : (Ωₛ).Band 0 1 0 gStar := by
  have h := g0_band.add
    (((full_disk closing_end .zero).fst.widen (by shop)).grow (by shop))
  simp only [star_id]; exact h

private theorem star_agree : τ.Agrees Ωₛ gStar gStar := by
  have h : τ.Agrees Ωₛ (fullLF 0) (fullLF 0) :=
    LFKit.fullLF_agrees (τ := τ) (v := 0) (v' := 0) .zero .zero .zero
  have h' : τ.Agrees Ωₛ (fun y => (fullLF 0 y).1) (fun y => (fullLF 0 y).1) :=
    agree_map (u := fullLF 0) (v := fullLF 0) (ContinuousLinearMap.fst ..) h
  simp only [star_id]
  exact g0_agree.add h'

private theorem star_plot : (Ωₛ).Plot .arc (fun _ => gStar) :=
  fun y hy => .const_bd (star_band.bd.bare_val (d := Ωₛ) y hy)

namespace Ready
variable (h : Ready W x p)
include h

omit [WiredUp] in
theorem base : (Ωₛ).Band 0 x (-b) p.1 := h.good.1

omit [WiredUp] in
theorem le_top : x ≤ 0.051 := h.close.2.trans (by norm_num)

omit [WiredUp] in
theorem le_one : x ≤ 1 := h.le_top.trans (by norm_num)

theorem rough : (Ωₛ).Band 0 1 (-10) p.1 :=
  (h.base.widen h.le_one).grow (by shop)

public theorem disk : PlantOK x W (fullLF p.1) p.2 where
  cert := h.cert
  cap := ⟨h.close.1, h.le_top⟩
  lf := full_disk h.close h.base
  cuts i := (h.good.2 i).mono le_rfl (by shop)

theorem exec : Exec x (play W p) := h.disk.disk_exec

theorem logged : Logged x (fullLF p.1) (play W p).journal :=
  h.exec.logged

theorem logged_top : Logged 0.051 (fullLF p.1) (play W p).journal :=
  h.disk.disk_top.disk_exec.logged

local notation "full" => (View.all K (X 4))

theorem env (t : FieldTag) : (full).Env carrier x (-0.9*b) (book W p t) :=
  pasteEntry_env (u := fun c => (play W p).journal c t)
    (by shop [h.close.1]) fun c hc =>
    ((h.exec.journal_bounds hc).at_field t).env.mono (by shop)

theorem real (t : FieldTag) : EntryReal full (book W p t) :=
  pasteEntry_real (u := fun c => (play W p).journal c t)
    fun _ hc => h.exec.journal_real hc t

theorem low_band (t : FieldTag) : (full).Band 0 x (-(1.1*b)) (book W p t).low :=
  paste_band₀ (u := fun c => ((play W p).journal c t).low)
    (by shop [h.close.1]) fun c hc =>
    (((h.exec.journal_bounds hc).at_field t).low.restrict (Cell.view_sub_sq c)).grow (by shop)

theorem low_real (t : FieldTag) :
    (full).Null ((book W p t).low - star (book W p t).low) :=
  h.real t .lf (BeamOK.carrier full).low_mem

theorem low_ok (t : FieldTag) : (Ωₛ).Band 0 x (-(1.1*b)) (lowPage W p t) :=
  ((h.low_band t).map reCL).restrict View.of_sub_all

theorem dev : (Ωₛ).Band 0 1 (-0.9 * b) (changePage W p (book W p .act)) := by
  have hp := (h.base.widen h.le_one).grow (b' := -0.9*b) (by shop)
  have hb := ((h.low_ok .bound).widen h.le_one).grow (b' := -0.9*b) (by shop)
  exact (hp.add hb).add ((((h.env .act).wave h.le_one).map reCL).restrict View.of_sub_all)

theorem metric_gap : (Ω₊).Band 0 1 (-0.9 * b) (actual W p - gStar) := by
  simp only [actual, add_sub_cancel_left]
  exact h.dev.restrict work_25

theorem law_f : (Ω).Band 0 x 1 (law.F (gStar + p.1)) :=
  WiredUp.rules.F.rough ((h.base.restrict work_20).grow (by shop))
    h.close.1 (by shop [h.le_top])

theorem rough20 : (Ω).Band 0 1.01 (-10) p.1 :=
  (h.rough.restrict work_20).widen (by norm_num)

end Ready

structure Twin (τ : RefTime) (W : ℋ Witness) (x : ℝ) (p p' : ℋ Desk) : Prop where
  ready : Ready W x p
  twin : Ready W x p'
  batch : τ.Batch
  fst : τ.Agrees Ωₛ p.1 p'.1
  snd : Cuts.Sync τ p.2 p'.2

namespace Twin
variable (h : Twin τ W x p p')
include h

theorem lf : τ.Agrees Ωₛ (fullLF p.1) (fullLF p'.1) :=
  LFKit.fullLF_agrees h.ready.rough h.twin.rough h.fst

theorem entry (t : FieldTag) :
    EntrySync (View.all K (X 4)) τ (book W p t) (book W p' t) :=
  pasteEntry_sync (u := fun c => (play W p).journal c t)
    (v := fun c => (play W p').journal c t)
    fun _ hc => sync_full h.ready.disk h.twin.disk h.batch h.lf h.snd hc t

theorem low (t : FieldTag) : τ.Agrees Ωₛ (lowPage W p t) (lowPage W p' t) :=
  (agree_map reCL (h.entry t .lf (BeamOK.carrier Ωₛ).low_mem)).mono fun _ _ => trivial

theorem metric : τ.Agrees Ω₊ (actual W p) (actual W p') := by
  have k := agree_map reCL (wave_agrees (h.entry .act))
  exact (star_agree.add ((h.fst.add (h.low .bound)).add
    (k.mono fun _ _ => trivial))).mono (fun _ hx => (work_25 _ hx).1)

theorem small (t : FieldTag) : τ.Agrees Ω (lowPage W p t) (lowPage W p' t) :=
  (h.low t).mono fun _ hy => (work_20 _ hy).1

theorem out : τ.Agrees Ω (output W p) (output W p') :=
  ((WiredUp.rules.F.agrees h.ready.rough20 h.twin.rough20
    (h.fst.mono fun _ hy => (work_20 _ hy).1)).sub (h.small .cmp)).sub (h.small .rem)

theorem reply : Cuts.Sync τ (play W p).reply (play W p').reply :=
  sync_reply h.ready.disk h.twin.disk h.batch h.lf.equip_views h.snd

end Twin

structure Walk (W : ℋ Witness) (x : ℝ) (P : ℋ (ℝ → Desk)) : Prop where
  ready (t : ℋ ℝ) : K.Bd 0 t → Ready W x (P t)
  fst : (Ωₛ).Plot .arc (fun t => (P t).1)
  snd : Cuts.Plots (fun t => (P t).2)

namespace Walk

variable {P : ℋ (ℝ → Desk)} (h : Walk W x P)
include h

theorem lf : (Ωₛ).Plot .arc (fun t => fullLF (P t).1) :=
  LFKit.fullLF_plot (fun _ ht => (h.ready _ ht).rough) h.fst

theorem run : PlantPlots .arc (fun t => play W (P t)) :=
  plots (m := .arc) (fun _ ht => (h.ready _ ht).disk) h.lf h.snd

theorem entry (r : FieldTag) :
    EntryPlots (View.all K (X 4)) .arc (fun t => book W (P t) r) :=
  pasteEntry_plots (u := fun t c => (play W (P t)).journal c r)
    fun _ hc => h.run.journal hc r

theorem low (r : FieldTag) (d : View K (X 4)) :
    d.Plot .arc (fun t => lowPage W (P t) r) :=
  fun y _ => (h.entry r .lf (BeamOK.carrier d).low_mem y trivial).map reCL

theorem metric : (Ω₊).Plot .arc (fun t => actual W (P t)) := by
  have k : (Ωₛ).Plot .arc (fun t => unC (book W (P t) .act).wave) :=
    fun y _ => ((h.entry .act).wave y trivial).map reCL
  exact (star_plot.add ((h.fst.add (h.low .bound _)).add k)).mono
    fun _ hy => (work_25 _ hy).1

theorem out : (Ω).Plot .arc (fun t => output W (P t)) :=
  ((WiredUp.rules.F.plot (fun _ ht => (h.ready _ ht).rough20)
    (h.fst.mono fun _ hy => (work_20 _ hy).1)).sub (h.low .cmp _)).sub (h.low .rem _)

end Walk

omit [WiredUp] in
theorem reg {D : Type} {q : Range D} {f : ℋ (Desk → D)}
    (cert : Cert layout W) (hx : Closing x)
    (good : ∀ p : ℋ Desk, Ready W x p → q.good (f p))
    (twin : ∀ τ, ∀ p p' : ℋ Desk, Twin τ W x p p' → q.agrees τ (f p) (f p'))
    (walk : ∀ P : ℋ (ℝ → Desk), Walk W x P → q.plot (fun t => f (P t))) :
    Regular (Machine.box x) q f where
  good hp := good _ ⟨cert, hx, hp⟩
  agrees batch hp hp' h :=
    twin _ _ _ ⟨⟨cert, hx, hp⟩, ⟨cert, hx, hp'⟩, batch, h.1, h.2⟩
  plot hp h := walk _ ⟨fun _ ht => ⟨cert, hx, hp _ ht⟩, h.1, h.2⟩

section
variable (cert : Cert layout W) (hx : Closing x)
include cert hx

theorem reg_bound : Regular (Machine.box x) (.band Ω 0 x (-(1.1 * b)))
    (fun p => lowPage W p .bound) :=
  reg cert hx
    (fun _ r => (r.low_ok .bound).restrict work_20)
    (fun _ _ _ t => t.small .bound)
    (fun _ w => w.low .bound Ω)

theorem reg_metric : Regular (Machine.box x) (.band Ω₊ 0 1 0) (actual W) :=
  reg cert hx
    (fun _ r => (star_band.add (r.dev.grow (by shop))).restrict work_25)
    (fun _ _ _ t => t.metric)
    (fun _ w => w.metric)

theorem reg_outputs : ∃ c : ℝ,
    Regular (Machine.box x) (.band Ω 0 x c) (output W) ∧
    Regular (Machine.box x) (Cuts.range x (-c)) (fun p => (play W p).reply) := by
  refine ⟨derating + runBudget,
    reg cert hx ?_ (fun _ _ _ t => t.out) (fun _ w => w.out),
    reg cert hx ?_ (fun _ _ _ t => t.reply) (fun _ w => w.run.reply)⟩
  · intro p r
    have k (t) := ((r.low_ok t).restrict work_20).grow (b' := 1) (by shop)
    exact ((r.law_f.sub (k .cmp)).sub (k .rem)).grow (by shop)
  · intro p r
    rw [neg_add, ← sub_eq_add_neg]
    exact r.disk.disk_reply

end

/-! ## Restoring the law -/

namespace Ready
variable (h : Ready W x p)
include h

/-- Replace beamF by the actual residual at the field increased by D
(here D denotes any correction). Because D is real in powers,
small and null on the read patch, it can be added without affecting
settings in the residual. Hence for the beam calculation we can as
well use settings that read the field *with* D. -/
theorem restore {D : ℋ CTenF} (small : (Ω).Band 0 1 (-10) D)
    (real : (Ω).Null (D - star D)) (off : (patch).Null D) :
    (Ω).Null (beamF (fullLF p.1) D - toC (law.F (gStar + (p.1 + unC D)))) := by
  let m : ℋ TenF := (gStar - g0) + p.1
  let v : ℋ TenF := p.1 + unC D
  have hv : (Ω).Band 0 1.01 (-10) v :=
    h.rough20.add ((small.widen (by norm_num)).map reCL)
  have pv : (patch).Null (p.1 - v) := by
    simp only [v, sub_add_cancel_left]
    exact (off.map reCL).neg
  have diff : (Ω).Null (fullLF p.1 - atLF m v) := by
    have d := WiredUp.rules.changes.«patch» h.rough20 hv pv
    have dm : (Ω).Null (m - m) := Cell.null_refl
    exact dm.prod (d.restrict View.of_sub_all)

  have cf : CanF Ω 1 (fullLF p.1) D :=
    ⟨by shop, le_rfl, work_20, rfl,
      ((h.disk.lf.restrict work_20).widen h.le_one).grow (by shop),
      small.grow (by norm_num)⟩
  obtain ⟨cv, k⟩ := cf.transfer diff Cell.null_refl
  refine k.trans ((cv.reality real).congr ?_)
  evt [LFKit.frozen_eq] with e
  rw [e, show metric (atLF m v) = gStar + p.1 from metric_at p.1 v, add_assoc]
  rfl

theorem still : (Ω).Null (beamF (fullLF p.1) 0 - toC (law.F (gStar + p.1))) := by
  have e : (Ω).Null ((0 : CTenF) - star 0) := by
    simp only [star_zero, sub_zero]
    exact .zero
  simpa only [show unC 0 = 0 from rfl, add_zero] using h.restore (D := 0) .zero e .zero

theorem bound_off : (patch).Null (book W p .bound).low :=
  ((h.logged.support .bound) .lf (BeamOK.carrier Ω).low_mem).restrict fun _ hy =>
    ⟨⟨trivial, WiredUp.inactive _ hy⟩, .refl⟩

end Ready

/-- A candidate high field on the working cylinder. -/
structure Candidate (y : ℋ Entry) : Prop where
  env : (Ω).Env carrier 0.051 (-15) y
  real : EntryReal Ω y

namespace Ready
variable {y : ℋ Entry} (h : Ready W x p)
include h

theorem candidate : Candidate (book W p .act) :=
  ⟨(h.logged_top.env .act).restrict View.of_sub_all,
   fun q hq => (h.real .act q hq).restrict View.of_sub_all⟩

theorem change_small (cy : Candidate y) : (Ω).Band 0 1.01 (-10) (changePage W p y) := by
  have k := (cy.env.wave (by norm_num)).map reCL
  exact (h.rough20.add
    ((((h.low_ok .bound).restrict work_20).widen (by shop [h.le_one])).grow (by shop))).add
    ((k.widen (by norm_num)).grow (by norm_num))

theorem changed (cy : Candidate y) :
    (Ω).Null (beamF (fullLF p.1) ((book W p .bound).low + y.wave)
      - toC (law.F (gStar + changePage W p y))) := by
  have ek : (Ω).Band 0 1 (-15) ((book W p .bound).low + y.wave) :=
    ((((h.low_band .bound).widen h.le_one).grow (by shop)).restrict
      View.of_sub_all).add (cy.env.wave (by norm_num))
  refine (h.restore (ek.grow (by norm_num)) ?_ ?_).congr (Ev.all ?_)
  · simp only [star_add, add_sub_add_comm]
    exact ((h.low_real .bound).restrict View.of_sub_all).add (wave_real cy.real)
  · refine h.bound_off.add ((wave_support cy.env).restrict fun _ hy => ?_)
    exact ⟨⟨(WiredUp.room _ hy).1, WiredUp.inactive _ hy⟩, .refl⟩
  · intro _
    rw [changePage, add_assoc p.1]
    rfl

end Ready

def beamOut [Cur] (W : Witness) (p : Desk) : CTenF :=
  beamF (fullLF p.1) 0 - (book W p .cmp).low - (book W p .rem).low

omit [Epoch] [WiredUp] in
private theorem discharge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : View K (X 4)} {u v : ℋ (X 4 → E)}
    (du : d.Null (u - v)) (dv : d.Null v) : d.Null u :=
  (du.add dv).congr (Ev.all (sub_add_cancel _ _))

namespace Ready
variable (h : Ready W x p)
include h

theorem output_gap : (Ω).Null (unC (beamOut W p) - output W p) := by
  refine (h.still.map reCL).congr (Ev.all ?_)
  intro _
  change unC (beamF _ _) - law.F _ =
    (unC (beamF _ _) - lowPage _ _ _ - lowPage _ _ _) - output _ _
  rw [output, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

/-- At closed cuts, identifying the law up to the output residual. -/
theorem closed (s : Cuts.Similar p.2 (play W p).reply) :
    (Ω).Null (law.F (actual W p) - output W p) := by
  have k : (Ω).Null
      (beamF (fullLF p.1) ((book W p .bound).low + (book W p .act).wave)
        - beamOut W p) := by
    simp only [beamOut, ← sub_add]
    exact (h.logged.identity (joined h.disk s)).restrict
      (BeamOK.rim.work_sub (a := 20) (by norm_num))
  have n : (Ω).Null (law.F (actual W p) - unC (beamOut W p)) :=
    (((h.changed h.candidate).symm.trans k).map reCL)
  exact n.trans h.output_gap

theorem solves (z : (Ω).Null (output W p)) (s : Cuts.Similar p.2 (play W p).reply) :
    (Ω).Null (law.F (actual W p)) :=
  discharge (h.closed s) z

end Ready

/-! ## Necessity

Take a base-box run with solved cuts and vanishing residual. The
realization lemma prepares Far purification. Thus any past linear
kernel vector has prospective low and high parts. Test this vector
on an arc in the box:

* Assume first-order coefficient as stipulated on total (including
  the bound field) and external cuts.
* Compete with an affine high arc. It passes `BeamTest`: the total
  competing field has linear coefficient as desired, so solves the
  law on the past to first order. Transfer this back to the beam
  equation (the bound and high corrections are invisible in the
  settings patch).
* Propagate through the plant by `AffineAppeal`.
* Apply `BeamTest` recovery to obtain necessity for outputs.

Statements through power 0 & 1 are needed, though we package only
the first-order conclusions.
-/

theorem Ready.realization (h : Ready W x p) :
    ∃ z : ℋ Entry, (Ω₊).Env carrier x 0 z ∧
      (Ω₊).Null (toC (actual W p - g0) - carrier.realize z) := by
  let m : ℋ TenF := ((gStar - g0) + p.1) + lowPage W p .bound
  have C := BeamOK.carrier Ω₊
  have bm : (Ω₊).Band 0 x 0 m :=
    ((h.disk.lf.fst.grow (by shop)).add
      ((h.low_ok .bound).grow (by shop))).restrict work_25
  refine ⟨carrier.pure (toC m) + (book W p .act).high, ?_, ?_⟩
  · exact (View.Env.pure C (bm.map cxCL)).add
      (((h.env .act).restrict View.of_sub_all).mono (by shop)).high
  · refine ((real_proj (wave_real (h.real .act))).symm.restrict View.of_sub_all).congr ?_
    evt [C.realize_pure (toC m)] with e
    have id : actual W p - g0 = m + unC (book W p .act).wave := by
      rw [actual, changePage, add_sub_right_comm]
      unfold m
      simp only [add_assoc]
    rw [id, Carrier.realize_add, e]
    change _ = cxLM (_ + _) - (cxLM _ + _)
    rw [map_add, add_sub_add_left_eq_sub]
    rfl

local notation "bulk" => (Epoch.big 500000)

/-- Data from the low/high split of u, a putative variation solving
the past linearized law. -/
structure Prospect (u v : ℋ TenF) (w : ℋ Entry) (B : ℝ) : Prop where
  low : (Ω).Band 0 0.05 B v
  env : (Ω).Env carrier 0.05 B w
  even : Ev (w.flip = w)
  split : (Ω).past.Null (u - v - unC w.wave)

/-- Scale variation with this cost: enough for pricing its traces. -/
def reserveFor (B : ℝ) := B + 16 + s^2

/-- Data for attempting a lift on a plant arc. -/
structure Challenge (W : ℋ Witness)
    (u v : ℋ TenF) (w : ℋ Entry) (B : ℝ)
    (P : ℋ (ℝ → Desk)) (r : ℋ ℝ) : Prop extends Prospect u v w B, Walk W 0.05 P where
  ordinary : (Ω).Cap bulk u
  kernel : (Ω).past.Null (law.linF (actual W (P 0)) u)
  clears : (Ω).Null (law.F (actual W (P 0)))
  cuts : Cuts.Similar (P 0).2 (play W (P 0)).reply
  shrink : K.Bd (-reserveFor B) r
  tangent : RefTime.here.Agrees Ω
    (K.pcoeff .arc (fun t => (P t).1 + lowPage W (P t) .bound) 1)
    (r • v)
  cut_tangent : Cuts.Sync .here (K.pcoeff .arc (fun t => (P t).2) 1)
    (r • external w)

variable {u v : ℋ TenF} {w : ℋ Entry} {B : ℝ}
    {P : ℋ (ℝ → Desk)} {r : ℋ ℝ}

namespace Prospect
variable (h : Prospect u v w B)
include h

theorem receive : Receivable 0.05 (-B-0.001-s^2) w := by
  refine Receivable.of_env ⟨by shop, by norm_num⟩ h.env ?_
  intro q _
  refine View.Null.zero.congr ?_
  evt [h.even] with e
  rw [e, sub_self]
  rfl

theorem cap : (Desk.capRange Ω 0.05).good (v, external w) := by
  let c := min (-B) (-B-0.001-s^2-derating)
  refine ⟨c, h.low.grow ?_, fun i =>
    (h.receive.external_ok i).mono le_rfl (min_le_right _ _)⟩
  exact le_neg.mp (min_le_left _ _)

end Prospect

/-- Competitor's high entry, affine through solved base. -/
def rival [Cur] (W : Witness) (P : ℝ → Desk) (r : ℝ) (w : Entry) (t : ℝ) : Entry :=
  book W (P 0) .act + t • r • w

/-- Metric on the arc using competitor high. -/
def raised [Cur] (W : Witness) (P : ℝ → Desk) (r : ℝ) (w : Entry) (t : ℝ) : TenF :=
  gStar + changePage W (P t) (rival W P r w t)

local notation "Y" => (rival W P r w)
local notation "G" => (raised W P r w)

omit [WiredUp] in
private theorem past_sub : (Ω).past.Sub Ω :=
  fun _ h => ⟨h.1, .refl⟩

omit [WiredUp] in
private theorem scale_env {q a b : ℝ} {z : ℋ Entry} {t : ℋ ℝ}
    (hz : (Ω).Env carrier 0.05 b z) (ht : K.Bd a t) (hq : a + b ≤ q) :
    (Ω).Env carrier 0.051 q (t • z) where
  band i hi :=
    (((hz.band i hi).const_smul ht).widen (by norm_num)).grow hq
  support i hi :=
    (hz.support i hi).const_smul ht.modt

namespace Challenge
variable (h : Challenge W u v w B P r)
include h

theorem allowed (t : ℋ ℝ) (ht : K.Bd 0 t) : Candidate (Y t) := by
  have c := (h.ready 0 .zero).candidate
  unfold rival
  simp only [smul_smul]
  refine ⟨c.env.add (scale_env h.env (ht.mul h.shrink) ?_), ?_⟩
  · unfold reserveFor
    shop
  · intro q hq
    refine (c.real q hq).congr ?_
    evt [h.even] with e
    have k : star (w q.flip) = w q := congrFun e q
    simp only [Entry.flip, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      star_add, star_smul, star_trivial, k, add_sub_add_right_eq_sub]

theorem plot : EntryPlots Ω .arc Y := by
  intro q hq y hy
  have c := (h.ready 0 .zero).candidate
  have b := (c.env.band q hq).bd.bare_val (d := Ω) y hy
  have a := (h.env.band q hq).bd.bare_val (d := Ω) y hy
  exact (Scale.Plot.const_bd b).add ((K.plot_id .arc).smul
    (.const_bd (h.shrink.smul a)))

theorem change_plot : (Ω).Plot .arc (fun t => changePage W (P t) (Y t)) := by
  have inc := (h.fst.mono (fun _ hy => (work_20 _ hy).1)).add (h.toWalk.low .bound Ω)
  have wp : (Ω).Plot .arc (fun t => unC (Y t).wave) :=
    fun y hy => (h.plot.wave y hy).map reCL
  exact inc.add wp

omit h in
private theorem zero20 {q : ℝ} {f : ℋ TenF}
    (hf : (Ω).Cap q f) (n : ∀ y : ℋ (X 4), (Ω).has y → K.Negl (f y)) :
    (Ω).Null f :=
  (BeamOK.rim.work_reg (levEv 20)).null hf
    (fun b => (View.bd_bare (d := Ω)).mpr fun y hy => n y hy b)

theorem tangent_null :
    (Ω).Null
      (K.pcoeff .arc (fun t => (P t).1 + lowPage W (P t) .bound) 1 - r • v) := by
  have low (t : ℋ ℝ) (ht : K.PlotDom .arc t) :
      (Ω).Band 0 0.05 (-b) ((P t).1 + lowPage W (P t) .bound) :=
    let k := h.ready t ht
    (k.base.add ((k.low_ok .bound).grow (by shop))).restrict work_20
  have negl := RefTime.here_agrees.mp h.tangent
  exact zero20 ((View.Band.pcoeff low 1).cap.sub (h.low.cap.const_smul h.shrink.modt)) negl

omit [WiredUp] h in
private theorem high_dx [Cur] (W : Witness) (P : ℝ → Desk) (r : ℝ) (w : Entry) :
    K.pcoeff .arc (fun t => unC (rival W P r w t).wave) 1 = r • unC w.wave := by
  let L := reLM.comp (Entry.waveLinear.restrictScalars ℝ)
  change K.pcoeff _ (fun t => L (rival W P r w t)) _ = r • L w
  rw [Scale.pcoeff_map]
  unfold rival
  simp only [Scale.pcoeff_add, Scale.pcoeff_const, Scale.pcoeff_arc_smul,
    ite_eq_right one_ne_zero, ite_true, zero_add, map_smul]

theorem field_tangent : (Ω).past.Null (K.pcoeff .arc G 1 - r • u) := by
  refine ((h.tangent_null.restrict past_sub).sub
    (h.split.const_smul h.shrink.modt)).congr ?_
  evt []
  unfold raised
  simp only [changePage, Scale.pcoeff_add, Scale.pcoeff_const, ite_eq_right one_ne_zero,
    zero_add, high_dx]
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]
  abel

omit h [WiredUp] in
private theorem rz [Cur] (W : Witness) (P : ℝ → Desk) (r : ℝ) (w : Entry) :
    raised W P r w 0 = actual W (P 0) := by
  rw [raised, rival, zero_smul, add_zero]; rfl

/-- Competitor field solves law through first order. -/
theorem law_arc (i : ℤ) (hi : i ∈ ({0, 1} : Set ℤ)) :
    (Ω).past.Null (K.pcoeff .arc (fun t => law.F (G t)) i) := by
  have c (t : ℋ ℝ) (ht : K.Bd 0 t) :=
    (h.ready t ht).change_small (h.allowed t ht)
  rcases hi with rfl | e
  · have p : (Ω).Plot .arc (fun t => law.F (G t)) :=
      WiredUp.rules.F.plot c h.change_plot
    suffices k : (Ω).Null (K.pcoeff .arc (fun t => law.F (G t)) 0 - law.F (G 0)) by
      simp only [rz] at k
      exact (discharge k h.clears).restrict past_sub
    have sz (t : ℋ ℝ) (ht : K.PlotDom .arc t) : (Ω).Band 0 1.01 1 (law.F (G t)) :=
      WiredUp.rules.F.rough (c t ht) (by shop) le_rfl
    refine zero20 ((View.Band.pcoeff sz _).sub (sz 0 Scale.Bd.zero)).cap fun y hy => ?_
    simp only [Pi.sub_apply, Scale.pcoeff_apply]
    exact (p y hy).pcoeff_zero
  · obtain rfl := Set.mem_singleton_iff.mp e
    have s (t : ℋ ℝ) (ht : K.Bd 0 t) : (Ω).Band 0 1.01 (-10) (G t - gStar) := by
      simp only [raised, add_sub_cancel_left]
      exact c t ht
    have pl : (Ω).Plot .arc G :=
      (star_plot.mono fun _ hy => (work_20 _ hy).1).add h.change_plot
    have k := WiredUp.rules.arc.F_arc s pl h.ordinary h.shrink.modt h.field_tangent
    simp only [rz] at k
    exact discharge k (h.kernel.const_smul h.shrink.modt)

/-- The rival passes the test for the log on our plant arc. -/
theorem test : BeamTest 0.051 (fun t => fullLF (P t).1)
    (fun t => (play W (P t)).journal) Y where
  logged t ht := (h.ready t ht).logged_top
  plot := h.toWalk.lf
  plots _ hc := h.toWalk.run.journal hc
  env t ht := (h.allowed t ht).env.high.restrict past_sub
  high_plots q hq y hy := h.plot.high q hq y hy.1
  eqn i hi := by
    have k := View.Null.pcoeff (m := .arc)
      (f := fun t => beamF (fullLF (P t).1)
        ((book W (P t) .bound).low + (Y t).wave) - cxLM (law.F (G t)))
      (fun t ht => (h.ready t ht).changed (h.allowed t ht)) i
    simp only [Scale.pcoeff_sub] at k
    refine discharge (k.restrict past_sub) ?_
    have n : (Ω).past.Null (cxLM (K.pcoeff .arc (fun t => law.F (G t)) i)) :=
      (h.law_arc i hi).map cxCL
    exact n.congr (Ev.all (K.pcoeff_map _ _ _ _).symm)

/-- Trigger the oscillatory-cut propagation. -/
theorem appeal : AffineAppeal W (fun t => fullLF (P t).1)
    (fun t => (P t).2) Y w r where
  disk t ht := (h.ready t ht).disk.disk_top
  solve := h.cuts
  plots := h.snd
  test := h.test
  based := Ev.all (by intro _; rw [rival, zero_smul, add_zero]; rfl)
  seed := by
    have c := h.allowed 0 .zero
    exact ⟨_, Receivable.of_env ⟨by shop, le_rfl⟩ c.env c.real⟩
  slope s hs :=
    ((h.toProspect.receive s hs).smul h.shrink).mono (by norm_num)
      (by unfold reserveFor; shop)
  affine := Ev.all fun t => by simp only [rival, zero_smul, add_zero]
  tangent := h.cut_tangent

/-- Residual test, mapped from beam residual. -/
theorem residual :
    (Ω).past.Null (K.pcoeff .arc (fun t => output W (P t)) 1) := by
  have k := View.Null.pcoeff (m := .arc)
    (f := fun t => reLM (beamOut W (P t)) - output W (P t))
    (fun t ht => (h.ready t ht).output_gap) 1
  simp only [Scale.pcoeff_sub, Scale.pcoeff_map] at k
  refine discharge (k.symm.restrict past_sub) ?_
  exact (h.test.residual h.appeal.take 1 (by simp)).map reCL

omit h [WiredUp] in
private theorem field_sub [Cur] (W : Witness) (P : ℝ → Desk) (r : ℝ) (w : Entry) :
    K.pcoeff .arc (fun t => actual W (P t)) 1 - K.pcoeff .arc (raised W P r w) 1 =
      (reLM.comp realizeLM)
        (K.pcoeff .arc
          (fun t => (book W (P t) .act).high - (rival W P r w t).high) 1) := by
  rw [← Scale.pcoeff_sub, ← Scale.pcoeff_map]
  simp only [actual, raised, changePage, add_sub_add_left_eq_sub, map_sub]
  rfl

/-- Recover the high field to get the full-metric test. -/
theorem field : (Ω).past.Null
    (K.pcoeff .arc (fun t => actual W (P t)) 1 - r • u) := by
  refine View.Null.trans ?_ h.field_tangent
  have k := h.test.recover h.appeal.take 1 (by simp)
  exact ((k.realize (BeamOK.carrier _)).map reCL).congr (Ev.all (field_sub W P r w).symm)

end Challenge

omit [WiredUp] in
private theorem test20 {f g : ℋ TenF} (h : (Ω).past.Null (f - g)) :
    RefTime.test.Agrees Ω f g :=
  RefTime.test_agrees.mpr fun y hy t b =>
    (h.bd b).bare_val (d := (Ω).past) y ⟨hy, t⟩

/-- Read out the results of the appeal and beam recovery. -/
theorem Challenge.matches (noise : ℋ (TenF → TenF)) (h : Challenge W u v w B P r) :
    (Desk.capRange Ω 0.05).agrees .test
        (K.pcoeff .arc (fun t => (machine W noise).miss (P t)) 1) 0 ∧
    RefTime.test.Agrees Ω
        (K.pcoeff .arc (fun t => (machine W noise).metric (P t)) 1) (r • u) := by
  refine ⟨⟨?_, ?_⟩, test20 h.field⟩
  · simp only [Scale.pcoeff_fst]
    apply test20
    exact h.residual.congr (Ev.all (sub_zero _).symm)
  · simp only [Scale.pcoeff_snd]
    exact h.appeal.cuts

/-! ## Assembly (usual epochs) -/

local notation "collar" => (workV (20 + K.val ^ (-0.0005 : ℝ)))

private theorem fits : (Ω).Sub collar :=
  BeamOK.rim.work_sub_ev (Ev.all (le_add_of_nonneg_right (Real.rpow_nonneg K.pos.le _)))

omit [Epoch] [WiredUp]

theorem split : Usually (
    ∀ (W : ℋ Witness) (p : ℋ Desk) (u : ℋ TenF),
      Ready W eps0 p → (collar).Cap bulk u →
      (collar).past.Null (law.linF (actual W p) u) →
      ∃ v w B, Prospect u v w B) := by
  generic ep =>
    have : WiredUp := demand% wiredUp
    intro W p u h cu hu
    obtain ⟨z, hz, e⟩ := h.realization
    obtain ⟨v, w, B, hv, hw, ev, n⟩ := (demand% purify) _ h.metric_gap _ _ hz e _ cu hu
    refine ⟨v, w, B, hv, hw, ev.mono And.right, (n.map reCL).congr ?_⟩
    evt [ev]
    have eq : w.high = w := by
      funext q
      by_cases h : q = Far.Charge.lf
      · rw [h, Entry.high, ite_eq_left rfl, ev.1]
      · rw [Entry.high, ite_eq_right h]
    rw [Entry.wave, eq]
    rfl

/-- Rough machine, including linear necessity, for any oscillator certificate. -/
public theorem machine_works : Usually (
    ∀ (W : ℋ Witness) (noise : ℋ (TenF → TenF)),
      Cert layout W → Machine.Works (machine W noise)) := by
  generic ep =>
    have : WiredUp := demand% wiredUp
    intro W noise cert
    refine
      { bound := reg_bound cert
        outputs := reg_outputs cert
        metric := reg_metric cert
        solves := ?_
        necessity := ?_ }
    · intro p s
      have h : Ready W eps0 p := ⟨cert, closing_end, s.good⟩
      exact ⟨h.metric_gap, h.solves s.zero s.cuts⟩
    intro p s _ u cu hu
    have k : Ready W eps0 p := ⟨cert, closing_end, s.good⟩
    obtain ⟨v, w, B, h⟩ := (demand% split) _ _ _ k cu hu
    refine ⟨(v, external w), reserveFor B, h.cap, ?_⟩
    rintro r hr P hp walk plot ⟨t₁, t₂⟩
    suffices c : Challenge W u v w B P r from c.matches noise
    have close : Closing 0.05 := ⟨by shop, le_rfl⟩
    simp only [Scale.pcoeff_fst] at t₁
    simp only [Scale.pcoeff_snd] at t₂
    refine ⟨h, ⟨fun t ht => ⟨cert, close, walk t ht⟩, plot.1, plot.2⟩,
      cu.restrict fits, ?_, ?_, ?_, hr, t₁, t₂⟩
    · have f : (Ω).past.Sub (collar).past :=
        fun y hy => ⟨⟨(fits y hy.1).1, hy.2⟩, .refl⟩
      refine (hu.restrict f).congr ?_
      evt [hp]
      rw [hp]; rfl
    · refine (k.solves s.zero s.cuts).congr ?_
      evt [hp]
      rw [hp]
    · intro i
      refine (s.cuts i).congr ?_ ?_ <;> evt [hp] <;> rw [hp]
      rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps
