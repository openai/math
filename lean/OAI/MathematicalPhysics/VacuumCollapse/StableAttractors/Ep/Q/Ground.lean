module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Warrant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden.Cloud
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice

/-!
# The dark probe workspace

Internal to probes throughout. A flight starting
at `s` (either `0` or `-Δ`) uses **all** the times `Safe` inside the
window; these include forward evolution to and past detection, and a
short backward interval too. Along it we will solve for profiles in a
fixed domain `Y` of comoving labels (`InTube`), of exponent `-0.41*q`.
Symbol hypotheses are needed in tiny cells (`Cell`) centered on the
nominal trajectory at each such time, much larger than both the
comoving tube and the stencil shifts. Here we collect facts about these
domains, including those symbol bounds from the branch theory.

Towards `gain` in `Q.Gain`, we also
establish softer mapping and leading-term properties of symbol actions
in general:
* `Zone.On.T` (slice), `Joint.act` (including time derivatives),
  `plot_T` (dependence on inputs);
* `Zone.On.constant_T`, `Zone.On.lead_T` (leading term at a node),
  `Zone.On.center_T`.

Here and in what follows, `P : Probe` indexes the whole geometry (`route P`),
`t` is usually a time on the flight and `Station P t ℓ` means `t` is
safely indoors and the carrier there has frequency level `ℓ`. `Y` is
the fixed comoving profile domain; `D : Labels` is a possibly smaller
domain. `y` is a label. `Sup`, `Joint` apply to profiles (cf. `Zone.On`).
`Bound`, `Stamp`, `Seal` apply to symbols, all referring to a slice
(even `Seal`, which tests spacetime jets at that slice).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Est Price VDom

open Set PS Packet ER Fifth
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive FastComplex EstAuto MatrixEst MatrixEntries

-- For matrix estimates use the norm-induced topology instance rather than
-- the generic one, to avoid mild diamond issues in e.g. norms on CLMs.

attribute [-instance] instTopologicalSpaceMatrix

variable [Epoch]

/-- Standing analytic hypotheses, discharged for usual epochs in `Q.API`. -/
class Ground : Prop extends Geometry, ProbeGeometry where
  film : FlightFilm

attribute [scoped instance] Ground.film

namespace Auto

open Lean in
/-- Like `est`, retaining only the indicated hypotheses (and dependencies). -/
scoped macro "estonly" " [" hs:term,* "]" : tactic => do
  let is ← hs.getElems.mapM fun _ => withFreshMacroScope `(ident| h)
  let ts ← (is.zip hs.getElems).mapM fun (i, h) => `(tactic| have $i := $h)
  `(tactic| ($[$ts:tactic]*; clear * - $is*; est))

end Auto
open scoped Auto

/-! ## Domains in time -/

variable {P : Probe} {s t r u : ℋ ℝ} {ℓ : ℝ}

lemma Safe.move (ht : Safe P t) (hu : K.Bd (-0.03*q) (u - t)) : Safe P u :=
  fun _ h => ht _ (by vdom [h, hu])

lemma Safe.int (ht : Safe P t) : Ev (t ∈ interior (probeWindow P)) :=
  ht t (by simp only [sub_self]; exact .zero)

lemma Safe.mem (ht : Safe P t) : Ev (t ∈ probeWindow P) :=
  ht.int.mono fun h => interior_subset h

lemma Safe.segment (hs : Safe P s) (ht : Safe P t) (hr : Ev (r ∈ uIcc s t)) :
    Safe P r := by
  intro u hu
  evt [hr, hs (s + (u - r)) (by vdom [hu]), ht (t + (u - r)) (by vdom [hu])] with h hs' ht'
  simp only [probeWindow, interior_Icc] at *
  refine ordConnected_Ioo.uIcc_subset hs' ht' ?_
  simpa using Monotone.mapsTo_uIcc (add_left_mono (a := u - r)) h

lemma flight [Ground] (P : Probe) : ProbeFlight P := ProbeGeometry.flight P

lemma Safe.reg [Ground] (ht : Safe P t) : Route.Regular (route P) t :=
  Geometry.regular P t ht

lemma Safe.ok [Ground] (ht : Safe P t) : Ev ((route P).Ok t) := ht.reg.ok

/-- Station: time equipped with local frequency level. -/
structure Station (P : Probe) (t : ℋ ℝ) (ℓ : ℝ) : Prop extends Level t ℓ where
  safe : Safe P t

lemma Safe.station [Ground] (ht : Safe P t) : ∃ ℓ, Station P t ℓ := by
  obtain ⟨ℓ, h⟩ := Geometry.level P t ht
  exact ⟨_, h, ht⟩

/-- Range through detection where the small workspace suffices. -/
def Core (t : ℋ ℝ) : Prop := ¬ K.Lo 0 (max 0 (t - probeEnd))

lemma Core.before (ht : Core t) (hu : Ev (u ≤ t)) : Core u := by
  intro h; apply ht
  vdom [h, hu]

lemma Core.through (ht : Ev (t ≤ probeEnd)) : Core t := by
  intro h
  vdom [h, ht]

omit [Epoch] in
lemma order_ev (t u : ℋ ℝ) : Ev (t ≤ u) ∨ Ev (u ≤ t) :=
  Ev.or_iff.mp (Ev.all (by intro; exact le_total ..))

lemma Core.segment (hs : Core s) (ht : Core t) (hr : Ev (r ∈ uIcc s t)) : Core r := by
  rcases order_ev s t with h | h
  · exact ht.before (by evt [hr, h]; rw [uIcc_of_le h] at hr; exact hr.2)
  · exact hs.before (by evt [hr, h]; rw [uIcc_of_ge h] at hr; exact hr.2)

lemma Core.end_near [Ladder] (ht : K.Bd (-0.03*q) (t - probeEnd)) : Core t := by
  intro h; vdom [h, ht]

/-- A flight interval: forward or ordinary-length. -/
structure Leg (P : Probe) (s t : ℋ ℝ) : Prop where
  start : Safe P s
  stop : Safe P t
  length : ordinary.Dom (max 0 (s - t)) 1

namespace Leg

variable (h : Leg P s t)
include h

lemma atSeg (hr : Ev (r ∈ uIcc s t)) : Safe P r :=
  h.start.segment h.stop hr

lemma left (hr : Ev (r ∈ uIcc s t)) : Leg P s r := by
  have lo : Ev (min s t ≤ r) := hr.mono fun h => h.1
  exact ⟨h.start, h.atSeg hr, by vdom [lo, h.length]⟩

lemma right (hr : Ev (r ∈ uIcc s t)) : Leg P r t := by
  have hi : Ev (r ≤ max s t) := hr.mono fun h => h.2
  exact ⟨h.atSeg hr, h.stop, by vdom [hi, h.length]⟩

lemma move [Ladder] (hr : K.Bd (-0.03*q) (r - t)) : Leg P s r :=
  ⟨h.start, h.stop.move hr, by vdom [hr, h.length]⟩

lemma len : Ev (s ≤ t) ∨ ordinary.Dom (t - s) 1 := by
  rcases order_ev s t with le | le
  · exact .inl le
  · exact .inr (by vdom [le, h.length])

end Leg

section Launch
variable [Ladder] [Ground]

lemma Safe.finish (P : Probe) (ht : Ev (0 ≤ t ∧ t ≤ probeEnd)) : Safe P t := by
  intro u hu
  simp only [probeWindow, interior_Icc, mem_Ioo]
  vdom [ht, hu, (flight P).room, (flight P).stop, one_le_Δ]

lemma terminal (P : Probe) : Station P probeEnd (q - j) :=
  ⟨Geometry.finish (by simp only [sub_self]; exact .zero), Safe.finish P
    ((flight P).late 0 |>.mono fun h => ⟨h.le, le_rfl⟩)⟩

lemma launch (P : Probe) (prev : Bool) : Station P (timeQ prev) q := by
  refine ⟨Geometry.start (.const _), fun u hu => ?_⟩
  simp only [probeWindow, interior_Icc, mem_Ioo]
  obtain ⟨ha, hb⟩ := timeQ_range prev
  vdom [hu, (flight P).late 1, (flight P).stop, one_le_Δ, ha, hb]

lemma Leg.launch (ht : Safe P t) (prev : Bool) : Leg P (timeQ prev) t := by
  refine ⟨(Q.launch ..).safe, ht, ?_⟩
  have h := ht.mem.mono (fun h => h.1)
  vdom [h]

omit [Ladder] in
lemma Core.launch (prev : Bool) : Core (timeQ prev) :=
  .through ((flight default).late (timeQ prev) |>.mono fun h => h.le)

end Launch

/-- Derivative cost of comoving profiles. -/
@[price_unfold] def cap : ℝ := 0.44*q

/-- Time domain for profile solver. -/
def hours [Ladder] (P : Probe) : Zone K cap ℝ where
  has := Safe P
  move ht hd := ht.move (hd.mono (by price))

structure Labels extends Zone K cap (X 3) where
  size {y : ℋ (X 3)} : has y → K.Bd (-0.41*q) y

/-- Label domain for profile solver. -/
def Y [Ladder] : Labels where
  has y := K.Bd (-0.41*q) y
  move h hd := by vdom [h, hd]
  size := id

abbrev region [Ladder] (P : Probe) := (hours P).prod Y.toZone

variable {y : ℋ (X 3)}

lemma Safe.phase [Ground] [Ladder] (ht : Safe P t) (hy : Y.has y) :
    Route.Phase (route P) (t, y) := Geometry.phase _ _ ⟨ht, hy⟩

lemma origin [Ladder] : Y.has 0 := Scale.Bd.zero

/-! ## Domain for symbols -/

abbrev plan := qScope.plan

@[price_unfold] def xCost : ℝ := 0.10*q
@[price_unfold] def kCost : ℝ := -0.90*q

def costPair {n : ℕ} (x k : ℝ) : Fin n ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => x) (fun _ => k)

def costs {n : ℕ} : Fin n ⊕ Fin 3 → ℝ := costPair xCost kCost

structure Cell (P : Probe) (t : ℋ ℝ) (w : ℋ Z3) : Prop where
  x : K.Bd (-xCost) (w.1 - ((route P).center t).1)
  k : K.Bd (-kCost) (w.2 - ((route P).center t).2)

variable {w w' : ℋ Z3}

lemma Cell.move (hw : Cell P t w)
    (hx : K.Bd (-xCost) (w'.1 - w.1)) (hk : K.Bd (-kCost) (w'.2 - w.2)) :
    Cell P t w' := ⟨by vdom [hx, hw.x], by vdom [hk, hw.k]⟩

namespace Auto
scoped macro "plan_price" : tactic =>
  `(tactic| (simp only [plan, Scope.plan, qScope] <;> price))
end Auto

lemma Cell.plan_move [Ladder] (hw : Cell P t w) (h : plan.inBox 0 w w') :
    Cell P t w' :=
  hw.move (h.fst.mono (by plan_price)) (h.snd.mono (by plan_price))

lemma Cell.center : Cell P t ((route P).center t) :=
  ⟨by vdom, by vdom⟩

lemma Safe.cell [Ground] [Ladder] (ht : Safe P t) (hy : Y.has y) :
    Cell P t ((route P).node t y) :=
  ⟨(ht.phase hy).near.mono (by price), (ht.phase hy).close.mono (by price)⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m n : ℝ}

/-- Slice value bound. -/
def Bound (P : Probe) (t : ℋ ℝ) (m : ℝ) (a : ℋ (Z3 → E)) : Prop :=
  ∀ w : ℋ Z3, Cell P t w → K.Bd m (a w)

/-- Slice symbol. -/
def Stamp (P : Probe) (t : ℋ ℝ) (m : ℝ) (a : ℋ (Z3 → E)) : Prop :=
  ∀ w : ℋ Z3, Cell P t w → K.ASym costs m a w

/-- Spacetime symbol at this slice. -/
def Seal (P : Probe) (t : ℋ ℝ) (m : ℝ) (a : ℋ (Z4 → E)) : Prop :=
  ∀ w : ℋ Z3, Cell P t w → K.ASym costs m a (timed t w)

section
omit [Epoch]
lemma price_dom (h : m ≤ n) : K.g.Dom (K.val ^ m) (K.val ^ n) :=
  ((K.pow_mag m).bd.mono h).dom

section ASym
variable {ι : Type} [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℋ (E → F)} {x : ℋ E} {c c' : ι → ℝ}

lemma asym_mono (h : K.ASym c m f x) (hc : ∀ i, c i ≤ c' i) (hm : m ≤ n) :
    K.ASym c' n f x :=
  (h.cost (fun i => price_dom (hc i))).mono (price_dom hm)

lemma asym_bd (h : K.ASym c m f x) : K.Bd m (f x) :=
  .of_dom h.val

lemma asym_pd (h : K.ASym c m f x) (i : ι) :
    K.ASym c (m + c i) (pd i f) x := by
  unfold Scale.ASym
  simp only [fun [Cur] => Real.rpow_add K.pos]
  exact h.pd i le_top

end ASym

lemma pair_pow {N : ℕ} (d e : ℝ) :
    (fun [Cur] (i : Fin N ⊕ Fin 3) => K.val ^ costPair d e i) =
      (fun [Cur] => Sum.elim (fun _ => K.val ^ d) (fun _ => K.val ^ e)) := by
  funext _ i
  cases i <;> rfl

end

section
variable {a b' : ℋ (Z3 → E)}

lemma Stamp.bound (h : Stamp P t m a) : Bound P t m a :=
  fun _ hw => asym_bd (h _ hw)

lemma Stamp.mono (h : Stamp P t m a) (hm : m ≤ n) : Stamp P t n a :=
  fun _ hw => (h _ hw).mono (price_dom hm)

lemma Stamp.sub (h : Stamp P t m a) (hb : Stamp P t m b') : Stamp P t m (a - b') :=
  fun _ hw => (h _ hw).sub (hb _ hw)

lemma Stamp.stencil [Ladder] (h : Stamp P t m a) (hw : Cell P t w) :
    plan.S 0 a w xCost kCost m := by
  intro w' hw'
  have h' := h w' (hw.plan_move hw')
  unfold Scale.ASym costs at h'
  rw [pair_pow] at h'
  exact h'

lemma Cell.box (hw : Cell P t w)
    (h : K.g.Box (fun i => K.val ^ costs i) (w' - w) 1) : Cell P t w' := by
  unfold costs at h
  rw [pair_pow] at h
  exact hw.move (K.bd_of_box h.fst) (K.bd_of_box h.snd)

lemma Stamp.renew (h : Stamp P t m a) (hb : Bound P t n a) :
    Stamp P t n a :=
  fun _ hw => K.renew_costs fun _ hy =>
    let hz := hw.box hy
    ⟨h _ hz, hb _ hz⟩

lemma Stamp.spread (h : Stamp P t m a) (hw : Cell P t w)
    {d : ℝ} (hd : d ≤ 0)
    (hx : K.Bd (d - xCost) (w'.1 - w.1)) (hk : K.Bd (d - kCost) (w'.2 - w.2)) :
    K.Bd (m + d) (a w' - a w) := by
  have h₀ (y : ℋ Z3) (hy : Cell P t y) := h _ hy
  unfold Scale.ASym costs at h₀
  simp only [pair_pow] at h₀
  have h₁ : K.Bd (m + kCost + (d - kCost)) (a w' - a (w'.1, w.2)) := by
    refine Patch.sym_spread (f := fun k => a (w'.1, k)) (fun k he => ?_) hk
    exact (h₀ (w'.1, k) (hw.move (hx.mono (by price [hd])) (he.mono (by price [hd])))).curryRight
      (fun _ _ => trivial)
  have h₂ : K.Bd (m + xCost + (d - xCost)) (a (w'.1, w.2) - a w) := by
    refine Patch.sym_spread (f := fun x => a (x, w.2)) (fun x he => ?_) hx
    exact (h₀ (x, w.2) (hw.move (he.mono (by price [hd])) (by vdom))).curryLeft
      (fun _ _ => trivial)
  vdom [h₁, h₂]

end

section
omit [Epoch]

def timedAxis : Fin 3 ⊕ Fin 3 → Fin 4 ⊕ Fin 3 := Sum.map Fin.succ id

lemma axes_timed (t : ℝ) : AxisMap (some ∘ timedAxis) (timed t) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (timed t) := by unfold timed; fun_prop
  exact ⟨fun _ _ => hs.contDiffAt, pd_phaseSlice t⟩

end

section
variable {a : ℋ (Z4 → E)}

lemma Seal.stamp (h : Seal P t m a) : Stamp P t m (slice a t) :=
  fun w hw => (h w hw).pullAxes _ (Ev.all (axes_timed t))
    (by rintro (i | i) j he <;> cases he <;> exact Gauge.Dom.refl) (fun _ _ _ => trivial)

lemma Seal.mono (h : Seal P t m a) (hm : m ≤ n) : Seal P t n a :=
  fun _ hw => (h _ hw).mono (price_dom hm)

lemma Seal.pd (h : Seal P t m a) (i : Fin 4 ⊕ Fin 3) : Seal P t (m + costs i) (pd i a) :=
  fun _ hw => asym_pd (h _ hw) i

end

/-! ## Symbols from the branch parametrix -/

lemma zero_good : Good 0 := View.Band.zero

lemma one_small [Ladder] : qScope.Small 1 :=
  show K.Bd (0.82*q) 1 from (K.const_bd (1 : ℝ)).mono (by price)

lemma one_arc [Ladder] : qScope.ArcSmall (fun _ => 1) :=
  ⟨.const ⟨_, K.const_bd (1 : ℝ)⟩, fun _ _ => one_small⟩

section
variable [Cur]

abbrev gen (i : ℤ) (f : LF) := qScope.gen (current i f) 1

abbrev lift (i : ℤ) (f : LF) := qScope.lift (current i f) 1

abbrev vel (i : ℤ) (f : LF) := qScope.vel (current i f) 1

end

/-- Arc for rough solutions. -/
structure Drive (f : ℋ (ℝ → LF)) : Prop where
  good (r : ℋ ℝ) : K.Bd 0 r → Good (f r)
  plot : lfView.Plot .arc f

lemma Drive.const {f : ℋ LF} (hf : Good f) : Drive (fun _ => f) :=
  ⟨fun _ _ => hf, fun _ hx => .const_bd (View.Band.bd hf |>.of_val _ hx)⟩

namespace Station
variable [Ground] [Ladder] (st : Station P t ℓ)
include st

/-- Use a branch patch centered on the ray phase point. -/
def patch : Patch qScope where
  z := (route P).pole t
  ℓ := ℓ
  d := z
  freq := st.safe.reg.center_mag st.toLevel
  pos := by change 0 < q; price
  lower := by change 0.96*q ≤ ℓ; price [st.lower]
  upper := by change ℓ ≤ 1.04*q; price [st.upper]
  nonneg := by price
  small := by change _ ≤ _ * q; price

lemma box (hw : Cell P t w) : st.patch.box (timed t w) := by
  refine ⟨?_, hw.k.mono (by change _ ≤ _ * q; price)⟩
  change K.Bd (-0.02*q) (X.cons t w.1 - X.cons t ((route P).center t).1)
  simp only [← X.cons_sub, sub_self]
  estonly [hw.x, show K.Bd (-xCost) (0 : ℋ ℝ) from .zero]

private lemma flight_patch : PrintPatch 55 false st.patch ∧
    (Core t → PrintPatch 20 false st.patch) := by
  refine FlightFilm.probe_patch P st.safe.mem le_rfl ?_ ?_
  · change K.Bd _ (st.patch.z.1 - st.patch.z.1)
    simp only [sub_self]; exact .zero
  · let a : ℋ (X 3) := ‖st.patch.z.2‖⁻¹ • st.patch.z.2
    change Cv (a - a) 0
    simp only [sub_self]
    exact tendsto_const_nhds

lemma printPatch : PrintPatch 55 false st.patch := st.flight_patch.1

variable {f : ℋ LF}

lemma fits (i : ℋ ℤ) (hf : Good f) : st.patch.Fits (current i f) :=
  FilmKit.fits i st.printPatch hf (by norm_num)

lemma base : st.patch.Fits nominal :=
  st.fits 0 zero_good

lemma clean (i : ℋ ℤ) (ht : Core t) (hf : Good f) (hc : EulerClean 20 m f) :
    st.patch.Clean m (current i f) :=
  FilmKit.clean i (st.flight_patch.2 ht) hf (by norm_num) hc

lemma seal_of {a : ℋ (Z4 → E)} (h : st.patch.Sym m a) : Seal P t m a := by
  intro v hv
  refine asym_mono (h _ (st.box hv)) ?_ le_rfl
  rintro (i | i)
  · change z ≤ xCost; price
  · change -ℓ ≤ kCost; price [st.lower]

variable (i : ℋ ℤ)

lemma seal_gen (hf : Good f) : Seal P t ℓ (gen i f) :=
  (st.seal_of (qScope.regular_gen.sym (st.fits i hf) one_small)).mono
    (by rw [one_mul]; exact le_rfl)

lemma seal_lift (hf : Good f) : Seal P t (-ℓ / 2) (lift i f) :=
  (st.seal_of (qScope.regular_lift.sym (st.fits i hf) one_small)).mono
    (by change -(1/2) * ℓ ≤ -ℓ / 2; price)

lemma seal_vel (hf : Good f) : Seal P t ℓ (vel i f) :=
  (st.seal_of (qScope.regular_vel.sym (st.fits i hf) one_small)).mono
    (by rw [one_mul]; exact le_rfl)

lemma arc {f : ℋ (ℝ → LF)} (hf : Drive f) : st.patch.Arc (fun r => current i (f r)) :=
  FilmKit.arc i st.printPatch hf.good (by norm_num) hf.plot

lemma plot_gen {f : ℋ (ℝ → LF)} (hf : Drive f) (hw : Cell P t w) :
    K.Plot .arc (fun r => gen i (f r) (timed t w)) :=
  qScope.regular_gen.plot ((st.arc i hf).atBox (st.box hw)) one_arc

lemma plot_lift {f : ℋ (ℝ → LF)} (hf : Drive f) (hw : Cell P t w) :
    K.Plot .arc (fun r => lift i (f r) (timed t w)) :=
  qScope.regular_lift.plot ((st.arc i hf).atBox (st.box hw)) one_arc

/-- Reach much rougher inputs, giving lip estimates below. -/
lemma broad_arc (hf : Good f) :
    st.patch.Arc (fun r => current i ((r * K.val ^ (0.5 : ℝ)) • f)) := by
  refine FilmKit.arc i st.printPatch (fun r hr => ?_) (show 0 < (0.508 : ℝ) by norm_num)
    (fun x hx => ?_)
  · exact (View.Band.const_smul hf (hr.mul (K.pow_mag _).bd)).grow (by norm_num)
  · exact ((K.plot_id _).mul (.const_bd (K.pow_mag _).bd)).smul
      ((Drive.const hf).plot x hx)

lemma lip (hf : Good f) {a : ℋ (Glass → Z4 → E)}
    (ha : ∀ {D : Patch qScope} {g : ℋ (ℝ → Glass)}, D.Arc g →
      K.Plot .arc (fun r => a (g r) D.z))
    (hb : ∀ {g : ℋ Glass}, st.patch.Fits g → st.patch.Sym m (a g)) {w : ℋ Z4}
    (hw : st.patch.box w) :
    K.Bd (m + (-0.5)) (a (current i f) w - a nominal w) := by
  have h := st.broad_arc i hf
  have hp := ha (h.atBox hw)
  have hr := (K.pow_mag (-0.5)).bd
  have he := hp.lip (fun r hr => asym_bd (hb (h.fits r hr) _ hw))
    (hr.mono (by norm_num)) Scale.Bd.zero (by simpa using hr)
  refine he.congr ?_
  evt [FilmKit.data] with data
  simp only [current, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero,
    one_smul, zero_mul, zero_smul, data.base]
  rfl

lemma lip_gen (hf : Good f) :
    Bound P t (-0.1) (slice (gen i f - gen 0 0) t) :=
  fun _ hw =>
    (st.lip i hf (a := fun g => qScope.gen g 1)
      (fun h => qScope.regular_gen.plot h one_arc)
      (fun h => qScope.regular_gen.sym h one_small) (st.box hw)).mono
      (by change 1*ℓ + _ ≤ _; price [st.upper])

lemma lip_lift (hf : Good f) :
    Bound P t (-0.1) (slice (lift i f - lift 0 0) t) :=
  fun _ hw =>
    (st.lip i hf (a := fun g => qScope.lift g 1)
      (fun h => qScope.regular_lift.plot h one_arc)
      (fun h => qScope.regular_lift.sym h one_small) (st.box hw)).mono
      (by change _ * ℓ + _ ≤ _; price [st.lower])

lemma lip_ham (hf : Good f) :
    Bound P t (-0.1) (slice ((current i f).ham - nominal.ham) t) :=
  fun _ hw =>
    (st.lip i hf (a := Glass.ham)
      (fun h => h.plot_ofPoint Glass.ham_ofPoint)
      (fun h => h.sym_ham) (st.box hw)).mono (by change ℓ + _ ≤ _; price [st.upper])

end Station

/-! ## Bounds for actions on profiles -/

variable {D : Labels}

/-- Value bound on a slice of a tube. -/
def Sup (D : Labels) (m : ℝ) (u : ℋ (X 3 → E)) : Prop :=
  ∀ y : ℋ (X 3), D.has y → K.Bd m (u y)

/-- Spacetime symbol bounds on a slice of a tube. -/
def Joint (D : Labels) (t : ℋ ℝ) (m : ℝ) (u : ℋ (ZY → E)) : Prop :=
  ∀ y : ℋ (X 3), D.has y → K.Sym cap m u (t, y)

lemma Zone.On.sup {f : ℋ (X 3 → E)} (h : D.On m f) : Sup D m f :=
  fun _ hy => h.bd hy

lemma Joint.part {f : ℋ (ZY → E)} (h : Joint D t m f) : D.On m (part f t) :=
  fun y hy => Zone.comp_sym (g := f)
    ((Gauge.Drift.const t).prodMk (Gauge.Drift.kid y)) (h y hy)

lemma Zone.On.joint [Ladder] {f : ℋ (ZY → E)} (h : (region P).On m f)
    (ht : Safe P t) : Joint Y t m f :=
  fun _ hy => h _ ⟨ht, hy⟩

lemma Labels.incl [Ladder] (D : Labels) (hy : D.has y) : Y.has y :=
  D.size hy

/-! ### Re-indexing `T` by stencil shifts

Read its samples at a symbol node `pin` and a profile label `hop`,
with a twist depending only on the time and stencil shift (not the
initial label!). The mapping properties then follow by composition
and averaging. -/

section
variable [Cur]

def dxShift (v : Pair) := K.val ^ (-plan.d) • v.1

def dpShift (v : Pair) := (K.val ^ plan.d * (1 : ℝ)) • v.2

namespace Route
variable (B : Route)

/-- Frequency sample in action. -/
def pin (v : Pair) (z : ZY) : Z3 := (B.x z, B.p z + dpShift v)

/-- Comoving position sample in action. -/
def hop (v : Pair) (z : ZY) := z.2 + (B.R z.1).inv.mv (dxShift v)

def twist (v : Pair) (t : ℝ) := osc (B.χ t (dxShift v))

variable {ι μ : Type} [Fintype μ]

lemma action (z : ZY) (h : B.Ok z.1) (a : Z3 → Matrix ι μ ℂ) (f : X 3 → Vec μ) :
    B.T z.1 a f z.2 =
      expect K (fun v => (a (B.pin v z)).mulVec (B.twist v z.1 • f (B.hop v z))) := by
  unfold T
  rw [Plan.prod_eq]
  refine congrArg (expect K (A := Vec ι)) (funext fun v => ?_)
  change (a (B.pin v z)).mulVec (osc (B.χ z.1 (B.x z + dxShift v - B.x z)) •
    f (B.label z.1 (B.x z + dxShift v))) = _
  rw [add_sub_cancel_left,
    show B.label z.1 (B.x z + dxShift v) = B.hop v z from h.shift ..]
  rfl

end Route
end

variable {shift : ℋ Pair}

lemma dxShift_bd (hv : K.Bd 0 shift) : K.Bd (-(0.7*q)) (dxShift shift) :=
  ((K.pow_mag (-plan.d)).bd.smul hv.fst).mono (by rw [add_zero]; exact le_rfl)

lemma dpShift_bd (hv : K.Bd 0 shift) : K.Bd (0.7*q) (dpShift shift) := by
  simp only [dpShift, mul_one]
  exact ((K.pow_mag plan.d).bd.smul hv.snd).mono (by rw [add_zero]; exact le_rfl)

namespace Safe
variable [Ladder] [Ground] (ht : Safe P t)
include ht

lemma pin (hv : K.Bd 0 shift) (hy : Y.has y) :
    Cell P t ((route P).pin shift (t, y)) :=
  (ht.cell hy).move
    (by simp only [Route.pin, Route.node, sub_self]; exact .zero)
    (by
      change K.Bd _ (_ + dpShift shift - _)
      simp only [Route.node, add_sub_cancel_left]
      exact (dpShift_bd hv).mono (by price))

set_option linter.unusedSectionVars false in -- price uses Ladder during elaboration
lemma sample {δ : ℋ (X 3)} (hy : D.has y) (hv : K.Bd (-0.6*q) δ) :
    D.has (y + ((route P).R t).inv.mv δ) :=
  Zone.add_has hy (by estonly [ht.reg.inv.kval, hv])

lemma hop (hv : K.Bd 0 shift) (hy : D.has y) :
    D.has ((route P).hop shift (t, y)) :=
  ht.sample hy ((dxShift_bd hv).mono (by price))

lemma twist (hv : K.Bd 0 shift) : K.Sym cap 0 ((route P).twist shift) t :=
  ((ht.phase origin).bend_time ((dxShift_bd hv).mono (by price))).kcost (by price)

end Safe

/-! ### Elementary symbol pullbacks -/

section
omit [Epoch]

variable {ι : Type} [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : ℝ} {x : ℋ E}

lemma sym_phase_pull {N : ℕ} {f : ℋ (Z N → F)}
    {xp : ℋ (E → X N)} {ξ : ℋ (E → X 3)} {px pk : ℝ}
    (h : K.ASym (costPair px pk) m f (xp x, ξ x))
    (hx : K.Wander d (-px) xp x) (hξ : K.Wander d (-pk) ξ x) :
    K.Sym d m (fun y => f (xp y, ξ y)) x := by
  refine h.comp (f := fun y => (xp y, ξ y)) ?_
  rw [pair_pow]
  exact hx.kfits.prodMk hξ.kfits

end

omit [Epoch] in
lemma of_time {d : ℝ} {f : ℋ (ℝ → E)}
    (h : K.Sym d m f t) (y : ℋ (X 3)) : K.Sym d m (fun z : ZY => f z.1) (t, y) :=
  Zone.comp_sym (Gauge.Drift.kid (t, y)).fst h

section
variable [Ground] [Ladder]

lemma Safe.pos_sym (ht : Safe P t) (hy : Y.has y) :
    K.Sym slack 0 (route P).x (t, y) := by
  have h : K.Sym slack 0 (fun z => X.tail ((route P).pt z)) (t, y) := by
    estonly [(ht.phase hy).pt]
  simpa [Route.pt] using h

lemma Safe.k_sym (ht : Safe P t) (hy : Y.has y) :
    K.Wander cap (-kCost) (fun z => (route P).p z + dpShift shift) (t, y) :=
  ((ht.phase hy).p.drift.kpay (by price) (by price)).add (.const _)

lemma Stamp.pin {a : ℋ (Z3 → E)}
    (h : Stamp P t m a) (ht : Safe P t) (hy : Y.has y) (hv : K.Bd 0 shift) :
    K.Sym cap m (fun z => a ((route P).pin shift z)) (t, y) :=
  sym_phase_pull (xp := (route P).x) (h _ (ht.pin hv hy))
    ((ht.pos_sym hy).drift.kpay (by price) (by price)) (ht.k_sym hy)

lemma Seal.pin {a : ℋ (Z4 → E)}
    (h : Seal P t m a) (ht : Safe P t) (hy : Y.has y) (hv : K.Bd 0 shift) :
    K.Sym cap m (fun z => a (timed z.1 ((route P).pin shift z))) (t, y) :=
  sym_phase_pull (xp := (route P).pt) (h _ (ht.pin hv hy))
    ((ht.phase hy).pt.drift.kpay (by price) (by price)) (ht.k_sym hy)

lemma Joint.hop {f : ℋ (ZY → E)}
    (h : Joint D t m f) (ht : Safe P t) (hy : D.has y) (hv : K.Bd 0 shift) :
    K.Sym cap m (fun z => f (z.1, (route P).hop shift z)) (t, y) := by
  have hi := Gauge.Drift.kid (K := K) (d := cap) (t, y)
  refine Zone.comp_sym (hi.fst.prodMk (hi.snd.add ?_)) (h _ (ht.hop hv hy))
  have hmv : K.Sym cap (-cap)
      (fun z : ZY => ((route P).R z.1).inv.mv (dxShift shift)) (t, y) := by
    estonly [of_time ht.reg.inv y, dxShift_bd hv]
  exact hmv.drift

end

section
omit [Epoch]
variable {ι : Type} [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma sym_expect {d : ℝ} {x : ℋ E} {f : ℋ (Pair → E → F)}
    (h : ∀ s : ℋ Pair, K.Bd 0 s → K.Sym d m (f s) x) :
    K.Sym d m (fun x => expect K (fun s => f s x)) x := by
  apply PS.Hidden.sym_sum
  · simpa using bd_card K
  · intro i
    estonly [bd_wt K i, h _ ((bd_s K i).prodMk (bd_t K i))]

lemma plot_expect {f : ℋ (Pair → ℝ → F)}
    (h : ∀ s : ℋ Pair, K.Bd 0 s → K.Plot .arc (f s)) :
    K.Plot .arc (fun r => expect K (fun s => f s r)) := by
  apply Scale.Plot.hsum_dep
  · simpa using bd_card K
  · exact fun i _ => (.const_bd (bd_wt K i) : K.Plot .arc _).smul
      (h _ ((bd_s K i).prodMk (bd_t K i)))

end

variable {ι μ : Type} [Fintype ι] [Fintype μ]

namespace Auto
open VacuumCollapse.Extensions
omit [Epoch]

attribute [scoped est] Scale.Bd.ofReal

variable {ν : Type} [Axes E ν] {G : Gauge} {k : ℕ∞} {x : ℋ E} {c : ℋ (ν → ℝ)}

@[scoped est]
lemma sym_mulVec {a : ℋ (E → Matrix ι μ ℂ)} {u : ℋ (E → Vec μ)}
    (ha : G.Sym k a x c s) (hu : G.Sym k u x c t) :
    G.Sym k (fun y => (a y).mulVec (u y)) x c (s * t) :=
  ha.bilinear hu Matrix.mulVecRealCLM

@[scoped est]
lemma plot_mulVec {a : ℋ (ℝ → Matrix ι μ ℂ)} {u : ℋ (ℝ → Vec μ)}
    (ha : K.Plot .arc a) (hu : K.Plot .arc u) :
    K.Plot .arc (fun y => (a y).mulVec (u y)) :=
  ha.bilin hu Matrix.mulVecRealCLM

end Auto
open scoped Auto

/-! ### Mapping properties -/

abbrev Sym3 (ι μ : Type) := Z3 → Matrix ι μ ℂ

section
variable [Ladder] [Ground]

lemma Sup.T {a : ℋ (Sym3 ι μ)} {f : ℋ (X 3 → Vec μ)}
    (h : Sup D m f) (ha : Bound P t n a) (ht : Safe P t) :
    Sup D (n + m) ((route P).T t a f) := by
  intro y hy
  refine Scale.Bd.congr ?_ (ht.ok.mono fun ok => ((route P).action (t, y) ok a f).symm)
  apply bd_expect
  intro v hv
  estonly [ha _ (ht.pin hv (D.incl hy)), (ht.twist hv).kval, h _ (ht.hop hv hy)]

lemma Joint.action {a : ℋ (ℝ → Sym3 ι μ)} {f : ℋ (ZY → Vec μ)}
    (h : Joint D t m f) (ht : Safe P t)
    (ha : ∀ y : ℋ (X 3), Y.has y → ∀ v : ℋ Pair, K.Bd 0 v →
      K.Sym cap n (fun z => a z.1 ((route P).pin v z)) (t, y)) :
    Joint D t (n + m) (fun z => (route P).T z.1 (a z.1) (Q.part f z.1) z.2) := by
  intro y hy
  let g : ℋ (Pair → ZY → Vec ι) := fun v z =>
    (a z.1 ((route P).pin v z)).mulVec
      ((route P).twist v z.1 • f (z.1, (route P).hop v z))
  refine (sym_expect (f := g) ?_).congr (Patch.ev_nhds (K := K) (b := -0.03*q) (fun z hz =>
    (ht.move hz.fst).ok.mono fun ok => (route P).action z ok _ _))
  intro v hv
  unfold g
  estonly [ha y (D.incl hy) v hv, h.hop ht hy hv, of_time (ht.twist hv) y]

lemma Joint.act {a : ℋ (Symbol ι μ)} {f : ℋ (ZY → Vec μ)}
    (h : Joint D t m f) (ha : Seal P t n a) (ht : Safe P t) :
    Joint D t (n + m) ((route P).act a f) :=
  h.action ht (a := slice a) (fun _ hy _ hv => ha.pin ht hy hv)

lemma Zone.On.T {a : ℋ (Sym3 ι μ)} {f : ℋ (X 3 → Vec μ)}
    (h : D.On m f) (ha : Stamp P t n a) (ht : Safe P t) :
    D.On (n + m) ((route P).T t a f) := by
  have hf : Joint D t m (fun z => f z.2) :=
    fun y hy => comp_sym (Gauge.Drift.kid (t, y)).snd (h _ hy)
  exact (hf.action ht (a := fun _ => a) (fun _ hy _ hv => ha.pin ht hy hv)).part

lemma plot_T {a : ℋ (ℝ → Sym3 ι μ)} {f : ℋ (ℝ → X 3 → Vec μ)}
    (ht : Safe P t)
    (ha : ∀ w : ℋ Z3, Cell P t w → K.Plot .arc (fun r => a r w))
    (hf : ∀ y : ℋ (X 3), D.has y → K.Plot .arc (fun r => f r y))
    (hy : D.has y) :
    K.Plot .arc (fun r => (route P).T t (a r) (f r) y) := by
  refine (plot_expect (f := fun v r => (a r ((route P).pin v (t, y))).mulVec
    ((route P).twist v t • f r ((route P).hop v (t, y)))) ?_).congr
      (fun _ _ => ht.ok.mono fun ok => ((route P).action (t, y) ok ..).symm)
  intro v hv
  exact Auto.plot_mulVec (ha _ (ht.pin hv (D.incl hy)))
    ((Scale.Plot.const_bd (ht.twist hv).kval).smul (hf _ (ht.hop hv hy)))

end

namespace Route

section
variable [Cur] (B : Route) (t : ℝ) (a b : Sym3 ι μ) (f g : X 3 → Vec μ)

lemma T_add_left : B.T t (a + b) f = B.T t a f + B.T t b f :=
  funext fun y => plan.prod_add_left 1 a b (B.pad t f _) (B.node t y)

lemma T_zero : B.T t a 0 = 0 := by
  funext y
  rw [T]
  unfold pad
  simp only [Pi.zero_apply, smul_zero, Plan.prod_zero_right]

lemma T_add : B.T t a (f + g) = B.T t a f + B.T t a g := by
  funext y
  simp only [Pi.add_apply, T, ← plan.prod_add_right]
  congr 2
  funext w
  simp only [pad, Pi.add_apply, smul_add]

lemma T_sub_left : B.T t (a - b) f = B.T t a f - B.T t b f :=
  sub_eq_iff_eq_add.mpr (by rw [← T_add_left, sub_add_cancel]) |>.symm

lemma T_sub : B.T t a (f - g) = B.T t a f - B.T t a g :=
  sub_eq_iff_eq_add.mpr (by rw [← T_add, sub_add_cancel]) |>.symm

lemma T_csmul_left (s : ℂ) : B.T t (s • a) f = s • B.T t a f :=
  funext fun y => plan.prod_smul_left 1 a (B.pad t f _) (B.node t y) s

lemma T_csmul (s : ℂ) : B.T t a (s • f) = s • B.T t a f := by
  funext y
  simp only [Pi.smul_apply, T, ← plan.prod_smul_right]
  congr 2
  funext w
  simp only [pad, Pi.smul_apply, smul_comm s]

lemma T_smul_left (s : ℝ) : B.T t (s • a) f = s • B.T t a f := by
  simpa using B.T_csmul_left t a f s

lemma T_smul (s : ℝ) : B.T t a (s • f) = s • B.T t a f := by
  simpa using B.T_csmul t a f s

end
end Route

/-! ### Leading terms -/

@[price_unfold] def mild : ℝ := cap + slack
@[price_unfold] def bend : ℝ := 0.51*q

/-- Envelope with just the profile (no phase bending). -/
def Route.slow {E : Type} (B : Route) (t : ℝ) (f : X 3 → E) (x : X 3) :=
  f (B.label t x)

omit [Epoch] in
lemma Route.deriv_label (B : Route) (t : ℝ) (x : X 3) :
    HasFDerivAt (B.label t) (B.R t).inv.clm x :=
  (B.R t).inv.clm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const _)

variable {x : ℋ (X 3)}

lemma Safe.label_dr [Ground] (ht : Safe P t) (x : ℋ (X 3)) :
    K.Wander mild (-cap) ((route P).label t) x := by
  unfold Route.label
  simp only [sub_eq_add_neg]
  refine Gauge.Drift.translate (f := fun z => ((route P).R t).inv.mv z)
    (Gauge.Drift.of_linear ((route P).R t).inv.clm (fun i => ?_))
  simp only [Mat.clm_apply, ← fun [Cur] => Real.rpow_add K.pos]
  exact (ht.reg.inv.kval.mv (K.const_bd _)).mono (by price) |>.dom

lemma Zone.On.slow [Ground] {f : ℋ (X 3 → E)} (h : D.On m f) (ht : Safe P t)
    (hx : D.has ((route P).label t x)) :
    K.Sym mild m ((route P).slow t f) x :=
  Zone.comp_sym (g := f) (ht.label_dr x) (h _ hx)

lemma Labels.congr (hy : D.has y) (he : Ev (y = x)) : D.has x :=
  D.move hy (by vdom [he])

section
variable [Ground] [Ladder]

lemma Safe.label_near (ht : Safe P t) (hy : D.has y)
    (hx : K.Bd (-0.6*q) (x - (route P).x (t, y))) :
    D.has ((route P).label t x) := by
  refine Labels.congr (ht.sample hy hx) (ht.ok.mono fun ok => ?_)
  rw [← ok.shift, add_sub_cancel]

omit [Ladder] in
lemma Safe.label_here (ht : Safe P t) (hy : D.has y) :
    D.has ((route P).label t ((route P).x (t, y))) :=
  Labels.congr hy (ht.ok.mono fun ok => (ok.left y).symm)

/-- The locally demodulated profile, on the stencil box; input to the
stencil product. See `Route.pad`. -/
lemma Safe.padded (ht : Safe P t) (hy : D.has y) {f : ℋ (X 3 → Vec ι)} (h : D.On m f)
    (hx : K.Bd (-0.6*q) (x - (route P).x (t, y))) :
    K.Sym bend m (fun x => osc ((route P).χ t (x - (route P).x (t, y))) •
      (route P).slow t f x) x := by
  have hc : K.Sym bend 0 (fun x => (route P).χ t (x - (route P).x (t, y))) x := by
    simp only [sub_eq_add_neg]
    exact ((ht.phase (D.incl hy)).bend (by simpa only [← sub_eq_add_neg] using hx)).translate
  exact hc.drift.kcis.ksmul₀ ((h.slow ht (ht.label_near hy hx)).kcost (by price))

lemma Zone.On.pad {f : ℋ (X 3 → Vec ι)} (h : D.On m f) (ht : Safe P t) (hy : D.has y) :
    plan.S 0 ((route P).pad t f ((route P).x (t, y))) ((route P).node t y)
      bend kCost m := by
  intro w hw
  exact (ht.padded hy h (hw.fst.mono (by plan_price))).liftLeft

end

omit [Epoch] in
lemma osc_zero : osc 0 = 1 := by simp [osc]

omit [Epoch] [Fintype ι] in
lemma Route.Ok.pad {B : Route} {t : ℝ} (h : B.Ok t) (f : X 3 → Vec ι) (y : X 3) :
    B.pad t f (B.x (t, y)) (B.node t y) = f y := by
  simp only [Route.pad, Route.node, h.left, sub_self, h.chi_const, osc_zero, one_smul]

lemma unit_small : plan.K.Bd 0 (1 : ℋ ℝ) := K.const_bd _

section
variable [Ladder] [Ground] {a : ℋ (Sym3 ι μ)} {f : ℋ (X 3 → Vec μ)}

lemma Zone.On.constant_T (h : D.On m f) (ht : Safe P t) (hy : D.has y)
    {c : ℋ (Matrix ι μ ℂ)} (hc : K.Modt c) :
    K.Negl ((route P).T t (fun _ => c) f y - c.mulVec (f y)) :=
  ((h.pad ht hy).const_left unit_small (by plan_price) hc).congr (ht.ok.mono fun ok => by
    rw [ok.pad]; rfl)

lemma Zone.On.lead_T (h : D.On m f) (ha : Stamp P t n a)
    (ht : Safe P t) (hy : D.has y) :
    K.Bd (n + m - 0.39*q) ((route P).T t a f y - (a ((route P).node t y)).mulVec (f y)) :=
  ((((ha.stencil (ht.cell (D.incl hy))).mono (by price) le_rfl le_rfl).leading
    (h.pad ht hy) unit_small (by plan_price) (by plan_price)).bd.mono (by price)).congr
      (ht.ok.mono fun ok => by rw [ok.pad]; rfl)

lemma Stamp.at_node {a : ℋ (Z3 → E)} (ha : Stamp P t n a)
    (ht : Safe P t) (hy : Y.has y) :
    K.Bd (n + (-0.30*q)) (a ((route P).node t y) - a ((route P).center t)) :=
  ha.spread Cell.center (by price) ((ht.phase hy).near.mono (by price))
    ((ht.phase hy).close.mono (by price))

lemma Zone.On.center_T (h : D.On m f) (ha : Stamp P t n a)
    (ht : Safe P t) (hy : D.has y) :
    K.Bd (n + m - 0.30*q) ((route P).T t a f y - (a ((route P).center t)).mulVec (f y)) := by
  have he : K.Bd (n + m - 0.30*q) ((a ((route P).node t y)).mulVec (f y) -
      (a ((route P).center t)).mulVec (f y)) := by
    simp only [← Matrix.sub_mulVec]
    estonly [ha.at_node ht (D.incl hy), h.bd hy]
  vdom [he, h.lead_T ha ht hy]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
