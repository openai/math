module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Story
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

open scoped Names

open_stabilization_methods

/-!
# Passage through the layer

We finish the exterior continuation theorem (`StageAPI`),
using a story through the layer — a WKB representative and
a variation of it, solving approximately after development —
and invoking correction (`EditAPI`).

Here we develop the fields, reading off estimates. Then we
combine with the editing process. In particular:
* `Boarding.negotiate`: recovering the WKB certificate of a
  variation of the corrected solution. The variation of the
  *developed approximate field* incurs equation error suppressed by
  both the variation scale and a high negative power of frequency
  (`Boarding.addendum`), so the linearization must track this
  variation.

## Relation and roadmap

See IV, *Continuing the focused waves through both chambers*, especially
*Outgoing waves near the receiving horizon* (label `iv:N3`). We need
the same high-accuracy continuation across a rim, with leading
modulation and with control of variations. Rather than formalize
the proposition there ad litteram, our statement is set up as
one step in a longer continuation proof. Like the manuscript:

* One eikonal and one circle-wave equation with a principal fast term
  deleted; the restored term is eikonal times fast second derivative,
  with the large frequency factor. (`restore`, `Line.restore_eq` here.)
* The mean gives a global slow equation; the nonconstant harmonics
  and the eikonal lead to transport problems on base rays. The linear
  approximation to this system can be solved in triangular order,
  with angle derivative (hence need to take a primitive) in the fast
  transport (`Model`). Wave inversion for the slow channel uses
  global retarded stability as input (`BulwarkAPI`).
* We stop fast waves early (logarithmic ages), exploiting decay;
  we can lose some decay in transport due e.g. to growth in the
  phase jet. This uses a geometric interface `Screen`.

Implementation differences:

* Finite Picard **in place of** the triangular array of formal
  rows. Rather than treating lots of different products in the
  recursion, we estimate one nonlinear remainder at each step.
  The weighted gains make step increments decrease geometrically.
  We work throughout on the truncated window, paying a very small price
  at each step for cutting off amplitude transport. And the eikonal
  stays approximate; this suffices for the low-level correction
  hypotheses (see `Page.portal`).
* **Collar** prescription and tapered equation in place of exact
  rim jets. We match solutions on an open strip. The incoming request
  prescribes data, including approximate WKB fields on the collar;
  we normalize these fields so their evaluation there is exact.
* Variations by **finite differences**. For example, for linear
  response, one allows arbitrarily tiny steps of data in a direction,
  and recovers approximation even to this accuracy. We don't need
  to handle differentiation inside the WKB construction itself.
  The required path properties are recovered at correction stage.

Files:

* `Edit` — interfaces for final correction and the single-stage result
* `Screen`, `Weights` — geometric interface for ray tubes; two weights
  for phase growth and amplitude decay. Evaluating the field costs
  no extra powers for phase growth (paid by amplitude decay).
* `Cruise` — finite Picard, propagating an accurate WKB variation;
  sets the targets for both model solving and nonlinear gain. Tracks
  the leading term simultaneously with accuracy to high inverse powers.
* `Tackle`, `Model` — three-channel model and its solver
* `Lines`, `Rigging` — concrete model coefficients, agreement at first
  order, and nonlinear gain. For the latter we use pointwise scaling
  to a regime of bounded jets, and keep track of the angle-dependent
  part (`Ripple`) to exploit the decay weight.
* `Story` — normalize and make the Picard argument twice (nominal,
  then variation), for incoming data satisfying the stage hypotheses
* Here — conclude the stage proof, using approximation in physical
  fields (`develop`) and final correction.

The stage statement covers both bounded and unbounded ray ages.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-!
## Developing approximate solutions

We pass from representatives to actual fields.

* `Shows`: the actual field obtained by evaluation in the active
  region. Matching the page there suffices to estimate its equation
  error, even though the environment is nonlocal (`Story.error`).
* `develop`: the field coming from the page through the whole
  layer **and** preserving (in the shadow) the original trace.
  It is a *single* regular field, by agreement on that initial strip.
-/

open Knot Branching.Micro SmoothBranching.Micro Filter

variable {ω : Scale} {d : Deck} {n b k j : ℕ} {δ : Hy ℝ}
variable {S : Hy Screen}
variable {c : Hy Request} {A : Set Sp}

theorem Ticketed.variation {flag} {x y : Hy Cargo} (t : d.Ticketed ω S flag A j k δ c x y) :
    Weight S A j δ (y.2 - x.2) :=
  t.tip.cost.mono (by ugrow [β_tiny ω])

/-! ## Restoring the deleted term -/

namespace Transit

variable {a μ : Hy ℝ} {q : ℕ} {flag : Prop}

theorem twirl_real {f : Carrier} {z} (hf : DifferentiableAt ℝ f z) :
    twirl f z = dTheta f z :=
  congrArg (fun l : Pad →L[ℝ] Ten ℝ => l _) (Dlin_eq hf)

theorem twirl_twice {f : Carrier} {z} (hf : ContDiffAt ℝ 2 f z) :
    twirl (twirl f) z = dTheta (dTheta f) z := by
  have he : twirl f =ᶠ[𝓝 z] dTheta f :=
    (hf.eventually (by decide)).mono fun _ h => twirl_real (h.differentiableAt (by decide))
  rw [twirl_congr he]
  exact twirl_real ((cd_dTheta (m := 1) hf (by decide)).differentiableAt (by decide))

def charge (e : Scalar) (f : Carrier) : Carrier :=
  fun z => e z.1 • twirl (twirl f) z

theorem charge_diff (e g : Scalar) (f h : Carrier) :
    charge g h - charge e f = charge (g-e) h + charge e (h-f) := by
  funext z
  simp only [charge, Pi.add_apply, Pi.sub_apply, map_sub]
  rw [sub_smul, smul_sub, sub_add_sub_cancel]

def restore (d : Deck) (K : ℝ) (x : Cargo) :=
  (d.bill K x).1 - K • charge (d.bill K x).2 x.2.amp

variable (hd : d.Crew ω S q b)
include hd

theorem charge_cost (ha : d.Boxed A) {f : Hy Carrier} {e : Hy Scalar}
    (he : Quote (S.core A) j (fun _ => a) e) (hf : d.Song S flag A (j+2) S.aw μ f) :
    JB (padded A) j (a*μ) (charge e f) := by
  have t := (hf.twist hd ha).twist hd ha
  intro z hz
  by_cases h : Ev (z.1 ∈ S.core A)
  · have i := t.voice.cost.toJB fun z hz => by
      unfold Screen.aw; ugrow [(hd.bank.restrict ha.subset z.1 hz).basic]
    exact (he.pad z h).smul (i z hz) (.const _)
  refine JetAt.zero.congr ?_
  filter_upwards [hz, ev_not.mpr h, t.shape, hd.screen.matches'] with _ hz hh hs m
  have hl : 1 < S.ρ z.1 :=
    lt_of_lt_of_le (by norm_num) (le_of_not_gt (fun h => hh ⟨hz, h⟩))
  filter_upwards [m.flat hd.toFirm ha hs hz hl z.2] with y hy
  exact (congrArg (e y.1 • ·) hy).trans (smul_zero _)

/-- One side of one page: active or collar. -/
structure Line (d : Deck) (ω : Scale) (S : Hy Screen) (flag : Prop) (A : Set Sp) (j k : ℕ)
    (x : Hy Cargo) : Prop where
  box : d.Boxed A
  pack : d.Packed S flag A j (β ω) (x - (d.calm S))
  through : Through S A j (toll ω k) (d.bill ω.K x)

variable {x y : Hy Cargo}

namespace Line

omit hd in
theorem lower (h : Line d ω S flag A n k x) (le : j ≤ n) :
    Line d ω S flag A j k x :=
  ⟨h.box, h.pack.lower le, h.through.lower le⟩

theorem rep (h : Line d ω S flag A j k x) (hj : j < q) : Weight S A j 1 x.2 :=
  Weight.of_diff h.pack.rep ((calm_cost hd hj).restrict h.box.subset) (β_tiny _).bound

omit hd in
theorem song (h : Line d ω S flag A j k x) :
    d.Song S flag A j S.aw 1 x.2.amp := by
  have t : d.Song S flag A j S.aw (β ω) (x.2.amp-0) := h.pack.amp_song
  simpa only [sub_zero] using t.mono (β_tiny _).bound

theorem cost (h : Line d ω S flag A (j+2) k x) :
    JB (padded A) j (ω.K * toll ω k) (restore d ω.K x) :=
  let t := h.through.lower (Nat.le_add_right j 2)
  (t.del.mono (by ugrow [one_le_K ω])).sub
    (((charge_cost hd h.box t.eik h.song).const_smul .rfl).mono (by ugrow []))

theorem cost_diff (hx : Line d ω S flag A (j+2) k x) (hy : Line d ω S flag A (j+2) k y)
    (t : d.Ticketed ω S flag A (j+2) k δ c x y) :
    JB (padded A) j (ω.K * (δ * toll ω k)) (restore d ω.K y - restore d ω.K x) := by
  have le := Nat.le_add_right j 2
  have hdif : d.Song S flag A (j+2) S.aw δ (y.2.amp - x.2.amp) :=
    ⟨⟨(t.variation).amp, fun p => (t.echo p).mono (·.amp)⟩, t.shape⟩
  have e := t.approx.lower le
  have hch : JB (padded A) j (δ * toll ω k)
      (charge (d.bill ω.K y).2 y.2.amp - charge (d.bill ω.K x).2 x.2.amp) := by
    simp only [charge_diff]
    exact JB.add ((charge_cost hd hy.box e.eik hy.song).mono (by unfold toll; ugrow []))
      ((charge_cost hd hx.box (hx.through.lower le).eik hdif).mono (by ugrow []))
  refine ((e.del.mono ?_).sub (hch.const_smul .rfl)).congr (.of_forall ?_)
  · unfold toll; ugrow [one_le_K ω]
  · intro _
    rw [restore, restore, sub_sub_sub_comm (d.bill ω.K y).1 _ (d.bill ω.K x).1 _, ← smul_sub]
    rfl

theorem close (hx : Line d ω S flag A 1 k x) :
    JB A 1 (β ω) (x.2.eval ω.K - d.u.uncurry) :=
  Weight.diff_low (hd.bank.restrict hx.box.subset) hx.pack.rep
    (hx.rep hd (lt_of_lt_of_le (by decide) hd.large))

theorem safe [ClipAPI] (hx : Line d ω S flag A 1 k x) :
    Ev (∀ z ∈ A, Safe d.γ ((output ω.K x).uncurry z)) := by
  simp only [output, uncurry_curry]
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨w, hw, e⟩ := (fixed_base hd.toFirm hd.pos).near
    hd.toFirm (x := z) (hz.mono fun h => hx.box.subset h)
  have h : Near (𝓝 0) (x.2.eval ω.K z - d.u.uncurry z) := by
    rw [near_nhds_iff]
    simpa only [dist_zero_right, Pi.sub_apply] using ((hx.close hd).val hz).trans_strict (β_tiny _)
  have t : Near (𝓝 (d.u.uncurry w)) (x.2.eval ω.K z) := by
    simpa only [sub_add_cancel, zero_add] using h.add e
  exact t.ev ((ClipAPI.isOpen_safe _).eventually_mem (hd.safe w hw))

end Line

abbrev Fout (d : Deck) (K : ℝ) (x : Cargo) := (d.F x.1 (output K x)).uncurry

variable [ClipAPI] [Reduced.ReducedAPI]

theorem Line.restore_eq (hx : Line d ω S flag A 2 k x) :
    Ev (EqOn (restore d ω.K x ∘ angle x.2.φ ω.K⁻¹) (Fout d ω.K x) A) := by
  have t := twice_of_cost (j := 0) (hx.rep hd (lt_of_lt_of_le (by decide) hd.large))
  filter_upwards [(hx.lower (by decide : 1 ≤ 2)).safe hd, t, one_le_K ω] with _ hs ht hk z hz
  have h := ht (angle x.2.φ ω.K⁻¹ z) hz
  rw [Fout, F_restore _ _ (hs z hz)]
  have e : WJ.j2 (output ω.K x).uncurry z = WJ.j2 (x.2.eval ω.K) z := by
    rw [output, uncurry_curry]
  rw [e, Function.comp_apply, restore, Pi.sub_apply, bill_del, sub_eq_iff_eq_add]
  simp only [Pi.smul_apply, charge, bill_eik, twirl_twice h.2.1, smul_smul]
  have r := Reduced.qform.del_eval 1
    (show ω.K⁻¹ ≠ 0 by positivity)
    (d.air ω.K x z) h.1 h.2.2 h.2.1
  rw [inv_inv] at r
  exact r

/-- On reinstating the eikonal term and evaluating, a difference
estimate costs us three frequency powers. -/
theorem Line.restore_cost (hj : j+3 < q) (hx : Line d ω S flag A (j+3) k x)
    (hy : Line d ω S flag A (j+3) k y)
    (t : d.Ticketed ω S flag A (j+3) k δ c x y)
    (rate : δ * (ω.K ^ 3 * toll ω k) ≲ a)
    {z : Hy Sp} (hz : Ev (z ∈ A)) :
    SharpAt ω.K j a (Fout d ω.K y - Fout d ω.K x) z := by
  have le : j ≤ j+3 := by omega
  have lo : 2 ≤ j+3 := by omega
  have m := hd.bank.restrict hx.box.subset z hz
  have mile := m.mileage (le.trans hj.le)
  have t' := Nat.le_succ (j+2)
  have f := turn (one_le_K ω) (v := S.w z ^ 4) (by ugrow [m.mild]) (c := a)
    (((hy.rep hd hj).lower le).φ z hz) (((hx.rep hd hj).lower le).φ z hz)
    ((t.variation.lower le).φ z hz) (fun _ =>
      (hx.lower t').cost_diff hd (hy.lower t') (t.lower t') _ hz)
    (fun _ => hx.cost hd _ hz)
    (by ugrow [mile, m.mild, rate]) (by ugrow [mile, m.mild, rate])
  refine f.germ ?_
  filter_upwards [(hx.lower lo).restore_eq hd, (hy.lower lo).restore_eq hd, hz] with _ ex ey hz
  have h := (hd.open_box hx.box).mem_nhds hz
  exact (ey.eventuallyEq_of_mem h).sub (ex.eventuallyEq_of_mem h)

end Transit

/-! ## Acceptance by the physical operator

Take an actual state matching the page representative on the active
region. The residual considers the physical equation for this state,
and the state in the represented request is only involved on the
collar. No residual estimates are needed for its extension out of
this collar into the rest of the active region.
-/

open Transit

variable {x y : Hy SpanPair} {q : ℕ} {flag : Prop}

theorem Page.outside (p : d.Page ω S flag j k x) : Line d ω S flag d.active j k (outside x) :=
  ⟨.inl rfl, p.anchor.out, p.through⟩

theorem Page.inside (p : d.Page ω S flag j k x) : Line d ω S flag d.collar j k x.1 :=
  ⟨.inr rfl, p.anchor.first, p.collar⟩

def Shows (d : Deck) (ω : Scale) (x : Hy SpanPair) (u : Hy State) :=
  Ev (EqOn u.uncurry (x.2.eval ω.K) d.active)

variable {u v : Hy State}

theorem Shows.quiet : d.Shows ω (d.quiet S) d.u :=
  .of_forall fun _ => congrFun (calm_eval d _ _).symm _

def spray (d : Deck) (K : ℝ) (x : SpanPair) :=
  Fout d K (outside x) - d.veil • Fout d K x.1

namespace Shows

attribute [local irreducible] Doctrine.env

theorem agree [CableAPI] (hd : d.Crew ω S q b) (h : d.Shows ω x u) :
    Ev (EqOn (d.error (sought ω.K x) u).uncurry (d.spray ω.K x) d.active) := by
  filter_upwards [h] with _ he z hz
  have hu : EqOn u.uncurry (output ω.K (outside x)).uncurry d.active := by
    rw [output, uncurry_curry]
    exact he
  have hj := j2_congr (hu.eventuallyEq_of_mem (hd.open_active.mem_nhds hz))
  rw [← uncurry_j2, ← uncurry_j2] at hj

  have hair := congrArg (·.uncurry z) (hd.cable.env_congr (outside x).1 hu)
  have heel := congrArg (clip d.γ).form.resid (congrArg₂ Prod.mk hair hj)
  exact congrArg₂ (· - ·) heel rfl

theorem germ (hd : d.Crew ω S q b) (h : d.Shows ω x u)
    {z : Hy Sp} (hz : Ev (z ∈ d.active)) :
    Ev (u.uncurry =ᶠ[𝓝 z] x.2.eval ω.K) :=
  filter_all _i => (¡h).eventuallyEq_of_mem (hd.open_active.mem_nhds ¡hz)

end Shows

theorem Page.sharp (hd : d.Crew ω S q b) (hj : j+1 < q) (p : d.Page ω S flag (j+1) k x)
    (hu : d.Shows ω x u) :
    Sharp ω.K d.active j 1 u.j1 := by
  intro z hz
  refine ((p.outside.rep hd hj).wave hd.bank hj.le hz).germ ?_
  filter_upwards [Shows.germ hd hu hz] with _ h
  rw [uncurry_j1]
  exact (eventually_eventually_nhds.mpr h.symm).mono fun _ => j1_congr

namespace Story

theorem sharp (hd : d.Crew ω S q b) (hj : j+2 < q) (h : d.Story ω S flag (j+2) k δ c x y)
    (hu : d.Shows ω x u) (hv : d.Shows ω y v) :
    Sharp ω.K d.active j (δ * ω.K) (v-u).j1 := by
  intro z hz
  have le : j+1 ≤ j+2 := by omega
  have f := Weight.diff_wave hd.bank (le.trans hj.le) ((h.right.outside.rep hd hj).lower le)
    (h.left.outside.rep hd hj) (h.ticket.variation.lower le) hz
  refine (f.enlarge (by ugrow [])).germ ?_
  filter_upwards [Shows.germ hd hu hz, Shows.germ hd hv hz] with _ hx hy
  rw [uncurry_j1]
  exact (eventually_eventually_nhds.mpr (hy.sub hx).symm).mono fun _ => j1_congr

private theorem taper (hd : d.Crew ω S q b) {z : Hy Sp} (hz : Ev (z ∈ d.active))
    {f : Hy TenField} {a : Hy ℝ}
    (hf : Ev (z ∈ d.collar) → SharpAt ω.K j a f z) :
    SharpAt ω.K j a (d.veil • f) z := by
  by_cases hc : Ev (z ∈ d.collar)
  · exact ((SharpAt.of_jet (hd.cut.smooth j z hz) (one_le_K ω)).smul (hf hc)
      (.const _)).relax (by ugrow [])
  have he : Ev (d.veil • f =ᶠ[𝓝 z] 0) :=
    filter_all _i => (hd.cut.off z ¡hz ¡(ev_not.mpr hc)).mono fun _ h =>
      (congrArg₂ (fun (a : ℝ) v => a • v) h rfl).trans (zero_smul ..)
  exact SharpAt.of_jet (JetAt.zero.congr he) (one_le_K ω)

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]

theorem error (hd : d.Crew ω S q b) (hj : j+3 < q) (h : d.Story ω S flag (j+3) k δ c x y)
    (hu : d.Shows ω x u) (hv : d.Shows ω y v)
    {a : Hy ℝ} (rate : δ * (ω.K ^ 3 * toll ω k) ≲ a) :
    Sharp ω.K d.active j a (d.error (sought ω.K y) v - d.error (sought ω.K x) u) := by
  intro z hz
  have ht := taper hd hz (h.left.inside.restore_cost hd hj h.right.inside h.collar rate)
  have ho := h.left.outside.restore_cost hd hj h.right.outside h.ticket rate hz
  refine SharpAt.germ (f := (Fout d ω.K (outside y) - Fout d ω.K (outside x)) -
    d.veil • (Fout d ω.K y.1 - Fout d ω.K x.1)) (ho.sub ht) ?_
  filter_upwards [Shows.agree hd hu, Shows.agree hd hv, hz] with _ hx hy hz
  have e := hd.open_active.mem_nhds hz
  rw [smul_sub, sub_sub_sub_comm]
  exact ((hy.eventuallyEq_of_mem e).sub (hx.eventuallyEq_of_mem e)).symm

end Story

/-! ## Developing pages to canonical fields -/

namespace Crossing

variable {u₀ v₀ : State}

theorem lower (h : d.Ext j u₀) (le : n ≤ j) : d.Ext n u₀ :=
  ⟨h.iso.imp (fun _ ha => Iso_of_le ha le), h.per, h.canon⟩

theorem sub_ext (hu : d.Ext j u₀) (hv : d.Ext j v₀) : d.Ext j (u₀ - v₀) :=
  ⟨Iso_valid.sub_mem hu.iso hv.iso, fun t ht => (hu.per t ht).sub (hv.per t ht),
    fun t => (hu.canon t).sub (hv.canon t)⟩

theorem add_ext (hu : d.Ext j u₀) (hv : d.Ext j v₀) : d.Ext j (u₀ + v₀) :=
  ⟨Iso_valid.add_mem hu.iso hv.iso, fun t ht => (hu.per t ht).add (hv.per t ht),
    fun t => (hu.canon t).add (hv.canon t)⟩

theorem smul_ext (hu : d.Ext j u₀) (r : ℝ) : d.Ext j (r • u₀) :=
  ⟨Iso_valid.smul_mem _ hu.iso,
    fun t ht x k => congrArg (r • ·) (hu.per t ht x k),
    fun t => (hu.canon t).smul _⟩

theorem patch_move {f g : State} (hu : d.Patch j f u₀) (hv : d.Patch j (f+g) v₀) :
    d.Patch j g (v₀-u₀) := by
  refine ⟨sub_ext hv.ext hu.ext, ?_⟩
  rw [show v₀-u₀-g = (v₀-(f+g))-(u₀-f) by abel]
  exact fun t x hx => sub_eq_zero.mpr ((hv.vanishes t x hx).trans (hu.vanishes t x hx).symm)

end Crossing

open Crossing

abbrev view (K : ℝ) (x : SpanPair) := x.2.eval K
abbrev inner (K : ℝ) (x : SpanPair) := (sought K x).2.uncurry

def sceneField (d : Deck) (K : ℝ) (x : SpanPair) :=
  d.stack (view K x, inner K x)

/-- Canonical extension of the field determined by a page. -/
def develop (d : Deck) (K : ℝ) (x : SpanPair) : State := d.walk (d.sceneField K x)

structure Presented (d : Deck) (ω : Scale) (n : ℕ) (x : Hy SpanPair)
    (u : Hy State) : Prop where
  shows : d.Shows ω x u
  patch : Ev (d.Patch n (sought ω.K x).2 u)

namespace Page

theorem joins (p : d.Page ω S flag j k x) : Ev (EqOn (view ω.K x) (inner ω.K x) d.row) := by
  filter_upwards [p.anchor.joins] with _ h z hz
  change _ = (Ground.curry (x.1.2.eval _)).uncurry _
  rw [uncurry_curry]
  change x.2.g z + ω.K⁻¹ • x.2.amp (z, _ * x.2.φ z) = _
  rw [h.g hz, h.amp hz, h.φ hz]
  rfl

theorem view_cost (hd : d.Crew ω S q b) (hj : j < q) (p : d.Page ω S flag j k x) :
    JB d.active j (ω.K ^ j) (view ω.K x) := by
  have r : Weight S d.active j 1 x.2 := p.outside.rep hd hj
  have f : JB d.active j (ω.K ^ j * _) (view ω.K x - x.2.g) :=
    fun _ hz => (r.fast hd.bank hj.le r.amp hz).to_jet (one_le_K ω)
  have hz : 1 ≲ ω.K ^ j := by simpa only [one_pow] using (show 1 ≲ ω.K by ugrow [one_le_K ω]).pow j
  have ht : ω.K ^ j * (ω.K⁻¹ * 1) ≲ ω.K ^ j := by ugrow [one_le_K ω]
  simpa only [sub_add_cancel] using (f.mono ht).add (r.g.mono hz)

theorem scene (hd : d.Crew ω S q b) (hj : j < q) (p : d.Page ω S flag j k x)
    {r : Hy ℝ} (hb : Ev (Iso b univ (sought ω.K x).2 r)) :
    JB d.field j (|ω.K ^ j| + |r|) (d.sceneField ω.K x) := by
  refine hd.stack_jb ((p.view_cost hd hj).mono (by ugrow []))
    (JB.mono (a := r) ((JB.of_iso ?_).restrict (subset_univ _)) ?_) p.joins
  · exact ⟨r, hb.mono fun h => Iso_of_le h (hj.trans_le hd.levels), .rfl⟩
  · ugrow []

theorem echo (hd : d.Crew ω S q b) (p : d.Page ω S True j k x) :
    Ev (Rep.Periodic d.active d.P x.2) := by
  filter_upwards [p.outside.pack.echo trivial, hd.calm_echo d.active] with _ h e
  change Rep.Periodic _ _ (x.2-(d.calm S).2) at h
  simpa only [sub_add_cancel] using h.add e

theorem periodic (hd : d.Crew ω S q b) (p : d.Page ω S True j k x)
    (hper : Ev (Function.Periodic (sought ω.K x).2 d.P)) :
    Ev (Function.Periodic (d.develop ω.K x) d.P) :=
  filter_all _i => walk_periodic (hd.stack_shifts ((¡(p.echo hd)).eval _)
    (fun _ _ => jump_periodic ¡hper _))

variable [PanelAPI] [RegAPI] [ParaPhysAPI]

theorem present (hd : d.Crew ω S q b) (pos : 6 ≤ j) (hj : j+10 < q) (p : d.Page ω S flag (j+10) k x)
    (hb : Ev (d.Ext b (sought ω.K x).2)) :
    d.Presented ω j x (d.develop ω.K x) := by
  obtain ⟨_, hr⟩ := ev_exists.mp (hb.mono (·.iso))
  obtain ⟨_, hv, e⟩ := (p.scene hd hj hr).walk hd.radius
  refine ⟨e.mono (fun e _ hz => (e hz.1).trans (stack_active hz)), ?_⟩
  filter_upwards [hv, hb, e, p.joins] with _ hv hb e h
  have le : j ≤ b := by have := hd.levels; omega
  refine ⟨hv, hd.of_shadow (sub_ext hv (Crossing.lower hb le)) pos ?_⟩
  exact fun _ hz => sub_eq_zero.mpr ((e hz.1).trans (stack_shadow h hz))

theorem poly (hd : d.Crew ω S q b) (hj : j+10 < q) (p : d.Page ω S flag (j+10) k x)
    (hb : (sought ω.K x).2 ≲g[ω.poly, Iso b univ] 1) :
    d.develop ω.K x ≲g[ω.poly, Iso j univ] 1 := by
  obtain ⟨_, hr, ht⟩ := hb
  exact (((p.scene hd hj hr).walk hd.radius).1.mono ω.poly.base_le).trans
    (by ugrow [ht, ω.Kpow_poly (j+10)])

theorem coherent (hd : d.Crew ω S q b) (hj : j+10+1 < q)
    (px : d.Page ω S flag (j+10+1) k x) (py : d.Page ω S flag (j+10+1) k y)
    (h : Light ω S d.active (j+10) (y.2-x.2))
    (hg : Negl ω d.shadow (j+10) (inner ω.K y-inner ω.K x)) :
    d.develop ω.K y - d.develop ω.K x ≺₀g[ω.poly, Iso j univ] 1 := by
  have f : Negl ω d.active (j+10) (view ω.K y-view ω.K x) :=
    h.eval_negl hd.bank (by omega) (px.outside.rep hd hj) ((py.outside.rep hd hj).lower (by omega))
  obtain ⟨_, ha, hf, ht⟩ := ((allowance_small _).and (f.allow.and hg.allow)).exists
  have t := (hd.stack_jb hf ht (filter_all _i => fun _ hz =>
    congrArg₂ (· - ·) ((¡py.joins) hz) ((¡px.joins) hz))).walk hd.radius
  refine ((t.1.mono ω.poly.base_le).trans_rel (R := ω.poly.Little) (.inr ha)).congr (.of_forall ?_)
  intro _
  rw [develop, develop, ← map_sub, sceneField, sceneField, ← map_sub]
  rfl

end Page

theorem Presented.close [PanelAPI] [RegAPI] [CanonLogAPI]
    (hd : d.Crew ω S q b) (p : d.Page ω S flag 1 k x) (hp : d.Presented ω j x u)
    (poly : u ≲g[ω.poly, Iso 7 univ] 1)
    (dim : ∀ z : Hy Sp, Ev (z ∈ d.shadow) →
      jnorm 1 ((sought ω.K x).2-d.u).uncurry z ≺[ω.sub] 1) :
    d.Close (sought ω.K x).1 u := by
  have ext : Ev (d.Ext 0 (u-d.u)) := hp.patch.mono fun h =>
    sub_ext (lower h.ext (Nat.zero_le _)) (lower hd.ext (Nat.zero_le _))
  have high : 7 ≤ q := le_trans (by decide) hd.large
  refine ⟨p.outside.pack.dial.trans_rel (.inr (by ugrow [β_tiny ω])),
    (low_canon hd.radius ext (Iso_valid.evValid.sub poly
      ((Iso_valid.bound_const (lower hd.ext high).iso).mono ω.poly.base_le)) ?_).little_mono
      ω.sub.base_le⟩
  intro z hz
  rcases ev_or.mp (hz.mono fun hx => hd.cover hx) with ha|hs
  · have h : JB d.active 1 (β ω) (u-d.u).uncurry :=
      (p.outside.close hd).eqOn hd.open_active (hp.shows.mono fun h _ hz =>
        congrArg₂ (· - ·) (h hz).symm rfl)
    ugrow [(h z ha).bound, β_sub ω]
  have he : Ev (jnorm 1 (u-d.u).uncurry z = jnorm 1 ((sought ω.K x).2-d.u).uncurry z) :=
    filter_all _i => jnorm_congr ((hd.open_shadow.eventually_mem ¡hs).mono fun _ h =>
      congrArg₂ (· - ·) (sub_eq_zero.mp ((¡hp.patch).vanishes.shadow h)) rfl)
  ugrow [he, dim z hs]

namespace Crossing

variable (hd : d.Firm q b)
include hd

theorem base_zero [CableAPI] {p : Request} (e : p.1 = d.ξ)
    (hh : EqOn p.2.uncurry d.u.uncurry (d.shadow ∪ d.collar)) :
    EqOn (d.error p d.u).uncurry 0 d.field := by
  intro z hz
  refine sub_eq_zero.mpr ?_
  change (d.F p.1 d.u).uncurry z =
    Real.smoothTransition (1-d.h (tx (z 0) (sp z))) • (d.F p.1 p.2).uncurry z
  rw [e, tx_sp]
  by_cases hh' : d.h z < 2
  · have hz' := hd.cover hz
    have hz'' : z ∈ d.shadow ∪ d.collar :=
      hz'.symm.imp_right (fun ha => ⟨ha, hh'⟩)
    have hj := j2_congr (hh.eventuallyEq_of_mem
      ((hd.open_shadow.union hd.open_collar).mem_nhds hz''))
    rw [← uncurry_j2, ← uncurry_j2] at hj
    have hm := mem_cube.mpr (Walk.narrow hd.radius hz).le
    have he := (hd.cable.env_collar d.ξ p.2 hm (.inr hh')).trans
      (hd.cable.env_collar d.ξ d.u hm (.inr hh')).symm
    have hf : (d.F d.ξ p.2).uncurry z = (d.F d.ξ d.u).uncurry z :=
      congrArg (clip d.γ).form.resid (congrArg₂ Prod.mk he hj)
    rw [hf]
    rcases hz' with ha | hs
    · rw [hd.equation ha, Pi.zero_apply, smul_zero]
    · rw [Real.smoothTransition.one_of_one_le (by linarith [hs.2]), one_smul]
  have ha : z ∈ d.active := ⟨hz, by linarith [hd.deep]⟩
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  exact hd.equation ha

theorem base_exact [CableAPI] {e : Experiment} (hg : d.Grounded e)
    (he : e.dial = d.ξ) (hp : d.Patch j e.request.2 d.u) :
    d.Exact j e.request d.u :=
  ⟨hp, hd.base_per, base_zero hd he hg.2.2.2⟩

theorem develop_rest [PanelAPI] [ParaPhysAPI] {K} {x : SpanPair}
    {s : Screen} (h : d.Lull s d.active x.2) (e : EqOn (inner K x) d.u.uncurry d.shadow) :
    d.develop K x = d.u := by
  refine (walk_congr ?_).trans (walk_ext hd.radius hd.ext (le_trans (by decide) hd.large))
  intro z hz
  by_cases ha : z ∈ d.active
  · exact (stack_active ha).trans (h.eval _ ha)
  · exact (ite_eq_right ha).trans (e ((hd.cover hz).resolve_left ha))

theorem sharp_abs [CableAPI] (p : Hy Request) (u : Hy State) {a : Hy ℝ}
    (h : Sharp ω.K d.active j a (d.error p u - d.error (sought ω.K (d.quiet S)) d.u)) :
    Sharp ω.K d.active j a (d.error p u) := by
  simp only [quiet_sought] at h
  intro z hz
  refine SharpAt.germ (h z hz) ?_
  have he : EqOn (d.error (d.ξ,d.u) d.u).uncurry 0 d.field := base_zero hd rfl (fun _ _ => rfl)
  filter_upwards [hz] with _ hz
  exact (d.open_field.eventually_mem hz.1).mono fun x hx =>
    show (d.error p u).uncurry x - (d.error (d.ξ,d.u) d.u).uncurry x = _ by
      rw [he hx, Pi.zero_apply, sub_zero]

end Crossing

variable {e e' : Hy Experiment} {s : Hy Request}

/-! ## Reading accuracy from stories

The label uses the fee from evaluation, irrespective of errors
of representation of a state. Thus label accuracy after correction
amounts only to keeping the evaluation error small.
-/

/-- Evaluation error relative to a showing state becomes
error relative to evaluation on the active region. -/
theorem Shows.gap (hd : d.Crew ω S q b) (hv : d.Shows ω x v) {a : Hy ℝ}
    (he : JB d.active n a (u-v).uncurry) :
    JB d.active n a (u.uncurry - x.2.eval ω.K) :=
  he.eqOn hd.open_active (hv.mono fun he _ hz => congrArg₂ (· - ·) rfl (he hz))

namespace Page

variable (hd : d.Crew ω S q b)
include hd

theorem off_packet (p : d.Page ω S flag j k x) :
    Ev (EqOn x.2.amp 0 (padded (d.active ∩ d.beam.clear q ω.K))) :=
  filter_all _i => fun z hz => (¡p.outside.song.shape).support z.1 hz.1
    (((¡hd.screen.matches').clear hz.1).mp hz.2) z.2

/-- The mark goes further by using environment from the actual
state; we have it at the low order used for correction. -/
theorem portal [CableAPI] [ClipAPI] [Reduced.ReducedAPI]
    (p : d.Page ω S flag 7 k x) (hk : 8 ≤ k)
    (gap : JB d.active 2 (dew ω) (u.uncurry - x.2.eval ω.K)) :
    d.Portal ω x.1.1 u := by
  have hu := gap.lower (by decide : 1 ≤ 2)
  have through := (p.through.lower (by decide : 1 ≤ 7)).mono (Kpow_inv_le ω hk)
  have le : 1+2 < q := lt_of_lt_of_le (by decide) hd.large
  have mark := transfer_fee hd le
    ((toll_strict ω (by decide)).bound.trans (σ_β ω).bound)
    (anchored hd le (p.outside.pack.lower (by decide))) through hu
  have cost : Weight S d.active 7 (β ω) (x.2 - (d.calm S).2) :=
    p.outside.pack.rep
  have fee : β ω ≲ fog ω := by unfold fog; ugrow [one_le_K ω, β_high ω]
  refine ⟨x.2, q, le_trans (by decide) hd.large, hd.road, ?_,
    (cost.slow.lower (by decide)).mono fee, gap, ?_⟩
  · exact (p.off_packet hd).mono fun e x hx ho t => e ⟨hx,ho⟩
  intro z hz
  have ha := hz.mono (·.1)
  have m := hd.bank z ha
  have hc : Ev (z ∈ S.core d.active) := by
    filter_upwards [hd.screen.matches', hz] with _ e hz
    exact ⟨hz.1, (e.core z hz.1).mpr ⟨hz.2.1.trans (by norm_num), hz.2.2⟩⟩
  refine ⟨((cost.φ z ha).relax m.foggy).congr ?_, mark.eik z hc,
    fun t => ⟨((cost.amp_rest.lower (by decide)) (z,t) ha).relax ?_, mark.del (z,t) ha⟩⟩
  · filter_upwards [hc, hd.screen.matches', hd.open_core] with _ hc e op
    exact Filter.EventuallyEq.sub .rfl (e.agrees.symm.eventuallyEq_of_mem (op.mem_nhds hc))
  · unfold Screen.aw; ugrow [m.basic, fee]

end Page

/-- For a west deck (bounded flight), our screened cost convention
agrees with the unweighted one. -/
theorem Crew.accurate (hd : d.Crew ω S q b) (west : d.rate ≤ 0) {s : Hy Stamp}
    (tip : Tip ω S d.active n δ c.2.uncurry s.1)
    (shape : Ev (Next.Shape S.toBeam d.active s.1.amp))
    (through : Through S d.active n (δ * toll ω n) s.2.1)
    (gap : JB d.active n (δ * toll ω n) s.2.2) :
    Accurate ω d.beam d.active n δ c.2.uncurry s := by
  have same := hd.same_west west
  refine ⟨tip.leads (hd.west_easy west),
    filter_all _i => ((¡same).shape _).mp ¡shape,
    through.del, fun _ hx => through.eik _ ?_, gap⟩
  filter_upwards [hx, same] with _ hx m
  rwa [m.core]

namespace Story

variable (hd : d.Crew ω S q b) (pos : 0 < n) (room : n < q)
include hd pos room

theorem glint (h : d.Story ω S flag n k δ c x y) (nz : Ev (δ ≠ 0))
    {f : Hy TenField}
    (cost : JB d.active n (δ * toll ω n) (δ • f - (y.2.eval ω.K - x.2.eval ω.K))) :
    GlintAt ω d.active (d.beam.clear q ω.K) n (f - ω.σ • c.2.uncurry) :=
  h.ticket.tip.glint hd.bank pos nz
    ((h.left.outside.rep hd room).lower (Nat.zero_le _))
    ((h.right.outside.rep hd room).lower (Nat.zero_le _))
    ((Weight.amp_rest h.left.outside.pack.rep).lower pos)
    ((h.left.off_packet hd).and (h.right.off_packet hd)) cost

variable (le : n ≤ k)
include le

/-- Estimate a difference of labels for a movement away from a showing
state towards the target. Only the error in movement, not the full
state error, needs to be small for this conclusion. -/
theorem motion (h : d.Story ω S flag n k δ c x y) (nz : Ev (δ ≠ 0))
    (hu : d.Shows ω x u) (hv : d.Shows ω y v)
    (u' w : Hy State)
    (he : JB d.active n (δ * toll ω n) (δ • w - (v-u)).uncurry) :
    GlintAt ω d.active (d.beam.clear q ω.K) n (w.uncurry - ω.σ • c.2.uncurry) ∧
      (d.rate ≤ 0 → Accurate ω d.beam d.active n δ c.2.uncurry
        (d.label ω.K (y.1.1,u' + δ • w) y.2 - d.label ω.K (x.1.1,u') x.2)) := by
  have cost : JB d.active n (δ * toll ω n)
      (δ • w.uncurry - (y.2.eval ω.K - x.2.eval ω.K)) :=
    he.eqOn hd.open_active (filter_all _i => fun _ hz =>
      congrArg₂ (· - ·) rfl (congrArg₂ (· - ·) ((¡hv) hz) ((¡hu) hz)))
  have t := h.ticket.lower_accuracy le
  refine ⟨h.glint hd pos room nz cost, fun west => hd.accurate west t.tip t.shape t.approx ?_⟩
  change JB _ _ _ ((u'.uncurry + δ • w.uncurry - _) - (u'.uncurry - _))
  exact cost.congr (.of_forall (by intros; abel))

theorem nominal (h : d.Story ω S flag n k 1 c (d.quiet S) y)
    (gap : JB d.active n (toll ω n) (u.uncurry - y.2.eval ω.K)) :
    GlintAt ω d.active (d.beam.clear q ω.K) n
      ((u-d.u).uncurry - ω.σ • c.2.uncurry) ∧
    HazeAt ω d.active n (u-d.u).uncurry ∧
    (d.rate ≤ 0 → Accurate ω d.beam d.active n 1 c.2.uncurry
      (d.label ω.K (y.1.1,u) y.2 - d.blank)) := by
  have cost : Weight S d.active n (β ω) (y.2 - rest S.toBeam d.u.uncurry) :=
    h.right.outside.pack.rep
  refine ⟨h.glint hd pos room (.of_forall one_ne_zero) ?_,
    cost.haze hd.bank room.le pos (h.right.outside.rep hd room) gap,
    fun west => hd.accurate west ?_ h.ticket.shape ?_ ?_⟩
  · change JB _ _ _ ((1 : ℝ) • (u.uncurry - d.u.uncurry) - (_ - (d.calm S).2.eval ω.K))
    simpa only [one_mul, one_smul, calm_eval, sub_sub_sub_cancel_right] using gap
  · exact Tip.change_rest h.ticket.tip hd.open_active
      (hd.screen.matches'.mono fun m => m.west west)
  · change Through _ _ _ _ (d.bill ω.K (outside y) - 0)
    simpa only [one_mul, sub_zero] using h.right.through.mono (Kpow_inv_le ω le)
  · change JB _ _ _ (u.uncurry - y.2.eval ω.K - 0)
    simpa only [one_mul, sub_zero] using gap

end Story

/-! ## Entering correction

Use the editing theorem to order `2*n`; we retain order `n` with
ample reserves.
-/

def rough (d : Deck) (S : Screen) (K σ : ℝ) (n : ℕ) (e : Experiment) :=
  d.develop K (d.basePage S K σ n e)

namespace Stocked

variable (ok : d.Stocked ω S n b)
include ok

theorem slack : 200 ≤ n ∧ 200*n + 200 ≤ depthGoal n ∧ depthGoal n < 2 * fuel n :=
  ⟨(le_trans (by decide) ok.1), by unfold depthGoal; have := ok.1; unfold W at *; omega,
    by have := ok.goal_room; omega⟩

theorem rate : ω.K ^ 3 * toll ω (depthGoal n) ≲ toll ω (100*(2*n)) := by
  have le : 100*(2*n)+3 ≤ depthGoal n := by have := ok.slack; omega
  have h := Kpow_inv_le ω le
  simp only [pow_add] at h
  unfold toll
  ugrow [h]

theorem size : 1000 * W ≤ 2*n := ok.1.trans (by omega)

theorem range : 20 * (2*n) ≤ 2 * fuel n := by have := ok.slack; omega

end Stocked

theorem Boarding.trace_poly (h : d.Boarding ω n b e) :
    e.request.2 ≲g[ω.poly, Iso b univ] 1 :=
  h.poly.map (.of_forall (fun _ h => h.2))

theorem Presented.lower (hp : d.Presented ω j x u) (le : n ≤ j) : d.Presented ω n x u :=
  ⟨hp.shows, hp.patch.mono fun h => ⟨Crossing.lower h.ext le, h.vanishes⟩⟩

variable [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]
  [CableAPI] [ClipAPI] [Reduced.ReducedAPI]

namespace Boarding

variable (h : d.Boarding ω n b e) (ok : d.Stocked ω S n b)
include h ok

theorem story :
    d.Story ω S True (depthGoal n) (depthGoal n) 1 e.col (d.quiet S) (d.basePage S ω.K ω.σ n e) :=
  (h.first ok).lower goal_mid

theorem shows :
    d.Presented ω (10*(2*n)) (d.basePage S ω.K ω.σ n e) (d.rough S ω.K ω.σ n e) := by
  have := ok.slack
  refine Page.present ok.2 (by omega) (by omega) ((h.story ok).right.lower (by omega)) ?_
  simpa only [base_sought] using h.high.mono (·.2)

theorem patch :
    Ev (d.Patch (10*(2*n)) e.request.2 (d.rough S ω.K ω.σ n e)) := by
  simpa only [base_sought] using (h.shows ok).patch

theorem forecast [CanonLogAPI] :
    d.Forecast (10*(2*n)) e.dial (d.rough S ω.K ω.σ n e) := by
  have := ok.slack
  have p := (h.story ok).right
  refine ⟨Presented.close ok.2 (p.lower (by omega)) (h.shows ok) ?_ ?_,
    h.valid, (h.patch ok).mono (·.ext),
    p.periodic ok.2 (by simpa only [base_sought] using h.echo.mono (·.1))⟩
  · exact Page.poly ok.2 (by omega) (p.lower (by omega))
      (by simpa only [base_sought] using h.trace_poly)
  · simpa only [base_sought] using h.dim

theorem draft [CanonLogAPI] :
    d.Draft ω b (2*n) e.request (d.rough S ω.K ω.σ n e) := by
  have := ok.slack
  have t := h.story ok
  have hv := (h.shows ok).shows
  refine ⟨h.forecast ok, filter_all _i => ⟨(¡h.high).2, (¡h.echo).1⟩,
    (h.patch ok).mono (·.vanishes),
    Page.sharp ok.2 (by omega) (t.right.lower (by omega)) hv, ?_, ?_⟩
  · have hj : 9*(2*n)+3 ≤ depthGoal n := by omega
    simpa only [base_sought] using sharp_abs ok.2.toFirm _ _
      (Story.error ok.2 (by omega) (t.lower hj) Shows.quiet hv
        (by simpa only [one_mul] using ok.rate))
  · intro u hu
    exact (t.right.lower (by omega)).portal ok.2 (by omega)
      (hv.gap ok.2 ((JB.of_iso (((GBound.of_ball hu).iso_of_le (by omega)).trans_base
        (Kpow_inv_le ω (by decide)))).restrict (subset_univ _)))

theorem paired (p : d.Paired ω n e e') (h' : d.Boarding ω n b e') :
    d.rough S ω.K ω.σ n e' - d.rough S ω.K ω.σ n e ≺₀g[ω.poly, Iso (4*(2*n)) univ] 1 := by
  have := ok.slack
  have le := ok.goal_le
  refine Page.coherent ok.2 (by omega) ((h.story ok).right.lower (by omega))
    ((h'.story ok).right.lower (by omega)) ((p.coherence ok h h').lower
      (le_trans (by omega) goal_mid)) ?_
  simp only [inner, base_sought]
  exact p.request (by omega)

theorem copy_grounded
    (cp : d.Copy ω b (2*n) e.request (d.rough S ω.K ω.σ n e) u)
    (hg : Ev (d.Grounded e)) :
    Ev (u = d.u ∧ (d.rate ≤ 0 → d.Rested d.active (d.basePage S ω.K ω.σ n e).2)) := by
  have hp : Ev (d.Patch (4*(2*n)) e.request.2 (d.rough S ω.K ω.σ n e)) :=
    (h.patch ok).mono fun hp => ⟨Crossing.lower hp.ext (by omega), hp.vanishes⟩
  filter_upwards [hp, h.rest ok hg, h.dial_eq hg, cp.uniq, hg, one_le_K ω,
    ok.2.screen.matches'] with _ hp hr he hu hg hk m
  have heq : d.rough S ω.K ω.σ n e = d.u := develop_rest ok.2.toFirm hr (by
    rw [inner, base_sought]
    exact fun _ hz => hg.2.2.2 (.inl hz))
  rw [heq] at hp hu
  refine ⟨(hu _ ?_ (base_exact ok.2.toFirm hg he hp)).symm, fun w => hr.rested (m.west w)⟩
  rw [Inside, sub_self]
  exact Iso_valid.mono Iso_valid.zero (by positivity)

theorem addendum
    (t : d.Story ω S flag (depthGoal n) (depthGoal n) δ c (d.basePage S ω.K ω.σ n e) y)
    (he : ∀ [UIdx], sought ω.K y = e.request + δ • s)
    (hs : Ev (d.Ready b s)) :
    ∃ v : Hy State, d.Shows ω y v ∧
      d.Addendum ω (2*n) e.request (d.rough S ω.K ω.σ n e) s δ (v - d.rough S ω.K ω.σ n e) := by
  have := ok.slack
  have hb : Ev (d.Ext b (sought ω.K y).2) := by
    simp only [he]
    exact filter_all _i => add_ext (¡h.high).2 (smul_ext (¡hs).2 _)
  have hb' := (h.shows ok).lower (by omega : 4*(2*n) ≤ 10*(2*n))
  have hv := Page.present (j := 4*(2*n)) ok.2 (by omega) (by omega) (t.right.lower (by omega)) hb
  refine ⟨_, hv.shows, ?_, Story.sharp ok.2 (by omega) (t.lower (by omega)) hb'.shows hv.shows, ?_⟩
  · filter_upwards [hb'.patch, hv.patch] with _ hp hv
    rw [base_sought] at hp
    rw [he] at hv
    exact patch_move hp hv
  · have le : 3*(2*n)+3 ≤ depthGoal n := by omega
    simpa only [base_sought, he, add_sub_cancel] using
      Story.error ok.2 (by omega) (t.lower le) hb'.shows hv.shows
        ((show δ ≲ δ from .rfl).mul ok.rate)

theorem negotiate
    (cp : d.Copy ω b (2*n) e.request (d.rough S ω.K ω.σ n e) u)
    (hs : Ev (d.Ready b s)) (hc : d.Column (fuel n) c)
    (he : Ev (s.1 = ω.σ • c.1)) (ht : d.Twin ω d.collar (fuel n) e.request e.rep s c) :
    GlintAt ω d.active (d.beam.clear (2 * fuel n) ω.K) n
      ((d.flow e.request u s).uncurry - ω.σ • c.2.uncurry) ∧
    (d.rate ≤ 0 → d.Twin ω d.active n (e.dial,u) (d.basePage S ω.K ω.σ n e).2
      (s.1, d.flow e.request u s) c) := by
  -- Handle one arbitrary tolerance for both conclusions at once.
  unfold Twin
  have push {G W : Prop} {P : Hy ℝ → Prop}
      (step : ∀ t : Hy ℝ, Ev (0 < t) → G ∧ (W → @P @t)) :
      G ∧ (W → ∀ t : Hy ℝ, Ev (0 < t) → @P @t) :=
    ⟨(step 1 (.of_forall zero_lt_one)).1, fun w t ht => (step t ht).2 w⟩
  apply push
  have hb : s.1 ≲g[slotsGauge] 1 :=
    ((dial_valid.smul (s := 1) (by ugrow [σ_tiny ω]) hc.knobs).trans_base (by ugrow [])).congr
      (he.mono Eq.symm)
  obtain ⟨t, hp, ht'⟩ := cp.close_flow s hs hb
  intro tol htol
  -- Ask for incoming WKB data sufficiently close for the linearization estimate.
  obtain ⟨δ, r, hδ, cert⟩ := ht (min 1 (min t tol))
    (filter_all _i => lt_min zero_lt_one (lt_min ¡hp ¡htol))
  simp only [mem_Ioo, lt_min_iff] at hδ
  have hsmall : δ ≲ 1 := .of_le (hδ.mono (·.1.le)) (hδ.mono (·.2.1.le))
  have story := h.second ok hc he hsmall cert
  obtain ⟨v, hv, hy⟩ := h.addendum ok story (fun [_] => alt_sought ..) hs
  -- Now linearization approximates the developed increment.
  have cost := ht' δ (hδ.mono fun h => ⟨h.1, h.2.2.1⟩) _ hy
  have := ok.slack
  have hr : n ≤ depthGoal n := by omega
  have motion := (story.lower hr).motion ok.2 (by omega) (by omega) hr
    (hδ.mono fun h => h.1.ne') (h.shows ok).shows hv u (d.flow e.request u s)
    ((JB.of_iso (((cost.iso_of_le (by omega)).trans_base
      (.mul .rfl (Kpow_inv_le ω (by omega)))))).restrict (subset_univ _))
  exact ⟨motion.1, fun w => ⟨δ, _, hδ.mono (fun h => ⟨h.1,h.2.2.2⟩), motion.2 w⟩⟩

variable [CanonLogAPI]

theorem arrives
    (cp : d.Copy ω b (2*n) e.request (d.rough S ω.K ω.σ n e) u) :
    d.Arrival ω n b e u (d.basePage S ω.K ω.σ n e).2 := by
  have := ok.slack
  have c := (h.forecast ok).close
  have low : u - d.rough S ω.K ω.σ n e ≺₀g[Iso 1 univ] 1 :=
    (cp.close.iso_of_le (by omega)).trans_rel (by
      have hs := toll_strict ω (show 1 ≤ 2*n by omega)
      unfold toll at hs
      ugrow [hs, σ_tiny ω])
  have cost : JB d.active n (toll ω n) (u - d.rough S ω.K ω.σ n e).uncurry :=
    (JB.of_iso ((cp.close.iso_of_le (by omega)).trans_base (Kpow_inv_le ω (by omega)))).restrict
      (subset_univ _)
  have t := h.story ok
  obtain ⟨pu, pf⟩ := cp.poly h.trace_poly h.bounded
  have gap := (h.shows ok).shows.gap ok.2 cost
  have hr : n ≤ depthGoal n := by omega
  obtain ⟨glint,haze,cert⟩ := (t.lower hr).nominal ok.2 (by omega) (by omega) hr gap
  refine ⟨cp.solves, cp.stable, ⟨c.dial, ?_⟩, ?_, pu, glint, haze, cert,
    t.right.echo ok.2, h.copy_grounded ok cp,
    cp.solves_flow, cp.shift_flow, pf,
    fun _ _ hs hc he ht => (h.negotiate ok cp hs hc he ht).1,
    fun w _ _ hs hc he ht => (h.negotiate ok cp hs hc he ht).2 w⟩
  · simpa only [sub_add_sub_cancel] using Iso_valid.evValid.add low c.state
  · exact (t.right.lower (by omega)).portal ok.2 (by omega)
      ((gap.lower (by omega)).mono (Kpow_inv_le ω (by omega)))

end Boarding

/-! ## Stage procedure -/

def screen (d : Deck) (ω : Scale) (n : ℕ) : Hy Screen :=
  Classical.epsilon (α := Hy Screen) (Screen.Good d (2 * fuel n) ω)

variable [ScreenAPI]

omit [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI] [Reduced.ReducedAPI] in
theorem Equipped.stock (eq : d.Equipped n b) :
    d.Stocked ω (d.screen ω n) n b :=
  ⟨eq.1, eq.2, Classical.epsilon_spec (by
    obtain ⟨_, c⟩ := crew eq.2 ω
    exact ⟨_, c.screen⟩)⟩

@[instance_reducible]
def makeProcedure : Procedure where
  voyage d ω n _ e := d.edit (2*n) ω.K e.request (d.rough (d.screen ω n) ω.K ω.σ n e)
  logbook d ω n _ e := (d.basePage (d.screen ω n) ω.K ω.σ n e).2

attribute [local instance] makeProcedure in
theorem makeStageAPI [EditAPI] [CanonLogAPI] : @StageAPI makeProcedure where
  arrive eq h :=
    let ok := eq.stock
    h.arrives ok (EditAPI.correct eq.2 ok.size ok.range (h.draft ok))
  coherence {d ω n b e f} eq h h' p :=
    let ok := eq.stock
    ((p.coherence ok h h').lower (le_trans (by have := ok.slack; omega) goal_mid)).negl ok.2.bank
  jets {P _ _ _ d ω n b E s D} eq hD h pairs data ready :=
    let ok := eq.stock
    EditAPI.path (p := fun x => (E x).request) (dp := s)
      (a := fun x => d.rough (d.screen ω n) ω.K ω.σ n (E x))
      eq.2 ok.size ok.range hD (fun x hx => (h x hx).draft ok)
      (fun x y hx hy hxy => (h x hx).paired ok (pairs x y hx hy hxy) (h y hy)) data ready

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.Deck.makeProcedure
  Stabilization.Branching.Stab.Laser.Next.Deck.makeStageAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
