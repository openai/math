module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pool.PoolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailTipBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.WaveLimit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Indicial form of both tip wave operators

For the aligned wave operators of both fields, on polite tests
in general and on arbitrary comoving deep shells (toward [V] H2).
Main results at end.

* We package both local and asymptotic statements in `OpForm`.
* `Atlas` expresses identification with an aligned linear equation.
* Facts on time-axis coefficients; conclusion via `Third.Wedge.WaveLimit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

public section
open Wedge PBH ER
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace PBH

@[expose] def advect (R : ℝ → E →L[ℝ] E) (u : X 4 → E) : X 4 → E :=
  fun x => pd 0 u x - R (x 0) (u x)

/-- In the comoving shell, the difference between the scaled wave
operator and `∂z (∂t − R(t))`. -/
@[expose] def opError (D : Drum) (cross : ℝ → ℝ) (R : ℝ → E →L[ℝ] E)
    (ref : ℝ) (P : (X 4 → E) → X 4 → E) (u : X 4 → E) (x : X 4) : E :=
  let h := com D.o D.b ref
  (depth D.b ref (x 0) / cross (x 0)) • P u (h x) - pd 1 (advect R (u ∘ h)) x

open Topology

/-- Local additivity, regularity and echo. -/
structure Adapts (D : Drum) (L : ℝ) (P : (X 4 → E) → X 4 → E) : Prop where
  add_germ {u v w : X 4 → E} {x} (hx : x ∈ D.wedge ∩ D.punct) (hu : CAt 2 u x) (hv : CAt 2 v x)
    (he : w =ᶠ[𝓝 x] u+v) : P w =ᶠ[𝓝 x] P u + P v
  polite {u} (hu : Polite D u) : Polite D (P u)
  echo {u : Bool → X 4 → E} (hu : ∀ i, Polite D (u i)) {z : ℂ}
    (h : Echo D L z u) : Echo D L z (P ∘ u)

omit [CompleteSpace E] in
lemma Adapts.under {D : Drum} {L : ℝ} {P : (X 4 → E) → X 4 → E} {u}
    (h : Adapts D L P) (hd : D.Sound) (hu : Under D u 0) :
    Under D (P u) 0 := /-impl-/ by
  intro t
  filter_upwards [inlet_good hd t, hu.germ hd t] with x hx he
  have hs : CAt 2 u x := CAt.congr (CAt.const _) he
  have ha : u =ᶠ[𝓝 x] u+u := he.trans (by simpa only [add_zero] using (he.add he).symm)
  have h0 := (h.add_germ hx hs hs ha).self_of_nhds
  rw [Pi.add_apply, left_eq_add] at h0
  exact h0

/-- The indicial model, with error tested on unit-cost symbolic fields
on comoving shells of infinitesimal depth. Also bounds forward
propagation cost of the model, and requires local operator properties. -/
structure OpForm (D : Drum) (L β rate : ℝ)
    (P : (X 4 → E) → X 4 → E) (cross : ℝ → ℝ) (R : ℝ → E →L[ℝ] E) : Prop
    extends Adapts D L P where
  pos : ∀ t, 0 < cross t
  periodic : Function.Periodic cross L
  echoR : Function.Periodic R L
  smooth : COn ⊤ cross Set.univ
  smoothR : COn ⊤ R Set.univ
  growth : ∃ C : ℝ, ∀ s t : ℝ, s ≤ t →
    ‖Ode.prop R s t‖ ≤ C * Real.exp (rate*(t-s))
  indicial {ref : ℋ ℝ} {x : ℋ (X 4)}
    (hd : Cv (depth D.b ref (x 0)) 0)
    (hb : ordinary.Dom (X.tail x) 1)
    (hl : ordinary.Dom (1 : ℋ ℝ) ‖X.tail (X.tail x)‖)
    (hx : Ev (com D.o D.b ref x ∈ D.wedge))
    {u : ℋ (X 4 → E)} {w : ℋ ℝ}
    (hu : ordinary.Sym ⊤ (u ∘ com D.o D.b ref) x 1 w) :
    ordinary.Sym ⊤ (opError D cross R ref P u) x 1 (depth D.b ref (x 0) ^ β * w)

end PBH
end

-- begin internal

namespace OperatorProof
open scoped Dominance
open scoped Accelerate FastAdditive

open Wedge Wave Cyl ER Tail PBH Set Filter Topology
open Tail.Pool.Spot hiding depth cap

variable {ι : Type} [Fintype ι]

abbrev Fld (ι : Type) := X 4 → ι → ℝ

/-! ## Locality and echo for any aligned equation -/

structure Atlas (D : Drum) (T : ℝ) (P : Fld ι → Fld ι) (L : LinearEq ι) : Prop where
  periodic : Periodic L T
  smooth : COn ⊤ L (D.wedge ∩ D.punct)
  germ {u x} (hx : x ∈ D.wedge ∩ D.punct) (hu : CAt 2 u x) :
    P u =ᶠ[𝓝 x] fun y => (L y).lhs u y

lemma lhs_eq {L : LinearEq ι} {u v : Fld ι} {x y : X 4} (h : L x = L y)
    (he : ∀ w, pds w u x = pds w v y) : (L x).lhs u x = (L y).lhs v y := by
  have he' : ∀ i j, pd i (pd j u) x = pd i (pd j v) y := fun i j => he [i, j]
  have hj : jet u (pd 0 u) x = jet v (pd 0 v) y := by
    funext i
    match i with
    | none => exact he []
    | some i =>
      rw [jet_pd, jet_pd]
      exact he [i]
  simp only [Coeff.lhs, Coeff.acc, Coeff.vel, WP.vel, h, he, he', hj]

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum} (h : s.Deck D)

/-- For echo we exploit that only agreement on
the set is needed to determine all derivatives on it, via lip domains.
In fact echo can use any fixed 2-by-2 matrix, row by row. -/
lemma Atlas.adapts {P : Fld ι → Fld ι} {L : LinearEq ι} (A : Atlas D s.L P L) (h : s.Deck D) :
    Adapts D s.L P where
  add_germ hx hu hv he := by
    refine (A.germ hx (CAt.congr (hu.add hv) he)).trans ?_
    refine Filter.EventuallyEq.trans ?_ ((A.germ hx hu).add (A.germ hx hv)).symm
    filter_upwards [he.eventually_nhds, hu.eventually (by simp), hv.eventually (by simp)]
      with y he' hu' hv'
    exact ((L y).lhs_congr he').trans ((L y).lhs_add hu' hv')
  polite {u} hu x hx := by
    have fu := hu x hx
    refine CAt.congr ?_ (A.germ hx (fu.lower le_top))
    exact (fu.pds _ le_top).sub ((A.smooth x hx).acc (fu.lower le_top))
  echo {u} hu {z} he x hx i := by
    have hx' : x + X.cons s.L 0 ∈ D.wedge ∩ D.punct := by
      exact ⟨(h.host.stage.periodic_D x).symm.mp hx.1, by simpa [Drum.punct] using hx.2⟩
    have cl : x ∈ closure (interior D.wedge) :=
      h.host.stage.lip.closure_interior.ge (subset_closure hx.1)
    let a := PBH.row z i false
    let b := PBH.row z i true
    change P (u i) (x + X.cons s.L 0) = a • P (u false) x + b • P (u true) x
    have fu := hu false x hx
    have fv := hu true x hx
    have fa : CAt ⊤ (a • u false) x := (CAt.const _).smul fu
    have fb : CAt ⊤ (b • u true) x := (CAt.const _).smul fv
    have fc : CAt ⊤ (a • u false + b • u true) x := fa.add fb
    have g := hu i _ hx'
    have fg : CAt ⊤ (fun y => u i (y + X.cons s.L 0)) x :=
      g.comp x (contDiffAt_id.add contDiffAt_const)
    rw [(A.germ hx' (g.lower le_top)).self_of_nhds,
      (A.germ hx (fu.lower le_top)).self_of_nhds, (A.germ hx (fv.lower le_top)).self_of_nhds,
      ← Coeff.lhs_smul _ _ (fu.lower le_top), ← Coeff.lhs_smul _ _ (fv.lower le_top),
      ← Coeff.lhs_add _ (fa.lower le_top) (fb.lower le_top)]
    refine lhs_eq (A.periodic x) fun w => ?_
    refine (congrFun (pds_comp_add_right w _ _).symm x).trans ?_
    refine pds_eq_boundary cl ?_ w (fg.lower le_top) (fc.lower le_top)
    apply eventuallyEq_nhdsWithin_iff.mpr
    filter_upwards [D.isOpen_punct.mem_nhds hx.2] with y hp hy using he y ⟨hy, hp⟩ i

/-! ## Identifying the wave operators -/
section Desk
open StableAttractors.Extensions

include h

lemma aligned (x : X 4) : Desk.Aligned s.tip x := by
  have hc := h.charts.lower (show 2 ≤ ⊤ from le_top)
  exact ⟨hc.pose_reg _, hc.pose_valid _⟩

lemma lab_field : s.orbit.G ∘ s.tip.psi = s.orbit.g :=
  funext fun x => congrArg s.orbit.g (h.host.solves.charts.phi_psi x)

lemma period_pkg : Periodic (s.tip.package s.orbit.G) s.L := by
  have e (x : X 4) : s.tip.phi (x + X.cons s.L 0) = s.tip.phi x + X.cons s.L 0 :=
    h.charts.phi_shift_one _
  have j : Periodic (jac s.tip.phi) s.L := jac_echo e
  intro x
  unfold Desk.package
  congr 1
  · have link := h.host.settings.periodic.base (D := univ) 1
    rw [Int.cast_one, one_mul] at link
    have me := (link.input (.of_eq (funext h.host.solves.periodic.g))).shift_eq
    unfold Desk.inbox
    rw [lab_field h, Function.comp_apply, e]
    exact congrFun me _
  · exact congrArg Change.invert (Prod.ext (j x) (funext fun i => Function.Periodic.pd j i x))

variable {x : X 4} (hx : x ∈ D.wedge ∩ D.punct)
include hx

lemma pkg_ok : CAt ⊤ (s.tip.package s.orbit.G) x ∧
    s.tip.package s.orbit.G x ∈ Desk.dock := by
  have tube : s.tip.phi x ∈ tube 1 :=
    h.host.solves.charts.domain_subset h.host.stage ⟨x, hx.1, rfl⟩
  have hdata : CAt ⊤ s.tip.f.data (s.tip.phi x) :=
    ER.Ports.base_data h.host.settings.base tube
  have gl : CAt ⊤ s.orbit.g (s.tip.phi x) :=
    interior_subset (h.lab ⟨x, hx, rfl⟩)
  have ph : CAt ⊤ s.tip.phi x := h.phi x trivial
  unfold Desk.package Desk.inbox
  rw [lab_field h]
  constructor
  · exact (((ER.Frozen.input_cAt (gl.lower le_top) hdata).comp x ph).prodMk
      (cAt_invChange (ph.lower le_top) (aligned h x).det))
  exact ⟨h.host.solves.sol.ok.temporal _ ⟨x, ⟨hx.1, trivial⟩, rfl⟩, trivial⟩

lemma temporal : ∀ᶠ y in 𝓝 x, Temporal (unpack (s.orbit.G y)) := by
  obtain ⟨hy, ht⟩ := pkg_ok h hx
  filter_upwards [hy.continuousAt (Desk.open_dock.mem_nhds ht)] with y wy
  have k := wy.1
  unfold Desk.package Desk.inbox at k
  rw [lab_field h] at k
  exact k

omit hx

lemma atlas (P : TenF → Fld ι → Fld ι) {read : Desk.Package → Coeff ι}
    (hr : COn ⊤ read Desk.dock) :
    let L := read ∘ s.tip.package s.orbit.G
    (∀ x u, Desk.Aligned s.tip x → Temporal (unpack (s.orbit.G x)) → CAt 2 u x →
      P (s.orbit.G ∘ s.tip.psi) (u ∘ s.tip.psi) (s.tip.phi x) = (L x).lhs u x) →
    Atlas D s.L (fun u => P s.orbit.g (u ∘ s.tip.psi) ∘ s.tip.phi) L := by
  intro L he
  refine {
    periodic := fun x => congrArg read (period_pkg h x)
    smooth := fun x hx => (hr _ (pkg_ok h hx).2).comp x (pkg_ok h hx).1
    germ := ?_
  }
  intro u x hx hu
  rw [lab_field h] at he
  filter_upwards [temporal h hx, hu.eventually (by decide)] with y ht huy using
    he y u (aligned h y) ht huy

end Desk

/-! ## Indicial form of periodic aligned equations -/

variable [DecidableEq ι]
variable {L : LinearEq ι} {a : ℝ → Coeff ι}
  (hm : ∀ z : (s.pool D).Spot, z.Closed → z.Models L a)

omit [c.Ready] in
lemma growth {r} (hg : (s.pool D).Growth a r) :
    ∃ C : ℝ, ∀ t t' : ℝ, t ≤ t' →
      ‖Ode.prop (Pool.ind s.v a) t t'‖ ≤ C * Real.exp (r * (t' - t)) := by
  obtain ⟨C, _, hC⟩ := Gauge.Dom.uniform
    (p := fun q : ℝ × ℝ => q.1 ≤ q.2)
    (x := fun q => Ode.prop (Pool.ind s.v a) q.1 q.2)
    (a := fun q => Real.exp (r * (q.2 - q.1)))
    fun q hq => hg q.1 q.2 (hq.mono fun hy => ⟨hy, trivial⟩)
  apply Ev.const_iff.mp
  evt [hC]
  exact ⟨C, fun t t' hy => by simpa only [Real.norm_eq_abs, Real.abs_exp] using hC.2 (t, t') hy⟩

include h hm in
lemma form {P : Fld ι → Fld ι} (A : Atlas D s.L P L)
    (he : ∀ t, a t = L (X.cons t focus)) {r} (hg : (s.pool D).Growth a r) :
    ∃ cross R, OpForm D s.L (c.α / 10) r P cross R := by
  have per (t : ℝ) : a (t + s.L) = a t := by
    rw [he, he, ← A.periodic (X.cons t focus), ← X.cons_add, add_zero]
  refine ⟨Source.crossCoeff ∘ a, Pool.ind s.v a, {
    toAdapts := A.adapts h
    pos t := (h.axis_reg hm t).1
    periodic t := congrArg Source.crossCoeff (per t)
    echoR t := by rw [Pool.ind, Pool.ind, per]
    smooth t _ := (h.axis_reg hm t).2.1
    smoothR t _ := (h.axis_reg hm t).2.2
    growth := growth hg
    indicial := ?_
  }⟩
  intro ref x hd hb hl hx u w hu
  rw [h.nest.rates] at hd hx hu ⊢
  rw [h.sound.center] at hx hu
  let z : (s.pool D).Spot :=
    ⟨ref, x, hb, hl, fun hh => cv_zero_iff.mp hd (hh.trans .self_norm), .all trivial⟩
  have hz : z.Closed := hx
  obtain ⟨_, _, model⟩ := hm z hz
  have hok := (cradle h.pool_good z).toOk
  refine ((model.leading (pc := 1) (cap := 1) (speed := 1) (u := fun _ => u)
    hok rfl le_rfl (fun _ => .refl) (fun _ => .refl)
    (hu.liftRight.mask (fun _ _ => trivial))).onFiber.mono ?_).congr ?_
  · have : c.α / 10 ≤ shellGain s.v := by
      rw [shellGain, αs_eq]
      linarith only [((show Source.Good c s.v from h.pool_good.rates).α_bounds 0).1, c.α_pos]
    change (s.pool D).G.Dom (w * 1 ^ 2 * z.d ^ shellGain s.v) (z.d ^ (c.α / 10) * w)
    dominance only [d_pos z, d_bound z, this]
  · evt [hx, cove h.pool_good z, hu.uc 2 le_top] with hw hc hv
    filter_upwards [(com_reg _ _ _ _).continuousAt.eventually
      (A.germ ⟨hw, hc.2⟩ (Shell.aligned_reg hv))] with y hy
    rw [opError, h.sound.center, h.nest.rates, hy]
    rfl

end OperatorProof

-- end internal

/-! ## Results -/
open Wedge PBH ER
open OperatorProof -- internal

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}

public theorem Station.Deck.wave_form (h : s.Deck D) :
    ∃ cross R, OpForm D s.L (c.α / 10) (s.v.κ * Source.m s.v) (wave s) cross R := /-impl-/
  form h h.models_e
    (atlas h s.tip.f.linF Desk.smooth_e (fun _ _ hy ht hu => hy.linF ht hu))
    (fun _ => rfl) h.growth_e

public theorem Station.Deck.gauge_form (h : s.Deck D) :
    ∃ cross R, OpForm D s.L (c.α / 10) 0 (PBH.gauge s) cross R := /-impl-/
  form h h.models_c
    (atlas h s.tip.f.cF Desk.smooth_c (fun _ _ hy ht hu => hy.cF ht hu))
    (fun _ => rfl) h.growth_c

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
