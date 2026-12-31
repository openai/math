module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Drive
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Bureau
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Sailing
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix

/-!
# Paying for motion

Cruising is the general case of just the relabeling argument;
also used on the final workspace in K. On a Desk we additionally
have star tests and a vorticity-marker hypothesis allowing us
to pay for the Euler nonlinearity with an RI raw forcing.
That payment works at a larger radius: it then gives a Coupon.

Then, interpretation of an invoice. The simple criterion, also used
on the larger K workspace, is `Rental.linear_iff`: what we must solve
in linearized variables. In E/P, `Rental.station` handles the nonlinear
criterion: settlement is precisely Euler (and launch) for the new motion,
together with the claim (circle and station bill equations).
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField StressInverse MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale] [Params]

/-- Conditions on a product ledger with launch cap as on Desk. -/
public structure Cruising (d : ProbeBudget)
    (L : MovingDomain.Ledger AsymptoticVector3) (K : Set ST) (Y v : Vec)
    (b : ℝ) : Prop where
  period : ∃ t stars, Epoch L d.launch t stars ∧ ∀ s ∈ stars, Lit s (wind Y v)
  clock : L.clock = d.clock
  cap : L.cap d.launch = d.L.cap d.launch
  move : MovingDomain.Move L.dom Y
  sub : K ⊆ L.dom
  stable : ∀ p ∈ K, ∀ x, (p.1, x) ∈ L.dom → ‖x - p.2‖ ≤ d.tier.speed⁻¹ → (p.1, x) ∈ K
  ribbon : Geo.Ribbon L Y d.tier.G d.tier.resolution
  loan : MovingDomain.LineExtensionBound L v b
  small : b * d.tier.speed ^ 4 ≤ 1

namespace Cruising
variable {d : ProbeBudget} {L : MovingDomain.Ledger AsymptoticVector3}
  {K : Set ST} {Y v : Vec} {b : ℝ}

lemma speed (h : Cruising d L K Y v b) :
    MovingDomain.LineExtensionBound L (wind Y v) (b * d.tier.resolution) := by
  rw [mul_comm]
  exact h.ribbon.inv.mulVec h.loan

variable [HarmonicTransfer.FarApart]

lemma wind_ok (h : Cruising d L K Y v b) (c : d.Climate) :
    Wind L d.launch (wind Y v) (b * d.tier.resolution ^ 2) where
  epoch := h.period
  op := h.move.op
  short := by rw [h.clock]; exact fun _ ht => c.timing.norm_sub ht c.timing.start
  small := by
    rw [h.cap]
    have hs := c.timing.start
    let m := (c.ok.capEquiv hs).toLinearMap.toContinuousLinearMap
    refine h.speed.clm_of m (fun x hx =>
      (cap_upper d.tier.H_pos (c.z_lb hs) x).trans ?_)
    rw [sq, ← mul_assoc, mul_comm _ d.tier.resolution]
    exact mul_le_mul (c.layout.z_ub _ hs) hx (norm_nonneg _) (Real.exp_pos _).le
  lt := by ratify d.tier [h.small, h.loan.nonneg]

lemma maps (h : Cruising d L K Y v b) {Q : Vec} (hq : MapsTo (MovingDomain.along Q) L.dom L.dom)
    (q : MovingDomain.LineExtensionBound L (Q - Prod.snd) (b * d.tier.resolution)) :
      MapsTo (MovingDomain.along Q) K K :=
  fun _ hp => h.stable _ hp _ (hq (h.sub hp)) ((q.bound (h.sub hp)).trans
    (by ratify d.tier [h.small, h.loan.nonneg]))

variable [EpochAPI] [NearlyInternal.ColKernelTheory]

public lemma cruise (h : Cruising d L K Y v b) (c : d.Climate) :
    Cruise L d.launch K Y v b d.tier.resolution := by
  obtain ⟨_, _, e, _⟩ := h.period
  have w := h.wind_ok c
  have f := Wind.drifts w
  have s := Wind.sails w h.move (h.loan.reg e.ok.sheet)
  obtain ⟨q, p⟩ := f.finer (M := id) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ h.speed
  have o := f.near.offset e w.lt
  have v' := (o.carries (.id _) w.lt.le).pull h.loan
  have bill : max (d.tier.G * (b * d.tier.resolution ^ 2)) b ≤ b * d.tier.resolution ^ 4 := by
    ratify d.tier [h.loan.nonneg]
  refine ⟨w, f, ⟨h.maps f.maps q, h.maps f.mapsBack p⟩, s, q, p,
    (o.diff h.ribbon.position).mono (le_max_left .. |>.trans bill), ?_, v'⟩
  refine (((o.diff h.ribbon.velocity).add v').mono bill).congr fun x hx => ?_
  dsimp only
  rw [Pi.sub_apply, s.dot hx, sub_add_eq_add_sub]
  rfl

public lemma pulse {v : 𝓡 → Vec} (h : ∀ z, ‖z‖ < 1 → Cruising d L K Y (v z) b)
    (c : d.Climate) (hv : Pulse L.dom v) : PulseCruise L.dom d.launch Y v := by
  have w z hz := (h z hz).cruise c
  obtain ⟨q, p⟩ := Wind.pulse (fun z hz => (w z hz).wind_ok)
    (fun _ hx => (Disc.const _).mulVec (hv _ hx))
  have h₀ := h 0 (by simp)
  obtain ⟨_, _, e, _⟩ := h₀.period
  have k := (h₀.wind_ok c).lt
  have n z hz := (w z hz).drift.near
  have u := q.near e k n hv fun z hz => (h z hz).loan.filed
  refine ⟨q.near e k n (fun _ _ => Disc.const _) (fun _ _ => h₀.ribbon.position.filed), ?_, u, p⟩
  have g := q.near e k n (f := fun _ => MovingDomain.dot Y) (fun _ _ => Disc.const _)
    (fun _ _ => h₀.ribbon.velocity.filed)
  exact fun x hx => ((g x hx).add (u x hx)).congr fun z hz => ((w z hz).sails.dot hx).symm

end Cruising

variable {d : ProbeBudget} {v : Vec} {b : ℝ}

namespace Mild

variable [HarmonicTransfer.FarApart] [EpochAPI]
variable (h : Mild d v b) (c : d.Climate)
include h c

lemma lights : d.Starry (wind d.Y v) :=
  fun _ hs => (c.inv_glass.lit _ hs).mulVec (h.lit _ hs)

lemma cruising :
    Cruising d d.eraLedger (d.K ∩ d.eraLedger.dom) d.Y v b where
  period := ⟨_, _, c.epoch, h.lights c⟩
  clock := rfl
  cap := rfl
  move := c.move.mono (c.open_U.prod c.open_era) c.era_sheet.dom
  sub := inter_subset_right
  stable p hp x hx hs := ⟨add_sub_cancel p.2 x ▸ c.layout.stable p hp.1 _ hs, hx⟩
  ribbon := ribbon_sub c.belt c.era_sheet
  loan := h.loan.restrict c.era_sheet
  small := h.small

/-- The quadratic raw error remains affordable at these absolute speeds. -/
lemma quadratic (i : MovingDomain.Inside d.D d.K (MovingDomain.curlY d.Y v)) :
    d.Raw (vortex d.Y v) (b ^ 2 * d.tier.speed) := by
  have q := h.loan.cross (c.curl h.loan)
  refine ⟨q.mono (by ratify d.tier [h.pos]), i.of_imp ?_,
    fun t _ _ => (q.day t).mono (by ratify d.tier [h.pos]), ?_⟩
  · intro p hp e
    rw [vortex, e, map_zero]
  · have g : d.Glass v := ⟨h.loan.filed, h.lit⟩
    exact fun _ hs => (h.lit _ hs).vortex ((g.jacY c).lit _ hs)

/-- Add the auxiliary tests. -/
lemma drive [NearlyInternal.ColKernelTheory] : Ride d v b := by
  have f := h.cruising c
  have r := f.cruise c
  have l s (hs : s ∈ d.stars) := r.drift.lit (above c.epoch hs) (h.lights c s hs)
  refine ⟨r, ⟨?_, ?_⟩, fun s hs => (l s hs).2.sub lit_labels, h.quadratic c⟩
  · exact fun s hs => r.drift.near.lit c.epoch r.wind_ok.lt (c.epoch.fit hs)
      ((l s hs).1.sub lit_labels) f.ribbon.position.filed (c.chart_glass.lit s hs)
  · exact fun s hs => r.drift.near.lit c.epoch r.wind_ok.lt (c.epoch.fit hs)
      ((l s hs).1.sub lit_labels) f.loan.filed (h.lit s hs)

end Mild

/-! ## Coupon -/

open Account
variable [HarmonicTransfer.Return.Baseline]
variable {A : Type} [AddCommGroup A] [Module 𝓡 A] {c : Account d A}

lemma coupon [EpochAPI] [HarmonicTransfer.FarApart] (h : c.Road b) :
    c.Coupon True (fun x => d.raw (vortex d.Y x.1.v)) := by
  -- Work at largest account size compatible with b.
  have sp : 0 < d.tier.speed := Real.exp_pos _
  have f := h.resize (div_pos h.mild.pos sp) (mul_div_cancel₀ _ sp.ne' |>.le)
  refine Coupon.within ?_ h.toOK (h.toOK.within_resize ((le_div_iff₀' sp).mpr h.speed))
  refine .of_small f.toOK ?_ ?_ (fun _ _ => (exchange_raw h.office _).symm)
  · intro X p
    exact plot_raw h.office (Pulse.vortex p.pose.v h.climate.move.isOpen
      fun z hz => ((p.here z hz).valid f.toOK).current.reg)
  · intro x hx
    have q := (f.calm hx).quadratic f.climate (hx.valid f.toOK).current.inside
    have le : b ^ 2 * d.tier.speed ≤ (b / d.tier.speed) / 2 := by
      apply le_half <;> ratify d.tier [h.mild.pos, h.mild.small]
    exact cost_raw h.office (h.office.raw.mono q le)

omit [Scale] [Params] [HarmonicTransfer.Return.Baseline]

public theorem motorway [NearlyInternal.ColKernelTheory] [EpochAPI] :
    WStep (HarmonicTransfer.FarApart HarmonicTransfer.Return.Baseline) (: Motorway) := by
  filter_upwards with p
  intros
  constructor
  · exact fun h c => h.drive c
  · intro d v b h hv c
    exact Cruising.pulse (fun z hz => (h z hz).cruising c) c
      (fun _ hp => hv _ (c.era_sheet.dom hp))
  · exact coupon

end

/-! ## Settlement
To check on the new motion use `Sails.iff` in the stress version;
then we also get a glow identity, so exterior billing holds
regardless of any pin/demand.
-/
namespace Rental
open NonlinearStack

variable [Scale] [Params] {d : ProbeBudget} {x : Pose} {S : Stress} {F : Vec}

variable [HarmonicTransfer.Return.Baseline] {τ : 𝓡} {p : Repinning.Pack}

lemma read_criterion (h : d.Valid x) (r : RegularOn F d.D) :
    d.ρ x = d.read F τ p ↔ MovingDomain.Delta d.D d.K d.Y x.v (d.incident x.b) F ∧ Claim d x τ p := by
  obtain ⟨_, _⟩ := p
  simp only [ProbeBudget.ρ, ProbeBudget.read, Prod.mk.injEq, sub_eq_iff_eq_add']
  constructor
  · rintro ⟨e, a, b, c⟩
    refine ⟨⟨h.current, r, fun p hp => ?_⟩, ⟨a, b, h.pin, c⟩⟩
    simpa only [indicator_of_mem hp] using congrFun e p
  · rintro ⟨d, q⟩
    exact ⟨indicator_congr (fun p => d.eqn p), q.alpha, q.r, q.request⟩

/-- Linearized criterion on the whole domain (stress and force
already at reference labels). -/
public theorem linear_iff (c : d.Climate) (rf : RegularOn F d.D) (rs : RegularOn S d.D) :
    (d.Valid x ∧ d.ρ x = invoice d x.v F S τ p) ↔
    (MovingDomain.Delta d.D d.K d.Y x.v (d.incident x.b)
      (vortex d.Y x.v + F - MovingDomain.sdivY d.Y S) ∧
      MovingDomain.Starts d.D d.Y x.v d.launch (vertical x.p) ∧ Claim d x τ p) := by
  by_cases h : d.Valid x
  · rw [and_iff_right h, and_iff_right h.start]
    have rn : RegularOn (-MovingDomain.sdivY d.Y S) d.D := (c.move.reg_sdivY rs).neg
    have rv : RegularOn (vortex d.Y x.v) d.D := c.move.reg_vortex h.current.reg
    have r : RegularOn (vortex d.Y x.v + F) d.D := rv.add rf
    rw [invoice, ProbeBudget.raw, ProbeBudget.stress,
      ProbeBudget.raw, ← read_add c rv rf, zero_add, zero_add,
      ← read_add c r rn, add_zero, add_zero,
      sub_eq_add_neg]
    exact read_criterion h (r.add rn)
  · exact iff_of_false (fun k => h k.1) fun k => h ⟨k.1.toCurrent, k.2.1, k.2.2.pin⟩

variable {H : Vec} {a : AsymptoticVector3 → 𝓡}

section
omit [HarmonicTransfer.Return.Baseline]

lemma slid {N : Type} (f : ST → N) (e : d.D = d.U ×ˢ d.era) (v : Vec) :
    EqOn (slide d v f) (f ∘ MovingDomain.along (back d.launch (wind d.Y v))) d.D :=
  fun _ hp => slide_era (e.le hp)

variable (e : d.D = d.U ×ˢ d.era)
  (s : Sails d.launch d.Y x.v d.D) (k : Holds d.launch d.Y x.v d.K)
  (m : MovingDomain.Euler d.D d.K d.Y (H ∘ MovingDomain.along d.Y) 0)
  (b : MovingDomain.Starts d.D d.Y (MovingDomain.dot d.Y) d.launch (vertical a))

include e s k m b

lemma runs (rs : RegularOn S d.D) (rf : RegularOn F d.D) :
    (MovingDomain.Delta d.D d.K d.Y x.v (d.incident x.b) (vortex d.Y x.v +
          slide d x.v F - MovingDomain.sdivY d.Y (slide d x.v S)) ∧
      MovingDomain.Starts d.D d.Y x.v d.launch (vertical x.p)) ↔ Running d x H a S F := by
  rw [Running, Glue.Active, ← e, vertical_add, root, ← s.iff_stress k m b rf rs]
  refine and_congr (Delta.iff_force fun _ hp => ?_) Iff.rfl
  rw [Pi.sub_apply, Pi.add_apply, slid F e _ hp,
    MovingDomain.sdivY_congr .rfl ((slid S e x.v).eventuallyEq_of_mem (m.move.nhds hp))]
  rfl

end

/-- Criterion at the new motion (E/P). -/
public theorem station [Motorway] [NearlyInternal.ColKernelTheory]
    {b} (n : d.tier ≠ .K) (c : d.Climate)
    (h : Mild d x.v b) (m : MovingDomain.Euler d.D d.K d.Y (H ∘ MovingDomain.along d.Y) 0)
    (w : MovingDomain.Starts d.D d.Y (MovingDomain.dot d.Y) d.launch (vertical a)) :
    Station d x H a := by
  have r := h.ride c
  have f := r.drift
  have e : d.D = d.eraLedger.dom := (c.layout.nonK n).2.1
  have s := e.symm ▸ r.sails
  have k := r.holds
  rw [← e, inter_eq_left.mpr c.sub] at k
  constructor
  · intro S F τ p rs rf
    have g := e.symm ▸ f.P.reg_along
    have u := e.symm ▸ f.mapsBack
    rw [linear_iff c ((rf.comp g u).congr (slid F e x.v))
      ((rs.comp g u).congr (slid S e x.v)), ← and_assoc, runs e s k m w rs rf]
  · intro S F rs rf run v t ht y
    have current := ((runs e s k m w rs rf).mpr run).1.toCurrent
    have eq (Y u) : shine d Y u t y = MovingDomain.glow d.D Y u (t, y) :=
      congrArg (fun D => MovingDomain.glowAt D (MovingDomain.freeze Y t)
        (MovingDomain.freeze u t) y) (c.fiber_era n ht).symm
    have mul : MovingDomain.glow d.D d.Y (x.α • d.circleV)
      (t, y) = x.α • MovingDomain.glow d.D d.Y d.circleV (t, y) :=
      v.glow_smul (fun _ => x.α) _
    have sub : MovingDomain.glow d.D d.Y (x.v - x.α • d.circleV) =
        MovingDomain.glow d.D d.Y x.v - MovingDomain.glow d.D d.Y
          (x.α • d.circleV) := current.glow_sub (v.smul x.α)
    rw [eq, eq, eq, ProbeBudget.selfField, root, s.glow m.toCurrent current,
      sub, Pi.add_apply, Pi.sub_apply, mul,
      ← smul_add, add_assoc, add_sub_cancel]
  · exact s.image
  · exact fun _ hy => r.sails.start ⟨c.timing.start, hy⟩

end Rental
end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
