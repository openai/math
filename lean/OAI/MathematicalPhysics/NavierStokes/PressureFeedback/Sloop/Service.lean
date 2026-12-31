module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Base
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Panel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization

/-!
# Leg solver: momentum and slip

Paper III RX.e. We solve on a leg in reference labels via:

* current momentum impulse → vorticity → velocity
* evolve momentum correction via kicks in these labels
* then slip to track actual trajectories

Here: algorithm, some specifications, budgets and basic geometry.
In Calls: estimates on the instantaneous algorithm.
In Solve: the two solves, Euler receipts, slope.
Leg inputs: `Ready`. Algorithm: `Ballast.Call`, `history`, `wind`, `slip`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters Signature
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Initial conditions: pitch-family axial impulse, feedback strength,
and starting momentum correction. -/
structure Order (I : Type) where
  p : VorticityClearance.Field I 𝓡
  a : 𝓡
  m : State I

section
variable [p : Params]
wvariable ReferenceMotion.Plate LaunchLabels.Address Material.Farm Day Act

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}

abbrev margin := Real.exp (0.01 * Cadence.delta)
abbrev feedback := Real.exp (0.005 * Cadence.delta)

def purse (R : ℝ) := window (margin / R ^ 4) (margin / R)

/-- Momentum currency for the correction to the wax impulse. -/
structure Charged (b : Banner I J) (Z R : ℝ) (m : State I) : Prop where
  good : Good b workspace Z (Function.curry m)
  bound : ∀ x ∈ stage I, m x ∈ purse R
  inside (σ) : MovingDomain.Inside workspace sparkCore (Function.curry m σ)

structure Ready (b : Banner I J) (v : Voyage) (o : Order I) : Prop where
  named : Named b
  afloat : Afloat v
  wax : LaunchBounds b o.p
  feedback : ‖o.a‖ ≤ feedback
  charged : Charged b v.Z v.R o.m

/-! ## The algorithm -/

namespace Ballast

/-- One slice / call to a Picard drive. -/
structure Call (I : Type) where
  v : Voyage
  o : Order I
  t : 𝓡
  m : State I

namespace Call

variable (d : Call I)

abbrev S := slice d.v.S d.t
abbrev F := jacobianWithin univ d.S
abbrev bar := fun x => Geo.bar d.v.R (d.F x)

/-- Momentum (a covector) in reference labels. We carry the wax contribution
also through the hole in the workspace. -/
def N (σ) := fun x => StressInverse.vertical (d.o.p σ) x +
  workspace.indicator (Function.curry d.m σ) x

/-- Vorticity. -/
def src (σ) := fun x => d.F x *ᵥ ccurl univ (d.N σ) x

def u (σ) := NearlyInternal.cBs (MovingDomain.put workspace d.S (d.src σ))

def onDeck (σ) := d.u σ ∘ d.S

def torque (σ) := fun x => (d.F x)ᵀ *ᵥ (d.onDeck σ x ⨯₃ d.src σ x)

def helm (σ) := fun x => (d.F x)⁻¹ *ᵥ d.onDeck σ x

end Call

def push (v : Voyage) (o : Order I) : Drive (Seat I) :=
  fun t m z => o.a • (Call.mk v o t m).torque z.1 z.2

abbrev today (v : Voyage) (o : Order I) (m : Scroll I) (t : 𝓡) : Call I :=
  ⟨v, o, t, slice m t⟩

def pull (v : Voyage) (o : Order I) (m : Scroll I) : Drive (Seat I) :=
  fun t w z => (today v o m t).helm z.1 (z.2 + w z)

end Ballast

section

variable (v : Voyage) (o : Order I)

/-- Evolution of the momentum correction, in **pure** coordinates. -/
def history : Scroll I :=
  (Ballast.push v o).solve v.leg o.m

/-- Physical induced velocity, not including incident command
(or scalar feedback). -/
def wind (t : 𝓡) (σ : Yaw I) :=
  (Ballast.today v o (history v o) t).u σ

abbrev Air := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Velocity adjustment, before adding the commanded field. -/
def deviation (σ : Yaw I) : Air :=
  fun t x => o.a • wind v o t σ x

/-- Physical velocity. -/
def current (σ : Yaw I) : Air :=
  fun t x => VJet.ceval (v.c t) x + deviation v o σ t x

/-- Slip, to be composed under the pure chart. Used at feedback one. -/
def slip (w : State I) : Scroll I :=
  (Ballast.pull v o (history v o)).solve v.leg w

/-- Vorticity along slipped labels (supported in sparkCore). -/
def sparks (w : State I) : Scroll I :=
  fun p => (Ballast.today v o (history v o) p.1).src p.2.1 (p.2.2 + slip v o w p)

end

/-! ## Single run -/

def Slope (f : State I) : Prop :=
  ∀ σ, ∀ x ∈ workspace,
    ‖dirDerivWithin univ (asymptoticUnitVec 2)
      (Function.curry f σ) x‖ ≤ Real.exp (0.736 * Cadence.delta)

abbrev aboard (v : Voyage) := v.leg.J ×ˢ workspace

/-- A test ball query. The Leg and thus the pure motion is always fixed;
date and/or other inputs can vary. -/
structure Query (v : Voyage) (t d : 𝓡) (x : 𝓡 → AsymptoticVector3) : Prop where
  mem : t ∈ v.leg.J
  step : ‖d‖ ≤ spanT
  disc : Disc x
  unit {z} : ‖z‖ < 1 → ‖x z‖ ≤ 1
  range {z} : ‖z‖ < 1 → ∀ y ∈ sparkCore,
    ‖x z - v.S (t + z * d, y)‖ ≤ ‖x 0 - v.S (t, y)‖

/-! ## Variation -/

structure Trial (b : Banner I J) (v : Voyage) (o : 𝓡 → Order I) : Prop where
  ready {z} : ‖z‖ < 1 → Ready b v (o z)
  p (σ) : ∀ x ∈ workspace, Disc (fun z => (o z).p σ x)
  a : Disc (fun z => (o z).a)
  m : Sig.Plot (stage I) (fun z => (o z).m)

/-- Two voyages coinciding along sources, up to a retiming u ↦ c + d * u.
The second may run a looser depth currency. -/
structure Restart (v v' : Voyage) (o o' : Order I) (J : Set 𝓡) (c d : 𝓡) : Prop where
  depth : v'.R ≤ v.R
  width : v'.Z = v.Z
  p : o'.p = o.p
  a : o'.a = d * o.a
  ord : J.OrdConnected
  sub : J ⊆ v'.leg.J
  maps : MapsTo (fun t => c + d * t) J v.leg.J
  pure : ∀ t ∈ J, EqOn (slice v'.S t) (slice v.S (c + d * t)) sparkCore
  matchAt : ∃ t ∈ J, EqOn (slice (history v' o') t)
    (slice (history v o) (c + d * t)) (stage I)

variable {v : Voyage} {o : Order I}

/-- Constant trial. -/
theorem Ready.trial (h : Ready b v o) : Trial b v (fun _ => o) :=
  ⟨fun _ => h, fun _ _ _ => Disc.const _, Disc.const _, fun _ _ => Disc.const _⟩

/-! ## Changing depth -/

variable {Z R R' : ℝ}
omit [ReferenceMotion.Plate]

theorem Charged.mono {m} (h : Charged b Z R m) (p : 0 < R') (l : R' ≤ R) : Charged b Z R' m :=
  { h with
    bound x hx := window_mono (by trop [p, l]) (by trop [p, l]) (h.bound x hx) }

omit [LaunchLabels.Address] [Day] [Act] in
theorem Stowed.mono {m} (h : Stowed b Z R m) (p : 0 < R') (l : R' ≤ R) : Stowed b Z R' m :=
  { h with
    bound x hx := window_mono (by trop [p, l]) (by trop [p, l]) (h.bound x hx) }

theorem Charged.zero (p : 0 < R) : Charged b Z R 0 where
  good := Good.const _
  bound _ _ := window_zero (by trop [p]) (by trop [p])
  inside _ _ _ h := (h rfl).elim

omit [LaunchLabels.Address] [Day] [Act] in
theorem Stowed.zero (p : 0 < R) : Stowed b Z R 0 where
  good := Good.const _
  bound _ _ := window_zero (by trop [p]) (by trop [p])

omit [LaunchLabels.Address] [Day] [Act] [Fintype I] [DecidableEq I] in
theorem Slope.zero : Slope (0 : State I) := by
  intro _ x _
  change ‖dirDerivWithin _ _ (fun _ => 0) x‖ ≤ _
  rw [dirDerivWithin_const, norm_zero]
  exact (Real.exp_pos _).le

end

/-!
## Purses for the Picard solves

Both the momentum correction and the position slip have aperture
control, with a component-dependent value budget. The currencies
are closed under uniform limits and averaging.

Also collects normalized-frame basics at the depth of a leg.
-/

open Sig Filter Geo

namespace Ballast

section
variable [Params] [Material.Farm]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}
variable {Z : ℝ}

/-- Closure works equally with or without a support restriction. -/
private theorem cash (h : Eyepiece b workspace Z) {B : State I → Prop}
    {K : Set AsymptoticVector3} {A C : ℝ} (hzero : B 0)
    (rule : ∀ f, B f ↔ Good b workspace Z (Function.curry f) ∧
      ∀ x ∈ stage I, f x ∈ window A C ∧ (x.2 ∉ K → f x = 0)) :
    LocalBox (stage I) B := by
  have cost {f} (hf : B f) (x) (hx : x ∈ stage I) : ‖f x‖ ≤ max A C :=
    let m := (((rule _).mp hf).2 x hx).1
    (norm_asymptoticVector3 _).trans_le (max_le_max m.1 m.2)
  refine {
    zero := hzero
    ni := fun _ hf => (h.book.rules ((rule _).mp hf).1).joint.ni
    bound := ⟨_, fun _ => cost⟩
    add := ?_
    smul := ?_
    closed := ?_
    avg := ?_
  }
  · intro f g hf hg
    obtain ⟨ef, cf⟩ := (rule _).mp hf
    obtain ⟨eg, cg⟩ := (rule _).mp hg
    refine (rule _).mpr ⟨ef.add eg, fun x hx => ?_⟩
    obtain ⟨a, z⟩ := cf x hx
    obtain ⟨b, w⟩ := cg x hx
    exact ⟨window_add a b, fun n => by rw [Pi.add_apply, z n, w n, add_zero]⟩
  · intro r f hr hf
    obtain ⟨ef, cf⟩ := (rule _).mp hf
    refine (rule _).mpr ⟨ef.const_smul _, fun x hx => ?_⟩
    obtain ⟨a, z⟩ := cf x hx
    exact ⟨window_unit a hr, fun n => by rw [Pi.smul_apply, z n, smul_zero]⟩
  · intro f g hf hg
    rw [rule]
    constructor
    · apply h.book.approx
      intro ε he
      obtain ⟨i, hi⟩ := ((Metric.tendstoUniformlyOn_iff.mp hg) ε he).exists
      refine ⟨_, ((rule _).mp (hf i)).1, fun σ x hx => ?_⟩
      rw [← dist_eq_norm]
      exact (hi _ ⟨trivial, hx⟩).le
    intro x hx
    have h₁ := hg.tendsto_at hx
    have h₂ i := ((rule _).mp (hf i)).2 x hx
    exact ⟨⟨le_of_tendsto' ((hor.continuous.tendsto _).comp h₁).norm (fun i => (h₂ i).1.1),
      le_of_tendsto' (tendsto_pi_nhds.mp h₁ _).norm (fun i => (h₂ i).1.2)⟩,
      fun n => tendsto_nhds_unique h₁ (by simp [fun i => (h₂ i).2 n])⟩
  · intro f hf hni
    rw [← uIcc_of_le zero_le_one] at hf hni
    rw [rule]
    constructor
    · exact h.book.ci (f := fun t => Function.curry (f t)) hni
        (fun t ht => ((rule _).mp (hf t ht)).1)
        (fun t ht _ _ hx => cost (hf t ht) _ ⟨trivial, hx⟩)
    intro x hx
    have cf t ht := ((rule _).mp (hf t ht)).2 x hx
    have n := hni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ ht => ⟨ht, hx⟩)
    refine ⟨⟨?_, ?_⟩, fun k =>
      (intervalIntegral_congr (fun _ ht => (cf _ ht).2 k)).trans (by simp)⟩
    · rw [← intervalIntegral_clm n hor]
      exact norm_intervalIntegral_le_unit (n.clm hor) (fun t ht => (cf t ht).1.1)
    · let l : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
      change ‖l (intervalIntegral _ _ _)‖ ≤ _
      rw [← intervalIntegral_clm n l]
      exact norm_intervalIntegral_le_unit (n.clm l) (fun t ht => (cf t ht).1.2)

theorem stowed_box (h : Eyepiece b workspace Z) {R} (hR : 0 < R) :
    LocalBox (stage I) (Stowed b Z R) :=
  cash h (K := univ) (.zero hR) fun _ =>
    ⟨fun hf => ⟨hf.good, fun _ hx => ⟨hf.bound _ hx, fun hn => (hn trivial).elim⟩⟩,
      fun hf => ⟨hf.1, fun _ hx => (hf.2 _ hx).1⟩⟩

wvariable Day Act LaunchLabels.Address

theorem charged_box (h : Eyepiece b workspace Z) {R} (hR : 0 < R) :
    LocalBox (stage I) (Charged b Z R) :=
  cash h (K := sparkCore) (.zero hR) fun _ =>
    ⟨fun hf => ⟨hf.good, fun _ hx => ⟨hf.bound _ hx, (hf.inside _).eq_zero hx.2⟩⟩,
      fun hf => ⟨hf.1, fun _ hx => (hf.2 _ hx).1,
        fun σ => MovingDomain.inside_iff.mpr fun x hx => (hf.2 (σ, x) ⟨trivial, hx⟩).2⟩⟩

end

/-! ## Normalization

Write L for scale R. We use both the normalized vector units (via L⁻¹)
and the dual covector units (via L).
-/

lemma scale_symm (R : ℝ) : (scale R)ᵀ = scale R := Matrix.diagonal_transpose _

private lemma norm_diagonal (x y : 𝓡) (u : AsymptoticVector3) :
    ‖Matrix.diagonal ![x, x, y] *ᵥ u‖ = max (‖x‖ * ‖hor u‖) (‖y‖ * ‖u 2‖) := by
  simp [norm_asymptoticVector3, norm_asymptoticVector2,
    Matrix.mulVec_diagonal, mul_max_of_nonneg _ _ (norm_nonneg x)]

lemma norm_fwd {R} (hR : 0 < R) (u : AsymptoticVector3) :
    ‖scale R *ᵥ u‖ = max (R * ‖hor u‖) ((R ^ 2)⁻¹ * ‖u 2‖) := by
  rw [scale, norm_diagonal, norm_inv, norm_pow, norm_rod hR]

lemma norm_bwd {R} (hR : 0 < R) (u : AsymptoticVector3) :
    ‖(scale R)⁻¹ *ᵥ u‖ = max (R⁻¹ * ‖hor u‖) (R ^ 2 * ‖u 2‖) := by
  rw [scale_inverse, norm_diagonal, norm_pow, norm_inv, norm_rod hR]

variable [p : Params] {R : ℝ}

lemma mem_purse {u : AsymptoticVector3} (hR : 0 < R) (h : ‖scale R *ᵥ u‖ ≤ margin / R ^ 3) :
    u ∈ purse R := by
  rw [norm_fwd hR] at h
  constructor <;> trop [h, hR]

lemma mem_reach {u : AsymptoticVector3} (hR : 0 < R) (h : ‖(scale R)⁻¹ *ᵥ u‖ ≤ slipCost / R ^ 2) :
    u ∈ reach R := by
  rw [norm_bwd hR] at h
  constructor <;> trop [h, hR]

/-- Common strict gain. -/
def rebate := rod ((rate 490)⁻¹)

lemma rebate_norm : ‖rebate‖ = (rate 490)⁻¹ :=
  norm_rod (inv_pos.mpr (Real.exp_pos _))

wvariable HarmonicTransfer.FarApart

lemma gain : Gain rebate :=
  ⟨rod_ne _, rebate_norm.trans_lt (by trop)⟩

/-! ## The spark zone -/

wvariable GridOK YardLaws LaunchLabels.Address

lemma spark_open : IsOpen sparkCore := by
  refine Metric.isOpen_iff.mpr fun x hx => ⟨waxZ⁻¹, by trop, ?_⟩
  intro y hy
  have h : ‖y - x‖ < waxZ⁻¹ := by rwa [← dist_eq_norm]
  have e : Soft (y - x) := ⟨by trop [h], (norm_le_pi_norm _ _).trans_lt (by trop [h])⟩
  simpa [add_sub_cancel] using e.spark hx

end Ballast

open LaunchLabels

variable [p : Params]

/-! ## Reference chart -/

namespace Afloat

wvariable AddressOK
variable {v : Voyage}

theorem diskMove (h : Afloat v) : MovingDomain.Move (v.leg.J ×ˢ Address.disk) v.S :=
  h.pane.move (h.time.op.prod AddressOK.region)

wvariable YardLaws HarmonicTransfer.FarApart ReferenceMotion.Plate.OnScreen

theorem seaMove (h : Afloat v) : MovingDomain.Move (aboard v) v.S :=
  h.diskMove.mono (h.time.op.prod work_open) (prod_mono .rfl work_disk)

end Afloat

namespace Ballast

variable {I : Type}
variable [Fintype I] [DecidableEq I] {J : ℕ}
wvariable Material.Farm Day Act Address ReferenceMotion.Plate

structure Loaded (b : Banner I J) (d : Call I) : Prop extends Ready b d.v d.o where
  date : d.t ∈ d.v.leg.J
  state : Charged b d.v.Z d.v.R d.m

namespace Loaded

variable {b : Banner I J} {d : Call I} (h : Loaded b d)
include h

lemma prices : Prices d.v.R d.v.Z := h.afloat.toPrices

lemma clarity : Clarity d.v.R (Function.curry d.v.S) d.t :=
  h.afloat.pane.at' h.date

variable {x : AsymptoticVector3}

lemma bar (hx : x ∈ Address.disk) :
    ‖d.bar x‖ ≤ Real.exp (p.S 225) :=
  (h.clarity.bar hx).norm

lemma inv (hx : x ∈ Address.disk) :
    ‖(d.bar x)⁻¹‖ ≤ Real.exp (p.S 225) ^ 2 :=
  inv_sq_le ((det_bar ..).trans (h.clarity.det hx)) (h.bar hx)

wvariable AddressOK

lemma full : MovingDomain.Place Address.disk d.S := by
  have hp := h.afloat.diskMove.place d.t
  simpa [MovingDomain.fibre_prod_of_mem h.date] using hp

wvariable YardLaws HarmonicTransfer.FarApart ReferenceMotion.Plate.OnScreen

lemma sea : MovingDomain.Place workspace d.S := h.full.mono work_open work_disk

omit [Hall] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] in
lemma eye [Optics] : Eyepiece b workspace d.v.Z := h.named.lens h.prices.wax

end Loaded
end Ballast
end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
