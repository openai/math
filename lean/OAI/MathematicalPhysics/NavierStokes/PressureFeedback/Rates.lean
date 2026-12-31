module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PathStudio
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Vista
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Paying for a short leg

Sampler and billing API. Whenever we read exterior velocity for
coupon accounting, we can take the **hull wind**. Off the leg's
occupied image this is exact. Hence the release along a strip is
independent of the pose over the hull (e.g. offset choice) and
can be priced/varied even at *slow* rates.

`Estate.Office χ` is the resulting agreement, cash estimates
and analytic dependence. Takes a weight χ (e.g., supported on
this leg); the resulting office works at all dials. Thus
`E.ticket χ h`, computed from the hull, can be used in place of
`PressureFeedback.SupplementaryPaths.charge`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField MovingDomain Set Repinning Ports
open scoped FastCol

public section

/-! ## Shutters

We can charge a short leg using any supported mild weight.
Here is how such costs apply to regular winding paths:
on a pair-band charge the strip — the difference of the lights;
on a comparison path charge the full light.
-/

namespace SupplementaryPaths
open PressureFeedback Slot Cadence
open Return (fee)

variable [Scale] [p : Params] [FarApart]

omit [FarApart] in
theorem Mild.der {χ} (h : Mild χ) (t) :
    ‖deriv χ t‖ ≤ Real.exp (p.S 209.7) := by
  rw [← derivWithin_univ, ← dirDerivWithin_one]
  exact ((h.jet t).dirDerivWithin_of_smul_mem lag_pos.ne'
    (by rw [smul_eq_mul, mul_one]; exact show ‖lag‖ ≤ ‖lag‖ from le_rfl)).norm.trans
      (by rw [norm_lag]; trop)

theorem Mild.hist {χ} {d : Dial} (h : Mild χ) (hd : d.OK) :
    MovingDomain.PathExtensionBound d.clock χ (Real.exp (p.S 209.7)) :=
  hd.smooth_pathExtensionBound (h.reg.mono (Set.subset_univ _))
    (fun t ht => (h.jet t).mono_set fun v hv => show ‖v‖ ≤ ‖lag‖ from
      le_trans hv (by rw [norm_lag]; trop [reach_le_one ht]))
    (fun t _ => (h.jet t).norm.trans (by trop))
    (fun t _ => h.der t)

variable {c : LaunchDepth.Track} {χ : Light} {i : ℕ} {d : Dial}

theorem Mild.shutter {f U} (m : Mild f) (hd : d.OK)
    (active : ∀ t ∈ hours, f t ≠ 0 → t ∈ U) (lower : U ⊆ Ioi 0.28) :
    Shutter d U f (Return.fee 300) where
  hist := (m.hist hd).mono (by tfast)
  active := active
  mute _ ht h := not_ne_iff.mp fun hn =>
    (mem_Ioi.mp (lower (active _ ht hn))).not_ge (h.trans (by norm_num [startup]))

variable {W ε : ℝ} (l : Lighting c χ) (hd : d.OK)
include l hd

theorem Lighting.strip_shutter (a : Timed c W ε) (s : Seasons c) (hi : i < c.m) :
    Shutter d (LaunchDepth.Track.pairBand c i) (strip χ i) (Return.fee 300) :=
  (l.mild_strip i).shutter hd (fun _ _ => l.pair a hi)
    fun _ ht => s.margin hi.le (thicken_mono le_rfl Icc_subset_Ici_self ht)

theorem Lighting.shutter (a : c.Laws W ε) (s : Seasons c) (hi : i ≤ c.m) :
    Shutter d (LaunchDepth.Track.screen c i) (χ i) (Return.fee 300) :=
  (l.mild i).shutter hd (fun _ ht hn => ⟨ht, l.path a hi hn⟩)
    fun _ ht => s.margin hi ht.2

end SupplementaryPaths

end

namespace LayerMatching

open PressureFeedback NonlinearStack
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Tickets -/

@[expose] public section

variable [Scale] [a : Params] [Return.Baseline]

namespace Estate

variable (E : Estate) (χ : 𝓡 → 𝓡)

/-- Bill for the hull, weighted by χ. -/
def ticket (h : Hull) : Bill :=
  emit (SupplementaryPaths.dim χ (Function.curry (E.wind h)))

/-- Paying for the leg. -/
structure Office : Prop where
  -- Keep the Kept guard like cash and plot (exact_charge below
  -- proves the identity in greater generality).
  eq {π π' h Y} : E.Kept π h → E.Pose π' h Y →
    SupplementaryPaths.charge E.Ω Y χ = E.ticket χ h
  cash {d : Dial} {π h} : d.OK → E.Kept π h →
    Cash d (E.ticket χ h) (1 / E.d)
  upgrade {I : Type} {J : ℕ} [Fintype I] {b : Banner I J} {j}
    {r r' : Player I} {d : Dial} {π π'} :
    d.OK → E.Kept π r.h → E.Kept π' r'.h → Upgrade E b j r r' →
    Cash d (E.ticket χ r'.h - E.ticket χ r.h) (‖b.ell j‖ ^ 2 / E.d ^ 2)
  plot {h : 𝓡 → Hull} {π : 𝓡 → AsymptoticVector3 → 𝓡} :
    (∀ z, ‖z‖ < 1 → E.Kept (π z) (h z)) → E.Plot h →
    Bill.Plot (fun z => E.ticket χ (h z))
  still {h} : E.Still h → E.ticket χ h = 0
  congr {h h' : Hull} : EqOn h.w h'.w E.dom → E.ticket χ h = E.ticket χ h'

/-- Geometry qualifying the piece to pay via its hull. -/
structure Eligible : Prop where
  ok : E.OK
  early : E.U ⊆ Ioo 0.28 0.31
  safe : ∀ p ∈ E.dom, Safe p.1 (E.S p)
  bt : E.bt = a.S 209.5
  g : E.g = a.B 299
  pay : a.B 302 ≤ E.p

end Estate

class Rates : Prop where
  office {E : Estate} {χ : 𝓡 → 𝓡} :
    E.Eligible → SupplementaryPaths.Mild χ → Function.support χ ⊆ E.U →
    E.Office χ

end

/-! ## Exposure of the hull source -/

open PressureFeedback Slot

section

variable [Scale] [a : Params] [Return.Baseline] {E : Estate} {χ : 𝓡 → 𝓡} {d : Dial}

open Real

namespace Estate.Eligible

variable (g : E.Eligible)
include g

theorem hours_sub : E.U ⊆ hours :=
  fun _ ht => Icc_subset_hours
    ⟨(g.early ht).1.le.trans' (by norm_num),
     (g.early ht).2.le.trans (le_trans (by norm_num) one_lt_last.le)⟩

variable [FarApart]

theorem labels : ∀ q ∈ E.dom, ‖q.2‖ ≤ Return.fee 300 :=
  fun _ h => (g.ok.size _ h.2).trans (by rw [g.g]; trop)

theorem bt_fit : (Return.fee 300)⁻¹ ≤ exp (-E.bt) := by rw [g.bt]; trop

theorem restricted (hd : d.OK) : (d.clock.restrict E.U).OK :=
  hd.clock.restrict g.ok.open_U g.hours_sub (fun {t s} ht h => by
    rw [← add_sub_cancel t s]
    refine g.ok.stable_U ht ((le_trans h (hd.span_small (g.hours_sub ht)).le).trans ?_)
    rw [g.bt]
    trop)

theorem batched {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    {B} (h : E.Jet f B) : Batched E.dom f B where
  stable {t s x} ht p := by
    refine ⟨?_, ht.2⟩
    rw [← add_sub_cancel t s]
    exact g.ok.stable_U ht.1 (p.trans g.bt_fit)
  jet {t x} ht :=
    (h _ ht).left fun v hv => ⟨(mem_closedBall_zero_iff.mp hv).trans g.bt_fit, E.dirs_zero.2⟩

end Estate.Eligible

namespace Estate

omit a [Return.Baseline] in
theorem Kept.source {seed h} (k : E.Kept seed h) : Source E.dom E.core h.w :=
  ⟨k.reg, k.inside⟩

namespace Eligible
variable (g : E.Eligible)
include g

private theorem beam_eq (h : Hull) :
    beam .leray E.dom E.S h.w = Function.curry (E.wind h) := by
  unfold beam
  rw [g.ok.move.denPush_eq]
  rfl

theorem ticket (χ) (h : Hull) :
    E.ticket χ h = emit (expose .leray E.dom E.S h.w χ) := by
  unfold expose
  rw [g.beam_eq]
  rfl

theorem congr_ticket {h h' : Hull} (e : EqOn h.w h'.w E.dom) :
    E.ticket χ h = E.ticket χ h' := by
  rw [g.ticket, g.ticket, expose_congr g.ok.move.toTravel e]

theorem free [HarmFrame] [NearlyInternal.ColKernelTheory] {h} (k : E.Still h) : E.ticket χ h = 0 := by
  rw [g.ticket, expose_zero g.ok.move.toTravel k.w, emit_zero]

private theorem exterior_eq [FarApart] {seed h Y} (k : E.Pose seed h Y)
    {t} (ht : t ∈ E.U) {y} (hy : y ∈ watch t) :
      SupplementaryPaths.aura E.Ω Y t y = E.wind h (t, y) := by
  rw [SupplementaryPaths.aura_eq ht]
  apply k.exterior ht
  rintro ⟨x, hx, rfl⟩
  exact Safe.not_watch (g.safe (t, x) ⟨ht, hx⟩) hy

theorem exact_charge [HarmFrame] [FarApart]
    {seed h Y} (k : E.Pose seed h Y) (s : Function.support χ ⊆ E.U) :
    SupplementaryPaths.charge E.Ω Y χ = E.ticket χ h := by
  refine emit_congr ?_
  intro t ht y hy
  change χ t • SupplementaryPaths.aura E.Ω Y t y = χ t • E.wind h (t, y)
  by_cases c : χ t = 0
  · rw [c, zero_smul, zero_smul]
  rw [g.exterior_eq k (s c) hy]

/-- At each send aperture probe, time width through the whole leg. -/
public theorem at_send [FarApart] [NearlyInternal.ColKernelTheory] {launch seed h Y}
    (k : E.Kept launch h) (p : E.Pose seed h Y)
    {x} (hx : x ∈ VJet.cshell) {t} (ht : t ∈ E.U) :
    JetBound (Metric.closedBall 0 (Return.fee 300)⁻¹)
      (fun t => SupplementaryPaths.aura E.Ω Y t (sendAt x)) t 1 := by
  have far : 1 < ‖sendAt x‖ := (norm_sendAt hx).symm ▸ radius_far
  have j := (beam_far .leray g.ok.inlage g.ok.move.toTravel
    (exp_pos _).le g.labels (g.batched g.ok.jet)
    k.source (by trop [g.ok.d]) (g.batched k.fee.w) far).2 t ht
  rw [g.beam_eq] at j
  refine (j.mono (by trop [lin% g.pay, g.ok.depth])).congr ?_
  filter_upwards [g.ok.open_U.isOpen.mem_nhds ht] with s hs
  exact g.exterior_eq p hs (.inl ⟨_, hx, rfl⟩)

private theorem peered [FarApart] [Exposures]
    {h : 𝓡 → Hull} {seed : 𝓡 → AsymptoticVector3 → 𝓡}
    (k : ∀ z, ‖z‖ < 1 → E.Kept (seed z) (h z)) (p : E.Plot h) :
    Peered (fun z => expose .leray E.dom E.S (h z).w χ) := by
  refine Exposures.peered g.ok.inlage (fun _ _ => g.ok.move.toTravel)
    (fun z hz => (k z hz).source) (fun _ _ => g.safe)
    (fun q _ => Disc.const (E.S q))
    p.w (fun _ _ _ _ _ => ?_) _ _
  rw [sub_self, norm_zero]
  trop

/-- Same probes through a player roll. -/
public theorem at_send_disc [FarApart] [Exposures]
    {launch seed : 𝓡 → AsymptoticVector3 → 𝓡} {h} {Y : 𝓡 → 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    (k : ∀ z, ‖z‖ < 1 → E.Kept (launch z) (h z))
    (p : ∀ z, ‖z‖ < 1 → E.Pose (seed z) (h z) (Y z))
    (plot : E.Plot h)
    {x} (hx : x ∈ VJet.cshell) {t} (ht : t ∈ E.U) :
    Disc (fun z => SupplementaryPaths.aura E.Ω (Y z) t (sendAt x)) := by
  have m : sendAt x ∈ watch t := .inl ⟨_, hx, rfl⟩
  refine ((g.peered (χ := 1) k plot).disc _ (g.hours_sub ht) _ m).congr ?_
  intro z hz
  rw [g.exterior_eq (p z hz) ht m, expose, g.beam_eq, Pi.one_apply, one_smul]
  rfl

theorem plot [FarApart] [Exposures] [Sales]
    {h : 𝓡 → Hull} {seed : 𝓡 → AsymptoticVector3 → 𝓡}
    (k : ∀ z, ‖z‖ < 1 → E.Kept (seed z) (h z)) (p : E.Plot h) :
    Bill.Plot (fun z => E.ticket χ (h z)) := by
  simp only [g.ticket]
  exact Sales.plot (g.peered k p)

variable [FarApart] [Exposures]
  (m : SupplementaryPaths.Mild χ) (s : Function.support χ ⊆ E.U) (hd : d.OK)
include m s hd

theorem exposed {w} (src : Source E.dom E.core w) {B} (p : 0 ≤ B) (j : E.Jet w B) :
    Exposed d (expose .leray E.dom E.S w χ)
      (Return.fee 300.5 * Return.fee 300 * B) :=
  Exposures.crop hd g.hours_sub (g.restricted hd) g.ok.inlage g.ok.move.toTravel
    g.labels g.safe (g.batched g.ok.jet) src p (g.batched j)
    (m.shutter hd (fun _ _ h => s h) (fun _ h => (g.early h).1)) .leray

theorem paid {seed h} (k : E.Kept seed h) :
    Visible (expose .leray E.dom E.S h.w χ) ∧ Cash d (E.ticket χ h) (1 / E.d) := by
  have e := g.exposed m s hd k.source (by trop [g.ok.d]) k.fee.w
  rw [g.ticket]
  exact ⟨e.visible, Cash.mono e.cash (by trop [lin% g.pay, g.ok.depth])⟩

theorem upgraded [HarmFrame] [NearlyInternal.ColKernelTheory]
    {I : Type} [Fintype I] {J : ℕ} {b : Banner I J} {j}
    {r r' : Player I} {seed seed'}
    (k : E.Kept seed r.h) (k' : E.Kept seed' r'.h) (up : Upgrade E b j r r') :
    Cash d (E.ticket χ r'.h - E.ticket χ r.h) (‖b.ell j‖ ^ 2 / E.d ^ 2) := by
  rw [g.ticket, g.ticket,
    ← emit_sub (g.paid m s hd k').1 (g.paid m s hd k).1,
    ← expose_sub g.ok.move.toTravel g.ok.inlage k'.source k.source]
  have src : Source E.dom E.core (r'.h.w - r.h.w) :=
    ⟨k'.reg.sub k.reg, k'.inside.sub k.inside⟩
  exact Cash.mono (g.exposed m s hd src (by trop [g.ok.d]) up.w).cash
    (by trop [lin% g.pay, g.ok.depth])

end Eligible
end Estate

theorem rates [HarmFrame] [NearlyInternal.ColKernelTheory]
    [FarApart] [Exposures] [Sales] : Rates where
  office g m s := {
    eq := fun _ k => g.exact_charge k s
    cash := fun hd k => (g.paid m s hd k).2
    upgrade := fun hd k k' u => g.upgraded m s hd k k' u
    plot := g.plot
    still := g.free
    congr := g.congr_ticket
  }

end

public theorem rateStep [HarmFrame] [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Exposures Sales) (: Rates) := by
  filter_upwards with p
  intros
  exact rates

/-! ## Studio hops -/

public section

namespace Estate.Blue
open LaunchDepth SupplementaryPaths

variable [Scale] [Params] [Return.Baseline] [ReferenceMotion.Safety]
  {E : Estate} {c : LaunchDepth.Track} {i : ℕ} {G : Placement} {h j : ℝ}
  (b : E.Blue c i G h j)
include b

theorem eligible : E.Eligible where
  ok := b.ok
  early := b.early
  safe p hp := by
    have h := (b.early hp.1).2
    exact ReferenceMotion.Safety.early (h.le.trans (by norm_num)) _ (b.size p hp)
  bt := b.bt
  g := b.g
  pay := b.pay

variable [Rates] {χ : 𝓡 → 𝓡}
  (m : Mild χ) (s : Function.support χ ⊆ E.U)
include m s

theorem office : E.Office χ :=
  Rates.office b.eligible m s

/-- Ticket holder, even after trimming the hop: if the trajectory
restricted to a subregion pays the same aura through the leg, the
bill there is still this ticket. -/
theorem trimmed {Ω : Set AsymptoticVector3} {π π' u Y}
    (k : E.Kept π u) (p : E.Pose π' u Y)
    (eq : Set.EqOn (aura Ω Y) (aura E.Ω Y) E.U) :
    charge Ω Y χ = E.ticket χ u := by
  rw [← (b.office m s).eq k p]
  unfold charge
  apply congrArg
  rw [← eqOn_univ]
  exact dim_eqOn fun _ _ n => eq (s n)

end Estate.Blue
end

end LayerMatching
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
