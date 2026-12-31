module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.KindlingOutput
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.ReheatTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantNonlinear
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.R.Tape
import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Slot sensitivity through activation

Paper V §11. The charged slots of the charter let us
probe relatively, including in the direction of an
actual hand-off error. Thus we can use the twice-differentiable
estimates of the chamber (at the level of point values),
even when studying the secants here.

The slot sensitivity estimate is `radiance`.
-/

open OAI.Analysis.AsymptoticField
open SeparatedParameters OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Glow

open HarmonicTransfer.Asymptotic Set StableCascade.PhysicalCascade StableCascade.Mesh
  StableCascade.Activation R StableCascade.Main PressureFeedback Cage
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

section

variable [Scale] [p : Params] {i : ℕ}

private abbrev roomFee := high 930.9

/-! ## Two-center probing in the charter

A fuel load has the nominal inputs and also literal slip and mist.
We center at a permitted load and try a unit direction, each with
its own pair of slots for these extras.

* Both changes from base — including a quadratic chord
  estimate to the second tip.
* From first tip to the chord point, using slots for the bend.

So we also pay the secant bend of the solution values.
-/

section
variable [Screens] [Almanac]

private abbrev Fuel (i : ℕ) := Inp i × (R3 → R3) × Movie

private structure Probe (d : Fuel i) : Prop where
  norm : ‖d.1‖ ≤ high 930.5 i
  slip : Slip i d.2.1
  mist : Mist i d.2.2

variable [Tests.Cuts] [Downbeat] [Cloud] [Castle]

private structure Center (x : Fuel i) : Prop where
  clearance : Clearance x.1
  slip : Slip i x.2.1
  mist : Mist i (high 954.5 i • x.2.2)

private def burn (t : ℝ) (a : R3) (x : Fuel i) := run x.1 x.2.1 x.2.2 t a

private abbrev chordFee := high 930.7

variable [Separated p] [Tropical.Funded i] [Chamber.SpeedJetTheory]

private theorem probe {x d y : Fuel i} {δ v θ t : ℝ}
    (hx : Center x) (hd : Probe d)
    (hp : 0 < δ) (hs : δ ≤ (high 950 i)⁻¹)
    (hv : ‖v‖ ≤ δ) (hy : v • d = y - x)
    (hθ : θ ∈ Icc 0 1)
    (ht : t ∈ life i) (a : R3) :
    let f := burn t a
    ‖f y - f x‖ ≤ δ * chordFee i ∧
      ‖f (x + θ • (y - x)) - f x - θ • (f y - f x)‖ ≤ θ * δ ^ 2 * chordFee i := by
  intro f

  -- Realize this line in a single charter.
  let S : R.Extra := ⟨x.2.1, d.2.1, high 954.5 i • x.2.2, d.2.2⟩
  have allow : Permit S x.1 := ⟨⟨hx.slip, hd.slip, hx.mist, hd.mist⟩, hx.clearance⟩
  let z : Super i := (x.1, (blast i)⁻¹, 0, (high 954.5 i)⁻¹, 0)
  let w : Super i := (d.1, 0, (blast i)⁻¹, 0, 1)
  have line (r : ℝ) : R.movie S (z + r • w) t a = f (x + r • d) := by
    have b : blast i ≠ 0 := (Real.exp_pos _).ne'
    have h : high 954.5 i ≠ 0 := (scalePower_pos ..).ne'
    simp [R.movie, f, burn, Extra.error, Extra.wind, z, w, S, smul_add, smul_smul,
      mul_left_comm (blast i) r, b, h]
  have here : R.movie S z t a = f x := by simpa using line 0

  -- Stay inside, probing to length L.
  let L := δ * high 930.6 i
  let g := (v / L) • w
  have hL : 0 < L := mul_pos hp (scalePower_pos ..)
  have hz : ‖z - (x.1, 0)‖ ≤ space i / 2 := by
    simp [z, Prod.norm_def]
    refine ⟨?_, ?_, ?_⟩ <;> bank []
  have hw : ‖w‖ ≤ high 930.5 i := by
    refine max_le hd.norm (max_le ?_ (max_le ?_ (max_le ?_ ?_))) <;> bank []
  have hg : ‖g‖ ≤ space i := by bank [hp, hv, hw]
  have hz' : z ∈ room x.1 := in_room.mpr (hz.trans (by bank []))

  -- Priced tangent and Taylor estimate at any chord fraction.
  obtain ⟨u, hu, paid, -⟩ := allow.short hz' hg
  have low := hu.smooth.pay ht (paid.cost _ ht) a
  have err {r} (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖f (x + r • (y - x)) - f x - (r * L) • u t a‖ ≤ 2 * cap i * (r * L) ^ 2 := by
    have he : z + (r * L) • g ∈ room x.1 := by
      rw [in_room, add_sub_right_comm]
      bank [hp, hs, hz, hg, hr.1, hr.2]
    have e := allow.line hz' hg (mul_nonneg hr.1 hL.le) he hu ht a
    dsimp only [g] at e
    rwa [smul_smul, mul_assoc, mul_div_cancel₀ _ hL.ne', line, mul_smul, hy, here] at e

  -- Combine for Lipschitz and chord prices.
  have far := err (right_mem_Icc.mpr zero_le_one)
  rw [one_mul, one_smul, add_sub_cancel] at far
  constructor
  · rw [← sub_add_cancel (f y - f x) (L • u t a)]
    bank [hp, hs, low, far]
  · rw [← sub_sub_sub_cancel_right _ _ ((θ * L) • u t a), mul_smul, ← smul_sub,
      ← mul_smul]
    bank [hp, far, hθ.1, hθ.2, err hθ]

private theorem probes {x : Fork → Fuel i} {P : Sec}
    (hp : P.Small (high 950 i)⁻¹)
    (hc : ∀ b, Center (x b))
    (hl : ∀ g : Locking.Grade, g ≠ .base → Probe (g.read P x))
    {t} (ht : t ∈ life i) (a : R3) :
    P.Bill (roomFee i) (fun b => burn t a (x b)) := by
  have frac : P.t ∈ Icc 0 1 := ⟨P.t_pos.le, P.t_le⟩
  have main (l) := Glow.probe (hc .base) (hl (.diff l) (by nofun)) (P.cost_pos _) (hp.cost _)
    (Real.norm_of_nonneg (P.cost_pos _).le).le
    (y := x (.tip l)) (Grade.read_diff ..) frac ht a
  let y := P.mid x
  have last := Glow.probe (hc (.tip .fst)) (hl .defect (by nofun)) P.d_pos hp.d
    (v := -P.d) (by rw [norm_neg, Real.norm_of_nonneg P.d_pos.le]) (y := y) (by
      rw [neg_smul, Grade.read_defect, P.bend_eq, neg_sub])
    frac ht a
  exact (P.of_chord (fun b => burn t a (x b)) (burn t a y)
    (fun l => (main l).1) last.1 (main .snd).2).weaken (by bank [])

end

/-! ## Slot clearance for mist -/

variable [Separated p] [Tropical.Funded i] [Almanac]

open Horizon StableCascade.Afterburn ClimateLine

variable [Width] [Calendar] [Markers] [SlotSession] [Swept] [Intake] [Command]
  [Valve] [ClimateLine] [AmbientField.Climate]
variable {c : Challenge i}

private lemma wisps (f : Front c) {g : Locking.Grade} (hg : g ≠ .base) :
    Mist i (g.read c.P' (fun b => mist (c.s b))) := by
  -- Curl on bells is linear.
  let L t x : RawBell i →ₗ[ℝ] R3 := {
    toFun u := curl (u t) x
    map_add' u v := curl_op.add ((u t).smooth.differentiable (by simp) x)
      ((v t).smooth.differentiable (by simp) x)
    map_smul' r u := curl_op.const_smul r (u t) x }
  let w b := AmbientField.Climate.e (c.s b)
  let v := g.read c.P' w
  have view : g.read c.P' (fun b => mist (c.s b)) = fun t => ⇑(v t) := by cases g <;> rfl
  rw [view]
  refine ⟨⟨v.cxr.mono (subset_univ _), fun t _ => funext (v t).div⟩, ?_, ?_⟩
  · intro t _
    rw [← congrFun view t, g.read_apply]
    have h := (f.eJets t).variation hg
    exact (h.order (by apply g.le_pick <;> decide)).weaken (by bank)
  · intro t ht x hx hd
    change ‖L t x (g.read c.P' w)‖ ≤ _
    rw [← g.read_map]
    exact ((f.eCore t x ht.1 hx hd).read hg).trans (by bank)

/-! ## Drift

Absolute high jets from the dawn price; for variations
use the weather environment norm.
-/

variable [Screens] [Lilt.Pilot] [Midpoint] [Downbeat] [Cloud] [Tests.Cuts] [Castle]

open scoped ContDiff

private lemma drift (f : Front c) (h : Path (c.s .base)) {t} (ht : t ∈ life i) :
    c.P'.Jets (m+2) (m+1) m (roomFee i) (roomFee i) (fun b => (weather (c.s b)).H t) univ := by
  let z b := env (c.s b)
  let F b := (load (z b)).H t
  have base : JetBoundOn (m+2) 1 1 (F .base) univ (cap i) := by
    let e := AmbientField.Climate.e (c.s .base) t
    have p : SpatiallyPeriodic ∞ (AmbientField.P i) (F .base) := by
      rw [← add_sub_cancel_right (F .base) (⇑e)]
      exact (h.sustained.sol.reg.ambient.slice _ ht).sub ⟨e.smooth, e.per⟩
    exact (((p.of_le (by per_order)).bc (scalePower_pos ..)).bound.weaken
      (h.dawn t ht)).order (by decide)

  let Paid (g : Fork → R3 → R3) :=
    JetBoundOn (m+2) 1 1 (g .base) univ (cap i) →
    c.P'.Jets (m+2) (m+1) m (cap i) (cap i) g univ
  have read {r : ℝ} {g : Fork → SolG r (AmbientField.P i)}
      (hr : (big 500 i)⁻¹ ≤ r) (bill : c.P'.Bill (high 890 i) g) :
      Paid (fun b => g b) := by
    have jet (w : SolG r (AmbientField.P i)) {q} (pq : 0 < q) (h : ‖w‖ ≤ q * high 890 i) :
        JetBoundOn (m+1) 1 1 (⇑w) univ (q * cap i) := by
      have hs : 1 ≤ big 501 i := by bank []
      exact ((((w.gevOn _).lower 1).scale hs).shrink
        (by norm_num [m]; bank [hr])).weaken (by bank [pq, h])
    exact fun b => ⟨b, fun l => jet _ (c.P'.cost_pos _) (bill.diff l),
      (jet _ c.P'.d_pos bill.defect).order (by decide)⟩
  have dry : Paid F := by
    dsimp only [F, load, R.read, Chamber.Load.H_mk]
    split
    · split
      · exact read (by bank []) (f.env.fst.fst.time t)
      · exact read (by bank []) (f.env.fst.snd.time t)
    · exact fun b => .weaken (.same b) le_rfl (scalePower_pos ..).le
  exact ((dry base).add (f.eJets t)).weaken (by bank []) (by bank [])

/-! ## Full bills -/

variable [ChamberPackets.ReelClock] [Afterburn] [Lighthouse] [Overture]
  [Afterburn.Ignition] [Chamber.SpeedJetTheory]

private theorem offer (f : Front c) (w : Written c)
    (h : ∀ b, Path (c.s b)) (tk : ∀ b, Ticket (c.s b)) :
    Reheat.Offered i c.P' (roomFee i) 0.18 (lastTime i)
      (fun b => Afterburn.span (c.s b)) := by
  have small : c.P'.Small (high 950 i)⁻¹ := by
    constructor
    · intro l
      change c.P.cost _ * _ ≤ _
      bank [c.small.cost l, c.P.cost_pos l]
    · change c.P.d * _ ≤ _
      bank [c.small.d, c.P.d_pos]
  have tiny : (high 950 i)⁻¹ ≤ 1 := by bank []

  -- Scalar inputs.
  let σ b := (Afterburn.span (c.s b)).σ
  have speed (t) (ht : t ∈ life i) : c.P'.Load 2 (high 890 i) (fun b => σ b t) := by
    refine ⟨fun b => (tk b).fee.rate_le t ht, ?_⟩
    simp only [σ, fun b => (tk b).speed, R.speed, R.rate]
    split
    · exact (f.env.snd.snd.time t).const_add 1
    · exact .weaken (.const _) (scalePower_pos ..).le
  let coef b := vpow (-2) i * (env (c.s b)).2.1
  have wet : c.P'.Load 1 (high 890 i) coef := by
    refine ⟨?_, (f.env.snd.fst.const_smul _).weaken (by bank [])⟩
    -- This factor can be read off at startup.
    intro b
    have lim := (tk b).fee.visc_mem _ (left_mem_Icc.mpr (life_lt i).le)
    norm_num [(tk b).visc, (tk b).speed, R.speed, R.rate] at lim
    rw [Real.norm_of_nonneg (le_trans (by bank []) lim.1)]
    exact lim.2

  refine {
    room := by bank []
    small := ⟨fun l => (small.cost l).trans tiny, small.d.trans tiny⟩
    lit b := (tk b).fee.toLit
    speed t ht := (speed t ht).bill.weaken (by bank [])
    visc t ht := (((speed t ht).mul wet).bill.weaken (by bank [])).congr
      (fun b => ((tk b).visc t).trans (mul_left_comm ..))
    ambient t ht := by
      simp only [Afterburn.Ignition.ambient]
      exact drift f (h _) ht
    ic := by
      simp only [Afterburn.Ignition.whirl]
      exact w.start.weaken (by bank []) (by bank [])
    up := ?_
  }

  -- Supremum bill, probing with the variations furnished by
  -- Horizon (environment + mist) and Kindling (wake + slip).
  let z b := inlet (c.s b)
  have hz : c.P'.Bill (high 930.5 i) z := w.wake.prod (f.env.weaken (by bank []))
  let x : Fork → Fuel i := fun b => (z b, slip (c.s b), mist (c.s b))
  intro t ht a
  simp only [Afterburn.Ignition.whirl]
  refine probes (x := x) small (fun b => ⟨(h b).clearance, (h b).slip_ok, (h b).mist_ok⟩)
    ?_ ht a
  intro g hg
  have e : g.read c.P' x = (g.read c.P' z,
      g.read c.P' (fun b => slip (c.s b)), g.read c.P' (fun b => mist (c.s b))) := by
    cases g <;> rfl
  rw [e]
  exact ⟨hz.read hg, w.slip hg, wisps f hg⟩

end

open Horizon

public theorem radiance [KernelTheory] [Chamber.SpeedJetTheory] :
    WStep (FrontReady WriteReady Afterburn.Ignition Afterburn.Glowing Reheat.Upgrade)
      (: Radiance) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [Tropical.eventually_funded, FrontReady.good, WriteReady.good,
    Afterburn.Ignition.good, Afterburn.Glowing.good, Reheat.Upgrade.good, CavityDisplay.vantage]
    with i _ front written paths given upgrade vantage
  intro c
  have w := written c
  have tk (b) := given.ticket (c.s b)
  have h := offer (front c) w (fun b => paths _) tk
  constructor
  · have late := Sec.proxy_bill vantage (CavityDisplay.usable i)
      (fun b => (tk b).fee) (scalePower_pos ..).le h.up
    exact ((w.proxy.add late).weaken (by bank [])).congr (fun b => Afterburn.tape (c.s b))
  · have warmed := upgrade h
    have price : Reheat.fee (roomFee i) ≤ high 931 i := by bank []
    exact fun t ht => (warmed.q t ht).weaken price price

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Glow
