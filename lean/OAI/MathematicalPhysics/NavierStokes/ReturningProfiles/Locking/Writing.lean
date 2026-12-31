module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Output
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.KindlingOutput
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.ReheatTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Pencil
import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Wizard


open OAI.Analysis.AsymptoticField
open SeparatedParameters Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Writing

open HarmonicTransfer.Asymptotic Set StableCascade.PhysicalCascade
  StableCascade.Mesh StableCascade.Activation StableCascade.MemoryGeometry
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed ContDiff

/-! ## Exact potential relations -/

structure Potential (L : ℝ) (M w : Lilt.VF) : Prop where
  reg : SpatiallyPeriodic ∞ L M
  eq : curl M = w

section
variable {M N u v : Lilt.VF} {L : ℝ}

theorem Potential.sub (h : Potential L M u) (k : Potential L N v) :
    Potential L (M - N) (u - v) := by
  rw [← h.eq, ← k.eq]
  exact ⟨h.reg.sub k.reg, funext fun x => curl_op.sub_pi
    (h.reg.smooth.differentiable (by decide) x)
    (k.reg.smooth.differentiable (by decide) x)⟩

theorem Potential.smul (h : Potential L M u) (r : ℝ) :
    Potential L (r • M) (r • u) :=
  ⟨⟨h.reg.smooth.const_smul r, (IsPer.const r).smul h.reg.per⟩, by rw [curl_op.const_smul_pi, h.eq]⟩

theorem Potential.add (h : Potential L M u) (k : Potential L N v) :
    Potential L (M + N) (u + v) := by
  simpa using h.sub (k.smul (-1))

theorem potential_read {M w : Fork → Lilt.VF}
    (h : ∀ b, Potential L (M b) (w b)) (P : Sec) (g : Locking.Grade) :
    Potential L (g.read P M) (g.read P w) :=
  g.read_rel P (Potential L) (fun _ _ _ _ => Potential.sub) (fun r _ _ h => h.smul r) h

end

/-! ## Some elementary estimates -/

theorem scale_small {a r : ℝ} (h : |a - 1| ≤ 0.01) (hr : |r| ≤ 0.01) :
    |a⁻¹ ^ 2 + r - 1| ≤ 0.5 := by
  rw [abs_le] at *
  have l : 0.99 ≤ a := by linarith
  have u : a ≤ 1.01 := by linarith
  have ha : 0 < a := by linarith
  have lo : ((1.01 : ℝ)⁻¹) ^ 2 ≤ a⁻¹ ^ 2 := by gcongr
  have hi : a⁻¹ ^ 2 ≤ ((0.99 : ℝ)⁻¹) ^ 2 := by gcongr
  constructor <;> linarith

theorem stop : 0.18 ∈ Lilt.times := ⟨by norm_num [Lilt.start], le_rfl⟩

theorem field {k : ℕ} {L B : ℝ} {w : ℝ → Lilt.VF}
    (h : Lilt.Tints L k B w) (hL : 0 < L) :
    Pencil.Field k B w := by
  obtain ⟨u, hu, p, a, b⟩ := h
  exact ⟨u, a, fun z hz => ((hu z hz).bc hL).bound.weaken (p z hz), b⟩

theorem point {k : ℕ} {L B : ℝ} {w : ℝ → Lilt.VF}
    (h : Lilt.Tints L k B w) (hL : 0 < L) (y) :
    Pencil.Disk B (fun r => w r y) := by
  obtain ⟨u, a, b, c⟩ := field h hL
  exact ⟨_, a y, fun z hz => (b z hz y trivial).norm_le, fun r hr => c r hr _⟩

variable [Scale] [p : Params] [Almanac] {i : ℕ}

/-! ## Criterion for a paid slip -/

/-- Restart-after-secant. Need a sup estimate on the seam only;
pay high orders on the substantial fields instead. -/
theorem pays [Separated p] [Tropical.Funded i] (kit : WakeConstruction.Residual.Kit (Root.system i))
    {w M e : Lilt.VF}
    (hw : JetBoundOn (memoryOrder+1) 1 1 w univ (high 999 i))
    (hM : JetBoundOn (memoryOrder+2) 1 1 M univ (high 999 i))
    (curlM : Potential (AmbientField.P i) M (w - e))
    (curls : ∃ N, Potential (AmbientField.P i) N e)
    (low : ∀ y, ‖e y‖ ≤ Real.exp (-cash 290.8 i))
    (tail : R.Tail i 0.18 0.41 0.015 e) : R.Slip i e := by
  refine ⟨?_, tail⟩
  obtain ⟨N, h⟩ := curls
  have f : Potential (AmbientField.P i) (M + N) w := by simpa using curlM.add h
  have s := f.reg.smooth
  have per := f.reg.per
  have sup y : ‖w y - curl M y‖ ≤ Real.exp (-cash 290.8 i) := by
    rw [curlM.eq, Pi.sub_apply, sub_sub_cancel]
    exact low y
  obtain ⟨W, sw, pw, j, eq⟩ := kit.residue
    (by rw [← f.eq]; exact contDiff_curl s (by decide))
    (by rw [← f.eq]; exact per.curl)
    (by rw [← f.eq]; exact funext fun _ => coordDivergence_curl (s.of_le (by decide)).contDiffAt)
    (by rw [← f.eq]; exact IsDiffOp.integral_perBox curl_op (scalePower_pos ..) (s.of_le (by decide)) per)
    hw curlM.reg.smooth curlM.reg.per hM sup
  have aws : Potential (AmbientField.P i) (M + W) w :=
    ⟨curlM.reg.add ⟨sw, pw⟩, eq.symm⟩
  exact ⟨W, ⟨sw, pw⟩, j.weaken (by bank []), by simpa using (aws.sub curlM).eq⟩

/-! ## Guard margin -/

variable [Width] [Screens] [Lilt.Pilot]

abbrev Inputs (i : ℕ) := Lilt.Sky i × Lilt.Cargo i

def seam (x : Inputs i) : Lilt.VF :=
  Lilt.whirl x.1 x.2 0.18 - curl (Lilt.wake x.1 x.2)

variable [SlotSession] [Overture] [ClimateLine] [Valve] [Midpoint]
open ClimateLine (sky)

/-- Data for charging the hand-off. In particular the writing guard
still applies with perturbed weather and cargo. -/
structure Edges (i : ℕ) : Prop where
  kit : WakeConstruction.Residual.Kit (Root.system i)
  interp : interpCost 1 ≤ big 1 i
  curls (s : SlotSession.Session i) : ∃ N, Potential (AmbientField.P i) N (Afterburn.slip s)
  jump (s : SlotSession.Session i) (y) : y ∈ R.region i → Almanac.D i 0.18 y ≤ 0.41 → Afterburn.jump s y = 0
  guard (s : SlotSession.Session i) (u : Lilt.Sky i) : ‖u‖ ≤ (high 929.5 i)⁻¹ →
    ∀ a, Lilt.Call (ClimateLine.sky s + u) a →
      R.Tail i 0.18 0.41 0.017 (seam (ClimateLine.sky s + u, a))

section

variable [Separated p]

open StableCascade.AmbientField.Climate
wvariable Forecast Licensed PoseLine.Charged Valve.Paid Lilt.Guarded Lilt.Latent Afterburn.Ignition

theorem edges [KernelTheory] : Ev i, Edges i := by
  filter_upwards [eventually_funded, WakeConstruction.Residual.kit, holds_le_scalePower (p.B_pos 1) (interpCost 1),
    Forecast.good, Licensed.covers, PoseLine.Charged.good, Valve.Paid.good,
    Lilt.Guarded.garrison, Lilt.Latent.quiet, Afterburn.Ignition.good]
    with i _ kit cheap weather k posed v safe quiet lit
  refine ⟨kit, cheap, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨g, h, _, e⟩ := (lit s).slip_ok.weak
    exact ⟨g, h, e⟩
  · intro s y hy hd
    rw [(lit s).spot hy]
    by_contra h
    exact (show ¬(0.55 : ℝ) ≤ 0.41 by norm_num) ((v.spot s h).trans hd)
  · intro s u hu a call y hy hd
    have hd' := hd.trans (show (0.41 : ℝ) ≤ 0.42 by norm_num)
    rw [seam, Pi.sub_apply, quiet _ y hy hd', sub_zero]
    have m := (posed.snug s).scale.trans (show _ ≤ 0.01 by bank [])
    obtain ⟨r, r'⟩ : |u.2.1| ≤ 0.01 ∧ |u.2.2| ≤ 0.01 :=
      max_le_iff.mp ((le_of_max_le_right hu).trans (by bank []))
    refine safe _ ?_ ?_ ?_ _ call _ stop y hy hd'
    · exact (norm_add_le ..).trans <| (add_le_add (weather.sky_norm s)
        (le_of_max_le_left hu)).trans (by bank [])
    · rw [Prod.snd_add, k.sky]
      exact scale_small m r
    · rw [Prod.snd_add, k.sky]
      exact scale_small m r'

end

/-! ## Chamber licenses and pencil tests -/

variable [Calendar] [Markers] [Swept] [Intake] [Command] [AmbientField.Climate] [TripFeed]

structure Stage (c : Challenge i) : Prop where
  sail : Relay.SailBill c
  front : Horizon.Front c
  burner : Burner.Given i
  handles : Burner.Handles i
  score : ∀ t ∈ Lilt.times, JetBoundOn (m+2) 1 1 ((Overture.main i).H t) univ (high 880 i)

namespace Stage

open scoped StableCascade.RegularStages.Arrow.RawVS

abbrev inputs (c : Challenge i) : Fork → Inputs i :=
  fun b => (ClimateLine.sky (c.s b), Midpoint.cargo (c.s b))

variable [Separated p] [Tropical.Funded i] {c : Challenge i} (h : Stage c)
include h

abbrev probe (c : Challenge i) (g : Locking.Grade) := g.path c.torch (inputs c)

omit [Tropical.Funded i] in
theorem size (g : Locking.Grade) :
    ‖g.dir c.torch (inputs c)‖ ≤ (high 929.5 i)⁻¹ :=
  (h.front.torch.prod (h.sail.torch.bill (by decide))).dir g

omit [Tropical.Funded i] in
theorem wing (g : Locking.Grade) :
    Lilt.Wing (fun r => (Stage.probe c g r).1) (fun r => (Stage.probe c g r).2) :=
  (h.burner.receipt (c.s g.center)).wing _ _
    (le_of_max_le_left (h.size g)) (le_of_max_le_right (h.size g))

local notation "baseFee" => high 929.95 i

theorem up (t) (ht : t ∈ Lilt.times) (y) :
    c.torch.Bill baseFee (fun b => Burner.whirl (c.s b) t y) :=
  (Pencil.bill c.small_torch (inputs c) (fun x => Lilt.whirl x.1 x.2 t y)
    fun g => (point ((h.wing g).ink t ht) (scalePower_pos ..) y).arc).weaken (by bank [])

local notation "fee" => high 930.5 i

theorem wake :
    c.P'.Jets (memoryOrder+5) (memoryOrder+5) (memoryOrder+5) fee fee
      (fun b => Burner.wake (c.s b)) univ := by
  refine (Pencil.jets c.small_torch (inputs c) (fun x => Lilt.wake x.1 x.2)
    (A := high 929.8 i) le_rfl le_rfl ?_).relax ?_ (.out ?_ ?_)
  · intro g
    rw [g.pick_self]
    exact field (h.wing g).color (scalePower_pos ..)
  all_goals norm_num only [Pencil.charge, memoryOrder, Nat.cast_add, Nat.cast_ofNat]; bank []

theorem wake_bill : c.P'.Bill fee (fun b => Burner.wake (c.s b)) :=
  ⟨fun l => (Sm.norm_le_iff _).mpr ((h.wake.diff l).order (by decide)),
    (Sm.norm_le_iff _).mpr (h.wake.defect.order (by decide))⟩

/-! ## High orders through writing -/

local notation "z" => fun b => Burner.span (c.s b)

omit [Tropical.Funded i] in
theorem initial :
    c.torch.Jets (m+2) (m+1) m baseFee baseFee (fun b => (z b).w Lilt.start) univ := by
  let D := high 929.5 i
  let cargo b := Midpoint.cargo (c.s b)
  let L := h.handles.linear.mk' _
  have e b : (z b).w Lilt.start = L (cargo b) := (h.burner.call _).runs
  rw [funext e]
  have low : high 2 i * D ≤ baseFee := by bank []
  refine Sec.Jets.weaken (.of_read ?_) low low
  intro g
  rw [g.read_map, Grade.pick_self]
  refine h.handles.launch ?_ (show 0 ≤ D by bank []) _ (fun j => ?_)
  · apply g.pick_le <;> decide
  · rw [Sec.unpack_read .early .pass g cargo]
    have t := (h.sail.torch j).weaken le_rfl (show _ ≤ D by bank [])
    simpa only [D, Grade.pick_self] using t.read g

open StableCascade.Lilt (start)

theorem offer : Reheat.Offered i c.torch baseFee Lilt.start 0.18 z where
  room := by bank []
  small := Sec.small_of_quarter c.small_torch
  lit b := (h.burner.fee _).toLit
  up := h.up
  visc t ht := by
    let v := ((Root.system i).V ^ 2)⁻¹
    have low : ‖v‖ * (high 929.5 i)⁻¹ ≤ baseFee := by bank []
    change c.torch.Bill _ (fun b => Lilt.visc _ _)
    by_cases e : t < 0.145 <;> simp only [Lilt.visc, ite_eq_left, e]
    · exact (h.front.torch.snd.fst.const_smul v).weaken low
    · exact (h.front.torch.snd.snd.const_smul v).weaken low
  speed _ _ := (Sec.Bill.const _).weaken (by bank [])
  ambient t ht := by
    have breeze : c.torch.Jets (m+2) (m+1) m 1 (high 929.5 i)⁻¹
        (fun b => Lilt.breeze (ClimateLine.sky (c.s b)).1 t) univ := by
      by_cases e : t < Lilt.stop
      · simp only [Lilt.breeze, ite_eq_left e]; exact h.front.torch_jets t
      · simp only [Lilt.breeze, ite_eq_right e]; exact Sec.Jets.zero.weaken zero_le_one (by bank [])
    exact ((Sec.Jets.same (h.score t ht)).add breeze).weaken (by bank []) (by bank [])
  ic := h.initial

/-! ## Literal hand-off -/

theorem jump :
    c.P'.Jets (m+2) (m+1) m (Real.exp (-cash 290.75 i)) (Real.exp (-cash 290.75 i))
      (fun b => Afterburn.jump (c.s b)) univ := by
  have cheap : Horizon.tariff i ≤ Real.exp (-cash 290.75 i) :=
    Real.exp_le_exp.mpr (neg_le_neg (by bank []))
  exact (h.front.charge.weaken cheap cheap).periodize (scalePower_pos ..) (by bank [])
    (fun b => (Valve.charge (c.s b)).support_subset)

omit [Tropical.Funded i] in
theorem disk (y) (g : Locking.Grade) :
    Pencil.Disk (Real.exp (-cash 290.71 i)) (fun r => seam (Stage.probe c g r) y) :=
  (h.wing g).seam y

theorem low (y) : c.P'.Bill (Real.exp (-cash 290.8 i)) (fun b => Afterburn.slip (c.s b) y) := by
  -- Cauchy on seam; plus the periodized charge
  have b := Pencil.bill c.small_torch (inputs c) (fun x => seam x y)
    fun g => (h.disk y g).arc
  have cheap := b.relax (N := Real.exp (-cash 290.75 i))
    (.out (by bank []) (by bank []))
  refine ((cheap.add (h.jump.eval (mem_univ y))).weaken ?_).congr ?_
  · bank []
  · intro b
    rw [Afterburn.slip, add_sub_right_comm]
    rfl

variable (e : Edges i)
include e

omit [Tropical.Funded i] in
theorem guarded (g : Locking.Grade) (r : ℝ) (hr : |r| < 1) :
    R.Tail i 0.18 0.41 0.017 (seam (Stage.probe c g r)) := by
  refine e.guard (c.s g.center) (r • (g.dir c.torch (inputs c)).1) ?_ _ ((h.wing g).call r hr)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.le).trans (le_of_max_le_left (h.size g))

theorem tail (y) (hy : y ∈ R.region i) (hd : Almanac.D i 0.18 y ≤ 0.41) :
    c.P'.Bill (chilly 0.015 i) (fun b => Afterburn.slip (c.s b) y) := by
  have b := Pencil.bill c.small_torch (inputs c) (fun x => seam x y)
    fun g => (h.disk y g).arc_interp (fun r hr => h.guarded e g r hr y hy hd)
  refine (b.relax (.out ?_ ?_)).congr ?_
  · bank [e.interp, interpCost_pos 1]
  · bank [e.interp, interpCost_pos 1]
  · intro a
    rw [Afterburn.slip, Pi.sub_apply, Pi.add_apply, e.jump _ y hy hd, add_zero]
    rfl

variable [Main.Downbeat] [PressureFeedback.Cage.Cloud]

local notation "Paid" => c.P'.Jets (m+2) (m+1) m (high 930 i) fee
  (fun b => Afterburn.fire (c.s b) 0.18) univ

theorem slips (hw : Paid) {g : Locking.Grade} (hg : g ≠ .base) :
    R.Slip i (g.read c.P' (fun b => Afterburn.slip (c.s b))) := by
  have bigfee : fee ≤ high 999 i := by bank []
  refine pays e.kit (((hw.variation hg).order ?_).weaken bigfee)
    (((h.wake.variation hg).order ?_).weaken bigfee) ?_ ?_ ?_ ?_
  · apply g.le_pick <;> decide
  · rw [g.pick_self]; decide
  · rw [← g.read_sub]
    refine potential_read (fun b => ⟨⟨(Burner.wake (c.s b)).contDiff,
      R.Mesh.per _⟩, ?_⟩) _ _
    rw [Afterburn.handoff, Afterburn.slip, sub_sub_cancel]
  · choose N p using fun b => e.curls (c.s b)
    exact ⟨_, potential_read p _ _⟩
  · intro y
    rw [g.read_apply]
    exact (h.low y).read hg
  · intro y hy hd
    rw [g.read_apply]
    exact (h.tail e y hy hd).read hg

theorem finish [KernelTheory] (v : CavityDisplay.Vantage i)
    (warmed : Reheat.Warmed i c.torch baseFee Lilt.start 0.18 z) : Written c := by
  have lo : Reheat.fee baseFee ≤ high 929.99 i := by bank []
  have hi : c.torch.Relax (Reheat.fee baseFee) c.P' (high 929.99 i) :=
    .out (by bank []) (by bank [])
  have lo' : Reheat.fee baseFee ≤ high 930 i := lo.trans (by bank [])
  have hi' : c.torch.Relax (Reheat.fee baseFee) c.P' fee := hi.trans (.mono (by bank []))

  -- Literal activation launch: add the periodized jump.
  have hw : Paid := by
    rw [funext (fun b => Afterburn.handoff (c.s b))]
    exact (((warmed.w _ stop).relax lo hi).add h.jump).weaken (by bank []) (by bank [])

  refine ⟨?_, fun t ht => (warmed.q t ht).relax lo' hi', ?_, h.wake_bill,
    h.slips e hw, hw⟩
  · refine (Sec.proxy_bill v ?_ (fun b => h.burner.fee (c.s b))
      (scalePower_pos ..).le h.up).relax (.out (by bank []) (by bank []))
    exact ⟨by bank [], by bank []⟩
  · refine (warmed.bonus _ stop ?_).relax lo' hi'
    norm_num [Lilt.start]; bank []

end Stage
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Writing

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open HarmonicTransfer.Asymptotic StableCascade.PhysicalCascade StableCascade.Mesh
  StableCascade.MemoryGeometry StableCascade.AmbientField.Climate

public theorem write [KernelTheory] : WStep
    (Horizon.FrontReady Relay.Sailed Reheat.Upgrade
     Burner.Charged Burner.Delivery Rental.Sound Overture.Ready
     Forecast Licensed PoseLine.Charged Valve.Paid Lilt.Guarded Lilt.Latent Afterburn.Ignition)
    (: WriteReady) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  filter_upwards [eventually_funded, Horizon.FrontReady.good, Relay.Sailed.good,
    Burner.Charged.good, Burner.Delivery.handles, Overture.Ready.pos,
    Rental.Sound.funds, Rental.Sound.depth (m+2),
    Writing.edges, Reheat.Upgrade.good, CavityDisplay.vantage]
    with i _ f s b handles ⟨a, b', g⟩ funds depth e up v c
  have h : Writing.Stage c := by
    refine ⟨s c, f c, b, handles, fun t ht =>
      score (funds .early) depth (T := (Rental.caps .early i).pay.seat) g ?_⟩
    rw [LocalizedVorticity.MotionSchedule.I, a, b']
    norm_num [Lilt.times, Lilt.start, Lilt.stop] at ht ⊢
    exact ht
  exact h.finish e v (up h.offer)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
