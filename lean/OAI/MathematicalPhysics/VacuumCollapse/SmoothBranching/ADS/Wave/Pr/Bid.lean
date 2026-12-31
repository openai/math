module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDivide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Ring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat.MachineMainProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Chip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.DrawEra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Paying the wave bill

ADS iprice and gend: activation and prepayment.

Here is the last part of the proof. We are given a *family* of forces as in
`Serve`. We want a Jacobi response as in `Chip`, correcting both this force
and (through doubled precision) the wall mismatch; and we can choose
satellite settings, including activating new satellites.

* At each dial setting get a Jacobi response to the force from the
  pulse solver (`Ring`) and consider the associated drive D.
* Read D on the packet side and apply `activate` from `Divide`.
  This step chooses the dial z.
* Add a Jacobi response to **zero** bulk force, such that the original
  wall mismatch plus this second drive cancels D. It comes from computing
  with *perturbed* momentum and screen control from `activate`.
  Since we're using widths that can read D, this is an invocation
  of the **anchored** response theorem (`Replay`). These are the
  widths with extended palette including the sharp primary component,
  and a very deep, relatively broad primary dip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Bid

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Echo Screen Screen.Pulse Lab Ext.G.Launch

variable [Request] [Design] [Block] [Loom] [OptNorm] [SecNorm]
  [Tidy] [Portal] [Dress] [Draw] [Beacon] [Lens] [Shade] [DrawLens] [DrawEra]

local notation "q" => Beacon.pilot
local notation "σ" => Dress.speed
local notation "μ" => Draw.marks
local notation "wide" => 1 + a₁
local notation "k" => s 486

/-! ## Posting

First go from forces to a bill F on packets. Start with a station
and a pulse solver.
-/

structure Order where
  T : ℝ
  f : Dial → LabTen
  high : 2 * (s 930 : ℝ) ≤ T
  serve : Serve T f
  plate : Tray
  v : Boat
  coin : Coin plate v
  send : WallTen → LabTen → WallTen
  melody : Melodic q Draw.topPlan.s σ μ Draw.χ T send

namespace Order

-- Shared ambient context in these internal proofs.

set_option linter.unusedSectionVars false

variable (o : Order)

/-- Extension plan; it uses the same grid and tray at a given tier,
but activates extended palette and changes the strip. -/
def X (p : ℝ) : Plan :=
  o.v.grid.plan (o.plate.trim p) true p o.v.grid.deep

/-- Wall response. -/
def D (z : Dial) : WallTen := o.send (Draw.target z) (o.f z)

/-- The bill. -/
def F (z : Dial) : Bank := o.v.grid.report (o.D z)

variable {z z' : Dial} {p : ℝ}

theorem port (hz : Vol z) (hp : DialTier p z) :
    (o.v.inflate z).Port (o.plate.trim p) false p := by
  obtain ⟨_, _, h⟩ := o.coin.stock
  exact (h z p hz hp).toPort

theorem retune_plans {g : Grid} {C : Tray} {s t : Strip} :
    Retune (g.plan C false p s) (g.plan C true p t) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem retune (p : ℝ) : Retune (Draw.plan p) (o.X p) := by
  rw [o.coin.plan, X]
  exact retune_plans

variable [DrawOK] [Box.MotionTheory]

/-- We can post to the pulse solver at every width allowed by
satellite settings. The plan X is for output; the *force*
uses the unextended palette on the ordinary plan. -/
theorem post (hz : Vol z) (hp : DialTier p z) :
    Post q (Draw.plan p) (o.X p) σ (Draw.target z) μ Draw.χ o.T (o.f z) := by
  have hv := o.port hz hp
  obtain ⟨hb, hr, hd⟩ := hv.deep
  refine ⟨DrawOK.enabled hz hp, DrawOK.plan_u p, DrawOK.plan_q p, ?_, DrawOK.plan_ext p,
    hb.valid, rfl, ?_, (o.retune p).grid, (o.retune p).tray, rfl, hd, o.high, ?_⟩
  · rw [o.coin.plan]
    exact hv.reg.lower 0
  · rw [o.coin.plan]
    exact hr
  · rw [DrawOK.plan_s, ← DrawOK.eq_grow]
    change ∃ G, Era _ _ (Draw.reg z) G ∧
      Force _ (Draw.Q z) _ _ _ G _ _
    rw [← DrawLens.plan, ← DrawLens.Q]
    exact ⟨_, DrawEra.era hz hp, o.serve.force hz hp⟩

theorem receipt (hz : Vol z) (hp : DialTier p z) :
    Receipt q (Draw.plan p) (o.X p) σ (Draw.target z) μ Draw.χ o.T (o.f z) (o.D z) :=
  o.melody.receipt (DrawOK.plan_s p) (o.post hz hp)

theorem tender (hz : Vol z) (hp : DialTier p z) :
    (o.X p).Tender k (o.D z) :=
  ⟨(o.receipt hz hp).face, (o.receipt hz hp).signal⟩

variable [LoadTheory]

theorem cargo [FitTheory] (hz : Vol z) (hp : DialTier p z) :
    (o.X p).Cargo (o.F z) :=
  ((o.post hz hp).valid.load.extract (o.tender hz hp)).smul _

variable [DressBasic]

theorem valid : (o.X wide).Valid k :=
  (o.post DressBasic.vol (.top _)).valid

theorem load : Load.Berth (o.X wide) k := o.valid.load

theorem price_D (hz : Vol z) : Price (o.T - s 841) (o.D z) :=
  (o.receipt hz (.top z)).price

/-- We can take holomorphic arcs in z: here we use top tier
(every dial is allowed), and although the primal Jacobi response
is not required to behave well on arcs, its drive does. -/
theorem hol : Hol o.F {z | Vox z} := by
  intro g ag mg
  have hg : FullLine g := ⟨ag, fun t ht => Vox.vol (mg ht)⟩
  have ad : Arc (fun t => o.D (g t)) := o.melody.arc (DrawOK.plan_s wide)
    (fun t ht => o.post (hg.vol t ht) (.top _))
    (DrawOK.arc hg)
    (fun t ht => (DrawOK.near (hg.vol t ht)).sub_trans
      (DrawOK.near (hg.vol 0 zero_mem_delta)).sub_symm)
    (o.serve.arc hg)
  have ae := o.load.arc_extract (fun t ht => o.tender (hg.vol t ht) (.top _)) ad
  exact fun i w x => (Arc.const reportFactor).smul (ae i w x)

theorem twist {φ} (hz : Vol z) (hz' : Vol z') (h : Twist φ z z') (i w) :
    o.F z' i w = KC.phase (φ i ⬝ᵥ w) • o.F z i w := by
  have e : o.D z' = fun θ => o.D z (θ + φ) :=
    funext (o.melody.twist (DrawOK.plan_s wide) (o.post hz (.top _)) (o.post hz' (.top _)) _
      (DrawOK.twist hz hz' h) (o.serve.twist hz hz' h))
  have e' : (o.X wide).g.extract (o.D z') = Bank.phase φ (o.v.grid.extract (o.D z)) := by
    rw [e]
    exact o.load.extract_phase o.valid rfl _ (o.tender hz (.top _))
      (e ▸ o.tender hz' (.top _))
  change reportFactor • (o.X wide).g.extract (o.D z') i w = _
  rw [e']
  exact smul_comm reportFactor _ _

theorem turn_eq (v : Boat) (e : Fin 3 → K) (h : cross3 e v.actual.Ω = 0) :
    cross3 e v.speed.Ω = 0 := by
  have eq (a b : Fin 3 → K) (t : K) : cross3 a (t • b) = t • cross3 a b := by
    funext i
    fin_cases i <;> simp [cross3, arr3] <;> ring
  rw [← smul_eq_zero_iff_right (div_ne_zero (mon_pos lumen).ne' K.pi_pos.ne'), ← eq]
  exact h

variable [FitTheory]

theorem bill : Bill o.plate o.v o.F o.T := by
  have ward {z} (hz : Vox z) :=
    let hv := o.port hz.vol (.top z)
    hv.report_ward hv.deep.1 (o.tender hz.vol (.top z)) (by
      have h := (o.receipt hz.vol (.top z)).ward
      rw [o.coin.speed, o.coin.target] at h
      exact h)
  exact {
    price := fun hz => (exact_reportFactor.price.smul
      (o.load.extract_price (o.tender hz.vol (.top _)) (o.price_D hz.vol))).mono (by price [])
    hol := o.hol
    support := fun hz i w hw => by
      by_contra h
      have := ((o.cargo hz.vol (.top _)).plain.site i).short h
      exact hw this.1
    twist := fun hz hz' => o.twist hz.vol hz'.vol
    place := fun hz hp => o.cargo hz.vol hp
    phase := fun hz => (ward hz).1
    time := fun hz => (ward hz).2.1
    turn := fun hz e he => (ward hz).2.2 e (turn_eq _ _ he) }

/-! ## Through widths -/

theorem retune_same {R : Plan} {g : Grid} {C : Tray} {e : Bool} {l : Strip}
    (h : Retune (g.plan C e p l) R) :
    g.plan C R.ext p R.s = R := by
  unfold Grid.plan
  rw [← show R.g = g from h.grid, ← show R.c = C from h.tray,
    ← show R.p = p from h.tier, ← show R.heat = none from h.heat]

theorem across (hz : Vol z) (hp : DialTier p z) :
    let t := Draw.target z
    Across k (Draw.plan p) (o.X p) (fun R => Enabled q k R σ t (some μ) Draw.χ) ∧
    Enabled q k (o.X p) σ t (some μ) Draw.χ := by
  obtain ⟨χ, e, h⟩ := o.coin.stock
  have hv := h z p hz hp
  have hb := hv.deep.1
  rw [o.coin.target, o.coin.plan, o.coin.speed, ← e]
  refine ⟨⟨hv.base.valid.mono hb.min, hb.valid, retune_plans, ?_⟩, hv.enable hb rfl⟩
  intro R hR hr _ _
  have eq := retune_same hr
  rw [← eq]
  exact hv.enabled rfl hb.min hb.max (Bool.false_le _) (eq.symm ▸ hR)

theorem trim : o.plate.trim wide = o.plate :=
  Tray.trim_of_fits (fun i => (o.coin.fits _ _ DressBasic.tier.hi).mpr (DressBasic.width i))

/-! ## On the perturbed configuration

Relock at the new geometry; in particular we don't have to Taylor-expand
through a change of strip.

Here w is the new station; z is the satellite setting where we can
pay. So although we've changed setting from z₀ to z, for this argument
we just operate at z; when we say "old", we mean at z before changing
to the perturbed station. Y has the perturbed packet geometry.
-/

def Y (w : Boat) : Plan :=
  w.grid.plan (o.plate.trim wide) true wide o.v.grid.deep

def here (w : Boat) (χ : Signal) : WallTen :=
  growDrive q (o.X wide).s σ w.target (some μ) (drawHelm χ).effective

variable {w : Boat} {χ : Signal} (h : Liquid o.plate o.v o.F o.T z χ w)
include h

theorem relock : Load.Relock (o.X wide) (o.Y w) k (o.T - s 844) :=
  o.load.relock (h.admit.reg.mono (by price [])) (by price [o.high]) h.near.q h.near.u

theorem admit : w.Admit (drawHelm χ) (o.plate.trim wide) true wide := by
  rw [o.trim]
  exact h.admit

theorem berth : w.Berth (o.plate.trim wide) true wide k true o.v.grid.deep :=
  ⟨⟨le_rfl, (o.relock h).valid⟩, by price [], by price []⟩

theorem enabled : Enabled q k (o.Y w) σ w.target (some μ) (drawHelm χ).effective := by
  rw [← h.speed]
  exact (o.admit h).enable (o.berth h) rfl

theorem sync :
    (μ).Sync (o.X wide) ((drawHelm χ).effective - Draw.χ) := by
  have h₁ := ((o.enabled h).present μ rfl).2.1
  have h₂ := ((o.across h.vox.vol (.top _)).2.present μ rfl).2.1
  exact ⟨h₁.lifts.sub h₂.lifts,
    fun t n hn => congrArg₂ (· - ·) (h₁.periodic _ n hn) (h₂.periodic _ n hn),
    fun t => (h₁.wide t).sub (h₂.wide t)⟩

theorem target :
    (o.X wide).Tender k (w.target - Draw.target z) := by
  have e := (o.across h.vox.vol (.top _)).2
  exact o.load.tender_sub
    (((o.relock h).tender _).mp ⟨(o.enabled h).face, (o.enabled h).signal⟩)
    ⟨e.face, e.signal⟩

theorem near :
    Price (o.T - s 846) (w.target - Draw.target z) := by
  let v := o.v.inflate z
  have cw : (o.X wide).Cargo w.x :=
    ((o.relock h).cargo _).mp (o.admit h).toMatchGrid
  have cv : (o.X wide).Cargo v.x :=
    (o.port h.vox.vol (.top _)).toMatchGrid.extend (Bool.le_true _)
  have p : Price (o.T - s 845) ((o.Y w).g.send w.x - (o.X wide).g.send v.x) := by
    refine (((o.relock h).send_diff cw h.admit.x_price).mono (by price [])).sub_trans ?_
    rw [← o.load.send_sub cw cv]
    exact (o.load.send_price (cw.sub cv) h.near.x).mono (by price [])
  rw [o.coin.target]
  change Price _ (amp • w.mom - amp • v.mom)
  rw [← smul_sub]
  exact (exact_amp.price.smul p).mono (by price [])

variable [PortalTheory] [HubTheory]

/-- On X's strip the new drive cancels the old pulse through
the target precision. -/
theorem refund :
    Price (2 * o.T - s 846) (o.here w χ + o.D z) := by
  have L := o.relock h
  have b := L.valid.load
  have th : (o.Y w).Tender k (o.here w χ) :=
    (PortalTheory.grown (o.enabled h)).fill.drive.tender
  have td := o.tender h.vox.vol (.top _)
  have td' := (L.tender _).mpr td
  have rd : Price (2 * o.T - s 845) ((o.Y w).g.report (o.D z) - o.F z) := by
    rw [F, Grid.report, Grid.report, ← smul_sub]
    exact (exact_reportFactor.price.smul (L.extract_diff td (o.price_D h.vox.vol))).mono
      (by price [])
  have rh : (o.Y w).g.report (o.here w χ) = w.G (drawHelm χ) := by
    rw [here, ← h.speed]
    exact (o.admit h).report (o.berth h)
  -- Report on Y: even for the pulse we can read there, at the cost
  -- controlled by rd. Now use that w is the paid solution.
  have r : Price (2 * o.T - s 845) ((o.Y w).g.report (o.here w χ + o.D z)) := by
    rw [Grid.report, b.extract_add th td', smul_add]
    change Price _ ((o.Y w).g.report _ + (o.Y w).g.report _)
    rw [rh]
    simpa only [add_assoc, add_sub_cancel] using h.gradient.add rd
  -- Accurate report implies accurate drive (injectivity estimate).
  have p := exact_reportFactor.inv.price.smul r
  rw [Grid.report, inv_smul_smul₀ exact_reportFactor.ne_zero] at p
  exact (b.of_extract_price (b.tender_add th td') p).mono (by price [])

/-! ## Redemption by anchored replay -/

omit h in
theorem gate_le : gate ≤ edge 6 := by
  change 3 / 2 * mon (s 800) ≤ mon (s 800) * (3 + 6 * mon (q).width) / 2
  linarith only [mul_pos (mon_pos (s 800)) (mon_pos (q).width)]

variable [Cal.ZoomTheory] [Collar.Theory] [GenericTheory] [TorusTheory]
  [ReplayTheory] [Chip]

theorem redeem : ∃ v, PayG o.T o.f z v := by
  have hz := h.vox.vol
  obtain ⟨a, fa, ra, pa, ea, _, da⟩ := (o.receipt hz (.top z)).solution
  -- The new drive is through the old strip of X. Anchor to find b on the
  -- actual narrower-palette background realizing the difference.
  obtain ⟨b, fb, rb, pb, eb, _, db⟩ := ReplayTheory.anchor (o.across hz (.top z)).1
    (o.post hz (.top z)).refines (by price [o.high])
    (o.target h).face (o.target h).signal (o.near h)
    (o.sync h) (h.control.mono (by price []))
  have sub : shell6 ⊆ shell gate 1 := fun _ hx => ⟨gate_le.trans hx.1, hx.2⟩
  have pose : ReachPose (q).width (Draw.Q z) (σ).ν (a + b) := ra.add rb
  rw [← DrawLens.Q] at pose
  refine ⟨_, Chip.toPay o.high hz (h.amplitude.mono (by price [])) gate_le
    (Brush.var_add fa fb) (pose.regular.mono sub) pose.around ?_ ?_ ?_⟩
  · intro θ x hx
    rw [(dB_linear _ _ θ (sub hx)).add fa.toSmoothT fb.toSmoothT, DrawOK.eq_grow]
    rw [Draw.topPlan, eb θ x hx, add_zero]
    exact ea θ x hx
  · intro θ x hx
    exact ((pa θ x (sub hx)).mono (by price [])).add
      ((pb θ x (sub hx)).mono (by price []))
  intro θ x
  rw [DrawOK.eq_grow, Brush.dDrive_add, da]
  specialize db θ x
  rw [add_sub_cancel, add_sub_cancel] at db
  let d := growDrive q Draw.topPlan.s σ (Draw.target z) (some μ) Draw.χ
  change Price _ (o.here w χ θ x - d θ x - dDrive σ b θ x) at db
  change Price _ (d θ x + (o.D z θ x + dDrive σ b θ x))
  rw [show d θ x + (o.D z θ x + dDrive σ b θ x) =
    (o.here w χ θ x + o.D z θ x) - (o.here w χ θ x - d θ x - dDrive σ b θ x) by abel]
  exact ((o.refund h θ x).mono (by price [])).sub (db.mono (by price []))

end Order

public theorem makePaymaster
    [DrawOK] [DressBasic] [Box.MotionTheory] [RingTheory] [LoadTheory] [FitTheory]
    [ArcTheory] [SiteTheory] [Degree.PairTheory] [Mint] [HubTheory] [PortalTheory]
    [Cal.ZoomTheory] [Collar.Theory] [GenericTheory] [TorusTheory] [ReplayTheory]
    [Chip] :
    Paymaster where
  pay {T f} high serve := by
    obtain ⟨plate, v, coin, pay⟩ := activate high
    obtain ⟨send, melody⟩ := RingTheory.send q Draw.topPlan.s σ μ Draw.χ T
    let o : Order := ⟨T, f, high, serve, plate, v, coin, send, melody⟩
    obtain ⟨z, χ, w, h⟩ := pay o.F o.bill
    exact ⟨z, o.redeem h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Bid.makePaymaster

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Bid
