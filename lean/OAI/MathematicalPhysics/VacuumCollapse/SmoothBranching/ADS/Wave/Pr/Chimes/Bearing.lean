module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Bells
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Pole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Unwind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlayed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Axis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Pole under activation and after solution

Reflecting proof, ADS `iprice`.

A finer neighborhood of the pilot (`Lit`) solution, allowing arbitrary
reinflation. The primary packets control the tilt of the frame relative to
the nominal axes on this whole set. We'll use this to authorize the clock
and angle calibration here, in particular on the divided station charts.

Also, at the pilot solution we sharpen alignment using the helical adiabatic
variation of all the packets: the precession sum is **exactly axial** before
the amplitude-expansion error. It's important here that even the occupied
satellite contributions can be written with analytic dependence on the
occupation variables after division. Near this solution one inherits the
sharp alignment without exact cancellation. See `Bearing` for both bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

variable [Loft] [Vapor] [Lit] [Beacon]

abbrev floorTier := Room.second.hi

/-- Pilot solution data. -/
class Quay : Prop where
  deck : Lit.x.day.Deck Loft.tray false floorTier
  close : Price (0.001 * Jj) (Lit.x.X - Loft.o.X)
  fixed (θ) : Sheaf.turn (Loft.wind 0) θ (Lit.x.X 0) = Lit.x.X 0
  amp : Lit.x.z ∈ ampPool
  occ : Lit.x.lam ∈ occPool
  sq : Lit.x.z ^ 2 = Lit.x.lam
  full : Full Lit.x.grid
  ridge : Lit.x.boat.Ridge
  worthy : Beacon.pilot.Worthy

theorem makeQuay [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish] [Cleared]
    [LitSuccess] [HullLaw] [LoftLaws] [RawAD] [Echo.Box.MotionTheory] : Quay := by
  have profile := LitSuccess.profile
  have coast := profile.success.coast
  have deck := coast.near.day_deck
  have ledger := coast.near.ledger
  have ridge := profile.ridge
  have full : Full Lit.x.grid :=
    ⟨deck.reg, ledger.u_pos, ridge.primary,
     fun {i} hi => (ridge.ordinary hi (ledger.u_pos i).ne').2, ledger.scales⟩
  have admit := profile.admit _ le_rfl (acres_tier coast.tier).2
  exact ⟨deck, Sh.eye_X.price profile.success.regular.price,
    wound coast.self_regular.tip, coast.near.amp, coast.near.occ,
    Degree.sq_root profile.success.lam, full, ridge, (admit.enable admit.skim rfl).worthy⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Chimes.makeQuay

abbrev stepSize : ℝ := 1.1 * pitch

structure Camp (v : Boat) (z : Site → K) : Prop where
  amp : z ∈ ampPool
  tick : Tick Lit.x.grid v.grid
  screw : Price (-Vv - 2 * Jj) v.speed.Ω
  x : Price stepSize (v.x - Bank.inflate z Lit.x.X)

class Bearing [OptNorm] [Tidy] : Prop where
  stable {v : Boat} {C e p k m l z} :
    v.Port C e p → v.Berth C e p k m l → Camp v z →
    let A := centerConn (regular l v.actual v.target)
    Axled k A ∧ Price (1.05 * pitch) (getQ A - 1)

  sharp {v : Boat} {C p} : v.Port C false p → v.Near Lit.x.boat (2 * life) →
    Price (0.45 * lumen) (Bells.pose v - 1)

variable [Quay]

section

variable {v : Boat} {C : Tray} {e : Bool} {p : ℝ} {z : Site → K}

private theorem screw {a : Fin 3 → K} (h : Price (2 * life) (a - Lit.x.speed.Ω)) :
    Price (-Vv - 2 * Jj) a := by
  have h₀ : Price (-Vv - 2 * Jj) Lit.x.speed.Ω := Quay.ridge.rotation
  zprice [h, h₀]

theorem camp_near (h : v.Near Lit.x.boat (2 * life)) : Camp v Lit.x.z :=
  ⟨Quay.amp, ⟨h.q.sub_symm.mono (by zprice []), h.u.sub_symm.mono (by zprice [])⟩,
    screw (Speed.price_iff.mp h.speed).2.1, h.x.mono (by zprice [])⟩

theorem camp_inflate (h : v.Near Lit.x.day (2 * life)) (hz : z ∈ ampPool) :
    Camp (v.inflate z) z := by
  refine ⟨hz, ⟨h.q.sub_symm.mono (by zprice []), h.u.sub_symm.mono (by zprice [])⟩,
    screw (Speed.price_iff.mp h.speed).2.1, ?_⟩
  have hh := Bank.price_inflate (hz.price.mono (by zprice [])) h.x
  rw [Bank.inflate_sub] at hh
  exact hh.mono (by zprice [])

theorem Camp.full (h : Camp v z) (hv : v.Port C e p) : Full v.grid :=
  Quay.full.tick h.tick hv.reg

theorem Camp.first (h : Camp v z) : Price stepSize (v.x 0 - Lit.x.X 0) := by
  have h' : Price stepSize (v.x 0 - (Lit.x.day.inflate z).x 0) := h.x 0
  rw [Quay.deck.inflate_primary] at h'
  exact h'

variable [LoftLaws]

theorem lit_price : Price (-c 40 : ℝ) Lit.x.X := by zprice [loft_price, Quay.close]

theorem lit_price_inflate (hz : z ∈ ampPool) :
    Price (-c 40 : ℝ) (Bank.inflate z Lit.x.X) :=
  Bank.price_inflate (hz.price.mono (by zprice [])) lit_price

theorem lit_plain [FitTheory] : Bank.Plain Lit.x.X :=
  Quay.deck.fits.plain (buffer Room.second.hi_mem _)

theorem lit_zenith [FitTheory] : Zenith (Lit.x.X 0) :=
  ⟨lit_plain.site 0, (Quay.deck.fits.site 0).flip, Quay.fixed, (Quay.close 0).mono (by zprice [])⟩

theorem Camp.price (h : Camp v z) : Price (-c 40 : ℝ) v.x := by
  zprice [h.x, lit_price_inflate h.amp]

theorem Camp.ridge (h : Camp v z) (hv : v.Port C e p) : v.Ridge := by
  have f := h.full hv
  refine ⟨f.primary, fun hi _ => ⟨f.narrow _, f.ordinary hi⟩, h.screw,
    h.price.mono (by zprice []), 0, ?_⟩
  simp only [zero_dotProduct, KC.phase_zero, one_smul]
  exact (h.first.mono (by zprice [])).sub_trans ((Quay.close 0).mono (by zprice []))

end

/-! ## At the pilot solution the precession sum is axial

We will exploit a slow-play cancellation lemma, applying it to
the first component after an arbitrary azimuth rotation.
-/

namespace Cycle

variable [LoftLaws] [FitTheory]

private theorem core (i : Site) :
    ∃ U, Haze U (c 40) (Lit.x.u i) (Lit.x.X i) := by
  let g := Quay.full
  obtain ⟨U, h⟩ := exists_exact (g.ne i)
  refine ⟨U, ?_⟩
  exact ⟨by zprice [h, g.narrow i], by zprice [h, g.low i], by zprice [], by zprice [],
    g.pos i, h, lit_plain.site i, (Quay.deck.fits.site i).flip, lit_price i⟩

variable [PlumeTheory]

/-- Re-express through divided quantities before playing. -/
private theorem weight (i : Site) :
    spinSite Lit.x.boat i = cloud (Lit.x.u i) (Lit.x.X i) (Lit.x.lam i) := by
  obtain ⟨_, h⟩ := core i
  rw [spinSite, cloud_one]
  apply integralZ_congr
  intro w _
  change pp (Lit.x.u i) (Lit.x.z i ^ satDeg w • Lit.x.X i w) = _
  rw [PlumeTheory.pp_smul (h.good w), pow_right_comm, show Lit.x.z i ^ 2 = Lit.x.lam i from congrFun Quay.sq i]

private def wave (a : K) (V : Fin 3 → K) : K :=
  K.cos a * V 0 - K.sin a * V 1

variable [PulseLaw]

private theorem unroll (i : Site) (a) :
    wave (a + (-i.spin)) (spinSite Lit.x.boat i) =
      wave a (cloud (Lit.x.u i) (i.unturn (Lit.x.X i)) (Lit.x.lam i)) := by
  obtain ⟨_, h⟩ := core i
  rw [weight, Site.unturn, Sheaf.turn, h.act, KS3.az_mulVec]
  simp [wave, K.cos_add, K.sin_add]
  ring

variable [HullLaw] (coast : Sh.Coast floorTier Lit.x)
include coast

private theorem axial {i : Site} (hi : Loft.tilt i = 0) (j) (hj : j ≠ 2) :
    spinSite Lit.x.boat i j = 0 := by
  obtain ⟨_, h⟩ := core i
  rw [weight]
  exact h.axial (fun θ => by
    have t := coast.self_regular.tip i θ
    rwa [hi, priceTilt_zero_iff, sub_eq_zero] at t) _ _ hj

variable [IntegrationTheory] [Through] [Wave.Script] [PlayedAD] [ArcTheory]

/-- Analyticity on slow windows after unturning, via
the relative-time-scale analytic estimate of `Haze.arc`. -/
private theorem play {i : Site} (hi : Loft.tilt i ≠ 0) (θ) :
    Plays (0.01 * Jj) (fun n =>
      wave (θ - turnStep * n) (spinSite Lit.x.boat (i.offset n))) := by
  have reg := coast.self_regular
  have slow : Slow (fun j => j.unturn (Lit.x.X j)) := reg.spin
  let X := i.clock (fun j => j.unturn (Lit.x.X j))
  let l := i.clock Lit.x.lam
  let s := i.clock Lit.x.u
  have s0 : s 0 = Lit.x.u i := coast.waft.u.read_zero hi
  have delta' (t) (ht : t ∈ delta) : Price (0.05 * Jj) (s t / Lit.x.u i - 1) :=
    coast.waft.u_clock hi t ht
  obtain ⟨U, hz⟩ := core i
  have pane := PlayedAD.pane hi
  have buf : i.hood.Buffered false floorTier :=
    (buffer Room.second.hi_mem false i).rotate (KS3.az (-i.spin))
  have haze (t) (ht : t ∈ delta) : Haze U (c 41) (s t) (X t) :=
    let ⟨hx, hp⟩ := pane.bank_clock coast.tier lit_price reg.fits.X slow t ht
    ⟨hz.lo, hz.hi, by zprice [], by zprice [], by zprice +sign [hz.pos, delta' t ht],
      by zprice [hz.scale, delta' t ht], hx.plain buf, hx.flip, hp.mono (by zprice [])⟩
  have arc : Arc (fun t => cloud (s t) (X t) (l t)) :=
    Haze.arc haze (fun t ht => by rw [s0]; exact (delta' t ht).high (by zprice []))
      (coast.waft.u.arc hi) (slow.arc hi) (reg.lam.arc hi)
  refine Plays.weaken (p := slowRate)
    ⟨fun t => wave (θ + i.spin) (cloud (s t) (X t) (l t)),
      ((Arc.const _).mul (arc 0)).sub ((Arc.const _).mul (arc 1)), ?_⟩ (by zprice [])
  intro n hn hn'
  dsimp only [X, l, s]
  rw [coast.waft.u.read hi hn hn', slow.read hi hn hn', reg.lam.read hi hn hn', ← unroll]
  rw [Site.spin, Site.spin, (pane.offset hn hn').1]
  congr 1
  ring

variable [ElemTheory] [GenericTheory] [SpinFar]

private theorem vertical :
    ∀ j, j ≠ 2 → integralZ siteZ (spinSite Lit.x.boat) j = 0 := by
  have hv : Lit.x.boat.Port Loft.tray false 1.1 := Quay.deck.port_full Quay.amp
  let V := spinSite Lit.x.boat
  have hl : Lifts V := lifts_site hv Quay.ridge
  let B (i : Site) (θ : K) := wave θ (V i)
  have hlb : Lifts (Function.uncurry B) :=
    let l := hl.comp (LiftsOn.id (U := Set.univ (α := Site × K))).fst
      (fun _ _ => Set.mem_univ _)
    (LiftsOn.id.snd.cos.mul (l.apply 0)).sub (LiftsOn.id.snd.sin.mul (l.apply 1))
  have hp : Price (-c 114 : ℝ) B := by
    intro i θ
    obtain ⟨U, hz⟩ := haze hv Quay.ridge (Quay.full.ne i)
    have h : Price _ (V i) := hz.cloud_price
    unfold B wave
    zprice [h, hz.hi]
  have inv (a : K) : integralZ siteZ (fun i => B i a) = integralZ siteZ (fun i => B i 0) := by
    refine SpinFar.sum (fun i => Loft.tilt i ≠ 0) hlb hp ?_ ?_ ?_ ?_
      (fun _ hi θ => play coast hi θ) a
    · intro i θ n hn
      unfold B wave
      rw [show 4 * K.pi * n = (n+n) * (2*K.pi) by ring,
        K.cos_add_int_mul_two_pi _ (hn.add hn), K.sin_add_int_mul_two_pi _ (hn.add hn)]
    · intro i θ
      let f (t : K) := θ + mon (0.004 * Jj) * t
      have af : Arc f := (Arc.const _).add ((Arc.const _).mul .id)
      have df (t) (ht : t ∈ delta) : Price 0 (f t - f 0) := by
        unfold f
        rw [mul_zero, add_zero, add_sub_cancel_left]
        zprice [ht]
      exact ((af.cos df).mul (.const _)).sub ((af.sin df).mul (.const _))
    · intro i hi θ
      unfold B wave V
      rw [axial coast (not_not.mp hi) 0 (by decide), axial coast (not_not.mp hi) 1 (by decide)]
      simp
    · intro i hi
      have pane := PlayedAD.pane hi
      have : mon (-(0.01 * Jj)) ≤ mon (-Jj + c 69) := mon_strictAnti.antitone (by zprice [])
      exact ⟨this.trans pane.far₁, (add_le_add le_rfl this).trans pane.far₂⟩
  have w (a : K) : wave a (integralZ siteZ V) = integralZ siteZ V 0 := by
    simpa [B, wave, integralZ_apply, integralZ_sub, integralZ_const_mul] using inv a
  have r : integralZ siteZ V 0 = 0 := by
    have := w K.pi
    simp [wave] at this
    linarith only [this]
  intro j hj
  fin_cases j
  · exact r
  · simpa [wave, r] using w (K.pi / 2)
  · exact (hj rfl).elim

end Cycle

/-! ## Alignment estimates -/

variable [IntegrationTheory] [ArcTheory] [GenericTheory] [SiteTheory] [FitTheory]
  [LoftLaws] [PulseLaw] [PlumeTheory]

private theorem spin_change {v : Boat} {C e p} (hv : v.Port C e p)
    (hn : v.Near Lit.x.boat (2 * life)) :
    Price (0.99 * life)
      (integralZ siteZ (spinSite v) - integralZ siteZ (spinSite Lit.x.boat)) := by
  have f := (camp_near hn).full hv
  have r := (camp_near hn).ridge hv
  have hk : Lit.x.boat.Port Loft.tray false 1.1 := Quay.deck.port_full Quay.amp
  rw [← integralZ_sub]
  refine (price_siteZ (p := life)
    ((lifts_site hv r).sub (lifts_site hk Quay.ridge)) ?_).mono (by zprice [])
  intro i
  obtain ⟨U, h⟩ := haze hv r (f.ne i)
  obtain ⟨T, g⟩ := haze hk Quay.ridge (Quay.full.ne i)
  have d : Price (2 * life) (v.grid.u i - Lit.x.boat.grid.u i) := hn.u i
  obtain rfl : U = T := by zprice [d, h.scale, h.hi, g.scale]
  exact (h.lip g (r := 1.5 * life) (by zprice [])
    (d.mono (by zprice [h.hi])) ((hn.x i).mono (by zprice []))).mono (by zprice [h.hi])

variable [OptNorm] [Tidy] [Connector] [Tide] [TideDetail] [Damping] [Phosphor] [Degree.PairTheory]

theorem makeBearing [Echo.Box.MotionTheory] [HullLaw]
    [SecNorm] [Portal] [Through] [Turn] [Wish] [Cleared] [LitSuccess]
    [ElemTheory] [Wave.Script] [PlayedAD] [SpinFar] : Bearing := by
  constructor
  · intro v C e p k m l z hv hb hc
    obtain ⟨a,b⟩ := aligned hv (hc.ridge hv) hb lit_zenith (r := stepSize)
      (by zprice []) (by zprice []) (φ := 0) (by rw [Sheaf.act_id]; exact hc.first)
    exact ⟨a, (price_getQ (by zprice []) a.axial_ne
      (b 0 (by decide)) (b 1 (by decide))).mono (by zprice [])⟩
  · intro v C p hv hn
    have r := (camp_near hn).ridge hv
    let A := centerConn v.reg
    have scale : ExactPrice (lumen - topScale) (A 2) := (axled hv r hv.base).scale
    have b (j) (hj : j ≠ 2) : Price (0.45 * lumen) (A j / A 2) := by
      have axial : Lit.x.boat.speed.Ω j = 0 := by
        change (Lit.x.rate • axisZ) j = _
        simp [axisZ, hj]
      have w : Price (2 * life) (v.speed.Ω j) := by
        rw [← sub_zero (v.speed.Ω j), ← axial]
        exact (Speed.price_iff.mp hn.speed).2.1 j
      have spin := spin_change hv hn j
      rw [Pi.sub_apply, Cycle.vertical LitSuccess.profile.success.coast j hj, sub_zero] at spin
      have t := Connector.pole hv hv.base
      rw [ppBank_eq hv r] at t
      have t : Price _ (mon (-lumen) * A j -
          ((2*K.real qOpt)⁻¹ * integralZ siteZ (spinSite v) j - K.pi⁻¹ * v.speed.Ω j)) :=
        t j
      zprice [w, spin, t, scale, OptNorm.pos]
    exact price_getQ (by zprice []) scale.ne_zero (b 0 (by decide)) (b 1 (by decide))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Chimes.makeBearing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes
