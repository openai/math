module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Entry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Toll
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Purpose
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Site
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProofsFilm

/-!
# Payout and postlude in P

Paper III §RP. The full payout, through both clearances.
Also, detailed node and edge quotes: exporting the leader prices
and the mechanisms to continue vertical control.

## Clearance comparison

In the ordinary P island, pass the payout back not only through the
clock but also the two clearance slots, now with the general `via`
stress transmission. We want the program using the *reference* clearance
setting (θ = 0). Indeed, comparing these two clearance settings at that
label: they agree in clearance inputs and they're both on the plateaus.
Thus everything we need matches: forward deformation, backward
transmission, clock's starting flag path (`Clean.pair`). This is exact
by tangent uniqueness; no estimates needed here (not even for the
slight coupling in the first clearance).
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback

open Analysis.AsymptoticField NonlinearStack Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ### Angle independence through clearance -/

namespace Stroke

variable [Scale]

/-- Equal conditions at two plateaus force identical new conditions
and identical transmission, regardless of solver. -/
lemma Solver.plateau {D a ν ν' T T' r} {s s' : Stroke}
    (p : s.Solver D a ν T) (p' : s'.Solver D a ν' T') (ha : a ∈ D)
    (g : s.Good D) (g' : s'.Good D)
    (h : s.Tangent D a ν r s.n) (h' : s'.Tangent D a ν' r s'.n)
    (k : s.k = s'.k) (f : EqOn s.F s'.F D) (v : EqOn ν ν' D) :
    EqOn (fun t => (s.child a t, s.rate a ν t))
      (fun t => (s'.child a t, s'.rate a ν' t)) D ∧
    ∀ {S}, RegularOn S D → EqOn (s.via T a S) (s'.via T' a S) D := by
  have n := p.uniq h (transport_test h' k f v (eqOn_refl ..))
  have m : Match D s s' := ⟨f, k, n⟩
  constructor
  · exact fun _ ht => m.pose g.ord ha v ht
  · intro S hS
    have eq := p.uniq (p.force g ha hS)
      (transport_test (p'.force g' ha hS) k f v (m.feed g.ord ha S))
    intro t ht
    simp only [via, N, f ht, n ht, eq ht]

end Stroke

namespace LeadingFrame
namespace Tickets

open RP (halo world)

wvariable RP.Harp RP.BannerID BufferedCylinder.Day BufferedCylinder.Hall

variable {x θ i q s b}

lemma Clean.step (h : Clean x θ i q s b) (t) (ht : t ∈ world.U) :
    row x θ i.succ t = ((stroke x θ i).child world.start t,
      (stroke x θ i).rate world.start (speed x θ i.castSucc) t) := by
  rw [h.self]
  exact h.pass.cast.step t ht

/-- One clearance at a plateau setting θ, alongside the reference setting 0.
Forward: agreeing poses yield agreeing poses. Backward: transmit any scaled
payout using the *reference* stroke, keeping its scale outside. -/
lemma Clean.pair (h : Clean x θ i q s b) (g : Clean x 0 i q s b)
    (pre : EqOn (row x θ i.castSucc) (row x 0 i.castSucc) world.U)
    (ha : world.start ∈ world.U) (chain : halo.isle.Chain 5 RP.banner (x, θ))
    (lo : halo.isle.start ≤ i.castSucc) (lt : i < 5) :
    EqOn (row x θ i.succ) (row x 0 i.succ) world.U ∧
    ∀ {c : 𝓡} {S}, RegularOn S world.U →
      halo.isle.Pays 5 (x, θ) i.succ (c • S) →
      RegularOn ((passO i).send x S) world.U ∧
      halo.isle.Pays 5 (x, θ) i.castSucc (c • (passO i).send x S) := by
  have f : EqOn (stroke x θ i).F (stroke x 0 i).F world.U := by
    rw [h.F, g.F]
    exact fun t ht => congrArg Prod.fst (pre ht)
  obtain ⟨after, send⟩ := h.solver.plateau g.solver ha h.good g.good h.tangent g.tangent
    (h.k.trans g.k.symm) f (fun t ht => congrArg Prod.snd (pre ht))
  refine ⟨fun t ht => (h.step t ht).trans ((after ht).trans (g.step t ht).symm), ?_⟩
  intro c S hS pay
  refine ⟨g.solver.via_reg g.good ha hS, ?_⟩
  have via := chain.via lo lt h.active (h.rate.symm ▸ h.solver) pay
  exact chain.congr via fun t ht =>
    (h.solver.via_smul h.good ha hS ht (c := c) (fun _ _ => rfl)).trans
      (congrArg (c • ·) (send hS ht))

end Tickets

/-!
## P Tickets

For payout formulas and clearance readings in P.
-/

section

open ApertureScript Playbill Geo.Ghost

variable [Scale]

namespace Session

open Tickets

variable {I : Type} [Fintype I] [DecidableEq I]
variable {J n : ℕ} {w : World I}
variable [Params] {s : Session w J n} {z : Venue I}

/-! ### Reading also the clearance shot -/

lemma OK.ticketed (h : s.OK)
    (hz : z ∈ s.b.S)
    {t : Tag n} (ear : s.ear z t) (ne : t.cue ≠ .probe)
    {σ} (e : s.signal t.cue z = σ)
    (factor : s.rig.factor = 1) (gain : s.rig.gain = PolarPhase.P.α) :
    s.shot 0 t.cue z = Tickets.shot (s.rig.chart t z.1) σ := by
  have k : (s.shot 0 t.cue z).k = _ := h.k_strong hz ear ne
  rw [factor, one_smul] at k
  have v : (s.shot 0 t.cue z).v = σ / PolarPhase.P.α := by
    rw [h.loud 0 (h.use hz ear) ne, ← e, signal, RegistrationParameters.signal, gain,
      mul_div_cancel_left₀ _ alpha_ne]
  rw [Tickets.shot, ← v, ← k, ← h.beam 0 hz ear ne]

end Session

namespace Tickets

open RP Strip

wvariable GhostID BannerID CoupledStages.StageGeometry
  BufferedCylinder.Day BufferedCylinder.Hall Material.Farm
wvariable Harp

variable [FarApart] [StepAPI]

/-! ### Clearance tickets -/

section

variable {x : AsymptoticVector3} {θ : PolarPhase.KP → 𝓡} (m : (x, θ) ∈ banner.S)
include m

lemma clean {q} (a : ordinary.session.Action 0 q) (on : ordinary.session.Active q (x, θ))
    {shot v} (eq : ordinary.session.shot 0 q (x, θ) = shot)
    (spin : Static world.U (ordinary.session.entry 0 q (x, θ)) v) :
    Clean x θ (pitchO q) q shot v := by
  subst shot
  exact
    { active := on
      rate := a.rate _
      F := a.F m
      k := a.k_eq m
      spin := fun _ ht => spin.beta ht
      tangent := a.tested m
      solver := (a.record m).solver on
      pass := a.paid m }

lemma through (album : ordinary.session.Album 0)
    (both : ordinary.session.Both (x, θ))
    (spin_eq : ordinary.session.spin (x, θ) = spin x) :
    Clears x θ := by
  have a := album.first rfl
  have b := album.second rfl
  have start : ordinary.session.ch.start = 2 := a.order.open_eq
  have ineq := a.initial 0 m
  rw [start] at ineq
  refine ⟨ineq, ?_, ?_⟩
  · obtain ⟨on, ear⟩ := a.hammer m rfl both.first
    have shot := a.ticketed m ear (by simp) both.first.plateau rfl rfl
    rw [hammerShot, ← spin_eq]
    exact clean m a on shot (a.alignment m).setting
  · obtain ⟨on, ear⟩ := b.chisel m rfl both
    have shot := b.ticketed m ear (by simp) both.plateau rfl rfl
    rw [chiselShot, tailSpin, ← spin_eq]
    exact clean m b on shot ((b.alignment m).setting both.first)

end

wvariable CoupledStages.Harp CoupledStages.HasStageBounds
  CoupledStages.Anchored RP.Ink RP.Anchored Lamp Opened Playback RungP

lemma ticket
    (r : ordinary.session.Recording) (e : (Entry.solo .duo).Recording) (f : solo.session.Recording) :
    Rinsed ∧ ReturnsP := by
  have inside : landI ⊆ yard 8 := fun _ h => yard_mono (by norm_num) (Lamp.landI h).1
  have land : landO ⊆ banner.W := (yard_mono (by norm_num)).trans Ink.W.symm.subset
  have mem : ∀ {x}, x ∈ landO → ∀ θ, (x, θ) ∈ banner.S := fun h _ => ⟨land h, trivial⟩
  have c := r.album.clock
  have rinsed : Rinsed := {
    ok := c.route
    clean := fun _ hx =>
      through (mem hx 0) r.album (RungP.accessible _ hx (land hx)) (spin_eq (mem hx 0)) }
  refine ⟨rinsed, ?_⟩
  constructor
  · exact e.returns rfl (CoupledStages.Anchored.start .duo)
      (fun _ => inside.trans CoupledStages.HasStageBounds.W.symm.subset)
        (line (CoupledStages.desk .duo).Y) (fun _ => rfl)
  · exact f.returns rfl Anchored.start (fun _ => inside.trans Ink.W.symm.subset)
      (line desk.Y) (fun _ => rfl)
  intro i a j x hx θ ear amp
  have d := r.album.probe
  have m := mem hx θ
  have ha := c.route.start
  have start : halo.isle.start = 2 := c.order.open_eq
  have chain := r.chain m d.used amp

  -- Both clearances on plateaus. Match forward, with backward transmission pending.
  have both := ((c.here m).clock (c.calls m ear).2).2.1 rfl
  have h := through m r.album both (spin_eq m)
  have g := Rinsed.clean x hx
  obtain ⟨next, transmit⟩ :=
    h.first.pair g.first (h.root.trans g.root.symm) ha chain start.le (by decide)
  obtain ⟨after, transmit'⟩ :=
    h.next.pair g.next next ha chain (by rw [start]; decide) (by decide)

  -- Probe payout read in the agreeing reference pose.
  obtain ⟨reg, pay⟩ := c.probe_pay m d ear chain Anchored.start after

  -- Transmit twice; the composite is sendO.
  obtain ⟨reg', pay'⟩ := transmit' reg pay
  rw [start]
  exact (transmit reg' pay').2

end Tickets

end

/-!
## Depth normalization through P

From wear prices after the last stroke in an island,
normalize columns for Geo. Horizontal-column rates:
we use the cheap fee from wear, not a strain bound
times a frame bound.
-/

section

open MovingDomain Geo

variable [Scale] {h c d Y η : ℝ}

lemma Film.sector {p w flex} (film : Film p w d Y h c η flex) :
    Sector (fun z => (p z).1) η := by
  obtain ⟨J, j, _, fare, _⟩ := film.ratio
  exact ⟨J, j.mild, fare⟩

namespace Bands

/-- Normalize a horizontal column. -/
private lemma thin {F : 𝓡 → AsymptoticMatrix3} {i} (hi : i ≠ 2) (hd : 0 < d)
    (u : Fare (fun z => F z *ᵥ asymptoticUnitVec i) (h / d)) :
    Fare (fun z => bar d (F z) *ᵥ asymptoticUnitVec i) h := by
  simpa only [Fees.plane_col d _ hi, norm_rod hd, mul_div_cancel₀ _ hd.ne'] using
    (LineExtensionBound.const _ (rod d)).smul u

private lemma tall (F : AsymptoticMatrix3) :
    bar d F *ᵥ asymptoticUnitVec 2 = ((rod d)^2)⁻¹ • (F *ᵥ asymptoticUnitVec 2) := by
  rw [bar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  simp [Geo.scale, asymptoticUnitVec, ← Pi.single_smul]

private lemma wide {F : 𝓡 → AsymptoticMatrix3} (dd : 1 ≤ d)
    (hy : 1 ≤ Y) (hc : 0 ≤ c) (hh : h ≤ c)
    (u : ∀ i, i ≠ 2 → Fare (fun z => F z *ᵥ asymptoticUnitVec i) (h / d))
    (v : Fare (fun z => F z *ᵥ asymptoticUnitVec 2) (c * rise Y d / d)) :
    Fare (fun z => bar d (F z)) (c * Y) := by
  have hd := zero_lt_one.trans_le dd
  refine LineExtensionBound.of_entry (mul_nonneg hc (zero_le_one.trans hy)) fun k i => ?_
  suffices Fare (fun z => bar d (F z) *ᵥ asymptoticUnitVec i) (c * Y) from by
    simpa [asymptoticUnitVec] using this.apply k
  by_cases hi : i ≠ 2
  · exact (thin hi hd (u i hi)).mono (hh.trans (le_mul_of_one_le_right hc hy))
  rw [not_not] at hi
  subst i
  simp only [tall]
  refine ((LineExtensionBound.const _ _).smul v).mono ?_
  rw [norm_inv, norm_pow, norm_rod hd]
  unfold rise
  trop [dd, hy, hc]

private lemma still {F} (dd : 1 ≤ d)
    (hy : 1 ≤ Y) (hc : 0 ≤ c)
    (b : Bill d (rise Y d) c c F) :
    ‖bar d F‖ ≤ c * Y ∧ ∀ i, i ≠ 2 → ‖bar d F *ᵥ asymptoticUnitVec i‖ ≤ c := by
  have u i hi : Fare (fun _ => F *ᵥ asymptoticUnitVec i)
    (c/d) := (LineExtensionBound.const _ _).mono (b.hor i hi)
  exact ⟨(wide dd hy hc le_rfl u
    ((LineExtensionBound.const _ _).mono b.ver)).bound MovingDomain.zero_mem_slit,
    fun i hi => (thin hi (zero_lt_one.trans_le dd) (u i hi)).bound MovingDomain.zero_mem_slit⟩

open Final

variable [Params] [FarApart]
open Budget (P)

/-- Rough in normalized columns on a temporal ray. -/
theorem through {p : Path} {w}
    (dd : 1 ≤ d)
    (det : ∀ z ∈ MovingDomain.slit, (p z).1.det = 1)
    (s : Shape d (rise (P.b^2) d) P.h (P.c .done) (p 0).1)
    (a : DayWear p w d P.h (P.c .done) η (Age.done.flex))
    (f : Film p w d (rise (P.b^2) d) P.h (P.c .done) η (Age.done.flex)) :
    Arcs (fun z => bar₂ d (p z)) (price 349.9) (bp 2.02) (price 354) η := by
  have hd := zero_lt_one.trans_le dd
  constructor
  · have F := wide dd (one_le_pow₀ P.tilt.le) (P.nonneg _) (P.cap _).1 f.hor f.ver
    have G : Fare (fun z => bar d (p z).2) _ := (a.strain.matMul F).congr (by
      intro z hz
      simp only [bar, ← Matrix.mul_assoc, A_frame (det z hz)])
    exact (F.prod G).mono (by tfast)
  · intro i hi
    exact ((thin hi hd (f.hor i hi)).prod (thin hi hd (a.horizontal i hi))).mono (by tfast)
  · change _ ≤ ‖wedge (bar d _)‖
    rw [Fees.wedge_bar hd]
    refine le_trans (show _ ≤ P.h⁻¹ by tfast) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s.wedge (sq_nonneg _))
    rw [mul_comm P.h, one_div, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]
  · simpa only [bar₂, bar_ratio, A] using a.strain.mono (show _ ≤ price 354 by tfast)
  · obtain ⟨M, hM, T⟩ := f.sector
    exact ⟨M, hM, by simpa only [bar₂, bar_ratio] using T⟩

theorem variation {p q}
    (dd : 1 ≤ d)
    (h : Close d (rise (P.b^2) d) (P.δ .done) p q) :
    ‖bar₂ d (q-p)‖ ≤ bp (-0.05) ∧
    ∀ i, i ≠ 2 → ‖col₂ i (bar₂ d (q-p))‖ ≤ bp (-2.07) := by
  have y := one_le_pow₀ (n := 2) P.tilt.le
  obtain ⟨a, b⟩ := still dd y (P.precision _) h.frame
  obtain ⟨c, e⟩ := still dd y (P.precision _) h.rate
  exact ⟨(max_le a c).trans (by tfast),
    fun i hi => (max_le (b i hi) (e i hi)).trans (by tfast)⟩

end Bands

end

/-!
## Node quotes through P

For the crest postlude: a ladder test at each node on the late screen;
final quote on the full screen at this station.
-/

open Cadence Stamp

variable [Scale] [p : Params]
open Budget (P)

namespace Strip

open RP
open Tickets (river)
open Vertical Vertical.Ladder
open Geo.Final (bp)

section
wvariable GridOK Routes Datebook

lemma late : VorticityClearance.air.dom ⊆ world.U := Datebook.U.symm ▸ air_screen

end

section
wvariable FarApart GridOK Depth₁

lemma shallow {t} (ht : t ∈ VorticityClearance.air.dom) : dStar t ≤ price 357.1 :=
  (Depth₁.line.suffixBand star_le GridOK.j.lt.le ht.2).trans
    (GridOK.j.hi.trans (by tfast))

end

section
wvariable Assigned

lemma ray_width {t w} (hw : w ∈ VorticityClearance.air.width t) : w ∈ width t :=
  widths_eq.symm ▸ hw

wvariable Anchored Datebook

lemma angle (t) {a : Geo.Final.yaw} (ha : ‖a‖ < bp (-2.55)) :
    (0, a) ∈ (MovingDomain.Ledger.pet basement.ledger) t := by
  change ‖_‖ < 1
  rw [speeds]
  refine max_lt ?_ ?_
  · rw [show (rates (0, a)).1 = 0 from by ext; simp [StressInverse.cap]]
    simp
  · change ‖PolarPhase.P.rate • a‖ < 1
    rw [norm_smul, PolarPhase.P.rate, norm_cpowN, ← lt_div_iff₀'
      (by positivity), one_div, ← Real.exp_neg]
    simpa only [bp, neg_mul] using ha

wvariable BannerID

lemma petite {t v} (hv : ‖(sheet banner VorticityClearance.air).cap t v‖ < 1) :
    v ∈ (MovingDomain.Ledger.pet basement.ledger) t := by
  change ‖_‖ < 1
  have e : rates v = (sheet banner VorticityClearance.air).cap t v := by
    refine Prod.ext ?_ rfl
    ext i
    simp only [StressInverse.cap, price, Geo.rod, sheet, Real.log_exp]
    split <;> rfl
  rwa [speeds, e]

end

section

wvariable Assigned Anchored Datebook RP.Ink RP.Shape GridOK TimeStamps Geo.Ghost.Invoices
wvariable FarApart

variable [StepAPI]
variable {n} {r : Program n} {x : Dial} {j : Age} {i : NonlinearStack.Node 5}

theorem quote (h : r.session.State x .done i) : Geo.Final.Quote (ladder (r.ch.frame x) i) where
  arcs := by
    refine ⟨_, h.route.error_lt, ?_⟩
    intro t ht w hw y hy θ
    have g := h.garb (show (y, θ) ∈ banner.S from ⟨Ink.W.symm.subset hy, trivial⟩)
    have t₀ := Datebook.U.symm.subset ht
    have w₀ := widths_eq.symm ▸ hw
    refine Bands.through (h.route.one_le t t₀) ?_ ?_ (g.arcs t t₀ w w₀)
      (StepAPI.film h.route g t t₀ w w₀)
    · exact fun z hz => g.det _ ((h.route.day t t₀ w w₀).2 z hz).1
    · simp only [zero_mul, add_zero]
      exact g.size t t₀
  variation t ht y hy θ θ' a := by
    have t₀ := Datebook.U.symm.subset ht
    have m := pair r
      (show (y, θ') ∈ banner.S from ⟨Ink.W.symm.subset hy, trivial⟩)
      t₀ _ (angle (a := θ-θ') t (by rwa [norm_sub_rev]))
    have test := h.fine m.1 t₀ m.2
    rw [Prod.mk_add_mk, add_zero, add_sub_cancel] at test
    exact Bands.variation (h.route.one_le t t₀) test

wvariable Depth₁ Routes

theorem node (h : r.session.State x j i) :
    NodeGrade banner VorticityClearance.air (ladder (r.ch.frame x) i) where
  columns _ hq := (h.garb hq.2).columns h.route (late hq.1) (shallow hq.1)
    (show P.c .done * _ ≤ _ by tfast)
    (show (P.c .done)^2 * LeadingFrame.rise (P.b^2) _ ≤ _ by tfast)
  sector q hq w hw :=
    ⟨_, h.route.error_lt,
      (StepAPI.film h.route (h.garb hq.2) q.1 (late hq.1) w (ray_width hw)).sector⟩
  strain q hq w hw :=
    ((h.garb hq.2).arcs q.1 (late hq.1) w (ray_width hw)).strain.mono
      ((P.cap j).2.trans (by tfast))
  static z hz t ht u hu := by
    obtain ⟨v, st, _⟩ := (h.alignment hz).horizontal
    change DifferentialLayer.beta (r.session.path x i z t) =
      DifferentialLayer.beta (r.session.path x i z u)
    rw [st.beta (late ht), st.beta (late hu)]
  horizontal q hq := by
    obtain ⟨v, st, v₂⟩ := (h.alignment hq.2).horizontal
    change DifferentialLayer.beta (r.session.path x i q.2 q.1) 0 1 = 0
    rw [st.beta (late hq.1)]
    exact crossHat_block v₂ (by decide) (by decide)
  relative := by
    rintro ⟨t, z⟩ hq v hv
    rw [Prod.mk_add_mk, add_zero]
    have ht := late hq.1
    have m := pair r hq.2 ht v (petite hv)
    exact (um_eq_one (h.tracks m.1 ht (.inl m.2))).le

end

/-!
## Edge quotes through P

This completes the postlude.
Use active-aperture readings and the drift through a cast;
the slot indices distinguish strong and weak cues.
-/

section

variable [FarApart]

private lemma vertical {α f k}
    (h : Guise P.b P.h α f)
    (j : Pitch f k 0 1) :
    k 2 = 1 ∧ ‖k - asymptoticUnitVec 2‖ ≤ bp (-2.99) := by
  refine ⟨by simpa [h.y, asymptoticUnitVec] using j.y,
    (h.pay (s := (P.b^3)⁻¹) ?_ ?_ ?_).trans (by tfast)⟩
  · simpa [sub_dotProduct, j.x, asymptoticUnitVec_dotProduct] using h.x.le
  · rw [sub_dotProduct, j.y, h.y, asymptoticUnitVec_dotProduct]
    simp only [asymptoticUnitVec, Pi.single_eq_same, sub_self, norm_zero]
    tfast
  · rw [sub_dotProduct, j.d, asymptoticUnitVec_dotProduct, h.d, sub_self, norm_zero]
    tfast

private lemma probe_cost : P.e ≤ Real.exp (-p.B 360.9) := by tfast

private lemma axial {k v a : AsymptoticVector3}
    (up : v 2 = 0) (block : crossHat a 1 0 = 0) (e : k ⬝ᵥ a = k ⬝ᵥ v)
    (fee : ‖crossHat a‖ ≤ P.e) : aligned k (crossHat v) := by
  have a₂ := (crossHat_cycle a 2).symm.trans block
  refine ⟨v - a, by simp [up, a₂], by rw [dotProduct_comm, dotProduct_sub, e, sub_self], fun i => ?_⟩
  rw [← crossHat_mulVec, ← Matrix.sub_mulVec, ← crossHat_sub, sub_sub_cancel]
  refine (norm_mulVec_le ..).trans ?_
  rw [norm_asymptoticUnitVec, mul_one]
  exact fee.trans probe_cost

end

section

wvariable BannerID

omit p in
private lemma masked {i : PolarPhase.PS} {a} (ha : banner.Here i a) (z) :
    wave banner i z a =
      banner.ell i.castSucc • ∑ j, a j • banner.grad j z := by
  rw [Ladder.wave, Finset.smul_sum, Finset.sum_subset (Finset.subset_univ _)]
  · exact Finset.sum_congr rfl (fun _ _ => smul_comm ..)
  · intro j _ hj
    rw [ha j (by simpa [Banner.angles] using hj), zero_smul]

end

section
wvariable RP.Calendar

structure Scorecard {n} (r : Program n) : Prop where
  unit : r.rig.factor = 1
  tick (q) : (r.ch.booth (r.slot q)).tick = .main (r.slot q)
  grade (q) : Strong (r.slot q) ↔ q ≠ .probe

end

wvariable Assigned Anchored Datebook RP.Ink RP.Shape GridOK TimeStamps Geo.Ghost.Invoices
wvariable FarApart

variable [StepAPI]
variable {n} {r : Program n} {x : Dial}
wvariable Routes

private lemma step {q} (a : r.session.Action x q) (sc : Scorecard r) :
    EdgeGrade banner VorticityClearance.air (r.session.slot q)
      (ladder (r.ch.frame x) (r.session.src q))
      (ladder (r.ch.frame x) (r.session.dst q)) where
  plane z hz on := by
    obtain ⟨l, here, tick, gate, freq⟩ := (a.valid a.used).mode hz on
    have e := (masked here _).trans freq
    refine ⟨l, ⟨(sc.tick q) ▸ tick, gate, ?_⟩, ?_⟩
    · -- Vertical through strong slots
      rw [e]
      obtain ⟨tag, rfl, ear⟩ := a.tag a.used hz on
      exact fun u => vertical (a.guise hz ear)
        (sc.unit ▸ (a.pitch hz ear ((sc.grade _).mp u)))
    · -- Alignment to high precision in all slots
      intro t ht
      rw [e]
      change aligned _ (DifferentialLayer.beta (r.session.entry x q z t))
      obtain ⟨v, st, up⟩ := (a.alignment hz).horizontal
      have h := a.price a.used
      rw [hat_beta]
      refine axial (by rwa [st _ (late ht)]) ?_
        (a.normal_spin hz a.used on (a.alignment hz) (late ht)) ?_ <;>
        rw [← a.proxy_matrix hz a.used]
      · exact h.block hz (by decide) (by decide)
      · exact (h.small hz).trans a.small
  weak no := by
    have : q = .probe := not_not.mp ((sc.grade q).not.mp no)
    subst q
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have pass := a.paid hz
    refine ⟨?_, (a.faint hz (late ht)).trans probe_cost⟩
    intro w hw
    have fw := ray_width hw
    refine ((pass.kick.day t (late ht) w fw).2.2.1.mono ?_).congr fun u hu =>
      pass.cast.increment ((a.route.day _ (late ht) w fw).2 u hu).1
    rw [splash, Session.probe_beam]
    change P.e * P.b ^ 5000 ≤ _
    tfast
  drift := by
    rintro _ ⟨t, z⟩ h v hv
    have ht := late h.1
    obtain ⟨m, near⟩ := pair r h.2 ht v (petite hv)
    rw [Prod.mk_add_mk, add_zero, norm_sub_rev]
    exact le_trans (a.pair m ht near).2 (show P.δ .done / P.b ≤ _ by tfast)

wvariable Depth₁

theorem crown (sc : Scorecard r) {lo}
    (e : r.session.ch.start = lo)
    (h : r.session.Playing) (walk : r.session.Walk x r.session.last) :
    Crest r.ch lo r.session.last x := by
  subst lo
  have a := h.replay walk
  refine ⟨?_, ?_, quote a.finish⟩
  · intro i left right
    obtain ⟨j, v⟩ := a.visit left right
    exact node v
  · intro i left right
    obtain ⟨q, u, rfl⟩ := h.order.covers left right
    exact step (a q u) sc

wvariable CastTicket RungP

theorem postlude (i : solo.session.Playing) (o : ordinary.session.Playing) :
    Postlude where
  focus := crown (r := solo) ⟨rfl, RungP.tickI, by
    change ∀ q, Strong (pitchI q) ↔ _
    intro q; cases q <;> unfold Strong <;> decide⟩ CastTicket.f_start i
  halo := crown (r := ordinary) ⟨rfl, RungP.tickO, by
    change ∀ q, Strong (pitchO q) ↔ _
    intro q; cases q <;> unfold Strong <;> decide⟩ CastTicket.h_start o

end Strip

end LeadingFrame
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
