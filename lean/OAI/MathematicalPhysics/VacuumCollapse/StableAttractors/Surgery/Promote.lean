module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Restore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Contrast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Atlas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawFollow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Companion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.RestoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.E5Persistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

/-!
# From quilt to full station

`Quilt.restore`: given one of the Stock Hessian conditions, restore a
good background. `Restored.result`: upgrade regularity (including
a removable-singularity argument after cusp subtraction, `Sheet.boot`)
and transfer stability by restriction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Price Source.Config

open Set _root_.Filter
open scoped Topology

open Cyl ER Focus Aug

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {a p : ℋ (Play c)} {x : ℋ (X 4)}
variable {η : ℝ} {r : Rim} {f e : ℋ TenF}
local notation "allg" => (r.glue f e)
local notation "gi" => (allg Side.inner)
local notation "go" => (allg Side.outer)
local notation "gi0" => (j.root.g Side.inner)

/-! ## Regularity upgrade once the geometry is restored -/

namespace Quilt

variable (h : Quilt j v K a p η r f e)
include h

lemma radial : Ev (∀ x ∈ r.skirt, IsTime (tensor e x) dtCov (-grad4 rad x)) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x hx
  exact (Rim.ann_periodCompact _ _ h.atlas.pos).prevails (rad_echo .inner _) h.atlas.g_per
    (fun _ hy => rad_cAt (lt_of_lt_of_le (by norm_num) hy.1))
    (fun _ hy => (h.atlas.g_reg _ (h.good.skirt_back hy).1).continuousAt)
    (fun _ hy => h.atlas.g_radial (h.good.skirt_back hy)) hx
    (h.add_small (hx.mono fun m => m.2)).val (by norm_num)

lemma cycle :
    Ev (E5.Cycle 300 .supp r.R 0 j.root.L (r.par j.root.toBackground) e) := by
  have old := h.atlas.cycle (le_trans (by norm_num) h.good.one.le) h.good.buffer.le
    (show (300:ℕ∞) ≤ mid c by budget c [])
  evt [h.annex, h.radial, h.add_temporal] with he hr ht
  refine {old with rim := ?_
                   periodic_g := he.periodic
                   field := he.reg.lower (by budget c [])
                   temporal := ht
                   solves := he.wave}
  intro x hx
  have hm : 1 < rad x := hx.symm ▸ h.good.one
  rw [ite_eq_right (by decide)]
  refine ⟨(rad_cAt (zero_lt_one.trans hm)).neg, ?_⟩
  convert hr x ⟨(by norm_num : (0.5:ℝ) ≤ 1).trans hm.le, hx.le⟩ using 1
  · rfl
  exact funext fun i => pd_neg ..

lemma high :
    Ev (∀ H m, (r.station j.root p f e H m).toBackground.Good c →
      COn (↑(c.r+390 : ℕ)) e (tube r.R)) := by
  evt [h.seam, h.radial, h.cycle, h.trace] with s hr hc ht
  intro H m hb
  have basin : Rim.Atlas.Basin r j.root r.R e (r.station j.root p f e H m).toBackground :=
    { atlas := s.toAtlas
      size := s.one.le
      cycle := hc
      tilted := Rim.Atlas.tilt_any hc.period hc.periodic_g (hc.field.lower (by norm_num)) hr
      anchor := hb
      period := rfl
      par := rfl
      field := fun _ hy => (s.outer hy).eq_of_nhds.symm
      reg := s.outerReg }
  rw [show c.r+390=c.r+400-10 by omega]
  apply E5.persists hc _ (by omega)
    ((s.settingsReg.mono (fun _ hy => le_trans hy s.buffer.le)).lower le_top)
    (fun _ hlo hhi => basin.decay le_rfl hc (by omega) (by budget c [hhi]))
    (show r.R-r.d/16 ∈ Ioo 0 r.R from
      ⟨by price only [s.lo, s.width], by price only [s.width]⟩)
  intro y hy
  obtain ⟨hl, hu⟩ := hy
  have hd := s.width
  have hlt : |rad y-r.R| < r.d/8 := abs_lt.mpr ⟨by price, by price⟩
  apply (ht.high _ ⟨by price, by price⟩).congr
  filter_upwards [
    (continuous_rad.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hlt)]
    with z hz using s.annex.match_rim _ (le_of_lt hz)

/-! ## Mark, restoring a good background -/

lemma ray_eq :
    Ev (∀ t, JEq (p.ray t) (mid c) gi p.g) := by
  evt [h.audit, h.seam, h.avoid h.atlas] with u m avoid
  intro t
  have hx : p.ray t ∈ p.domain := ⟨_, u.valid.ray t, rfl⟩
  rcases Seam.split (r := r) (u.domain_subset u.valid hx) with hy|hy
  · have hcore := m.enclosed_core hy
    have j := u.jets hx (m.filled.reg _ hcore) (m.filled.agree _ hcore)
    exact (JEq.of_eq j.left (m.enclosed hy).symm).symm.trans j
  · exact False.elim (avoid _ (m.fore_near hy) ⟨t, rfl⟩)

lemma ode : Ev (∀ t, HasDerivAt p.slots
    (Source.velocity p.par.base gi p.rates t (p.slots t)) t) := by
  evt [h.audit, h.rates, h.ray_eq] with u hr eq
  intro t
  have cmp : (c.arity:ℕ∞)+1 ≤ mid c := by budget c []
  have q := (eq t).lower cmp
  have hv := u.solves.usable u.valid (hr.symm ▸ h.deck.good.source) u.settings t
  have vel : Source.velocity p.par.base gi p.rates t (p.slots t) = p.velocity t :=
    DataJet.velocity_congr hv q.left (q.tape (by simp))
  rw [vel]
  exact u.solves.sol.slots t trivial

lemma framed : Ev (Source.Framed (tensor gi) j.root.L j.root.v p.frame) := by
  evt [h.audit, h.rates, h.ode] with u hr ode
  refine ⟨?_, u.pose_valid, ?_, h.deck.good.geo.mark.ordered⟩
  · intro t; rw [← u.period]; exact congrArg Prod.fst (u.solves.periodic.slots _)
  · intro t; rw [← hr]; exact (ode t).fst

lemma tight : Ev (∀ t, Source.TightFrame (p.frame t)) := by
  let g := h.deck.good
  apply Ev.forall_iff.mpr
  intro t
  obtain ⟨n, u, hu⟩ := exists_cv_mod t g.pos
  have tight := g.tracks.tightFrame g.geo.mark g.frame_valid u
  have at_t := (h.companion.slotsCv hu).fst.val.ev (Source.isOpen_tightFrame.mem_nhds tight)
  evt [h.framed, at_t] with fr ht
  change Source.TightFrame (p.frame _) at ht
  rwa [(fr.periodic.int_mul n).sub_eq] at ht

omit [c.Ready] in
lemma agree : Ev (∀ x ∈ over,
    tensor gi x = pullMetric (cross .inner) (tensor go) x) := by
  evt [h.seam] with m
  intro x hx
  let y := cross .inner x
  have eq : tensor go y = pullMetric (cross .outer) (tensor gi) y := by
    refine (congrArg unpack (m.cross_outer (cross_over hx).1)).trans (tensor_pullTen ..)
  have rd : rad x ∈ Ioo (0:ℝ) 1.5 := ⟨by price [hx.1], by price [hx.2]⟩
  refine (cross_pull (s := .inner) rd _).symm.trans ?_
  exact congrArg (Mat.pull · _) eq.symm

lemma ray_value {t : ℋ ℝ} {u} (ht : Cv t u) : Cv (p.ray t) (j.root.orbit.ray u) :=
  (h.cv_phi (x := X.cons t focus) (y := X.cons u focus)
    (ht.xcons tendsto_const_nhds)).val

public lemma ray_jet {t : ℋ ℝ} {u} (ht : Cv t u) :
    CvJet 15 gi (p.ray t) gi0 (j.root.orbit.ray u) := by
  have hy : j.root.orbit.ray u ∈ tube 1 := by
    rw [← h.deck.good.domain]
    exact ⟨_, h.deck.good.host.stage.ray u, rfl⟩
  have cmp : (15 : ℕ∞) ≤ mid c := by budget c []
  have reg := (h.deck.good.inner _ hy).lower cmp
  have base := CvJet.fixed reg (h.ray_value ht)
  have diff : Slow K (-(j.order + 1:ℝ)/4) 15 (p.g-gi0) (p.ray t) := by
    simp only [Play.ray, ← h.sound.center]
    exact .of_sym (h.companion.axis_duo t (by budget c [])).2
  refine (diff.jeq ?_).cv (by price only) (h.ray_value ht) reg
  evt [h.ray_eq, base.uc 15 le_rfl] with eq r
  exact ((eq t).symm.lower cmp).sub (.refl r)

omit h [c.Ready] in
lemma jet_shift {f : ℋ TenF} {g : TenF} {y : ℋ (X 4)} {z : X 4} {k : ℕ∞}
    (h : CvJet k f x g z) (he : Ev (x=y)) : CvJet k f y g z := by
  refine ⟨fun n hn => ?_, h.reg, fun w hw => (h.cv w hw).congr_ev ?_⟩
  · evt [he, h.uc n hn] with he r; exact he ▸ r
  · evt [he]; rw [he]

lemma marking : Ev (∃ m, IsMark (tensor gi) j.root.L m ∧
    Source.Tracks m p.frame ∧ m.v = j.root.v) := by
  evt [h.framed, h.tight, h.temporal, h.audit, h.ray_eq, h.seam] with fr tight ht u eq s
  refine fr.recover_low ⟨h.deck.good.pos, ?_, ?_⟩ (by budget c []) ?_ tight
  · exact fun x => congrArg unpack (s.innerPeriodic x)
  · intro x hx
    have hx' : x ∈ tube 1 := (show rad x ≤ 1 from le_trans hx (by norm_num : (0.3:ℝ) ≤ 1))
    exact TemporalAt.of_symm ((s.low _ (by budget c [])) _ _ hx').tensor
      (ht .inner _ hx') (Eventually.of_forall (tensor_symm _))
  · intro t
    have hx : p.ray t ∈ p.domain := ⟨_, u.valid.ray t, rfl⟩
    exact TemporalAt.of_symm ((eq t).left.lower (by budget c [])).tensor
      (ht .inner _ (u.domain_subset u.valid hx))
      (Eventually.of_forall (tensor_symm _))

lemma payload : ∃ m : ℋ Mark,
    Ev (Source.Tracks m p.frame) ∧ Stock.Payload c j.root.toBackground allg m K := by
  obtain ⟨m, hm⟩ := Ev.exists_iff.mp h.marking
  refine ⟨m, by evt [hm]; exact hm.2.1,
    ?_, h.contrast, ?_, ?_, h.companion.freckled gi h.accord⟩
  · evt [h.seam, hm, h.wave, h.agree, h.constraint] with s mark wave agree die
    refine ⟨s.low _ ?_, s.gluePeriodic, agree, wave, die, s.stable, mark.1, mark.2.2⟩
    budget c []
  · intro x hx w hw
    exact ((h.outer hx).sub_bd (h.reg hx (by budget c [])) (h.reg0 hx (by budget c []))
      w hw).mono (by norm_num)
  · intro t
    rw [h.deck.good.mark_ray]
    apply jet_shift ((h.ray_jet (tendsto_const_nhds (x := t))).lower (by norm_num))
    evt [hm]
    exact (hm.2.1.x t).symm

end Quilt

/-- Good background restored (also mark and horizon control). -/
public structure Restored (j : Job c) (v : j.Venue) (K : Scale) (a p : ℋ (Play c))
    (η : ℝ) (r : Rim) (f e : ℋ TenF) (m : ℋ Mark) (H : ℋ (Side → Horizon)) : Prop extends
    Quilt j v K a p η r f e where
  bg : Ev ((r.station j.root p f e H m).toBackground.Good c)
  mark : Ev (Source.Tracks m p.frame ∧ m.v = j.root.v)
  cv (i : Side) (x : ℋ (X 4)) (y) : Cv x y → 0 < rad y →
    CvJet 1 (H i) x (j.root.H i) y

/-- Invoke Stock restoration on the payload (including freckled and contrast
estimates, outer smallness and stability, the mark and convergence near it). -/
public lemma Quilt.restore (h : Quilt j v K a p η r f e)
    (hes : Stock.Mild j.root.toBackground allg ∨ Stock.Sharp j.root.toBackground allg K) :
    ∃ m H, Restored j v K a p η r f e m H := by
  obtain ⟨m, tr, hp⟩ := h.payload
  obtain ⟨H, g, cv⟩ := Stock.restore h.deck.good.bg hp hes
  refine ⟨m, H, h, g, ?_, cv⟩
  evt [tr, hp.proposal] with tr q
  exact ⟨tr, q.rates⟩

variable {m : ℋ Mark} {H : ℋ (Side → Horizon)}

/-! ## Inner play on the full tube -/

namespace Restored

variable (h : Restored j v K a p η r f e m H)
include h

local notation "S" => (r.station j.root p f e H m)
local notation "Hi" => (H Side.inner)

omit [c.Ready] in
lemma per : Ev (Periodic Hi j.root.L) := by
  evt [h.bg] with g
  exact g.geometry.geo.horPeriodic _

lemma horizon : Ev (IsHorizon 1 .inner (tensor gi) univ Hi) := by
  evt [h.bg] with g
  exact (g.geometry.geo.horizon _).of_le (by budget c [])

lemma enclosed : Ev (∀ x, gap Hi x ≤ 0 → x ∈ r.enclosed) := by
  have pos : Ev (∀ x ∈ r.near, Hi x < rad x) := by
    apply h.atlas.near_periodCompact.ev_all
    · evt [h.per] with hp
      exact fun x => congrArg₂ (· < ·) (hp x) (periodic_rad_add x)
    · intro x _ y hy hc
      have room := sub_pos.mp (h.atlas.room _ hy)
      have hr := ((h.deck.good.geo.horizon .inner).range y trivial).1.trans room
      exact ((h.cv .inner _ _ hc (by price)).val).eventually_lt
        ((continuous_rad.continuousAt).tendsto.comp hc) room
  evt [pos, h.horizon] with pos hz
  intro x hx
  have lo := sub_nonpos.mp hx
  exact (Seam.split (hz.tube_of_gap hx)).resolve_right
    (fun hf => (pos _ (h.atlas.fore_near hf)).not_ge lo)

/-- Inside the inner horizon, we are still within rim (`enclosed`),
so the cavity barrier shows we are in fact inside the wedge.
We use this to transfer augmented stability. -/
lemma dome : Ev (∀ x, gap Hi x ≤ 0 → x ∈ p.domain) := by
  evt [h.temporal, h.horizon, h.per, h.enclosed, h.seam, h.audit] with ht hz hp en s u
  have ew (x) : x ∈ p.domain ↔ p.psi x ∈ j.D.wedge := by
    rw [u.mem_domain, u.domain]
  intro x hx
  refine (ew x).mpr
    (h.sound.encloses (ψ := p.psi) (ht .inner) hz hp h.deck.good.pos ?_ ?_ ?_ ?_ _ hx)
  · exact fun _ _ => (u.psi_reg _).lower (by budget c [])
  · intro x
    rw [← u.period]
    exact u.psi_shift_one x
  · exact fun _ hx => s.filled.included (s.enclosed_core (en _ hx))
  · intro x hx hn
    have har : tensor gi x = tensor f x := congrArg unpack (s.enclosed (en _ hx)).eq_of_nhds
    rw [har]
    exact s.filled.barrier x ⟨s.enclosed_core (en _ hx), (ew x).not.mpr hn⟩

omit [c.Ready] in
lemma rate_eq : Ev (p.rates = (S).v) := by
  evt [h.rates, h.mark] with hr hm
  exact hr.trans hm.2.symm

omit [c.Ready] in
lemma charts : Ev ((S).orbit.Charts (mid c)) := by
  evt [h.audit] with u
  refine ⟨u.pose_valid, u.pose_reg, ?_⟩
  change Function.Periodic p.pose j.root.L
  exact u.period ▸ u.pose_per

omit [c.Ready] in
lemma domain : Ev ((S).orbit.domain = tube 1) := by
  evt [h.charts] with ch
  ext x
  rw [ch.mem_domain]
  exact ch.psi_tube (by norm_num)

lemma promoted : Ev (COn (↑(c.r + 390 : ℕ)) e (tube r.R)) := by
  evt [h.high, h.bg] with hi bg
  exact hi _ _ bg

lemma mid_reg : Ev (COn (mid c) gi (tube 1)) := by
  evt [h.promoted, h.seam] with hi s
  exact s.glueReg le_rfl (hi.lower (by budget c [])) .inner

lemma solves : Ev ((S).orbit.Solves) := by
  evt [h.audit, h.seam, h.rate_eq, h.domain, h.mid_reg, h.temporal, h.wave, h.ode]
    with u s rate domain reg temp wave ode
  have lab {x} (hx : x ∈ (S).orbit.lab univ) : x ∈ tube 1 :=
    domain ▸ ((Play.Charts.lab _).mp hx).1
  have regular (k : ℕ) (hk : (k:ℕ∞) ≤ mid c) :
      (S).orbit.Reg univ k (S).orbit.path :=
    ⟨u.solves.reg.slots.lower hk, fun _ hx => (reg _ (lab hx)).lower hk⟩
  refine ⟨⟨?_, s.innerPeriodic, fun _ => rfl⟩,
    ⟨regular _ (by budget c []),
     ⟨fun t _ => u.pose_valid t, fun x hx => temp .inner x (lab hx)⟩,
     fun _ hx => wave .inner _ (lab hx), ?_⟩,
    regular _ le_rfl⟩
  · change Function.Periodic p.slots j.root.L
    exact u.period ▸ u.solves.periodic.slots
  · rw [u.par, rate] at ode
    exact fun t _ => ode t

end Restored

/-! ## Rebuilding the slice tail

Freeze time-dependent parameters at their affine jet. `trace` (value
and first time derivative on slice zero) doesn't see this change, so
we can calculate it in terms of

* a chart and a cusp field, each with **smooth** time parameters
  (but of course the cusp field itself won't be smooth across axis);
* the physical metric field on this chart.

Two applications to the data pair: `pair_high` for regularity off
axis; `pair_dark`/`dark_sym` for bounds up to axis where cusp is absent.
-/

public lemma near_axis {x : X 4} (hx : ‖X.tail x - focus‖ < 0.04) : rad x < 1 :=
  lt_trans (lt_of_not_ge (fun h => hx.not_ge (Play.Charts.far h))) (by norm_num)

lemma through_axis (t : ℝ) : rad (X.cons t focus) < 1 :=
  near_axis (by rw [X.tail_cons, sub_self, norm_zero]; norm_num)

section

variable {q : Play c}

/-- Hypotheses on the enlarged play after exterior regularity is upgraded.
This part works *at a single, classical metric*. -/
structure Sheet (q : Play c) : Prop where
  sol : q.Solves
  profile : Source.Valid q.profile
  source : Source.Good c q.rates
  pos : 0 < q.L
  arena : q.D = tube 1
  smooth : ∀ y ∈ q.domain, y ∉ range q.ray → CAt ((work c:ℕ∞)+1+1) q.g y

namespace Sheet
open scoped Dominance

variable (h : Sheet q)
include h

local notation "section₀" => (X.cons 0)

def C (q : Play c) (t : ℝ) := (q.g (q.ray t), q.slots t)
def parameter (q : Play c) (x : X 4) := (C q (x 0), x)

abbrev Params (c : Source.Config) := (Ten ℝ × Source.Slots c) × X 4
def singular (q : Play c) (p : Params c) :=
  Source.cusp p.1.1 p.1.2 q.rates q.L (fun _ => q.profile) (p.2 0) (X.tail p.2)
def chart (p : Params c) :=
  X.cons (p.2 0) (p.1.2.pose.fwd (X.tail p.2))

omit [c.Ready] in
lemma ray_lab (t) : q.ray t ∈ q.lab univ :=
  (Play.Charts.lab _).mpr ⟨⟨_, h.arena.symm ▸ (through_axis t).le, rfl⟩, trivial⟩

lemma regC (t) : CAt 2 (C q) t := by
  have c2 : (2:ℕ∞) ≤ mid c := by budget c []
  exact (((h.sol.reg.g _ (h.ray_lab t)).lower c2).comp t
    ((h.sol.charts.ray_reg t).lower c2)).prodMk ((h.sol.reg.slots _ trivial).lower c2)

omit [c.Ready] in
lemma singular_reg (k : ℕ) (x) (hx : X.tail x = focus → (k:ℝ) < Source.m q.rates) :
    CAt k (singular q) (parameter q x) := by
  unfold singular
  apply Source.cusp_reg
  · exact h.sol.sol.ok.temporal _ (h.ray_lab (x 0))
  · exact h.sol.charts.pose_valid _
  · exact h.source
  · exact h.pos
  · exact hx
  · unfold CAt; fun_prop
  · unfold CAt; fun_prop
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (h.profile.playlist.cue _).lower le_top
  · unfold CAt; fun_prop
  · unfold CAt; fun_prop

omit [c.Ready] in
lemma singular2 (x) : CAt 2 (singular q) (parameter q x) :=
  h.singular_reg 2 x (fun _ => lt_trans (by norm_num) h.source.m_large)

omit [c.Ready] in
lemma chart_reg (x) : CAt ⊤ chart (parameter q x) := by
  have a : CAt ⊤ (fun p : Params c => (p.1.2.pose, X.tail p.2)) (parameter q x) := by
    unfold Source.Slots.pose CAt
    fun_prop
  have b : CAt ⊤ (fun p : Params c => p.1.2.pose.fwd (X.tail p.2)) (parameter q x) :=
    ContDiffAt.comp (f := fun p : Params c => (p.1.2.pose, X.tail p.2)) (parameter q x)
      ((h.sol.charts.pose_valid (x 0)).smooth_fwd _) a
  have d : CAt ⊤ (fun p : Params c => p.2 0) (parameter q x) := by unfold CAt; fun_prop
  exact d.xcons b

lemma parameter_reg (x) : CAt 2 (parameter q) x := by
  have d : CAt 2 (fun x : X 4 => x 0) x := by unfold CAt; fun_prop
  exact (ContDiffAt.comp _ (h.regC _) d).prodMk contDiffAt_id

lemma cusp2 (x) : CAt 2 q.cusp x :=
  ContDiffAt.comp _ (h.singular2 x) (h.parameter_reg x)

/-- First-order Taylor polynomial. -/
def affine (q : Play c) := (tape 1 (C q) 0).evalAt (0:ℝ)
def frozen (q : Play c) (x : X 4) := (affine q (x 0), x)

omit h [c.Ready] in
lemma frozen_reg (x) : CAt ⊤ (frozen q) x := by
  have d : CAt ⊤ (fun x : X 4 => x 0) x := by unfold CAt; fun_prop
  exact (ContDiffAt.comp _ (Tape.cAt_evalAt _ _ _) d).prodMk contDiffAt_id

lemma frozen_jet (z) : JEq (section₀ z) 1 (parameter q) (frozen q) := by
  have a : JEq (section₀ z 0) 1 (C q) (affine q) := by
    rw [X.cons_zero]
    exact JEq.taylor (k := 1) ((h.regC _).lower (by norm_num))
  exact (a.pre (p := fun x : X 4 => x 0) (y := section₀ z) (by unfold CAt; fun_prop)).prodMk
    (JEq.refl contDiffAt_id)

def trace (f : TenF) (z : X 3) := (f (section₀ z), pd 0 f (section₀ z))

omit h [c.Ready] in
lemma trace_reg {f : TenF} {z} {k : ℕ∞} (hf : CAt (k+1) f (section₀ z)) :
    CAt k (trace f) z := by
  have d : CAt k section₀ z :=
    contDiffAt_const.xcons contDiffAt_id
  exact ((hf.lower le_self_add).prodMk (hf.pd _ le_rfl)).comp _ d

omit h [c.Ready] in
lemma trace_eq {f g : TenF} {z} (j : JEq (section₀ z) 1 f g) : trace f z = trace g z :=
  Prod.ext j.value (j.jets [0] (by simp))

def signal (q : Play c) := q.g ∘ chart - singular q
def light (q : Play c) := chart ∘ frozen q

omit h [c.Ready] in
lemma pair_eq (q : Play c) :
    (q.snap 0).pair = trace (signal q ∘ parameter q) := rfl

lemma local_trace (p : Params c → Ten ℝ) {z}
    (hp : CAt 1 p (parameter q (section₀ z))) :
    trace (p ∘ parameter q) =ᶠ[𝓝 z] trace (p ∘ frozen q) := by
  have ct := (h.parameter_reg (section₀ z)).continuousAt.comp
    (continuousAt_const.xcons continuousAt_id)
  filter_upwards [ct.eventually (hp.eventually (by simp))] with y hy
  exact trace_eq ((h.frozen_jet y).post hy)

omit h [c.Ready] in
lemma eval_dom {z} (hz : z ∈ q.slice 0) : q.phi (section₀ z) ∈ q.domain := ⟨_, hz, rfl⟩

lemma metric2 {z} (hz : z ∈ q.slice 0) :
    CAt 2 (q.g ∘ chart) (parameter q (section₀ z)) := by
  have lab := (Play.Charts.lab _).mpr ⟨eval_dom hz, show _ ∈ (univ : Set ℝ) from trivial⟩
  have reg := h.sol.reg.g _ lab
  exact (ContDiffAt.comp (f := chart) _
    (reg.lower (show 2 ≤ (mid c:ℕ∞) from by budget c []))
    ((h.chart_reg _).lower le_top))

lemma signal_reg {z} (hz : z ∈ q.slice 0) :
    CAt 2 (signal q) (parameter q (section₀ z)) :=
  (h.metric2 hz).sub (h.singular2 _)

lemma pair_low {z} (hz : z ∈ q.slice 0) : CAt 1 (q.snap 0).pair z :=
  trace_reg (f := signal q ∘ parameter q) (ContDiffAt.comp _ (h.signal_reg hz) (h.parameter_reg _))

local notation "n" => ((work c:ℕ∞)+1)

omit [c.Ready] in
lemma off {z} (hz : z ∈ q.slice 0) (hn : z ≠ focus) : CAt (n+1) q.g (q.phi (section₀ z)) := by
  apply h.smooth _ (eval_dom hz)
  rintro ⟨t, e⟩
  have eq : X.cons t focus = section₀ z := h.sol.charts.homeo.injective e
  exact hn (by simpa using congrArg X.tail eq.symm)

lemma pair_high {z} (hz : z ∈ q.slice 0) (hn : z ≠ focus) :
    CAt n (q.snap 0).pair z := by
  rw [pair_eq]
  refine ContDiffAt.congr_of_eventuallyEq (trace_reg ?_)
    (h.local_trace _ ((h.signal_reg hz).lower (by norm_num)))
  apply ContDiffAt.comp _ _ ((frozen_reg _).lower le_top)
  rw [← (h.frozen_jet z).value]
  refine ContDiffAt.sub
    (ContDiffAt.comp (f := chart) _ (h.off hz hn) ((h.chart_reg _).lower le_top)) ?_
  exact_mod_cast h.singular_reg (work c + 1 + 1) (section₀ z)
    (fun e => (hn (by simpa using e)).elim)

lemma pair_dark {z} (hz : z ∈ q.slice 0) (d : q.cusp =ᶠ[𝓝 (section₀ z)] 0) :
    (q.snap 0).pair =ᶠ[𝓝 z] trace (q.g ∘ light q) := by
  have he : q.tail =ᶠ[𝓝 (section₀ z)] q.G := d.mono (fun y hy => by
    simp [Play.tail, show q.cusp y = 0 from hy])
  refine EventuallyEq.trans ?_ (h.local_trace _ ((h.metric2 hz).lower (by norm_num)))
  have ct : ContinuousAt section₀ z :=
    continuousAt_const.xcons continuousAt_id
  filter_upwards [ct.eventually he.eventually_nhds] with y hy
  exact Prod.ext hy.self_of_nhds (pd_congr 0 hy)

omit [c.Ready] in
lemma around : ∀ᶠ z in 𝓝 focus, z ∈ q.slice 0 := by
  have cont : Continuous (fun z : X 3 => rad (section₀ z)) :=
    continuous_rad.comp (continuous_const.xcons continuous_id)
  filter_upwards [(isOpen_lt cont continuous_const).mem_nhds (through_axis 0)] with z hz
  change section₀ z ∈ q.D
  rw [h.arena]
  exact le_of_lt hz

lemma dark_sym (z : ℋ (X 3)) (hz : Cv z focus) (d : Ev (q.cusp =ᶠ[𝓝 (section₀ z)] 0))
    (met : ordinary.Sym (n+1) q.g (q.phi (section₀ z)) 1 1) :
    ordinary.Sym n (q.snap 0).pair z 1 1 := by
  have t : CAt n section₀ focus :=
    contDiffAt_const.xcons contDiffAt_id
  have jet := CvJet.fixed t hz
  have lm : CAt (n+1) (light q) (section₀ focus) := by
    refine ContDiffAt.comp _ ?_ ((frozen_reg _).lower le_top)
    rw [← (h.frozen_jet focus).value]
    exact (h.chart_reg _).lower le_top
  have g : ordinary.Sym (n+1) (q.g ∘ light q) (section₀ z) 1 1 := by
    refine Gauge.Sym.comp (met.along_move ?_) (CvJet.fixed lm jet.val).sym.drift.fits_one
    evt []
    exact congrArg chart (h.frozen_jet z).value
  have dot : ordinary.Sym n (pd 0 (q.g ∘ light q)) (section₀ z) 1 1 :=
    (g.pd 0 le_rfl).mono (by dominance only)
  have hg : ordinary.Sym n (trace (q.g ∘ light q)) z 1 1 :=
    ((g.lower le_self_add).prodMk dot).comp jet.sym.drift.fits_one
  apply hg.congr
  evt [hz.ev h.around, d] with hz d
  exact h.pair_dark hz d

def Fringe (q : Play c) (d : Set (X 3)) :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝 focus, z ≠ focus → z ∉ d →
    q.cusp =ᶠ[𝓝 (section₀ z)] 0 ∧ ∀ w : List (Fin 4), w.length ≤ n+1 →
      ‖pds w q.g (q.phi (section₀ z))‖ ≤ C

/-- On d (wedge slice) we identify the pair with a high extension. Across
the cusp-free fringe it suffices to bound physical metric derivatives.
Then puncture removal yields regularity through order work. -/
lemma boot (d : Set (X 3)) (thick : d ⊆ closure (interior d))
    (ext : ∃ g, COn n g univ ∧ EqOn (q.snap 0).pair g d)
    (fringe : Fringe q d) :
    COn (work c) (q.snap 0).pair (q.slice 0) := by
  obtain ⟨g, gr, eq⟩ := ext
  obtain ⟨C, bd⟩ := fringe
  intro y hy
  by_cases hf : y = focus
  case neg => exact (h.pair_high hy hf).lower le_self_add
  subst y
  refine cat_removable (S := {y | y ≠ focus})
    (h.around.mono fun _ hy => (h.pair_low hy).continuousAt)
    (h.around.mono fun _ hy hp => h.pair_high hy hp) ?_
    (dense_avoid_level (LinearMap.id : X 3 →ₗ[ℝ] X 3) (fun x => ⟨x, rfl⟩) (by simp [X]) _)
  -- Bounded derivatives in punctured neighborhood; test at following points.
  intro w hw'
  have hw : w.length ≤ n := by exact_mod_cast hw'
  simp only [← eventually_nhdsWithin_iff]
  apply uniform_of_follows (p := fun B z => ‖pds w (q.snap 0).pair z‖ ≤ B)
    (fun _ _ he _ hz => hz.trans he)
  intro z hz
  have cv : Cv z focus := hz.mono_right nhdsWithin_le_nhds
  have mem := cv.ev h.around
  have ne : Ev (z ≠ focus) := hz.ev self_mem_nhdsWithin
  suffices dom : ordinary.Dom (pds w (q.snap 0).pair z) 1 by
    obtain ⟨D, he⟩ := dom
    exact ⟨_, he⟩
  by_cases zn : Ev (z ∈ d)
  · apply ((CvJet.fixed (gr focus trivial) cv).cv w hw).dom.congr
    evt [zn, mem, ne]
    have jets := JEq.of_closure (h.pair_high mem ne) (gr _ trivial)
      (closure_mono (interior_mono (show d ⊆ _ from fun _ hy => eq hy)) (thick zn))
    exact (jets.jets w hw).symm
  · have out := Ev.not_iff.mpr zn
    refine (h.dark_sym z cv ?_ ?_).along_bound w hw
    · evt [cv.ev bd, ne, out] with b ne no
      exact (b ne no).1
    refine Gauge.Sym.along_mk ?_ ?_
    · intro k hk
      evt [mem, ne]
      exact (h.off mem ne).lower hk
    · intro v hv
      refine Gauge.Dom.trans (Gauge.Dom.of_le ?_) (.const C)
      evt [cv.ev bd, ne, out] with b ne no
      exact ((b ne no).2 v hv).trans (le_abs_self _)

end Sheet
end

/-! ## Data and stability -/

namespace Restored

open Wedge

variable (h : Restored j v K a p η r f e m H)
include h

local notation "S" => (r.station j.root p f e H m)
local notation "q" => (Station.orbit S)

lemma sheet : Ev (Sheet q) := by
  evt [h.solves, h.mark, h.retune.valid, h.domain, h.seam, h.promoted]
    with solves mark profile domain s hi
  have rate : (q).rates = j.root.v := mark.2
  refine ⟨solves, profile, rate.symm ▸ h.deck.good.source,
    h.deck.good.pos, rfl, fun y hy hn => ?_⟩
  rcases Seam.split (r := r) (domain ▸ hy) with hx|hx
  · exact ((s.filled.high _ ⟨s.enclosed_core hx, hn⟩).congr
      (s.enclosed hx)).lower (by unfold work; norm_cast; omega)
  · exact ((cAt_pullTen ((s.reg_out _ (s.fore_near hx)).lower le_top)
      (hi _ (s.out_skirt hx).2)).congr (s.fore hx)).lower
        (by unfold work; norm_cast; omega)

lemma cusp : Ev ((q).cusp = p.cusp) := by
  evt [h.accord, h.audit, h.rate_eq] with eq u rate
  funext x
  have hy : p.ray (x 0) ∈ p.domain := ⟨_, u.valid.ray _, rfl⟩
  have period : p.L = (q).L := u.period
  unfold Play.cusp
  rw [rate, period, ← eq hy]
  rfl

lemma same_snap :
    Ev (EqOn ((q).snap 0).pair (p.snap 0).pair (p.slice 0)) := by
  evt [h.cusp, h.audit, h.sheet,
       h.jeq_domain (k := 1) (by budget c [])] with cusp u sheet jets
  intro z hz
  let y := X.cons 0 z
  have g : JEq y 1 (q).G p.G := by
    have hy : p.phi y ∈ p.domain := ⟨_, hz, rfl⟩
    exact (jets _ hy).pre ((u.phi_reg _).lower (by budget c []))
  have csp : JEq y 1 (q).cusp p.cusp := by
    rw [← cusp]; exact .refl ((sheet.cusp2 y).lower (by norm_num))
  exact Sheet.trace_eq (g.sub csp)

lemma fringe : Ev (Sheet.Fringe q (p.slice 0)) := by
  evt [h.cusp, h.audit, h.seam, h.avoid h.atlas, h.box, h.rates]
    with cusp u s avoid box rate
  unfold Sheet.Fringe
  rw [cusp]
  obtain ⟨C, hb⟩ := s.filled.bounded
  refine ⟨C, ?_⟩
  have ct : Continuous (X.cons 0 : X 3 → X 4) :=
    continuous_const.xcons continuous_id
  have ct' := (u.phi_reg (X.cons 0 focus)).continuousAt.comp ct.continuousAt
  have hn : ∀ᶠ z in 𝓝 focus, p.phi (X.cons 0 z) ∉ r.near :=
    ct'.eventually (h.atlas.near_closed.isOpen_compl.mem_nhds (by
      exact fun hz => avoid _ hz ⟨0, rfl⟩))
  have rd := (isOpen_lt (continuous_rad.comp ct) continuous_const).mem_nhds (through_axis 0)
  filter_upwards [hn, rd] with z hn rd
  intro ne hz
  let y := X.cons 0 z
  have en : p.phi y ∈ r.enclosed := by
    have t : p.phi y ∈ tube 1 := (u.phi_tube (by norm_num)).mpr (le_of_lt rd)
    exact (Seam.split t).resolve_right (fun fore => hn (s.fore_near fore))
  have core := s.enclosed_core en
  have full := s.filled.included core
  rw [u.psi_phi] at full
  constructor
  · have fit : Tail.Fits j.D p.profile := fun x hx => (h.guard.packed _ (box hx)).2
    have out : y ∉ j.D.wedge := u.domain ▸ hz
    obtain ⟨small, above⟩ := Classical.not_imp.mp (fun b => out ⟨full, b⟩)
    exact Tail.Fits.cusp_hi h.sound.center h.sound.weights fit
      (h.deck.nest.rates.trans rate.symm)
      (fun e => ne (by simpa [h.sound.center] using e))
      (h.sound.patch_ρ ((X.norm_tail_le _).trans small.le)).le (lt_of_not_ge above).le
  · have miss : p.phi y ∉ p.domain := by rwa [u.mem_domain, u.psi_phi]
    intro w hw
    change ‖pds w (r.inner f e) (p.phi y)‖ ≤ _
    rw [pds_congr _ (s.enclosed en)]
    exact hb w (by norm_cast at hw; unfold work at hw; omega) _ ⟨core, miss⟩

lemma data : Ev ((q).HasData (work c) 0) := by
  evt [h.fringe, h.same_snap, h.sheet, h.correction.host.host] with fringe same sheet host
  have ball_eq : (q).slice 0 = ball 1 := Set.ext fun _ => tube_mem_cons
  have thick : p.slice 0 ⊆ closure (interior (p.slice 0)) := by
    rw [(host.stage.lip_slice 0).closure_interior]; exact subset_closure
  obtain ⟨g, gr, eq⟩ :=
    Snap.reg_of_has (m := work c+1) (host.data_high 0) (by unfold high work; omega)
  refine Snap.has_of_reg five_work (ball_eq.symm ▸ ball_compact _) ?_
    (sheet.boot _ thick ⟨g, by exact_mod_cast gr, same.trans eq⟩ fringe)
  rw [ball_eq]
  exact fun x hx => (norm_le_len x).trans hx

lemma station : Ev ((S).Good) := by
  evt [h.bg, h.mark, h.sheet, h.data, h.seam] with bg mark sheet data s
  refine ⟨bg, ?_, h.deck.good.smooth, mark.1, sheet.profile, sheet.sol, data⟩
  intro x _ hx
  exact (congrArg unpack (s.cross_outer ((show (0.5:ℝ) ≤ 1 by norm_num).trans hx))).trans
    (tensor_pullTen ..)

lemma twin : Ev (p.Twin {(q) with D := p.D}) := by
  evt [h.accord, h.rate_eq, h.audit] with eq rate u
  constructor
  · change p.toStage = { D := p.D, L := j.root.L, par := j.root.par .inner }
    rw [← u.period, ← u.par]
  · change p.feed = ((S).v, p.profile, 0)
    rw [← rate, ← u.free]
  · exact ⟨fun _ _ => rfl, fun _ hx => (eq ((Play.Charts.lab _).mp hx).1).symm⟩

/-- With the high slice data we have full station goodness. Now recover
stability by stability of the restriction to the wedge (which encloses inner
horizon by `dome`). -/
public lemma result : Ev (Return j p S) := by
  evt [h.station, h.twin, h.correction.host.host, h.correction.stable, h.rate_eq,
       h.accord, h.dome, h.audit] with good twin host stable rate eq dome u
  refine ⟨good, good.stable_of_restriction host twin ?_ stable,
    rfl, rfl, rate.symm, rfl, rfl, eq⟩
  exact fun x hx => u.mem_domain.mp (dome x hx.le)

end Restored

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
