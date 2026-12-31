module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.PadEstimate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScreeningInAxialCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.ApplyingPaddingEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.SpinPaddingDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.Padding
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Solver on a plane bed

These are the equations used in the interaction model (Paper II A8).
Pressureless, flat bed. As well as an unmasked narrow iteration,
we run a masked iteration here in **either width**, using absolute
sweeping and upstream decay (see `SpinPadding.Padding`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding.Ideal
open Analysis.AsymptoticField Set HamiltonJacobi Packet Filter
open ElasticDrive.Pad
open scoped FastPack FastCache Topology

variable [Scale]

lemma run_match {x y : Slice} {A} (h : Slice.Match (Column A) x y) :
    x.run.Match A y.run := ⟨h.v.1.smul _, h.v.2.smul _, h.m⟩

open Wake.Gate in
lemma screen {w} : Window.Screen w (blind true) where
  pale :=
    let h := near.form true
    ⟨(h.over _).mono ⟨le_rfl, zero_le_one, zero_le_one⟩, h.macro w, h.fits.single.real⟩
  zero := blind_zero

lemma thick_column {A} (h : ZStable A) : JetThick (Column A) qSlab.cap := by
  intro x hx v hv t ht
  change Frame.z _ ∈ A
  rw [map_add, map_smul]
  exact h _ hx _ (by rw [norm_smul]; cost_le [ht, Panel.z_cap hv])

lemma domain_disk (w) : IsDisk (domain w) :=
  (Mom.isBox_box true w).image (ContinuousLinearMap.fst 𝓡 _ _)

variable [Challenge]

private lemma origin_le : ‖AxisymmetricTransport.origin‖ ≤ ‖emissionTimescale‖ := by
  unfold AxisymmetricTransport.origin
  split
  · rw [norm_zero]; exact norm_nonneg _
  · exact Time.norm_start.le

open Wall (DO hrad prad Mid Far)

section

variable {Y : Duo Qpkt} {r : Duo Run}

lemma load_bound (h : Sharp.Admissible Y r) {A} {c}
    (hb : ∀ x ∈ A, Real.exp 60 / Sharp.span (Frame.z x) ≤ c) :
    DO (Sharp.load Y r) A c :=
  have key x hx := (h.summary.load (Frame.z x)).mono
    (B := .const c) ⟨hb x hx, hb x hx, hb x hx⟩
  ⟨fun i x hx hr => (key x hr).all i x hx (mem_zPatch_self _),
    fun x hx hr => (key x hr).diff x hx (mem_zPatch_self _)⟩

lemma load_coarse (h : Sharp.Admissible Y r) :
    DO (Sharp.load Y r) univ (Real.exp 100) :=
  load_bound h fun _ _ => by unfold Sharp.span; cost_le

end

/-! ## The ideal run -/

open ElasticDrive (Direct BaseLaw)
variable [LayoutPkt] [ElasticDrive.Base]

def fan := blank .spin .pad

def floor : Root := (padLevel, (fan.glide AxisymmetricTransport.origin), 1)

def seed (n : Ypk) : Seed :=
  (floor, liftQ (Z n), 0)

def frame (μ) (n) := (seed n).state fan (blind μ)

abbrev solver : Solver := ⟨fun μ n => (frame μ n).run⟩

class Spec [s : Solver] : Prop where
  eqn : s = solver

def seeds (n : Duo Ypk) : Duo Seed := fun i => seed (n i)
def pairState (n : Duo Ypk) := pair fan (seeds n)

abbrev paired : Paired := ⟨fun n => pack fan (seeds n)⟩

class FullSpec [p : Paired] : Prop where
  eqn : p = paired

lemma diff_Z (n : Duo Ypk) :
    duoDiff (fun i => (seed (n i)).Z) = (seed (duoDiff n)).Z := by
  change duoDiff (fun i => liftQ ((-uppY .core) (n i))) = _
  rw [duoDiff_mapC, duoDiff_mapC]
  rfl

-- Below we have common context through each solver phase.

variable [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw]

omit [Challenge] [ElasticDrive.Base] [BaseLaw] in
lemma fair : fan.Fair := Design.blank_fair (by decide) (by decide)

omit [Challenge] [ElasticDrive.Base] [BaseLaw] in
lemma fast : Pale .narrow fan.s ‖P‖⁻¹ := Design.blank_rapid (.inr ⟨rfl, by decide⟩)

omit [Challenge] [ElasticDrive.Base] [LayoutBounds] [BaseLaw] in
lemma pad : PadWind fan := by
  rw [PadWind, fan, Design.blank_p, LayoutPktLaw.design_pad (by decide), inv_smul_smul₀ Pne]

omit [LayoutPkt] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] in
lemma graph : Pale .narrow (padLevel - halfQ) areaSize := by
  have : halfQ * (2 * padLevel - 1) = padLevel - halfQ := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm halfQ, two_mul_halfQ, one_mul]
  rw [← this]
  exact (half.mul level_gap).mono (by tfast)

lemma calm : floor.Calm fan where
  area := graph
  sole_area := level_base.sole
  dz_area := by
    change Pale _ (dz padLevel) _
    rw [dz_level]
    exact Pale.zero.mono (by tfast)
  time := by
    change Pale _ (_ * dt padLevel) _
    rw [dt_level, mul_zero]
    exact Pale.zero.mono (by tfast)
  shift := fair.glide origin_le
  sole_shift := fan.sole_glide _
  dz_shift := by
    change Pale _ (dz (fan.glide AxisymmetricTransport.origin)) _
    rw [fair.dz_glide]
    exact Pale.zero.mono (by tfast)
  speed := by
    change Pale _ (-(_ * dt (fan.glide AxisymmetricTransport.origin)) - _ - 0) _
    rw [fair.dt_glide, mul_neg, neg_neg, fair.inv', sub_zero, sub_self]
    exact Pale.zero.mono (by tfast)
  mass := Pale.one

section
variable {μ : Bool} {w : Width} {n : Ypk}

/-! ### Bed setup -/

open Window ElasticDrive.BoreBounds

omit [Challenge] [ElasticDrive.Base] [KPop] [DPop] [PadPop]
  [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma unbiased : fan.bias = 0 := rfl

omit [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] in
lemma space : dz floor.Y = 0 := dz_level

omit [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] in
lemma level_t : dt floor.Y = 0 := dt_level

omit [BaseLaw] in
lemma v_flat : floor.v = axial fan.p := by
  change axial (-dt (fan.glide AxisymmetricTransport.origin) *
    Ring.inverse (1 + dz (fan.glide AxisymmetricTransport.origin))) = _
  rw [fair.dt_glide, fair.dz_glide, neg_neg, add_zero, Ring.inverse_one, mul_one]

lemma flat : grad floor.Y = 0 := Prod.ext space calm.sole_area.da_eq

lemma k_flat : floor.k = axial fan.p := by
  rw [Root.k, v_flat]
  change (fan.p, _ * 0) + _ • grad floor.Y = _
  rw [flat, smul_zero, add_zero, mul_zero]
  rfl

lemma k_flat' : floor.k' fan = axial 1 := by
  rw [Root.k', k_flat]
  exact Prod.ext fair.inv' (mul_zero _)

lemma res : floor.res = 0 := by
  rw [Root.res, Root.k, resid_eq calm.near (calm.near.vel_mom _), v_flat, flat,
    smul_zero, add_zero, axial]
  exact Prod.ext (fair.along_p _) (by rw [mul_zero, map_zero]; rfl)

omit [BaseLaw] in
lemma continuity : floor.continuity = 0 := by
  simp [Root.continuity, cont, v_flat, axial, show floor.m = 1 from rfl,
    show dt (1 : Qpkt) = 0 from pd_one _, fair.dz_p]

lemma target : (seed n).target = 0 := show floor.res + 0 = _ by rw [res, zero_add]

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma drive : (seed n).drive fan = 0 := by
  rw [Seed.drive, show (seed n).force = 0 from rfl, smul_zero, map_zero]

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma free {σ} : Drive (seed n) fan σ := by
  rw [Drive, drive]
  exact ⟨Pale.zero.mono (sq_nonneg _), Pale.zero.mono (sq_nonneg _)⟩

section
/-! ### Masked iteration -/

variable (hn : n ∈ domain w)
include hn

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma graphMass : Mass w (seed n).Z := mass_dep hn

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma pale : Pale w (seed n).Z slope := mass_pale (graphMass hn)

lemma sound : (seed n).Sound fan w :=
  ⟨calm, (pale hn).mono (by tfast), (graphMass hn).good.silent, .zero⟩

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma slopes : VPale w (grad (seed n).Z) slope :=
  ⟨⟨(graphMass hn).dz.bound.mono (by cost_le), (pale hn).dz.macro, (pale hn).dz.real⟩, (pale hn).da⟩

omit [BaseLaw] in
lemma time_slope : Pale w (fan.s * dt (seed n).Z) slope :=
  (fast.widen.mul (pale hn).dt).mono (by tfast)

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma axial_slope (z) : On z (dz (seed n).Z) (slope * factor z) := by
  by_cases hz : ZLeft ‖B‖ z
  · have hr := rate_factor hz w
    exact (((graphMass hn).up hz).dz_rate_far (graphMass hn).good.macro hz.1 le_rfl).le hr
  · rw [factor, ite_eq_right hz, mul_one]
    exact on (slopes hn).1 z

omit [BaseLaw] in
lemma temporal_slope (z) : On z (fan.s * dt (seed n).Z) (slope * factor z) := by
  by_cases hz : ZLeft ‖B‖ z
  · rw [factor, ite_eq_left hz]
    apply ((on fast z).mul ((graphMass hn).up_t hz)).mono
    unfold reach
    cost_le [hz.1, zGain_pos z, zGain_le z]
  · rw [factor, ite_eq_right hz, mul_one]
    exact on (time_slope hn) z

lemma fit (z) : Fit (seed n) fan z (slope * factor z) angle := by
  refine ⟨by gain_le z, by gain_le z, by tfast, ?_, ?_,
    axial_slope hn z, on ((slopes hn).2.mono (by tfast)) z, temporal_slope hn z⟩
  · change Tilt fan _ _ _ floor.Y
    constructor <;> simp only [space, calm.sole_area.da_eq, level_t, mul_zero]
    all_goals exact WOver.zero.mono (by gain_le z)
  · change VOn z (floor.k' _ - _) _
    rw [k_flat', Wind.aim, Wind.target, unbiased, add_zero, sub_self]
    have g : On z 0 (err z) := WOver.zero.mono (by gain_le z)
    exact ⟨g, g⟩

lemma masked {c} (hc : Screen w c) :
    Paid (seed n) fan w c incr density ∧
      ∀ z, Bill (seed n) fan z (slope * factor z) angle ((seed n).vertex fan c) := by
  apply (sound hn).settle fair (rm hc.pale) (by tfast) (by tfast) (fit hn) (fun z => by gain_le z)
  intro x v _ _ b z
  have n := hc.price_energy fair ((sound hn).energy_good fair v.1)
    (fun i => by simpa [unbiased] using (b i).energy) z
  simp only [Seed.step, drive, zero_sub, smul_neg]
  exact ⟨⟨n.1.neg, n.2.neg⟩, (hc.price_flux fair ((sound hn).flux_good fair v.1 v.2)
    (fun i => by simpa [unbiased, show axial 0 = 0 from rfl] using (b i).flux) z).neg⟩

end

/-! ### Direct runs -/

omit [BaseLaw] in
lemma modelGood {R z} (h : Answers (seed n) w R z) : z.run.Good w where
  u := by
    rw [Slice.axial_vel, ← pad, ← smul_sub,
      ← show (seed n).root.v.1 = fan.p from congrArg Prod.fst v_flat]
    exact h.v.1.smul _
  v := h.v_silent
  m := h.m

lemma modelMotion {z} (h : Answers (seed n) w univ z) :
    z.run.Motion (seed n).Y := by
  rw [← h.area]
  exact Slice.motion h.near (h.res.eq.trans target)
    ((eq_univ h.continuity).trans continuity)

lemma pureRun (hn : n ∈ domain .narrow) : PureRun (seed n) fan :=
  ⟨sound hn, fair, free⟩

open Propagation in
/-- Preserve a reserve rate (order one) in the area parameter.
Transport commutes with this derivative. -/
lemma reserve (hn : n ∈ domain .narrow) (hr : n.YRate) :
    Slice.Rel (unary Qpkt.YRate) ((seed n).base fan) ((seed n).base fan) := by
  have p := LayoutPktLaw.design_profile .spin .pad
  have hp : Qpkt.YRate fan.p := by
    rw [fan, Design.blank_p]
    exact Rate.of_pd_eq_zero (Pack.ext (p.pd_zero rfl)) qyRateOK
  have lag : Qpkt.YRate (lag AxisymmetricTransport.origin) :=
    Rate.of_pd_eq_zero (pd_lag _ _ rfl) qyRateOK
  have seed : Seed.Rel (unary Qpkt.YRate) (seed n) (seed n) :=
    ⟨⟨(BaseLaw.axisRef_YRate _).liftQ, lag.mul hp qyRateOK, rate_rel.one⟩,
      (hr.uppY .core).neg.liftQ, ⟨Rate.zero, Rate.zero⟩⟩
  have a := (pureRun hn).settled
  refine seed.compare rate_rel fair fair a a hp ?_ rate_rel.one ?_
  · exact Rate.of_pd_eq_zero
      (Pack.ext ((LayoutPktLaw.inverse_profile ..).pd_zero rfl)) qyRateOK
  · exact ByRet.rate fun _ h =>
      Pack.ext fun i => fair.speed.toFlat.law.solves.pd_comm (p.pd_zero rfl 0) (h i).still

section
variable (hd : Direct μ w) (hn : n ∈ domain w)
include hd hn

lemma paid : Paid (seed n) fan w (blind μ) incr density := by
  cases μ with
  | true => exact (masked hn screen).1
  | false =>
    obtain rfl := hd rfl
    rw [blind_off]
    have e := (sound hn).price fair (by tfast) (by tfast) (slopes hn) (time_slope hn) free
    exact ⟨e.toSettled, e.momentum.mono (by tfast), e.mass.mono (by tfast), e.drift.mono (by tfast)⟩

lemma settles : Settled (seed n) fan w (blind μ) := (paid hd hn).toSettled

lemma momentum : ‖(frame μ n).k‖ ≤ ‖P‖ :=
  ((paid hd hn).envelope fair (by tfast) (by tfast)).k.norm

lemma answers : Answers (seed n) w (Column HarmonicTransfer.front) (frame μ n) :=
  (settles hd hn).answers fair stable_front.column (front_blind μ)

lemma outside (hm : μ = false) :
    Agree {x | ‖B‖ < ‖Frame.z x‖} (frame μ n).run.v 0 := by
  obtain rfl := hd hm
  rw [frame, hm, blind_off]
  exact (pureRun hn).outside

lemma up (z) (hz : ZLeft ‖B‖ z) : On z (frame μ n).run.v (Real.exp (-3.5)) := by
  cases μ with
  | false =>
    intro x hx hr i
    rw [outside hd hn rfl i x hx (hz.near (w := .narrow) (by tfast) hr).1]
    exact WAt.zero.mono (by cost_le) i
  | true =>
    have d := ((masked hn screen).2 z).drift.2
    rw [Prod.snd_sub, Wind.aim, axial, sub_zero] at d
    have e : (frame true n).run.v = Q * ((seed n).v' fan ((seed n).vertex fan (blind true)).1).2 :=
      congrArg Prod.snd (run_eq pad fair _ _)
    rw [e]
    apply ((on (pad.bound (w := w) fair) z).mul d).mono
    unfold factor
    rw [ite_eq_left hz]
    cost_le [Window.one_le hz]

lemma direct : DirectRun μ w n (frame μ n).run := by
  have e := paid hd hn
  have s := e.speed pad fair
  simp only [unbiased, add_zero, mul_one] at s
  refine ⟨modelGood (answers hd hn), (s.1.mono (by tfast)).bound, (s.2.mono (by tfast)).bound,
    (e.density.mono (by tfast)).bound, up hd hn, outside hd hn, ?_, ?_⟩
  · intro hm
    obtain rfl := hd hm
    rw [frame, hm, blind_off, show surf n = (seed n).Y from surf_eq _]
    exact modelMotion (pureRun hn).answers
  · intro hm hr
    obtain rfl := hd hm
    rw [frame, hm, blind_off]
    have r := reserve hn hr
    exact ⟨r.v.1.smul _, r.v.2.smul _, r.m⟩

end

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma seed_disc {p} (hp : Disc p) : Disc (fun x => seed (p x)) :=
  (.prodMk (.const _) ((((hp.cmap _).neg).cmap _).prodMk (.const _)))

omit [Challenge] [LayoutPkt] [ElasticDrive.Base] [KPop] [DPop]
  [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma past_front : Past (Column HarmonicTransfer.front) :=
  ⟨stable_front.column, fun {_ _} hx hy _ hr => hx (ZRight.of_le hr hy)⟩

omit [Challenge] [LayoutPkt] [ElasticDrive.Base] [KPop] [DPop]
  [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma past_precore : Past (Column HarmonicTransfer.precore) :=
  ⟨stable_precore.column, fun {_ _} hx hy _ => ZLeft.of_le hx hy⟩

lemma arc (hd : Direct μ w) {p} (hp : Disc p) (hm : ∀ x, ‖x‖ < 1 → p x ∈ domain w) :
    Disc (fun x => frame μ (p x)) ∧ Disc (fun x => (frame μ (p x)).v) :=
  have h x hx := settles hd (hm x hx)
  have a : Arc fan w (fun x => seed (p x)) := ⟨seed_disc hp, fun x hx => (h x hx).sound⟩
  ⟨a.state h, a.velocity h⟩

lemma matches_frame {μ' w' n' A} (hp : Past (Column A)) (hs : A ⊆ HarmonicTransfer.front)
    (hd : Direct μ w) (hd' : Direct μ' w') (hn : n ∈ domain w) (hn' : n' ∈ domain w')
    (ha : Agree (Column A) n n') :
    Slice.Match (Column A) (frame μ n) (frame μ' n') :=
  have h : Seed.Match (Column A) (seed n) (seed n') :=
    ⟨Root.Match.refl, dep_agree ha, VAgree.refl⟩
  h.state hp fair fair rfl (settles hd hn) (settles hd' hn')
    (((front_blind _).trans (front_blind _).symm).mono (Column.mono hs))

theorem solverLaw : letI := solver; SolverLaw :=
  letI := solver
  { direct := fun {_ _} hd {_} hn => direct hd hn
    rig := by
      intro μ w hd p hp hm
      have h := arc hd hp hm
      exact disc_run h.1 h.2
    front := fun {_ _ _ _} hd hd' {_ _} hn hn' ha =>
      run_match (matches_frame past_front .rfl hd hd' hn hn' ha)
    precore := fun {_ _ _ _} hd hd' {_ _} hn hn' ha =>
      run_match (matches_frame past_precore precore_front hd hd' hn hn' ha) }

/-! ## Anchor from reserve data -/

omit [Challenge] [ElasticDrive.Base] [LayoutBounds] [BaseLaw] in
lemma cap_p {v} (hv : v ∈ qSlab.cap) : ‖pd v fan.p‖ ≤ ‖P‖⁻¹ ^ 4 := by
  rw [fan, Design.blank_p]
  exact LayoutPktLaw.design_pd _ _ hv

lemma anchor (hn : n ∈ domain .narrow) (hr : n.YRate) :
    Anchor fan (seed n) where
  toPureRun := pureRun hn
  unbiased := rfl
  area v hv ht hz :=
    (rate_cap (reserve hn hr).Y
      (by rw [← show surf n = ((seed n).base fan).Y from surf_eq n]; exact dq_liftQ _)
      ((sound hn).graph.pale.norm.trans (by tfast)) v hv ht hz).trans (by tfast)
  res_cap := by
    rw [target]
    intro v _ _ _
    simp [Real.exp_nonneg]
  k_cap := by
    change CapSmallV floor.k _
    rw [k_flat]
    intro v hv _ _
    change max ‖pd v fan.p‖ ‖pd v 0‖ ≤ _
    rw [map_zero, norm_zero]
    exact max_le ((cap_p hv).trans (by tfast)) (Real.exp_nonneg _)
  shift_cap v hv ht _ :=
    (glide_cost origin_le ht).trans (by cost_le [cap_p hv])

end

/-!
## Solving through the wake in the ideal model

We use a coupled fast solve around the dry solution. Comparison
with the direct masked solve invokes local uniqueness on the
window (see `SpinPadding.PerturbedPassageLocality`).

The nominal speed for sweeping is always close to that at a
reference solution, by the `ample` domain. Importantly, we do
not require ordinary unit y-rates at all inputs here; it suffices
to have them at the reference row to transfer sweep estimates.
-/

open ElasticDrive (Reference)
variable [Reference] [OriginPad]

def refRow := (ElasticDrive.origin.rows .spin).n

variable {n : Duo Ypk} (hn : n ∈ ample)
include hn

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma change (i) :
    Pale i.width ((seed (n i)).Z - (seed refRow).Z) (Real.exp (-300)) := by
  have h := (pale (hn.1.1 i)).sub (pale OriginPad.mem).widen
  refine ⟨?_, h.macro, h.real⟩
  have := vert_liftQ.wOver ((vert_uppY .core).wOver (hn.2 i)).neg
  rw [map_sub, neg_sub, ← neg_sub_neg, map_sub] at this
  exact this

lemma shift : Shift fan (seed refRow) (seed (n .dry)) where
  calm x _ := by
    change Root.Calm (floor + x • (floor - floor)) _
    rw [sub_self, smul_zero, add_zero]
    exact calm
  silent := (graphMass (hn.1.1 _)).good.silent
  force := .zero
  area := (change hn .dry).mono (by tfast)
  diff := by
    change VPale _ (_ • (0 - (0 : V))) _
    rw [sub_zero, smul_zero]
    exact .axial (.mono .zero (by tfast))

omit [OriginPad] [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma fits : Fits (fun i => (seed (n i)).Z) Window.slope where
  bound := ⟨fun i => (pale (hn.1.1 i)).bound,
    by rw [diff_Z]; exact (pale hn.1.2).bound⟩
  good i := (graphMass (hn.1.1 i)).good

lemma cable : Cable fan (seeds n) (seed refRow) where
  toLicensed := (shift hn).licensed (anchor OriginPad.mem OriginPad.y_rate).licensed
  fixed _ := rfl
  zFits := (fits hn).mono (by tfast)
  fFits := Fits.zero.mono (by tfast)
  gFits := Fits.zero.mono (by tfast)

/-! ## The masked comparison -/

def screenPair (n : Duo Ypk) : Duo Slice := fun i => frame true (n i)

omit [OriginPad] in
lemma mask_close (i) :
    ‖(screenPair n i).k - (screenPair n .dry).k‖ ≤ thin := by
  have hd {w} : Direct true w := by intro h; cases h
  rcases World.dry_or_wet i with rfl | rfl
  · rw [sub_self, norm_zero]; tfast
  have b := IsTest.norm_le (X := V) (norm_nonneg P)
  have d : ‖duoDiff (fun i => (screenPair n i).k)‖ ≤ ‖P‖ :=
    duoDiff_mem (f := fun m => (frame true m).k)
      (domain_disk _) b.disk b.closed (.norm_le _)
      (fun _ hp hm => (arc hd hp hm).1.snd.fst) (fun _ => momentum hd)
      (hn.1.1 _) hn.1.2
  rw [← smul_duoDiff (fun i => (screenPair n i).k), norm_smul]
  cost_le [d]

lemma dry : pairState n .dry = frame false (n .dry) := by
  rw [pairState, (cable hn).dry, frame, blind_off]; rfl

lemma front (i) : Slice.Match (Column HarmonicTransfer.front) (pairState n i) (screenPair n i) := by
  refine (cable hn).unique (screenPair n) ⟨past_front, thick_column stable_front⟩
    ?_ (answers (μ := true) (fun h => by cases h) (hn.1.1 _)) (mask_close hn _) calm .refl
  rw [← pairState, dry hn]
  exact matches_frame past_front .rfl (μ := false) (μ' := true)
    (fun _ => rfl) (fun _ => rfl) (hn.1.1 .dry) (hn.1.1 .dry) (.refl _ _)

/-! ## Paired results and tail estimates -/

def full (n : Duo Ypk) := pack fan (seeds n)
def graphDuo (n : Duo Ypk) : Duo Qpkt := fun i => (seed (n i)).Y

lemma motion (i) : (full n i).Motion (graphDuo n i) := modelMotion ((cable hn).wet i _)

omit hn in
lemma rig : RigOn full ample := by
  intro p hp h
  apply Disc.pi
  intro i
  have a := Cable.arc (fun j => seed_disc (hp.apply j)) (fun x hx => cable (h x hx)) i
  exact disc_run a.solve a.perturbed.v

lemma admissible : Sharp.Admissible (graphDuo n) (full n) := by
  refine (cable hn).admissible pad free ?_ ?_
  · exact ((fits hn).mono (by tfast)).bound.diff
  · change ForceCost (duoGap⁻¹ • (0 - (0 : V))) _
    rw [sub_zero, smul_zero]
    intro z
    have h : 0 ≤ ‖P‖ ^ 2 * Real.exp 13 / Sharp.span z ^ 2 := by positivity
    exact ⟨WOver.zero.mono ⟨h, h, h⟩, WOver.zero.mono ⟨h, h, h⟩⟩

omit [OriginPad] in
lemma quiet : Sharp.Quiet {y | ‖1 - y‖ ≤ Wall.hrad (-0.008)} (graphDuo n) := by
  let s := {y : 𝓡 | ‖1 - y‖ ≤ Wall.hrad (-0.008)}
  refine ⟨padLevel, (calm.graph _).pale.macro, dt_level, dz_level, calm.sole_area.da_eq, ?_⟩
  have e : (fun i => graphDuo n i - padLevel) = (fun i => (seed (n i)).Z) :=
    funext fun _ => add_sub_cancel_left ..
  rw [e]
  have h {w n} (hn : n ∈ domain w) : WOver (seed n).Z tWeight (Sharp.face s)
      (.const (Real.exp (-0.007 * Ex.H))) :=
    (face_bound hn _).mono (by cost_le)
  exact ⟨fun i => h (hn.1.1 i), by rw [diff_Z]; exact h hn.1.2⟩

lemma load_face :
    DO (Sharp.load (graphDuo n) (full n)) rim (hrad (-0.002)) := by
  have hf : Sharp.Fast (full n .dry) := by
    rw [full, pack, (cable hn).dry]
    exact (cable hn).sharp_fast pad free rfl
  exact ((admissible hn).quiet (quiet hn) hf (motion hn _)).mono (by cost_le)

omit hn [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BaseLaw] [Reference] [OriginPad] in
lemma load_eq : (fun i => (full n i).load (n i)) = Sharp.load (graphDuo n) (full n) :=
  funext fun _ => by rw [Run.load, surf_eq]; rfl

omit hn

theorem tail : letI := paired; ModelTail := by
  let := paired
  have e (n) : model n = Sharp.load (graphDuo n) (full n) := load_eq
  refine ⟨?_, ?_, fun n hn => by rw [e]; exact load_face hn⟩
  all_goals
    intro n hn
    rw [e]
    apply load_bound (admissible hn)
    intro x hx
    change _ < ‖Frame.z x‖ at hx
    unfold Sharp.span; cost_le [hx]

theorem pairedLaw [s : Solver] [Spec] : letI := paired; PairedLaw := by
  have := Spec.eqn
  subst s
  let := solver
  let := paired
  refine ⟨?_, rig⟩
  intro n hn
  change FullRun n (full n)
  exact
    { good := fun i => modelGood ((cable hn).wet i univ)
      motion := fun i => by rw [surf_eq]; exact motion hn i
      load := by rw [load_eq]; exact load_coarse (admissible hn)
      front := fun i => run_match (front hn i)
      dry := congrArg Slice.run (dry hn)
      pure := fun h => by
        dsimp only [full, pack, pair, seeds]
        rw [h] }

end HarmonicTransfer.SpinPadding.Ideal

/-! ## Ideal steps -/

namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField HamiltonJacobi ElasticDrive Wall

/-
The direct model solver belongs low in the DAG; in particular
it must not assume a fixed `ElasticDrive.Reference`, Bed, Vacuum, etc.
The paired model solver needs a reference *row* to control the
nominal transport; this step is downstream of fixing an Engine origin
but precedes producing a full Engine solution or any Scene.
-/

theorem makeDirect :
    WStep (BaseLaw LayoutPktLaw LayoutBounds)
      (Pad.Solver Ideal.Spec : Pad.SolverLaw) := by
  filter_upwards
  intros
  let := Ideal.solver
  exact ⟨Ideal.solver, ⟨rfl⟩, Ideal.solverLaw⟩

theorem makePaired :
    WStep (BaseLaw LayoutPktLaw LayoutBounds
      Pad.OriginPad Ideal.Spec)
      (Pad.Paired Ideal.FullSpec ModelTail : Pad.PairedLaw) := by
  filter_upwards
  intros
  let := Ideal.paired
  exact ⟨Ideal.paired, ⟨rfl⟩, Ideal.tail, Ideal.pairedLaw⟩

end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
