module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.RIEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Climate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Trade
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Linker.Moment


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.StressInverse
open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Repinning.Fast StressInverse.Fast FastMatrix Matrix Matrix.Norms.Elementwise

/-!
## Probe through incidence

Through the pier we don't need to probe the ambient field: the incremental incident field
vanishes entirely on such times. On a clock day which crosses this
boundary, the movement price at one slice in fact suffices for all.
-/

section

variable [Scale]

lemma Post.same {L : MovingDomain.Ledger AsymptoticVector3}
    {f : Vec} {C : ℝ} {t s : 𝓡} {x : AsymptoticVector3}
    (h : Post L (1, 0) 1 f C) (k : L.OK) (hp : (t, x) ∈ L.dom) (hs : L.clock.same t s) :
    ‖f (s, x) - f (t, x)‖ ≤ ‖s - t‖ * C := by
  have mem : MapsTo (fun u => (u, x)) (uIcc t s) L.dom :=
    fun _ hu => k.mem hp (k.same_time hp (hs.uIcc hu))
  exact (h.loan.ni.comp (by fun_prop) mem).norm_sub_le (f' := fun u => MovingDomain.dot f (u, x))
    (fun _ hu => h.loan.filed.hasDerivAt k (mem (uIoo_subset_uIcc_self hu)))
    (fun _ hu => h.one_dot.bound (mem (uIoo_subset_uIcc_self hu)))

namespace ProbeBudget

open Repinning

variable [Params] [HarmonicTransfer.FarApart] [Return.Baseline] {d : ProbeBudget} {t s : 𝓡}

namespace World
variable (w : d.World)
include w

/-- Probe at ordinary resolution; spatial movement control at a single
late slice suffices as the day is narrow. -/
lemma day_probe (ht : t ∈ d.U) (hs : d.clock.same t s) (hp : d.pier ≤ s) :
    Probe (d.L.day t) d.Y d.tier.bill d.tier.G := by
  have r := w.ribbon.geometry t ht
  have ok := w.ok.day ht
  have post : Post (d.L.day t) (1, 0) 1 d.Y d.tier.G :=
    Post.make ok.sheet r.position ((one_mul d.tier.G).symm ▸ r.velocity)
  refine ⟨ok, by ratify d.tier [], by ratify d.tier [], fun u hu => ?_, post, ?_⟩
  · change _ * (d.clock.span u * _) < 1
    ratify d.tier [w.span hu]
  rintro ⟨u, x⟩ hu v hv
  have cap {q} (hq : q ∈ (d.L.day t).dom) : ‖d.L.cap q.1 v‖ ≤ 1 := by
    rwa [w.ok.cap_eq ht hq.2, ← w.ok.cap_eq ht hu.2]
  let f := dirDerivWithin univ (0, v) d.Y
  have fast : Post (d.L.day t) (1, 0) 1 f (d.tier.G * 1) :=
    post.dirDerivWithin_price ok.sheet zero_le_one fun a ha p h => .inr ⟨smul_zero _, by
      rw [Prod.smul_snd, (ok.linear (ok.time h)).map_smul, norm_smul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap h) (norm_nonneg _)) ha⟩
  have us : d.clock.same u s := (w.clock.same_iff ht hu.2).mpr hs
  have hx := ok.mem hu (ok.same_time hu us)
  have diff := fast.same ok hu us
  have bound : ‖f (s, x)‖ ≤ d.tier.bill⁻¹ := by
    rw [show f _ = _ from (MovingDomain.frame_mulVec (post.germ hx) v).symm]
    exact w.look.shift _ hx.1 hp v (cap hx)
  rw [show dirDerivWithin univ (0, v) d.Y (u, x) = f
    (s, x) - (f (s, x) - f (u, x)) by rw [sub_sub_cancel]]
  have span := us.trans (w.span (w.time hu.1))
  ratify d.tier [bound, diff, span]

omit [HarmonicTransfer.FarApart] in
lemma in_region : MapsTo (MovingDomain.along d.Y) d.D region :=
  fun _ hp => (w.look.safe _ hp).in_region (w.timing.hours (w.time hp))

variable {B : Vec} {P : ℝ}

private lemma over_day (q : Probe (d.L.day t) d.Y d.tier.bill d.tier.G)
    (h : Over d.dial region B P) (hP : 0 ≤ P)
    (vs : List AsymptoticVector3) (small : ∀ v ∈ vs, ‖v‖ ≤ leeway) :
    MovingDomain.LineExtensionBound (d.L.day t)
      (fun p => cds univ vs (MovingDomain.freeze B p.1) (d.Y p)) P :=
  h.lineExtensionBound_cds hP region_open q.ok (fun _ _ => Subset.rfl) q.post.loan.ni
    (fun _ hp => w.in_region hp.1) (fun r => by
      obtain ⟨a, ha, k⟩ := q.ray_shift r
      exact k.mono (by ratify d.tier [ha])) small

private lemma spatial_day (q : Probe (d.L.day t) d.Y d.tier.bill d.tier.G)
    (h : Over d.dial region B P) (hP : 0 ≤ P) (v : AsymptoticVector3) (hv : ‖v‖ ≤ 1) :
    MovingDomain.LineExtensionBound (d.L.day t)
      (fun p => dirDerivWithin univ (0, v) B (MovingDomain.along d.Y p)) (d.tier.G * P) := by
  let r := Geo.rod d.tier.G
  have hr : ‖r‖ = d.tier.G := Geo.norm_rod (Real.exp_pos _)
  have hz : r ≠ 0 := norm_pos_iff.mp (hr.symm ▸ Real.exp_pos _)
  have sm : ‖r⁻¹ • v‖ ≤ leeway := by
    rw [norm_smul, norm_inv, hr]
    ratify d.tier [hv]
  have l := w.over_day q h hP [r⁻¹ • v] (by simpa)
  refine (((LineExtensionBound.const _ r).smul l).mono (by rw [hr])).congr fun p hp => ?_
  have g := h.reg.regAt (region_open.mem_nhds (w.in_region hp.1))
  beta_reduce
  rw [cds_singleton]
  change _ = r • dirDerivWithin _ _ (MovingDomain.freeze B (MovingDomain.along d.Y p).1)
    (MovingDomain.along d.Y p).2
  rw [MovingDomain.dirDerivWithin_freeze g]
  rw [show dirDerivWithin _ _ _ _ = _ from
    (label_linear (f := B) _).map_smul r⁻¹ v, smul_inv_smul₀ hz]

/-- Pull an ambient field through the placement. Think increments: require
that they vanish on the placement before the pier. -/
lemma through (h : Over d.dial region B P) (hP : 0 ≤ P)
    (mute : ∀ p ∈ d.D, p.1 < d.pier → B (MovingDomain.along d.Y p) = 0) :
    Sent (Over d.dial region (MovingDomain.dot B) P) d.L
      (B ∘ MovingDomain.along d.Y) (d.tier.G ^ 2 * P) := by
  apply w.sent_days (h.reg.comp w.move.reg_along w.in_region)
  intro t ht
  by_cases cross : ∃ s, d.clock.same t s ∧ d.pier ≤ s
  · obtain ⟨_, hs, hp⟩ := cross
    have q := w.day_probe ht hs hp
    apply Sent.make q.ok.sheet ((w.over_day q h hP [] (by simp)).mono (by ratify d.tier [hP]))
    intro wind
    have vel := q.post.one_dot.moving_of_linear (fun _ _ => label_linear _) (w.spatial_day q h hP)
    refine (((w.over_day q wind hP [] (by simp)).add vel).mono
      (by ratify d.tier [hP])).congr fun p hp => ?_
    have g := h.reg.regAt (region_open.mem_nhds (w.in_region hp.1))
    exact (MovingDomain.dot_comp g (q.post.germ hp)).trans (by rw [MovingDomain.frame_mulVec g]; rfl)
  · exact (Sent.zero.mono (by positivity)).congr (w.ok.day ht).sheet.open_dom fun _ hp =>
      mute _ hp.1 (lt_of_not_ge fun k => cross ⟨_, hp.2, k⟩)

end World
end ProbeBudget

end

/-!
## Prices and sales with histories

Pin lets through incidences avoid deep costs. In particular to pay for
them as part of a pose, ordinary history prices suffice (no star/disk
price). Here a clean separation of exterior,
regular and re-pin actions; the last one sees neither the through
incidence, nor (by time support) the regular readback.
-/

namespace ProbeBudget
open Repinning Ports
variable [Scale] [Params] (d : ProbeBudget)

/-- Through regular field. -/
def breeze (h : Line) (p : ST) := Slot.regField (h p.1) (d.Y p)

/-- Through singular field (already at parent clock). -/
def gust (z : Line) (p : ST) := Slot.singFieldR p.1 (z p.1) (d.Y p)

/-- From exterior history on child clock. -/
abbrev gale (j : Line) := d.gust (child j)

variable {d}

lemma Timing.pin (k : d.Timing) {t} (ht : t ∈ d.U) (he : t ≤ d.pier) : t ∈ d.dial.pin :=
  ⟨(k.lateStart _ ht).trans' (by norm_num), he⟩

lemma Timing.pier_lt (k : d.Timing) : d.pier < 0.4 := k.pier_act.trans_le k.endAct

lemma Timing.pier_one (k : d.Timing) : d.pier < 1 := k.pier_lt.trans (by norm_num)

open TwoRegionControl

lemma repin_support {r} (h : Repin r) : Function.support r ⊆ Ioo tEnter tBack := by
  intro t ht
  rcases h ht with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact ⟨lo, hi.trans (turn_lt_back.trans' (by norm_num [tUnpack, tTurn]))⟩
  · exact ⟨lo.trans' (by norm_num [tEnter, tReset]), hi⟩

variable [HarmCol] {h j : Line}

lemma gale_before (d : ProbeBudget) (j : Line) {p : ST} (hp : p.1 < 1) : d.gale j p = 0 := by
  rw [gale, gust, child, ite_eq_right hp.not_ge, Slot.singFieldR_zero]; rfl

lemma turn_breeze_zero (d : ProbeBudget) : d.turn (d.breeze 0) = 0 := by
  funext p
  rw [turn, breeze, Pi.zero_apply, Slot.regField_zero,
    Pi.zero_apply, Matrix.mulVec_zero]
  rfl

lemma Climate.breeze_before (c : d.Climate) (mute : EqOn h 0 d.dial.pin) (p : ST)
    (hp : p ∈ d.D) (he : p.1 ≤ d.pier) : d.breeze h p = 0 := by
  rw [breeze, mute (c.timing.pin (c.time hp) he), Pi.zero_apply, Slot.regField_zero]
  rfl

variable [Return.Baseline] [HarmonicTransfer.FarApart]

namespace World
variable (w : d.World) {P : ℝ}
include w

lemma breeze (hh : MovingDomain.PathExtensionBound d.dial.clock h P) (mute : EqOn h 0 d.dial.pin) :
    Post d.L (1, 0) 1 (d.breeze h) (d.tier.G ^ 2 * (Return.fee 299 * P)) := by
  have f := (regular_sky w.timing.dial hh).region w.timing.dial
  exact (w.through f.over (by ratify d.tier [hh.val.nonneg])
    (fun _ hp he => w.breeze_before mute _ hp he.le)).post f.wind

lemma gale (hj : MovingDomain.PathExtensionBound d.dial.clock j P) (mute : Mute j startup) :
    Post d.L (1, 0) 1 (d.gale j) (d.tier.G ^ 2 * (Return.fee 299 * P)) := by
  have f := (exterior_sky w.timing.dial hj mute).region w.timing.dial
  exact (w.through f.over (by ratify d.tier [hj.val.nonneg])
    (fun p _ he => d.gale_before _ (p := p) (he.trans w.timing.pier_one))).post f.wind

open Slot

lemma gust (hj : MovingDomain.LineExtensionBound d.dial.clock j P) (mute : Mute j (phi startup)) :
    MovingDomain.LineExtensionBound d.L (d.gust j) (d.tier.G ^ 2 * (Return.fee 299 * P)) := by
  refine (w.through (weak_over w.timing.dial hj mute) (by ratify d.tier [hj.nonneg]) ?_).loan
  intro p hp he
  change d.gust j p = 0
  have le : 1 ≤ phi startup := phi_zero.symm.trans_le (phi_mono startup_pos.le)
  rw [ProbeBudget.gust, mute _ (w.timing.hours (w.time hp))
    ((he.trans w.timing.pier_one).le.trans le),
    singFieldR_zero]
  rfl

end World

namespace Broker

variable [NearlyInternal.ColKernelTheory] [HarmFrame] {G : Type} [AddCommGroup G] (b : d.Broker G)

private lemma air {r : Line} {e : Clip} (cost : d.dues (r, h, j, e))
    (pin : EqOn h r d.dial.pin) :
    b.raw (-d.turn (d.incident (r, h, j, e))) +
      (b.repin r + (b.inward (h - hours.indicator (Ports.inward h)) +
        (b.outward (j - hours.indicator (Ports.outward j)) +
        b.clip (e - Clip.trim (regClip h))))) = 0 := by
  have w := b.world
  have hp : Pin d.dial (r, h, j, e) := pin
  have off p (hm : p ∈ d.D) (he : p.1 ≤ d.pier) : d.incident (r, h, j, e) p = 0 := by
    rw [incident, hp.incident_eq_zero (w.timing.pin (w.time hm) he) (he.trans_lt w.timing.pier_one)]
    rfl
  have f := cost.fair w.timing.dial
  have l := w.through f.over (by ratify d.tier []) fun p hm he => off p hm he.le
  have k := b.incident_pose cost hp ⟨l.loan.mono (by ratify d.tier []), w.starry_zero off⟩
    (f.allowed w.move.toTravel region_open w.in_region)
  rw [b.split] at k
  exact k

private lemma front {r : Line} {e : Clip}
    (rfee : PinFee d.dial r d.tier.repin)
    (hh : MovingDomain.PathExtensionBound d.dial.clock h d.tier.issue)
    (trim : hours.indicator h = h) (pin : EqOn h r d.dial.pin)
    (fee : Repinning.Small e d.tier.diagnose) (cut : e.trim = e) :
    b.raw (-d.turn (d.breeze (h - r))) +
      (b.repin r + (b.inward (h - hours.indicator (Ports.inward h)) +
        b.clip (e - Clip.trim (regClip h)))) = 0 := by
  have ci : d.incident (r, h, 0, e) = d.breeze (h - r) := by
    funext p
    change Ports.incident (h - r) 0 _ _ = _
    rw [Ports.incident, exterior_zero, Pi.zero_apply, add_zero]
    rfl
  have z := b.office.money0.dues.bill
  have k := b.air (j := 0) (e := e) ⟨rfee, ⟨Prod.ext trim
    (Prod.ext (indicator_zero _ _) cut), hh, z.j, z.mute, fee⟩⟩ pin
  rwa [ci, outward_zero, indicator_zero', sub_zero, map_zero, zero_add] at k

lemma clip_sale {e} (fee : Repinning.Small e d.tier.diagnose) (cut : e.trim = e) :
    b.clip e = 0 := by
  have z := b.office.money0.dues
  have k := b.front (r := 0) (h := 0) z.r z.bill.h (indicator_zero _ _) (eqOn_refl _ _) fee cut
  rwa [sub_zero, turn_breeze_zero, neg_zero, b.raw_zero, inward_zero, indicator_zero', sub_zero,
    regClip_zero, Clip.trim_zero, sub_zero, map_zero, map_zero, zero_add, zero_add, zero_add] at k

lemma breeze_sale [Repinning.Base] [Repinning.Profile]
    (hh : MovingDomain.PathExtensionBound d.dial.clock h d.tier.diagnose)
    (trim : hours.indicator h = h) (pin : EqOn h 0 d.dial.pin) :
    b.raw (-d.turn (d.breeze h)) + b.inward (h - hours.indicator (Ports.inward h)) = 0 := by
  have k := b.front (r := 0) b.office.money0.dues.r (hh.mono (by ratify d.tier []))
    trim pin (Profile.small_reg hh.val).trim (Clip.trim_twice _)
  rwa [sub_zero, sub_self, map_zero, map_zero, zero_add, add_zero] at k

lemma gale_sale (hj : MovingDomain.PathExtensionBound d.dial.clock j d.tier.issue)
    (trim : hours.indicator j = j) (mute : Mute j startup) :
    b.raw (-d.turn (d.gale j)) + b.outward (j - hours.indicator (Ports.outward j)) = 0 := by
  have ci : d.incident (0, 0, j, 0) = d.gale j := by
    funext p
    change Ports.incident (0 - 0) j _ _ = _
    rw [sub_zero, Ports.incident, Pi.zero_apply, Slot.regField_zero, zero_add]; rfl
  have z := b.office.money0.dues
  have k := b.air (r := 0) (h := 0) (j := j) (e := 0)
    ⟨z.r, ⟨Prod.ext (indicator_zero _ _) (Prod.ext trim Clip.trim_zero),
      z.bill.h, hj, mute, z.bill.small⟩⟩ (eqOn_refl _ _)
  rwa [ci, inward_zero, indicator_zero', sub_zero, regClip_zero, Clip.trim_zero, sub_zero, map_zero,
    map_zero, map_zero, zero_add, zero_add, add_zero] at k

/-- Use matching inward history. No incidence; no clip or inward
readback as the release is confined between enter and back. -/
lemma repin_sale {r} (fee : PinFee d.dial r d.tier.repin) :
    b.repin r + b.inward r = 0 := by
  have late {t} (ht : tBack ≤ t) : r t = 0 := by_contra fun h =>
    ht.not_gt (repin_support fee.repin h).2
  have early {t} (ht : t ≤ tEnter) : r t = 0 := by_contra fun h =>
    ht.not_gt (repin_support fee.repin h).1
  have clip : Clip.trim (regClip r) = 0 := by
    refine Prod.ext (trimWind_zero _ _) (Prod.ext
      ((trimWind_congr ?_).trans (trimWind_zero _ _))
      ((trimWind_congr ?_).trans (trimWind_zero _ _)))
    · intro t ht x _
      change Slot.regField (r t) x = _
      rw [late ht.1, Slot.regField_zero]; rfl
    · intro t ht x _
      change Slot.regField (r t) x = _
      rw [early ht.2, Slot.regField_zero]; rfl
  have inward : hours.indicator (Ports.inward r) = 0 := by
    have z : hours.indicator (Ports.inward 0) = 0 := by rw [inward_zero, indicator_zero']
    refine (indicator_congr fun t ht => ?_).trans z
    have he := ExposureLaw.later (ExposureLaw.phi ⟨t, ht, rfl⟩)
    have w := b.world
    have back := w.look.back.trans_lt w.timing.pier_lt
    rw [Ports.inward, late ((back.trans (by norm_num)).trans he).le]
    rfl
  have k := b.front (e := 0) fee
    (fee.hist.toPathExtensionBound.mono (by ratify d.tier [])) fee.repin.trim
    (eqOn_refl _ _) b.office.money0.dues.bill.small Clip.trim_zero
  rwa [sub_self, turn_breeze_zero, neg_zero, b.raw_zero, clip, sub_zero, inward, sub_zero,
    map_zero, add_zero, zero_add] at k

end Broker
end ProbeBudget

/-!
## Closing-area primitives

Fix a late station. After activation, we use fields in its core.

* Draft = force with negative price as in `Letter`, supported late.
  In particular paid through a time derivative (weakening its rate
  to flick). Stock: actual positive-order price on days, not
  necessarily late; if late, gives draft by tender.
* Pulse = late impulse paid even to second order. Then the delivered
  force is a draft; the impulse itself has a negative price too.
-/

namespace ProbeBudget
open Moments
variable [Scale] [Params]

section

/-- W beyond dot; no dot needed for its mean estimate. -/
def rebate (d : ProbeBudget) (m : Vec) : Vec :=
  (fun p => (d.A p)ᵀ *ᵥ m p) - d.turn (d.light m)

omit [Params] in
lemma rebate_eq (d : ProbeBudget) (m : Vec) :
    d.gives m = MovingDomain.dot m + d.rebate m :=
  funext fun _ => add_sub_assoc ..

variable {d : ProbeBudget} {m : Vec} {t : 𝓡}

lemma Climate.light_chart (c : d.Climate) (ht : t ∈ d.days) (m x) :
    d.light m (t, x) = NearlyInternal.cLeray (MovingDomain.put d.omega (MovingDomain.freeze d.Y t)
      (MovingDomain.freeze m t)) (MovingDomain.freeze d.Y t x) := by
  rw [light_at, showAt, (c.layout.omega _ ht).1]

variable [NearlyInternal.ColKernelTheory]

lemma Climate.rebate_zero (c : d.Climate) (he : ∀ y ∈ MovingDomain.fibre d.D t, m (t, y) = 0)
    {x} (hx : (t, x) ∈ d.D) : d.rebate m (t, x) = 0 := by
  rw [rebate, Pi.sub_apply, turn, he x hx, c.light_zero he, Matrix.mulVec_zero,
    Matrix.mulVec_zero, sub_self]

variable [HarmonicTransfer.FarApart]

lemma Climate.light_post (c : d.Climate) (h : Linker.Parcel d m) {C}
    (p : Post d.journal (1, 0) 1 m C) :
    Post d.journal (1, 0) 1 (d.light m) (d.tier.G * C) := by
  have a := Linker.cargo_post c .journal le_rfl h p MovingDomain.door_cLeray.cargo
  rw [pow_one] at a
  exact a.congr c.open_yard.isOpen fun x hx => c.light_chart hx.1 m x.2

end

lemma total_add {d : ProbeBudget} {f g : Vec} (c : d.Climate) (h : Linker.Parcel d f)
    (k : Linker.Parcel d g) {t} (ht : t ∈ d.days) :
    d.total (f + g) t = d.total f t + d.total g t := by
  have a : Linker.Parcel d (fun p => f p + g p) := ⟨h.reg.add k.reg, h.inside.add k.inside⟩
  refine (a.total c ht).symm.trans ?_
  rw [Linker.send_add, ← h.total c ht, ← k.total c ht]
  exact spaceIntegral_add (h.spaceable c ht) (k.spaceable c ht)

variable [Return.Baseline]

/-- A choice of core etc. -/
structure Dock (d : ProbeBudget) where
  world : d.World
  core : Set AsymptoticVector3
  inner : Profile
  cover : Profile
  center : 𝓡 → AsymptoticVector3
  width : 𝓡 → ℝ
  background : Ports.Line
  singular : Ports.Line
  station : d.Station core inner cover center width background singular

variable {d : ProbeBudget}
namespace Dock
variable (e : d.Dock)

abbrev zone := d.late ×ˢ e.core

/-- Late core draft; `Letter` covers the active yard, `early` the rest. -/
structure Draft (f : Vec) (C : ℝ) : Prop extends d.Letter e.core f C where
  early : ∀ p ∈ d.D, p.1 ∉ d.active → f p = 0

/-- Impulse paid through a second time derivative with flick surcharge. -/
structure Pulse (m : Vec) (C : ℝ) : Prop extends Courier d.L (1, 0) d.tier.flick m C where
  inside : MovingDomain.Inside d.D e.zone m

abbrev climate := e.world.toClimate

lemma floor : e.zone ⊆ d.floor := prod_mono_right e.station.core_subset

lemma complement : IsOpen (d.D \ e.zone) :=
  e.world.op.isOpen.sdiff (closed_county e.station.closed)

variable {e} {f g m : Vec} {C A : ℝ}

lemma early (hi : MovingDomain.Inside d.D e.zone f) (p)
    (hp : p ∈ d.D) (he : p.1 ∉ d.active) : f p = 0 :=
  hi.eq_zero hp fun h => he (late_active h.1)

namespace Draft

lemma zone (h : e.Draft f C) : MovingDomain.Inside d.D e.zone f := fun _ hp hn =>
  h.inside (e.world.yard_mem hp (by_contra fun he => hn (h.early _ hp he))) hn

lemma mono (h : e.Draft f C) (hle : C ≤ A) : e.Draft f A :=
  { h with
    loan := h.loan.mono (mul_le_mul_of_nonneg_left hle d.tier.H_pos.le)
    weak := by
      obtain ⟨n, r, k, hn, hr, i, j⟩ := h.weak
      exact ⟨n, r, k, hn.mono hle, hr.mono hle, i, j⟩ }

lemma sub (h : e.Draft f C) (k : e.Draft g C) : e.Draft (f - g) C := by
  obtain ⟨n, r, a, hn, hr, i, j⟩ := h.weak
  obtain ⟨u, v, b, hu, hv, s, t⟩ := k.weak
  refine ⟨⟨h.loan.sub_same k.loan, h.inside.sub k.inside,
    n - u, r - v, ?_, (hn.sub hu).mono (max_le le_rfl le_rfl),
    (hr.sub hv).mono (max_le le_rfl le_rfl), i.sub s, j.sub t⟩, Dock.early (h.zone.sub k.zone)⟩
  intro p hp
  rw [Pi.sub_apply, a hp, b hp]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [show MovingDomain.sdivY d.Y (r - v) p = _ from MovingDomain.sdivY_sub
    (hr.germ hp) (hv.germ hp), add_sub_add_comm]

variable [HarmonicTransfer.FarApart]

lemma reg (h : e.Draft f C) : RegularOn f d.D :=
  (e.world.lineExtensionBound_of_journal h.loan h.zone).reg e.world.sheet

lemma parcel (h : e.Draft f C) : Linker.Parcel d f :=
  Linker.parcel_letter e.climate h.toLetter e.station.core_subset

lemma post (h : e.Draft f C) :
    Post d.sundial 1 d.tier.flick (d.total f) (d.tier.G ^ 3 * C) := by
  obtain ⟨n, r, k, hn, hr, i, j⟩ := h.weak
  have pn := Linker.pack_parcel e.climate e.station.core_subset hn.loan i
  have pr := Linker.pack_parcel e.climate e.station.core_subset hr.loan j
  exact (e.world.post_total hn pn.inside).congr e.world.open_days.isOpen fun _ ht =>
    Linker.effect_mean e.climate ht pn pr k h.parcel

end Draft

lemma draft_negative [HarmonicTransfer.FarApart] (h : d.Negative True e.zone C f) :
    e.Draft f (d.tier.G ^ 2 * C) :=
  ⟨h.letter e.climate e.station.closed, early (h.inside e.complement)⟩

/-- Core stock on active days: positive-order price, with support.
No information off active days; with rate ≤ flick, adding lateness makes a draft. -/
structure Stock (e : d.Dock) (r : ℝ) (f : Vec) (C : ℝ) : Prop where
  price : Post d.journal (1, 0) r f C
  area : MovingDomain.Inside d.yard (d.days ×ˢ e.core) f

lemma Stock.of_post {r} (p : Post d.L (1, 0) r f C) (hi : MovingDomain.Inside d.D e.zone f) :
    e.Stock r f C :=
  ⟨p.restrict e.world.journal_sub,
    fun _ hp ne => ⟨hp.1, (hi (e.world.yard_sub hp) ne).2⟩⟩

lemma skew (e : d.Dock) : MovingDomain.Inside d.yard (d.days ×ˢ e.core) d.B := by
  intro p hp ne
  refine ⟨hp.1, (e.station.velocity _ hp.1).inside hp.2 ?_⟩
  exact fun he => ne (sub_eq_zero.mpr ((axial_eq_zero (d.A p)).mp he))

lemma behind (e : d.Dock) : d.Behind .feedback e.core :=
  ⟨e.station.closed,
    fun _ hp he hn => (e.skew (e.world.yard_mem hp (late_active he)) hn).2⟩

lemma turn_area (e : d.Dock) (v : Vec) : MovingDomain.Inside d.yard (d.days ×ˢ e.core) (d.turn v) :=
  e.skew.of_imp fun _ _ k => by rw [ProbeBudget.turn, k, Matrix.zero_mulVec]

lemma turn_stock (e : d.Dock) {v : Vec} (hv : Post d.journal (1, 0) 1 v C) :
    e.Stock 1 (d.turn v) (d.tier.G * C) :=
  ⟨(e.world.skew_post.restrict e.world.journal_sub).mulVec hv, e.turn_area v⟩

namespace Pulse

lemma base (h : e.Pulse m C) : e.Stock 1 m C :=
  .of_post h.post h.inside

lemma dot_stock (h : e.Pulse m C) : e.Stock d.tier.flick (MovingDomain.dot m) C :=
  .of_post h.dot (h.inside.cd e.complement _)

end Pulse

variable [HarmonicTransfer.FarApart]

lemma Stock.tender (h : e.Stock d.tier.flick f C)
    (hz : ∀ p ∈ d.D, p.1 ∉ d.late → f p = 0) :
    e.Draft f C :=
  let p := h.price
  let i : MovingDomain.Inside d.yard e.zone f := fun _ hp ne =>
    ⟨by_contra fun early => ne (hz _ (e.world.yard_sub hp) early), (h.area hp ne).2⟩
  ⟨⟨p.loan.mono (by ratify d.tier [p.nonneg]), i,
    f, fun _ => 0, fun _ _ => by rw [Pi.add_apply, MovingDomain.sdivY_const, add_zero],
    p, Post.zero.mono p.nonneg, i, Inside.zero⟩,
    fun _ hp ha => hz _ hp fun h => ha (late_active h)⟩

lemma Stock.parcel {r} (h : e.Stock r f C) : Linker.Parcel d f :=
  Linker.pack_parcel e.climate e.station.core_subset h.price.loan h.area

lemma turn (e : d.Dock) {v : Vec}
    (hv : Post d.L (1, 0) 1 v C)
    (support : ∀ p ∈ d.D, p.1 ∉ d.late → v p = 0) :
    e.Draft (d.turn v) (d.tier.G * C) := by
  have a := e.turn_stock (hv.restrict e.world.journal_sub)
  apply Stock.tender ⟨a.price.rate (by ratify d.tier []), a.area⟩
  intro p hp he
  rw [ProbeBudget.turn, support _ hp he, Matrix.mulVec_zero]

lemma Stock.rebate [NearlyInternal.ColKernelTheory] (h : e.Stock 1 m C) :
    e.Stock 1 (d.rebate m) (d.tier.G ^ 2 * C) := by
  have a := (e.world.strain_post.restrict e.world.journal_sub).transpose.mulVec h.price
  have b := e.turn_stock (e.climate.light_post h.parcel h.price)
  refine ⟨(a.sub b.price).mono (by ratify d.tier [h.price.nonneg]), Inside.sub ?_ b.area⟩
  exact h.area.of_imp fun _ _ k => by rw [k, Matrix.mulVec_zero]

namespace Pulse

lemma negative (h : e.Pulse m C) : d.Negative True e.zone C m :=
  Tone.dirt e.climate
    ((e.world.roof (h.inside.weaken e.floor)).weaken inter_subset_left)
    h.inside h.post.sent

lemma gives [NearlyInternal.ColKernelTheory] (h : e.Pulse m C) :
    e.Draft (d.gives m) (d.tier.G ^ 2 * C) := by
  have a := h.dot_stock
  have b := h.base.rebate
  rw [rebate_eq]
  refine Stock.tender
    ⟨(a.price.mono (by ratify d.tier [a.price.nonneg])).add_same
      (b.price.rate (by ratify d.tier [])), a.area.add b.area⟩ ?_
  rintro ⟨t, x⟩ hp he
  have hd : MovingDomain.dot m (t, x) = 0 := (h.inside.cd e.complement _).eq_zero hp fun k => he k.1
  rw [Pi.add_apply, hd, zero_add]
  exact e.climate.rebate_zero (fun _ hy => h.inside.eq_zero hy fun k => he k.1) hp

end Pulse

/-- Make a late pulse from local data. -/
lemma extend (e : d.Dock)
    (hi : MovingDomain.Inside d.yard e.zone m)
    (h : Courier d.journal (1, 0) d.tier.flick m C) :
    e.Pulse (d.yard.indicator m) C := by
  have o := e.world.open_yard.isOpen
  have i : MovingDomain.Inside d.D e.zone (d.yard.indicator m) := by
    intro z _ hn
    have hz : z ∈ d.yard := by_contra fun k => hn (indicator_of_notMem k _)
    rw [indicator_of_mem hz] at hn
    exact hi hz hn
  have he : EqOn (d.yard.indicator m) m d.yard := fun _ hz => indicator_of_mem hz _
  refine ⟨⟨e.world.post_of_journal (h.post.congr o he) i,
    e.world.post_of_journal (h.dot.congr o ?_) (i.cd e.complement _)⟩, i⟩
  exact fun _ hz => MovingDomain.dirDerivWithin_congr (he.eventuallyEq_of_mem (o.mem_nhds hz)) _

end Dock

section High

variable {m : Vec}

/-- Zero before 1. -/
def Quiet (d : ProbeBudget) (m : Vec) := ∀ p ∈ d.D, p.1 < 1 → m p = 0

open Filter Topology

omit [Return.Baseline] in
lemma Quiet.one (h : d.Quiet m) (c : d.Climate) (hr : RegularOn m d.D)
    {p} (hp : p ∈ d.D) (ht : p.1 ≤ 1) : m p = 0 := by
  have n := c.op.isOpen.mem_nhds hp
  have hz : Tendsto (fun t => (t, p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have cl : p.1 ∈ closure (Iio (1 : 𝓡)) := by rwa [closure_Iio]
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.mp cl).and_eventually (hz.eventually n)).mono
      fun _ k => h _ k.2 k.1)
    ((hr.regAt n).diff.continuousAt.tendsto.comp hz)

omit [Return.Baseline] in
lemma Quiet.gives [NearlyInternal.ColKernelTheory]
    (h : d.Quiet m) (c : d.Climate) : d.Quiet (d.gives m) := by
  intro p hp ht
  have ev : m =ᶠ[𝓝 p] 0 := (Filter.eventuallyEq_of_mem
    (inter_mem (c.op.isOpen.mem_nhds hp) (continuousAt_fst.eventually (gt_mem_nhds ht)))
    (fun _ hz => h _ hz.1 hz.2))
  rw [rebate_eq, Pi.add_apply]
  have hz : d.rebate m p = 0 := c.rebate_zero (fun _ hx => h _ hx ht) hp
  rw [hz, add_zero]
  exact cds_zero_near ev [(1, 0)]

open Repinning

variable [NearlyInternal.ColKernelTheory]

lemma World.diagnostic (w : d.World) (hr : RegularOn m d.D)
    (q : d.Quiet m) : (d.charge m).2.2 = 0 := by
  have hz t (ht : t ≤ 1) := w.export_zero (t := t)
    (fun _ hx => q.one w.toClimate hr hx ht)
  rw [charge, emit_clip]
  refine Prod.ext ((trimWind_congr ?_).trans (trimWind_zero _ _))
    (Prod.ext ((trimWind_congr ?_).trans (trimWind_zero _ _)) (trimWind_zero _ _))
  · intro t ht x _
    dsimp only
    rw [side, hz t (ht.2.trans (w.look.back.trans w.timing.pier_one.le)),
      Pi.zero_apply, smul_zero]
    rfl
  · intro t ht x _
    dsimp only
    rw [hz t ht.2]
    rfl

end High

namespace Broker

open Repinning

variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] [AwakeAPI]
  [HarmFrame] [HarmCol] [Exposures]
variable {G : Type} [AddCommGroup G] (b : d.Broker G)
  {m : Vec} {C : ℝ}

lemma impulse {J X} (alpha : d.Alpha X 1) (starts : d.Floats X m)
    (h : d.Negative True J C m)
    (pay : C ≤ d.tier.storm 95) (low : C ≤ d.tier.mist 95 ∨ d.Quiet m) :
    b.raw (d.gives m) + b.circle X =
      b.inward (d.charge m).1 + b.outward (d.charge m).2.1 := by
  have c := b.world.toClimate
  have ship := h.ship c
  have src : Source d.D d.K m := ⟨ship.reg c, ship.inside⟩
  have speed : d.Speed (d.light m) 1 :=
    ⟨(ship.light_bill c (h.loan c)).mono (by ratify d.tier [pay]), (ship.light_glass c).lit⟩
  have diag : b.clip (d.charge m).2.2 = 0 := by
    rcases low with p | q
    · have k := (h.exposed b.world).cash
      exact b.clip_sale (k.small.mono (by ratify d.tier [p])) (congrArg (fun x => x.2.2) k.trim)
    · rw [b.world.diagnostic src.reg q, map_zero]
  rw [b.impulse_pose alpha starts src speed, b.split, diag, add_zero]

lemma pulse {e : d.Dock} (h : e.Pulse m C)
    (pay : C ≤ d.tier.storm 95) (low : C ≤ d.tier.mist 95 ∨ d.Quiet m) :
    b.raw (d.gives m) = b.inward (d.charge m).1 + b.outward (d.charge m).2.1 := by
  have z := b.office.money0
  have f := (h.negative.ship e.climate).empty_float e.climate z.height
    (fun _ hx => Dock.early h.inside _ hx e.world.launch_early)
  rw [← b.impulse (X := 0) z.alpha f h.negative pay low, b.circle_zero, add_zero]

end Broker
end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
