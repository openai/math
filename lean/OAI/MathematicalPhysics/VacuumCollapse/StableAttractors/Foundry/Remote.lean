module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRelease
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.LabCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Crate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker.Axis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationNearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Imposing moments remotely (Remote)

Implementation behind `Specs`; proves `remote`.

* `Crate`: pure profile argument. Take n further primitives from
  −∞; cutting off at a far positive echo distance
  and differentiating back gives the desired moment change. In
  longitudinally rescaled coordinates this change has smooth
  shape up to reciprocal distance zero. So after shrinking to
  unit distance it's tiny through high order (only small
  angular costs).
* `Hold.compare`: a late profile difference is invisible to
  seam membership on the wedge deck: cusp difference vanishes
  there near the focus and is otherwise smooth. So exact
  matching of nearby nonlinear branches on the deck follows by
  uniqueness at common feed.
* `Hold.response`: to see that this protects linear responses
  too, differentiate a stable branch with arbitrary external
  profile variation. This avoids a separate linearized cusp
  vanishing argument.
* `Rewrite`: literal change of echo representation affects no
  message, so changing just the profile works.
* `Hold.install`: deform by a small correction,
  change echo, get agreement with the old station. The horizon
  interior included by the deck suffices to conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl

variable {c : Source.Config}

open scoped Source.Config

open Wedge Aug
variable [c.Ready]

namespace Hold
open StableAttractors.Extensions
open scoped Est Price

open Source
variable {S : Station c}

/-! ## Center smoothness -/

theorem center_reg (hs : S.Good) (t : ℝ) :
    CAt ⊤ (fun s => S.orbit.g (S.orbit.ray s)) t := by
  obtain ⟨D, hd, -⟩ := hs.exists_deck
  change CAt _ (fun s => S.orbit.G (X.cons s focus)) _
  rw [← hd.sound.center]
  exact Marker.axis_reg hd.sound hd.smooth.smooth
    (fun s _ => (hs.solves.G_reg _ (hd.sound.axis_mem_wedge s).1.1).continuousAt) univ_mem

/-! ## Seams on the deck -/

/-- Shrink domain, overwrite profile. This doesn't change the equations
themselves, only the seam condition. -/
def play (D : Set (X 4)) (S : Station c) (φ : Profile) : Play c :=
  {S.orbit.crop D with feed := (S.v, φ, 0)}

variable {φ : Profile}

omit [c.Ready] in
theorem solves {D : Set (X 4)} (hd : D ⊆ tube 1) (hs : S.Good) (φ : Profile) :
    (play D S φ).Solves :=
  Play.Crop.solves_profile (p := S.orbit) hd hs.solves φ

/-- Profile-sensitive term in the seam condition, linear in the profile. -/
def spike (S : Station c) (φ : Profile) (x : X 4) : ER.Ten ℝ :=
  cusp (S.orbit.g (S.orbit.ray (x 0))) (S.orbit.slots (x 0)) S.v S.L
    (fun _ => φ) (x 0) (X.tail x)

theorem spike_reg (hs : S.Good) (hφ : Source.Valid φ)
    {x : X 4} {k : ℕ} (hk : X.tail x = focus → k < m S.v) :
    CAt k (spike S φ) x := by
  obtain ⟨D, hd, -⟩ := hs.exists_deck
  unfold spike
  refine cusp_reg (p := x) ?_ ?_ hs.source hs.pos hk ?_ ?_ contDiffAt_const contDiffAt_const
    (hφ.playlist.cue x |>.lower le_top) (by est) (by est)
  · exact hs.solves.sol.ok.temporal _ ⟨_, ⟨hs.host.stage.ray _, trivial⟩, rfl⟩
  · exact hs.frame_valid _
  · exact ((center_reg hs _).lower le_top).chain (f := fun y : X 4 => y 0) (x := x) (by est)
  · exact ((hd.slots _ trivial).lower le_top).chain (by est)

variable {D : Drum}

omit [c.Ready] in
theorem hidden (hd : D.Sound) (hv : D.b = S.v)
    (hφ : Late S.v D.upper φ)
    {x : X 4} (hx : x ∈ D.wedge) (hn : ‖D.rel x‖ < D.patch)
    (t : ℝ) : spike S φ (X.cons t (X.tail x)) = 0 := by
  have hw : Weights D.b := hd.weights
  have h : D.v x ≤ D.upper * rho D.b (D.θ x) := by
    rw [mul_comm]
    refine (hx.2 hn).trans (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (hw.rho_nonneg _))
    exact Real.rpow_nonneg (hw.rho_nonneg _) _
  unfold spike
  rw [X.tail_cons]
  apply cusp_eq_zero
  intro n hx
  have h' := hφ _ hx
  rw [← hv, locate, ← hd.center, tail_dil, dil_first,
    hw.rho_adil (by positivity), mul_left_comm] at h'
  exact h'.not_ge (mul_le_mul_of_nonneg_left h (by positivity))

/-- Replace the cusp difference by a regular extension along the seam;
agreement for a short time so we get both pieces of slice data.
Use `hidden` on the patch and cutoffs in both directions. -/
theorem truncSpike (hs : S.Good) (hd : D.Sound) (hv : D.b = S.v)
    (hφ : Source.Valid φ) (hl : Late S.v D.upper φ) (k : ℕ) :
    ∃ f : Aug.Tensor ℝ, (∃ r, CBd k f r) ∧
      ∀ y : X 3, X.cons 0 y ∈ D.wedge →
        ∀ᶠ t : ℝ in 𝓝 0, spike S φ (X.cons t y) = f (X.cons t y) := by
  let a : ContDiffBump (0 : X 4) := ⟨1, 2, by norm_num, by norm_num⟩
  let b : ContDiffBump D.o := ⟨D.patch/2, D.patch, half_pos hd.patch_pos, half_lt_self hd.patch_pos⟩
  refine ⟨fun x => a x • (1-b (X.tail x)) • spike S φ x,
    CBd.exists_of_compact (a.hasCompactSupport.smul_right (f' := fun x =>
      (1-b (X.tail x)) • spike S φ x)) ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    apply a.contDiffAt.smul
    by_cases e : X.tail x = focus
    · rw [← hd.center] at e
      have ht : Tendsto X.tail (𝓝 x) (𝓝 D.o) := by
        rw [← e]; exact (show Continuous (X.tail (d := 3)) from by fun_prop).continuousAt
      apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [ht.eventually b.eventuallyEq_one] with x (hx : _ = 1)
      simp [hx]
    · exact (contDiffAt_const.sub (b.contDiffAt.comp _ (by fun_prop))).smul
        (spike_reg hs hφ (fun h => (e h).elim))
  · intro y hy
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    have n : ‖y‖ ≤ 1 := (norm_le_len _).trans (by simpa [tube, rad] using hy.1.1)
    rw [X.tail_cons, a.one_of_mem_closedBall, one_smul]
    · rcases lt_or_ge ‖D.rel (X.cons 0 y)‖ D.patch with l | l
      · have z := hidden hd hv hl hy l t
        rw [X.tail_cons] at z
        rw [z, smul_zero]
      · have z : b y = 0 :=
          b.zero_of_le_dist (by simpa [Drum.rel, b, dist_eq_norm] using l)
        rw [z, sub_zero, one_smul]
    · rw [mem_closedBall_zero_iff, X.norm_cons]
      exact max_le (mem_closedBall_zero_iff.mp ht) n

omit [c.Ready] in
theorem snap_add {a b : Snap c ℝ} {d : Set (X 3)} {k : ℕ} (hk : 5 ≤ k)
    (ha : a.Has d k) (hb : b.Has d k) : (a+b).Has d k := by
  obtain ⟨v, hv, ev⟩ := Snap.hasC_iff.mp ha
  obtain ⟨w, hw, ew⟩ := Snap.hasC_iff.mp hb
  refine Snap.hasC_iff.mpr ⟨v+w, hv.add hw, ?_⟩
  rw [State.decode_add hk hv hw]
  have e : (a + b).ofReal = a.ofReal + b.ofReal :=
    by ext <;> exact Complex.ofReal_add ..
  rw [e]
  exact ev.add ew

omit [c.Ready] in
theorem snap_of_CBd {f : Aug.Tensor ℝ} {k : ℕ} (hk : 5 ≤ k) {r : ℝ} (hf : CBd k f r) :
    (Snap.fromPair (c := c) 0 f 0).Has (S.orbit.slice 0) k := by
  obtain ⟨C, -, h⟩ := snap_estimate c k hk
  obtain ⟨v, hv, e⟩ := h 0 f 0 r hf (by simpa using hf.nonneg)
  exact Snap.hasC_iff.mpr ⟨v, hv.has, e⟩

theorem tail_eq (hs : S.Good) (hφ : Source.Valid φ) :
    (play D.wedge S φ).tail = fun x =>
      S.orbit.tail x + spike S (S.profile - φ) x := by
  funext x
  change S.orbit.G x - spike S φ x = S.orbit.G x - spike S S.profile x + _
  nth_rw 1 [show S.profile = (S.profile - φ) + φ from (sub_add_cancel _ _).symm]
  unfold spike
  have e : (fun _ : ℤ => S.profile - φ + φ) =
      (fun _ => S.profile - φ) + (fun _ => φ) := rfl
  rw [e, cusp_add hs.source hs.pos
    ((hs.profile.sub hφ).playlist.lower le_top) (hφ.playlist.lower le_top)]
  abel

theorem rate_floor (hs : S.Good) : (c.r : ℝ) - 0.2 < m S.v := by
  have h : |S.v.s - (c.r + 1/2)| < 1/10 := hs.geometry.rates
  price only [(abs_lt.mp h).1, hs.source.m_bounds.1]

theorem spike_diff (hs : S.Good) (hφ : Source.Valid φ) (x) :
    DifferentiableAt ℝ (spike S φ) x := by
  apply (spike_reg (k := 1) hs hφ ?_).diff (by simp)
  intro; budget c [rate_floor hs]

theorem tail_diff (hs : S.Good) {x} (hx : x ∈ tube 1) :
    DifferentiableAt ℝ S.orbit.tail x :=
  ((hs.solves.G_reg _ hx).diff (by budget c [])).sub (spike_diff hs hs.profile x)

/-- On lab shrinking to the deck, a late difference in the feed can
simply be neglected. This concerns candidacy at the nonlinear level:
the proof above shows it doesn't disrupt the seam regularity condition. -/
theorem candidate (hs : S.Good) (hd : D.Sound) (hv : D.b = S.v)
    (hφ : Source.Valid φ) (hl : Late S.v D.upper (S.profile - φ)) :
    (play D.wedge S φ).Candidate := by
  refine ⟨solves (fun _ h => h.1.1) hs φ, ?_⟩
  have hk : 5 ≤ c.r + 1 := by budget c []
  have vp := hs.profile.sub hφ
  obtain ⟨f, ⟨_, hf⟩, ef⟩ := truncSpike hs hd hv vp hl (c.r + 1)
  have a := snap_add hk hs.host.data (snap_of_CBd hk hf)
  apply (a.mono (d' := (play D.wedge S φ).slice 0) (fun _ h => h.1.1)).congr
  constructor
  · exact add_zero (S.orbit.slots 0)
  · intro y hy
    let z := X.cons 0 y
    apply Prod.ext
    · change S.orbit.tail z + f z = (play _ _ _).tail z
      rw [tail_eq hs hφ]
      exact congrArg (S.orbit.tail z + ·) (ef y hy).self_of_nhds.symm
    · change pd 0 S.orbit.tail z + pd 0 f z = pd 0 (play _ _ _).tail z
      rw [tail_eq hs hφ, pd_add _ (tail_diff hs hy.1.1) (spike_diff hs vp z)]
      have h : DifferentiableAt ℝ f z := hf.reg.differentiable (by norm_cast) z
      exact congrArg _ (((spike_diff hs vp z).along_time.congr_of_eventuallyEq
        (EventuallyEq.symm (ef y hy))).unique h.along_time).symm

/-! ## Comparison -/

/-- Equality on the wedge after forgetting any profile change. -/
def Match (D : Drum) (S T : Station c) : Prop :=
  (S.deckPlay D).Twin (play D.wedge T S.profile)

omit [c.Ready] in
theorem refl : Match D S S := Play.Twin.refl _

omit [c.Ready] in
theorem rates {T} (m : Match D S T) : T.v = S.v :=
  congrArg Prod.fst (Play.Twin.feed m).symm

omit [c.Ready] in
theorem slots {T} (m : Match D S T) : T.slots = S.slots :=
  (Play.Twin.slots m).symm

omit [c.Ready] in
theorem G {T} (m : Match D S T) : EqOn T.orbit.G S.orbit.G D.wedge :=
  (Play.Twin.iff.mp m).2.2.2.symm

omit [c.Ready] in
theorem lab {T} (m : Match D S T) {x} (hx : x ∈ D.wedge) :
    T.orbit.g (S.orbit.phi x) = S.orbit.g (S.orbit.phi x) :=
  ((Play.Twin.same m).g ⟨x, ⟨hx, trivial⟩, rfl⟩).symm

variable {T : Station c} {V : ℋ (Station c)}

/-- Deck comparison: path distance is independent of profile and insensitive
to differences off the deck. -/
theorem path (hd : S.Deck D) (ht : T.Good) (m : Match D S T)
    (hv : Station.Cvg V T) (hg : Ev V.Good) :
    Cv ((S.deckPlay D).delta (V.deckPlay D)) 0 := by
  let p := S.deckPlay D
  let q := play D.wedge T S.profile
  have twin : p.Twin q := m
  have sub : D.wedge ⊆ tube 1 := fun _ h => h.1.1
  have hq : q.Solves := solves sub ht _
  have hp : p.Host := hd.host
  have eq (r : Play c) : q.delta r = p.delta r := by
    have z := (hp.solves.twin_iff hp.stage hq twin.stage.symm twin.feed.symm).mp twin
    unfold Play.delta at *
    rw [← twin.stage, dist_eq_zero.mp z]
  have hqs : q.Valid := twin.stage ▸ hp.stage
  have cv : Cv (q.delta (V.deckPlay D)) 0 := hv.delta_crop ht hg sub hqs
  exact Cv.congr_ev cv (Ev.all (eq _))

/-- Compare a pair of deformations. `U` deforms `S` by a small profile
change; `V` deforms `T` by any change, staying late relative to `U`. -/
theorem compare (hd : S.Deck D) (hs : S.Stable) (ht : T.Good) (m : Match D S T)
    {U : ℋ (Station c)} (hu : Station.Cvg U S) (hv : Station.Cvg V T)
    (hg : Ev (U.Good ∧ U.v = S.v)) (hk : Ev (V.Good ∧ V.v = T.v))
    {B} (hb : Aug.Box B)
    (hc : ∀ r, 0 < r → Ev (tsupport (U.profile - S.profile) ⊆ B ∧
      CBd (profileReg c) (U.profile - S.profile) r))
    (hl : Ev (Late S.v D.upper (V.profile - U.profile))) :
    Ev (Match D U V) := by
  obtain ⟨r, hr, un⟩ := hd.host.uniq_change (hd.stable_iff.mpr hs) hb
  evt [hg, hk, hc r hr, hl, hu.stage_crop D.wedge, hv.stage_crop D.wedge,
    (path hd hd.good refl hu (hg.mono And.left)).ev (ge_mem_nhds hr),
    (path hd ht m hv (hk.mono And.left)).ev (ge_mem_nhds hr)] with g k cst l su sv du dv
  have vu := g.2
  have vv := k.2.trans (rates m)
  refine un _ (g.1.profile.sub hd.good.profile) cst.1 cst.2 (U.deckPlay D) (play D.wedge V U.profile)
    su ?_ ?_ (sv.trans (Play.Twin.stage m).symm) ?_ ?_ du dv
  · exact Prod.ext (vu.trans (add_zero _).symm)
      (Prod.ext (add_sub_cancel _ _).symm (add_zero _).symm)
  · exact Play.Crop.candidate (fun _ h => h.1.1) g.1.host.candidate
  · exact Prod.ext (vv.trans (add_zero _).symm)
      (Prod.ext (add_sub_cancel _ _).symm (add_zero _).symm)
  · exact candidate k.1 hd.sound (hd.nest.rates.trans vv.symm) g.1.profile
      (by rwa [vv])

/-! ## The common response property -/

variable {ψ : Profile} {x y : Run c ℝ}

/-- Agreement of aligned first variations implies agreement of lab ones:
the base metrics also have equal derivatives (unique differentiation on the
lab image). -/
theorem lab_response (hd : S.Deck D) (ht : T.Good) (m : Match D S T)
    (hx : S.orbit.Reg univ c.W x) (hy : T.orbit.Reg univ c.W y)
    (h₁ : y.slots = x.slots) (h₂ : EqOn (T.orbit.linG y) (S.orbit.linG x) D.wedge) :
    EqOn (y.g ∘ S.orbit.phi) (x.g ∘ S.orbit.phi) D.wedge := by
  have hs := hd.good
  have C := hs.solves.charts
  have eφ : T.orbit.phi = S.orbit.phi := (Play.Twin.phi m).symm
  have ed : T.orbit.displace y = S.orbit.displace x := by
    unfold Play.displace Play.pose
    rw [h₁, show T.orbit.slots = S.orbit.slots from slots m]
  have k : (1 : ℕ∞) ≤ c.W := by budget c []
  let p := S.deckPlay D
  have lip : LipDomain (p.slab univ) := by
    rw [show p.slab univ = p.D by ext; simp [Aug.Stage.slab]]
    exact hd.host.stage.lip
  have ud := ((hd.host.solves.charts.lower (by exact_mod_cast c.W_mid)).lab_lip k lip).uniqueDiffOn
  intro z hz
  have zx : S.orbit.phi z ∈ S.orbit.lab univ := ⟨z, ⟨hz.1.1, trivial⟩, rfl⟩
  have zy : T.orbit.phi z ∈ T.orbit.lab univ := ⟨z, ⟨hz.1.1, trivial⟩, rfl⟩
  have zl : S.orbit.phi z ∈ p.lab univ := ⟨z, ⟨hz, trivial⟩, rfl⟩
  have ds := (hs.solves.sol.reg.g _ zx).diff k
  have dt := (ht.solves.sol.reg.g _ zy).diff k
  have h := h₂ hz
  rw [Play.linG_eq (ht.solves.charts.pose_valid _) dt ((hy.g _ zy).diff k),
    Play.linG_eq (C.pose_valid _) ds ((hx.g _ zx).diff k), ed, eφ] at h
  have eqT : EqOn T.orbit.g S.orbit.g (p.lab univ) := (Play.Twin.same m).g.symm
  rw [eφ] at dt
  rw [(ud _ zl).eq dt.hasFDerivAt.hasFDerivWithinAt
    (ds.hasFDerivAt.hasFDerivWithinAt.congr (fun _ hz => eqT hz) (eqT zl))] at h
  exact add_right_cancel h

/-- Step in profile directions `φ`, `ψ` differing only by a late profile.
These deformations retain matching by `compare`: still a late difference
and (first station) infinitesimal bounded-support profile change.
So first variations agree, by passing to secant limits. -/
theorem response (hd : S.Deck D) (hs' : S.Stable)
    (ht : T.Good) (ht' : T.Stable) (m : Match D S T)
    (late : Late S.v D.upper (T.profile - S.profile))
    (hφ : Source.Valid φ) (hψ : Source.Valid ψ)
    (hl : Late S.v D.upper (ψ - φ))
    (hx : S.orbit.LinOrbit (.ofProfile φ) x) (hy : T.orbit.LinOrbit (.ofProfile ψ) y) :
    EqOn (y.g ∘ S.orbit.phi) (x.g ∘ S.orbit.phi) D.wedge := by
  obtain ⟨t, hf, -⟩ := exists_follows
    (show ∃ᶠ _ : ℝ in 𝓝[≠] 0, True from (Eventually.of_forall fun _ => trivial).frequently)
  have hc : Cv t 0 := hf.mono_right nhdsWithin_le_nhds
  obtain ⟨U, u⟩ := hd.good.profileStep hs' hφ hx hf
  obtain ⟨V, v⟩ := ht.profileStep ht' hψ hy hf
  suffices hm : Ev (Match D U V) by
    refine lab_response hd ht m hx.lin.reg hy.lin.reg ?_ ?_
    · funext s
      refine tendsto_nhds_unique (v.slots s) (Cv.congr_ev (u.slots s) ?_)
      evt [hm] with h
      rw [slots h, slots m]
    · intro z hz
      refine tendsto_nhds_unique (v.G z hz.1.1) (Cv.congr_ev (u.G z hz.1.1) ?_)
      evt [hm] with h
      rw [G h hz, G m hz]
  refine compare hd hs' ht m u.cvg v.cvg u.good v.good (Box.tsupp hφ) ?_ ?_
  · intro r hr
    obtain ⟨a, ha⟩ := CBd.exists_of_compact (k := profileReg c) hφ.compact
      (contDiff_iff_contDiffAt.mpr fun z => (hφ.reg z).lower le_top)
    have h : Ev (‖t‖ * a ≤ r) := (hc.norm.mul_const a).eventually (ge_mem_nhds (by simpa))
    evt [h, u.profile] with h e
    rw [e, add_sub_cancel_left]
    exact ⟨tsupport_smul_subset_right (fun _ => t) φ, (ha.const_smul t).mono h⟩
  · evt [u.profile, v.profile] with h g
    rw [h, g, add_sub_add_comm, ← smul_sub]
    intro z hz
    rcases tsupport_add _ _ hz with h | h
    · exact late z h
    · exact hl z (tsupport_smul_subset_right (fun _ => t) (ψ-φ) h)

end Hold

/-! ## Changing echo representatives -/

namespace Rewrite

omit [c.Ready]

open Source

def set (S : Station c) (φ : Profile) : Station c := { S with profile := φ }

variable {S : Station c} {φ : Profile}

/-- Echo-representative condition independent of the field. -/
def Echoes (S : Station c) (φ : Profile) : Prop :=
  message c S.v S.L (fun _ => φ) = message c S.v S.L (fun _ => S.profile)

theorem cusp_eq (e : Echoes S φ) (g : ER.Ten ℝ) (s : Slots c) :
    cusp g s S.v S.L (fun _ => φ) = cusp g s S.v S.L (fun _ => S.profile) := by
  unfold Echoes at e
  unfold cusp; rw [e]

theorem good (hs : S.Good) (hφ : Valid φ) (e : Echoes S φ) :
    (set S φ).Good := by
  refine ⟨hs.bg, hs.post, hs.smooth, hs.tracks, hφ,
    Hold.solves Subset.rfl hs φ, ?_⟩
  have ec : (set S φ).orbit.cusp = S.orbit.cusp :=
    funext fun z => congrFun (congrFun (cusp_eq e _ _) _) _
  unfold Play.HasData Play.snap Play.tail
  rw [ec]
  exact hs.data

theorem lin_eq (e : Echoes S φ) (x : Run c ℝ) :
    (set S φ).orbit.linCusp 0 x = S.orbit.linCusp 0 x := by
  funext z
  unfold Play.linCusp Play.lin
  refine congrArg (fun f => deriv f 0) (funext fun t => ?_)
  rw [smul_zero, add_zero, add_zero]
  exact congrFun (congrFun (cusp_eq e _ _) _) _

theorem stable (hs : S.Stable) (e : Echoes S φ) :
    (set S φ).Stable := by
  intro z hz x h
  have ec : (set S φ).orbit.linCuspC 0 x = S.orbit.linCuspC 0 x := by
    unfold Play.linCuspC
    rw [show (0 : Feed ℂ).re = 0 from rfl, show (0 : Feed ℂ).im = 0 from rfl,
      lin_eq e, lin_eq e]
  have eq : (set S φ).orbit.linSnapC 0 x = S.orbit.linSnapC 0 x := by
    unfold Play.linSnapC Play.linTailC
    rw [ec]
    rfl
  rw [eq]
  exact hs z hz x ⟨⟨⟨h.1.reg.slots, h.1.reg.g⟩, h.1.wave, h.1.slots⟩,
    ⟨⟨h.2.reg.slots, h.2.reg.g⟩, h.2.wave, h.2.slots⟩⟩

theorem msg {T : Station c} {δ : Profile} (hδ : Valid δ)
    (hs : Valid S.profile) (hv : Source.Good c S.v) (hl : 0 < S.L)
    {k : ℕ} (ht : T.profile = S.profile + echo c S.v (-(k * S.L)) δ)
    (h₁ : T.v = S.v) (h₂ : T.L = S.L) :
    Echoes T (S.profile + δ) := by
  unfold Echoes
  rw [h₁, h₂, ht]
  funext w t x
  have add {ψ} (hψ : Valid ψ) :
      message c S.v S.L (fun _ => S.profile + ψ) w t x =
        message c S.v S.L (fun _ => S.profile) w t x + message c S.v S.L (fun _ => ψ) w t x :=
    message_add hv hl (hs.playlist.lower le_top) (hψ.playlist.lower le_top)
  rw [add hδ, add (hδ.echo ..), message_echo (φ := fun _ => δ)
    (fun _ => hδ.smooth.lower le_top)]
  have p : Function.Periodic (fun s => message c S.v S.L (fun _ => δ) w s x) S.L :=
    fun _ => message_period δ
  have eq : -(k * S.L) = (-(k : ℤ)) • S.L := by simp [zsmul_eq_mul]
  rw [eq]
  exact congrArg (_ + ·) (p.zsmul _ t).symm

end Rewrite

/-! ## Imposing more moments -/

namespace Hold

open Crate

theorem locker_box : Box locker := by
  refine ⟨compact_locker, ?_⟩
  rintro x hx rfl
  exact not_lt_of_ge hx.1.1 zero_lt_one

variable {S : Station c} {D : Drum}

/-- Install a correction using the echoed representation
to meet the small overload requirement. -/
theorem install (h : S.Deck D) (hs : S.Stable) (n : ℕ) :
    ∃ T : ℋ (Station c), Station.Cvg T S ∧
      Ev (T.Good ∧ T.Stable ∧ Match D S T ∧
        Correction S.v S.profile n D.upper (T.profile - S.profile)) := by
  have hw : Weights S.v := h.nest.rates ▸ h.sound.weights
  have q : profileReg c / (100 : ℝ) < Source.m S.v + c.moments := by
    budget c [rate_floor h.good]
  obtain ⟨δ, hp, stowed, small⟩ :=
    pack h.good.pos hw h.good.source.pos h.good.profile n _ q D.upper
  let ψ : ℋ Source.Profile := Source.echo c S.v (-(Cur.n * S.L)) δ
  obtain ⟨i, hi, hc⟩ := diagonal (p := fun j => CBd (profileReg c) ψ (slack j))
    (fun j => small _ (slack_pos j))
  obtain ⟨V, vc, hv⟩ := h.good.adjust hs locker_box hi.cv_slack (φ := ψ)
    ((hp.mono fun p => p.valid.echo _ _ _).and (stowed.and hc))
  -- Rewrite to impose moments, preserving stability and station convergence.
  let T : ℋ (Station c) := Rewrite.set V (S.profile + δ)
  have tc : Station.Cvg T S := ⟨vc.period, vc.par, vc.rates, vc.slots, vc.inner, vc.outer⟩
  have tg : Ev (T.Good ∧ T.Stable ∧ T.v = S.v) := by
    evt [hp, hv, vc.period] with p v e
    have echoes := Rewrite.msg p.valid h.good.profile h.good.source h.good.pos
      v.2.2.2.1 v.2.2.1 e
    exact ⟨Rewrite.good v.1 (h.good.profile.add p.valid) echoes, Rewrite.stable v.2.1 echoes, v.2.2.1⟩
  refine ⟨T, tc, ?_⟩
  -- Compare with constant sequence.
  suffices m : Ev (Match D S T) by
    evt [tg, m, hp] with g m p
    refine ⟨g.1, g.2.1, m, ?_⟩
    simpa [T, Rewrite.set] using p
  have sc : Station.Cvg S S :=
    (Station.cvg_iff h.good (Ev.all h.good)).mpr fun ε he => Ev.all
      ⟨rfl, rfl, by simpa using he.le, fun _ => by simpa using he.le,
       fun _ _ => by simpa using he.le, fun _ _ => by simpa using he.le⟩
  refine compare h hs h.good refl sc tc (Ev.all ⟨h.good, rfl⟩)
    (tg.mono fun g => ⟨g.1, g.2.2⟩) locker_box ?_ ?_
  · intro r hr
    apply Ev.all
    intro
    rw [sub_self]
    exact ⟨by simp, CBd.zero.mono hr.le⟩
  · evt [hp] with p
    change Late _ _ (S.profile + δ - _)
    rw [add_sub_cancel_left]
    exact p.late

end Hold

/-- Install an arbitrary number of further moments; can do so with
arbitrarily small change to the station, no change on the interior,
preserving stability and needed responses there. -/
public theorem remote {κ : ℝ} {a : Anchor c} (h : a.Good κ) (n : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ S, Released a n ε S := by
  obtain ⟨D, d, -⟩ := h.good.exists_deck
  obtain ⟨T, hc, ht⟩ := Hold.install d h.stable n
  obtain ⟨cur, ⟨g, s, m, p⟩, near⟩ :=
    (ht.and ((Station.cvg_iff h.good (ht.mono And.left)).mp hc ε hε)).exists
  have emp : Late a.s.v D.upper 0 := by simp [Late]
  have C := h.good.solves.charts
  refine ⟨T, g, s, Hold.rates m, near.period.symm, near.par.symm, Hold.slots m,
    ?_, ?_, ?_, ?_, near⟩
  · intro x hx
    rw [← C.phi_psi x]
    exact Hold.lab m (d.nest.inside x hx)
  · intro φ hφ x y hx hy z hz
    rw [← C.phi_psi z]
    exact Hold.response d h.stable g s m p.late hφ hφ (by rwa [sub_self]) hx hy
      (d.nest.inside z hz)
  · intro x y hx hy z hz
    rw [← C.phi_psi z]
    exact Hold.response d h.stable g s m p.late h.good.profile g.profile p.late hx hy
      (d.nest.inside z hz)
  · simpa using p.moments

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry
