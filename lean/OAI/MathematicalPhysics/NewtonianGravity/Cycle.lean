module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Junction
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Calibrate
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.ClockNC
import OAI.MathematicalPhysics.NewtonianGravity.PackingNC
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.FlowPhys
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cycle: hitting and model error

Final part of `CycleTheorem`: hit, step model and physical estimates.

Implicit return to binary apocenter in the zoomed equations. The
axial calculation now gives an *exact* description of the map on
each axis. Hence the defect from the radial-clock model is divisible
by δε. This gives our version of the one-step estimate of §Parabolic and
the input engine for the dyadic-legs theorem.

In particular there's no separate analysis of turning dynamics:
the coordinates and step are regular even there. A step hits apocenter
again near one period (we won't need a first-return statement).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

noncomputable section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

namespace Three.Parabolic.Lens.Rig

open Two Triple NC Filter Topology

variable {d : ℕ} (D : Rig d)

/-- Single-step arguments including the auxiliary δ. -/
abbrev Dual (d : ℕ) := Arg d × ℝ

/-- The diagonal, for true dynamics. -/
def diag (a : Arg d) : Dual d := (a, a.2.1 ^ 3)

def arc (b : Bool) (x : Dual d) (t : ℝ) : Pt d :=
  (field x.1 x.2).flow t (D.launch b x.1)

/-- Signed reference period. -/
def ref (b : Bool) : ℝ := orient b (period D.p)

/-- Hitting time; implicit root with uniqueness locally. -/
def hit (b : Bool) (x : Dual d) : ℝ :=
  rootNear (signal ∘ D.arc b x) (D.ref b)

def stop (b : Bool) (x : Dual d) : Pt d :=
  D.arc b x (D.hit b x)

open EpochCut

def yaw (b : Bool) (x : Dual d) :=
  readLon 0 (D.stop b x)

def land (b : Bool) (x : Dual d) :=
  toKnot (κ x.1.1) (rate x.1.1) b 1 (read 0 (D.stop b x))

def step (b : Bool) : Step Final.Param (Center d) where
  next p ε y := D.land b (diag (p, ε, y))
  time p ε y := D.hit b (diag (p, ε, y))
  yaw p ε y := D.yaw b (diag (p, ε, y))

def engine : Engine Final.Param (Center d) :=
  ⟨κ, rate, D.step⟩

variable {D} {a : Arg d}

theorem nc_diag : NCAt diag a := by unfold diag; nc
theorem Base.diag_eq (ha : D.Base a) : diag a = (a, 0) := by
  rw [diag, ha.zero, zero_pow (by decide : 3 ≠ 0)]

namespace Valid

variable (h : D.Valid)
include h

/-! ## Hitting time -/

theorem ref_arc (ha : D.Base a) (b : Bool) :
    D.ref b ∈ (field a 0).times (D.launch b a) ∧
    D.arc b (a, 0) (D.ref b) = D.launch b a := by
  have u : D.signed b a = D.ref b := h.signed_eq ha b
  have v := (h.axis ha b).self_of_nhds (.inr rfl)
  dsimp only at v
  rw [u, shift_zero] at v
  exact v

theorem arc_nc (ha : D.Base a) (b : Bool) :
    (∀ᶠ z in 𝓝 (((a, 0) : Dual d), D.ref b),
      z.2 ∈ (field z.1.1 z.1.2).times (D.launch b z.1.1)) ∧
    NCAt (fun z => D.arc b z.1 z.2) ((a, 0), D.ref b) := by
  have u : NCAt Prod.fst (((a, 0) : Dual d), D.ref b) := by nc
  exact nc_flow (u.fst.fst.andThen nc_mass) u.fst.snd.fst u.snd (by nc)
    (u.fst.andThen (h.nc_launch ha b)) ha.zero rfl (h.ref_arc ha b).1

theorem hit_germ (ha : D.Base a) (b : Bool) :
    D.hit b (a, 0) = D.ref b ∧ NCAt (D.hit b) (a, 0) ∧
    (∀ᶠ x in 𝓝 (a, 0), signal (D.stop b x) = 0) ∧
    (∀ᶠ z in 𝓝 ((a, 0), D.ref b), signal (D.arc b z.1 z.2) = 0 ↔ D.hit b z.1 = z.2) := by
  have n := nc_signal (h.arc_nc ha b).2
  have e : signal (D.arc b (a, 0) (D.ref b)) = 0 := by
    rw [(h.ref_arc ha b).2]
    exact (h.clear ha).signal_zero h.dim b _
  refine n.implicit_near e (fderiv_isInvertible_real ?_) tendsto_const_nhds

  have dv : HasDerivAt (fun t => signal (D.arc b (a, 0) t))
      (Lens.slope a.1.mass a.2.1 0 (D.arc b (a, 0) (D.ref b))) (D.ref b) :=
    deriv_signal (h.ref_arc ha b).1
  change deriv (fun t => signal (D.arc b (a, 0) t)) _ ≠ 0
  rw [dv.deriv, (h.ref_arc ha b).2]
  exact (h.slope_neg ha b).ne

theorem hit_eq (ha : D.Base a) (b : Bool) : D.hit b (a, 0) = D.ref b :=
  (h.hit_germ ha b).1

theorem nc_hit (ha : D.Base a) (b : Bool) : NCAt (D.hit b) (a, 0) :=
  (h.hit_germ ha b).2.1

theorem stop_eq (ha : D.Base a) (b : Bool) :
    D.stop b (a, 0) = D.launch b a := by
  rw [stop, h.hit_eq ha b, (h.ref_arc ha b).2]

theorem nc_stop (ha : D.Base a) (b : Bool) : NCAt (D.stop b) (a, 0) := by
  have n := (h.arc_nc ha b).2
  rw [← h.hit_eq ha b] at n
  have i : NCAt id ((a, 0) : Dual d) := by nc
  exact (i.pair (h.nc_hit ha b)).andThen n

theorem eventually_stop (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 (a, 0), D.hit b x ∈ (field x.1 x.2).times (D.launch b x.1) ∧
      signal (D.stop b x) = 0 := by
  have u := (h.arc_nc ha b).1
  rw [← h.hit_eq ha b] at u
  exact ((continuousAt_id.prodMk (h.nc_hit ha b).continuousAt).eventually u).and
    (h.hit_germ ha b).2.2.1

/-! ## Readout and exact formula on the axes

Remember that geographic readout and re-insertion on a snapshot
are still inverse in the angular and knot data even at ε=0.
The axis calculation at the Kepler period (`Valid.axis`) uses
the calibrated launch radius; we can identify this return using
the hitting germ's uniqueness. -/

variable (ep : EpochCut.API d)
include ep

theorem axes (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 (a, 0), x.1.2.1 = 0 ∨ x.2 = 0 →
      D.yaw b x = 0 ∧ D.land b x = advance x.1.2.2 x.2 := by
  have u := (h.hit_germ ha b).2.2.2
  rw [← show D.signed b a = D.ref b from h.signed_eq ha b] at u
  have shift0 : Clear (shift a 0) := (shift_zero a).symm ▸ h.clear ha
  have fst : Tendsto Prod.fst (𝓝 ((a, 0) : Dual d)) (𝓝 a) :=
    continuousAt_fst
  have s := (h.continuousAt_signed ha b).tendsto.comp fst
  have cont := tendsto_id.prodMk_nhds s
  filter_upwards [h.axis ha b, cont.eventually u,
      continuous_shift.continuousAt.eventually shift0.eventually,
      continuousAt_fst.eventually (h.eventually_launch ha b)]
    with x hv hu hc hl
  intro he
  have ht : D.arc b x (D.signed b x.1) = snap b (shift x.1 x.2) (D.cal b x.1) :=
    (hv he).2

  have hit : D.hit b x = D.signed b x.1 :=
    hu.mp ((congrArg signal ht).trans (hc.signal_zero h.dim b _))
  change Clear (shift x.1 x.2) at hc
  rw [yaw, land, stop, hit, ht]
  have q := hc.read_snap h.dim ep b hl.pos
  rw [q.2.2, localPort]
  refine ⟨q.2.1, ?_⟩
  dsimp only [shift]
  exact toKnot_toReduced hc.regular (κ_pos hc.valid) b zero_lt_one

theorem pair_eq (ha : D.Base a) (b : Bool) :
    D.yaw b (a, 0) = 0 ∧ D.land b (a, 0) = a.2.2 := by
  rcases (h.axes ep ha b).self_of_nhds (.inr rfl) with ⟨u, v⟩
  exact ⟨u, v.trans (advance_zero _)⟩

theorem readable_stop (ha : D.Base a) (b : Bool) :
    Readable 0 (D.stop b (a, 0)) := by
  rw [h.stop_eq ha b]
  exact ((h.clear ha).read_snap h.dim ep b (h.launch_ok ha b).pos).1

theorem out_stop (ha : D.Base a) (b : Bool) :
    Out (κ a.1) b 1 (read 0 (D.stop b (a, 0))) := by
  have hc := h.clear ha
  rw [h.stop_eq ha b, launch, (hc.read_snap h.dim ep b (h.launch_ok ha b).pos).2.2]
  exact out_toReduced hc.regular (κ_pos hc.valid) b zero_lt_one

theorem nc_read (ha : D.Base a) (b : Bool) :
    NCAt (fun x => (D.yaw b x, read 0 (D.stop b x))) (a, 0) := by
  have q : NCAt (fun _ => (0 : ℝ)) ((a, 0) : Dual d) := by nc
  exact (q.pair (h.nc_stop ha b)).andThen (ep.read_nc (h.readable_stop ep ha b))

theorem nc_yaw (ha : D.Base a) (b : Bool) : NCAt (D.yaw b) (a, 0) :=
  (h.nc_read ep ha b).fst

theorem nc_land (ha : D.Base a) (b : Bool) : NCAt (D.land b) (a, 0) := by
  have u : NCAt (fun x : Dual d => x.1.1) (a, 0) := by nc
  have v : NCAt (fun _ => (1 : ℝ)) ((a, 0) : Dual d) := by nc
  have p := (h.clear ha).valid
  exact ((u.andThen (nc_κ p)).pair
    ((u.andThen (nc_rate p)).pair (v.pair (h.nc_read ep ha b).snd))).andThen
    ((h.out_stop ep ha b).ncAt_toKnot (κ_pos p) (rate a.1) zero_lt_one)

theorem eventually_out (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 (a, 0),
      Out (κ x.1.1) b 1 (read 0 (D.stop b x)) := by
  have p := (h.clear ha).valid
  have u : NCAt (fun x : Dual d => x.1.1) (a, 0) := by nc

  exact ((u.andThen (nc_κ p)).continuousAt.prodMk
    (continuousAt_const.prodMk (h.nc_read ep ha b).snd.continuousAt)).eventually
    ((h.out_stop ep ha b).eventually (κ_pos p) zero_lt_one)

end Valid

/-! ## Model defect factors both parameters -/

def defect (D : Rig d) (b : Bool) (x : Dual d) :=
  (D.land b x, D.yaw b x) - (advance x.1.2.2 x.2, 0)

open scoped ContDiff

def vary (z : Dual d × ℝ) : Dual d := ((z.1.1.1, z.2, z.1.1.2.2), z.1.2)

/-- Factor an axis-vanishing function, dividing first by δ then ε.
`divLast` is an analytic divided difference, here around the last
variable equal to zero. At the second division, the subtracted
term times δ vanishes since f vanishes on the second axis. -/
theorem factor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    {f : Dual d → X} (h : AnalyticAt ℝ f (a, 0))
    (hz : a.2.1 = 0)
    (he : ∀ᶠ x in 𝓝 (a, 0), x.1.2.1 = 0 ∨ x.2 = 0 → f x = 0) :
    ∃ g : Dual d → X, AnalyticAt ℝ g (a, 0) ∧
      ∀ᶠ x in 𝓝 (a, 0), f x = (x.2 * x.1.2.1) • g x := by
  have hf : ContDiffAt ℝ ω f (a, 0) := h.contDiffAt
  have h1 := (ContDiffAt.divLast (m := ω) hf) le_top
  have hd : ∀ᶠ x in 𝓝 (a, 0), x.2 • divLast f x = f x := by
    have hr : ContinuousAt (fun x : Dual d => (x.1, (0 : ℝ))) (a, 0) :=
      continuousAt_fst.prodMk continuousAt_const
    filter_upwards [(ContDiffAt.eventually_smul_divLast hf) (by decide), hr.eventually he]
      with x hx he
    rw [hx, he (.inr rfl), sub_zero]

  have v0 : vary ((a, 0), 0) = (a, 0) := by
    unfold vary
    exact Prod.ext (Prod.ext rfl (Prod.ext hz.symm rfl)) rfl
  have v : ContDiffAt ℝ ω vary ((a, 0), 0) := by
    unfold vary
    fun_prop
  rw [← v0] at h1
  have h2 : ContDiffAt ℝ ω (divLast f ∘ vary) ((a, 0), 0) := h1.comp _ v
  have h3 := (ContDiffAt.divLast (m := ω) h2) le_top
  let j (x : Dual d) := (x, x.1.2.1)
  have cj : ContDiffAt ℝ ω j (a, 0) := by unfold j; fun_prop
  have j0 : j (a, 0) = ((a, 0), 0) := Prod.ext rfl hz
  rw [← j0] at h3
  refine ⟨_, (h3.comp _ cj).analyticAt, ?_⟩
  have vj : Tendsto (fun x => vary (x, 0)) (𝓝 (a, 0)) (𝓝 (a, 0)) := by
    have h := v.continuousAt.tendsto.comp (continuousAt_id.prodMk continuousAt_const).tendsto
    rwa [v0] at h
  have q := (ContDiffAt.eventually_smul_divLast h2) (by decide)
  rw [← j0] at q
  filter_upwards [cj.continuousAt.eventually q, hd, vj.eventually hd, vj.eventually he]
    with x hx hd hd' he'
  simp only [Function.comp_apply, j, show vary (x, x.1.2.1) = x from rfl] at hx
  change x.2 • _ = _ at hd'
  rw [Function.comp_apply, mul_smul, hx, smul_sub, hd, hd', he' (.inl rfl), sub_zero]

namespace Valid

variable (h : D.Valid) (ep : EpochCut.API d)
include h ep

theorem model (ha : D.Base a) (b : Bool) :
    ∃ g : Arg d → Knot (Center d) × ℝ,
      AnalyticAt ℝ g a ∧
      ∀ᶠ x in 𝓝 a,
        (D.land b (diag x), D.yaw b (diag x)) =
          (advance x.2.2 (x.2.1 ^ 3), 0) + x.2.1 ^ 4 • g x := by
  have q : NCAt (fun x : Dual d => (advance x.1.2.2 x.2, (0 : ℝ))) (a, 0) := by
    unfold advance; nc
  have f : AnalyticAt ℝ (D.defect b) (a, 0) :=
    (((h.nc_land ep ha b).pair (h.nc_yaw ep ha b)).sub q).analyticAt
  have z : ∀ᶠ x in 𝓝 (a, 0), x.1.2.1 = 0 ∨ x.2 = 0 → D.defect b x = 0 := by
    filter_upwards [h.axes ep ha b] with x hx
    intro he
    rw [defect, (hx he).1, (hx he).2, sub_self]
  rcases factor f ha.zero z with ⟨g, hg, he⟩
  rw [← ha.diag_eq] at hg he
  refine ⟨g ∘ diag, hg.comp nc_diag.analyticAt, ?_⟩
  filter_upwards [nc_diag.continuousAt.eventually he] with x hx
  rw [← sub_eq_iff_eq_add', pow_succ]
  exact hx

theorem step_nc (ha : D.Base a) (b : Bool) :
    NCAt (fun x => (D.land b (diag x), D.yaw b (diag x), D.hit b (diag x))) a := by
  have v := (h.nc_land ep ha b).pair ((h.nc_yaw ep ha b).pair (h.nc_hit ha b))
  rw [← ha.diag_eq] at v
  exact nc_diag.andThen v

omit h ep in
theorem tick (y : Knot (Center d)) (t : ℝ) :
    y + (t, 0, 0) = advance y t :=
  Prod.ext rfl (show y.2 + 0 = y.2 from add_zero _)

theorem engine_ready : D.engine.Ready D.p D.z := by
  have hp := h.params
  refine ⟨κ_pos hp, rate_pos hp, nc_κ hp, nc_rate hp, fun b => ⟨?_, ?_⟩⟩
  · intro y hy
    exact h.step_nc ep (a := (D.p, 0, y)) ⟨rfl, rfl, hy⟩ b
  · intro y hy
    rcases h.model ep (a := (D.p, 0, y)) ⟨rfl, rfl, hy⟩ b with ⟨g, hg, hm⟩
    refine ⟨g, hg, ?_⟩
    filter_upwards [hm]
    rintro ⟨p, ε, z⟩ he
    dsimp only
    rw [tick]
    exact he

end Valid

/-! ## Physical orbit -/

open Two.Final

theorem point_good {c : EpochCut} {x : Loc d}
    (hx : c.At x) (ep : EpochCut.API d) :
    c.split.H x.1.mass (c.pt (-1 / 2, x)) = -1 / 2 ∧
    J (c.pt (-1 / 2, x)) = x.1.1 • north d :=
  ⟨(ep.regular hx).has.2, (ep.regular hx).J_eq⟩

-- Rejoin the output at the epoch cut, using readable apocenter
-- data at that end and conservation through the physical passage.
theorem orbit_end (ep : EpochCut.API d) (hd : d = 2 ∨ d = 3)
    {c : EpochCut} {x y : Loc d} (hx : c.At x) (hy : c.At y)
    (hp : y.1 = x.1)
    {z : Pt d} {t l : ℝ}
    (h : c.split.Pass x.1.mass t (c.pt (-1 / 2, x)) z)
    (ha : c.split.IsApo x.1.mass z)
    (hr : ‖z.1.2‖ ∈ Set.Ioo c.lo c.hi)
    (hz : Readable 0 z) (hl : readLon 0 z = l)
    (he : read 0 z = pcRead d y.2) :
    OnOrbit c c x y t l := by
  rcases hx.param with ⟨hj, hm⟩
  obtain ⟨hH, hJ⟩ := point_good hx ep
  have f := ep.read_facts hz hm hj ha ((h.energy hm).trans hH) ((h.angular hm).trans hJ)
  have v : vars (-1 / 2, y) = (x.1.mass, -1 / 2, x.1.1, read 0 z) := by
    rw [he, ← hp]; rfl
  have g : c.Good (vars (-1 / 2, y)) := hy
  rw [v] at g

  have p : mapPt (azimuth d l) (c.pt (-1 / 2, y)) = z := by
    rw [pt, v, f.matches_cut c rfl g hr, hl, mapPt_mapPt]
    change mapPt (azimuth d l * azimuth d (-l)) z = z
    rw [← azimuth_add hd, add_neg_cancel, azimuth_zero]
    rfl
  refine ⟨hp, hx, hy, ?_⟩
  change Split.A.Pass _ _
    (c.split.change .A x.1.mass (c.pt (-1 / 2, x)))
    (mapPt _ (c.split.change .A y.1.mass (c.pt (-1 / 2, y))))
  rw [hp, ← Split.change_mapPt, p, Split.pass_change_iff _ _ hm]
  exact h

/-- End knot. -/
def after (D : Rig d) (b : Bool) (a : Arg d) : Arg d :=
  (a.1, a.2.1, D.land b (diag a))

namespace Valid

variable (h : D.Valid) (ep : EpochCut.API d)
include h ep

theorem after_eq (ha : D.Base a) (b : Bool) : D.after b a = a := by
  rw [after, ha.diag_eq, (h.pair_eq ep ha b).2]

theorem nc_after (ha : D.Base a) (b : Bool) : NCAt (D.after b) a := by
  have l := h.nc_land ep ha b
  rw [← ha.diag_eq] at l
  exact .pair (by nc) (.pair (by nc) (nc_diag.andThen l))

omit h ep in
theorem tendsto_diag (ha : D.Base a) :
    Tendsto diag (𝓝 a) (𝓝 (a, 0)) :=
  ha.diag_eq ▸ nc_diag.continuousAt

theorem eventually_read (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 a,
      Readable 0 (D.stop b (diag x)) ∧
      ‖(D.stop b (diag x)).1.2‖ ∈ Set.Ioo D.cut.lo D.cut.hi ∧
      restorePort x.2.1 (read 0 (D.stop b (diag x))) =
        pcRead d (loc b (D.after b x)).2 := by
  have cont := (h.nc_stop ha b).continuousAt
  have hr : ‖(D.stop b (a, 0)).1.2‖ ∈ Set.Ioo D.cut.lo D.cut.hi := by
    have q := h.launch_ok ha b
    rw [h.stop_eq ha b, launch, q.clear.inner_norm h.dim b q.pos]
    exact q.mem
  have v := ep.read_open.mem_nhds (x := (0, D.stop b (a, 0))) (h.readable_stop ep ha b)
  have f := tendsto_diag ha
  have hv := tendsto_const_nhds.prodMk_nhds (cont.tendsto.comp f) v
  have hm := cont.fst.snd.norm.tendsto.comp f (isOpen_Ioo.mem_nhds hr)
  filter_upwards [hv, hm, (h.clear ha).eventually, f.eventually (h.eventually_out ep ha b)]
    with x hz hr hc ho
  refine ⟨hz, hr, ?_⟩
  have u := ho.toReduced_toKnot (κ_pos hc.valid) (rate_pos hc.valid) zero_lt_one
  change toReduced _ _ _ _ (D.land b (diag x)) = _ at u

  dsimp only [loc, packed, after]
  rw [pcRead_write h.dim, ← u, restorePort_toReduced]
  rfl

omit ep in
theorem eventually_slope (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 a, Lens.slope x.1.mass x.2.1 (x.2.1 ^ 3) (D.stop b (diag x)) < 0 := by
  have hl := h.launch_ok ha b
  have hu : Spot a.1.mass a.2.1 (D.stop b (a, 0)) := by
    rw [h.stop_eq ha b]
    exact hl.spot
  have hp : NCAt Prod.fst ((a, 0) : Dual d) := by nc
  have hq : NCAt Prod.snd ((a, 0) : Dual d) := by nc
  have v := nc_slope (hp.fst.andThen nc_mass) hp.snd.fst hq (h.nc_stop ha b) hu
  have hc := v.continuousAt.tendsto.comp (tendsto_diag ha)
  exact hc.eventually (eventually_lt_nhds (show Lens.slope _ _ _ _ < _ by
    rw [h.stop_eq ha b]; exact h.slope_neg ha b))

theorem tendsto_after (ha : D.Base a) (b : Bool) :
    Tendsto (D.after b) (𝓝 a) (𝓝 a) := by
  have u := (h.nc_after ep ha b).continuousAt.tendsto
  rwa [h.after_eq ep ha b] at u

/-- One physical step. -/
theorem eventually_orbit (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 a, x.2.1 ≠ 0 →
      OnOrbit D.cut D.cut (loc b x) (loc b (D.after b x))
        (D.hit b (diag x)) (D.yaw b (diag x)) := by
  have u := h.eventually_at ha b
  filter_upwards [u, (h.tendsto_after ep ha b).eventually u, h.eventually_restore ep ha b,
      (tendsto_diag ha).eventually (h.eventually_stop ha b),
      h.eventually_read ep ha b, h.eventually_slope ha b]
    with x hx hy hh ht hr hl
  intro he
  change D.hit b (diag x) ∈
    (vf x.1.mass x.2.1 (x.2.1 ^ 3)).times (D.launch b x) ∧ _ at ht
  refine orbit_end ep h.dim (hx he) (hy he) rfl
    (z := restore x.2.1 (D.stop b (diag x))) ?_ ?_ hr.2.1
      (restore_readable he hr.1) (restore_lon he _)
      ((restore_read he _).trans hr.2.2)
  · rw [h.split, hh he]
    exact pass_restore he ht.1
  · rw [h.split]
    have v : Spot x.1.mass x.2.1 (D.stop b (diag x)) := spot_flow ht.1
    exact v.apo_restore he ht.2 hl

end Valid

/-! ## Endpoint readout in remote units

Return both scaled endpoints in chronology. We also give the
whole-step reference behavior at ε=0 for measuring moments.
-/

variable (D)

def frame (b : Bool) (a : Arg d) (θ : ℝ) :=
  mapPt (azimuth d θ) (slow a.2.1 (D.launch b a))

def chron (b : Bool) (a : Arg d) (θ : ℝ) :=
  let z := D.after b a
  let θ' := θ + orient b (D.yaw b (diag a))
  (D.frame b (if b then a else z) θ,
    D.frame b (if b then z else a) θ',
    orient b (D.hit b (diag a)))

variable {D}

theorem nc_orient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {f : E → ℝ} {x : E} (hf : NCAt f x) (b : Bool) :
    NCAt (fun x => orient b (f x)) x := by
  cases b
  · exact hf.neg
  · exact hf

namespace Valid

variable (h : D.Valid)
include h

theorem nc_frame (b : Bool)
    {f : Arg d × ℝ → Arg d} {g : Arg d × ℝ → ℝ} {x}
    (hf : NCAt f x) (hg : NCAt g x) (ha : D.Base (f x)) :
    NCAt (fun x => D.frame b (f x) (g x)) x := by
  have r : NCAt (fun x => azimuth d (g x)) x := by nc
  have y := hf.andThen (h.nc_launch ha b)
  exact (r.andThen (ncAt_mapPt _)).clm_apply
    (y.fst.pair ((hf.snd.fst.smul y.snd.fst).pair y.snd.snd))

theorem nc_chron (ep : EpochCut.API d) (ha : D.Base a) (b : Bool) :
    NCAt (Function.uncurry (D.chron b)) (a, 0) := by
  have x : NCAt Prod.fst (a, (0 : ℝ)) := by nc
  have y : NCAt Prod.snd (a, (0 : ℝ)) := by nc
  have z := x.andThen (h.nc_after ep ha b)
  have w := x.andThen nc_diag
  have n := h.nc_yaw ep ha b
  have k := h.nc_hit ha b
  rw [← ha.diag_eq] at n k
  have yy := y.add (nc_orient (w.andThen n) b)
  have t := nc_orient (w.andThen k) b
  have haz : D.Base (D.after b a) := by rwa [h.after_eq ep ha b]
  cases b
  · exact (h.nc_frame false z y haz).pair ((h.nc_frame false x yy ha).pair t)
  · exact (h.nc_frame true x y ha).pair ((h.nc_frame true z yy haz).pair t)

theorem eventually_frame (ep : EpochCut.API d) (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 a, x.2.1 ≠ 0 → ∀ θ,
      D.frame b x θ =
        shrink (x.2.1 ^ 2) (endpoint D.cut θ (loc b x)) := by
  filter_upwards [h.eventually_restore ep ha b, h.eventually_at ha b]
    with x hu hx
  intro he θ
  have hm := (hx he).param.2
  rw [frame, endpoint, Compact.atCut, shrink_mapPt]
  have g (w : Loc d) :
      D.cut.here w = D.cut.split.change .A w.1.mass (D.cut.pt (-1 / 2, w)) := rfl
  rw [g, h.split, Split.change_change _ _ _ hm, Split.change_self _ hm,
    hu he, shrink_restore he]

theorem chron_ref (ep : EpochCut.API d) (ha : D.Base a) (b : Bool) :
    D.chron b a 0 =
      let x := slow 0 (D.launch b a)
      (x, x, period D.p) := by
  simp only [chron, h.after_eq ep ha b, ha.diag_eq, (h.pair_eq ep ha b).1,
    ite_self, h.hit_eq ha b]
  have z : orient b 0 = 0 := by cases b; exact neg_zero; rfl
  rw [z, add_zero, frame, ha.zero, azimuth_zero, ref, orient_orient]
  rfl

omit h in
theorem static (m : M) (x : Pt d) (t : ℝ) :
    ((vf m 0 0).flow t x).1.1 = x.1.1 := by
  let p := (ContinuousLinearMap.fst ℝ (V d) (V d)).comp
    (ContinuousLinearMap.fst ℝ (Q d) (Q d))
  refine (vf m 0 0).eq_of_first_integral (f := p) (fun _ _ => p.differentiableAt)
    (fun y _ => ?_) t x
  rw [p.fderiv]
  exact zero_smul ℝ y.2.1

omit h in
theorem positive_return {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : VF E}
    {t : ℝ} (b : Bool) {x : E}
    (hx : orient b t ∈ X.times x) (hf : X.flow (orient b t) x = x) :
    t ∈ X.times x := by
  cases b
  · change X.flow (-t) x = x at hf
    have u := (X.neg_pair (t := -t) hx).1
    rwa [neg_neg, hf] at u
  · exact hx

theorem remote_ref (ha : D.Base a) (b : Bool)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 (period D.p)) :
    ∃ y,
      (Split.B.remote D.p.mass 0 d).PassOrd (slow 0 (D.launch b a)) y t ∧
      y.1.1 = (localPort b a).2.1 • (Parabolic.ray D.p D.z).1.1 := by
  obtain ⟨hu, hv⟩ := h.ref_arc ha b
  have hp : period D.p ∈ (field a 0).times (D.launch b a) :=
    positive_return b hu hv
  rw [field, ha.zero, ha.par] at hp
  have htv : t ∈ (vf D.p.mass 0 (0 ^ 3)).times (D.launch b a) := by
    rw [zero_pow (by decide : 3 ≠ 0)]
    exact VF.uIcc_subset_times _ hp ht
  have he := remote_pass htv
  rw [zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0)] at he
  refine ⟨_, he, ?_⟩
  rw [slow_apply, static, launch, snap_eq, ha.par, ha.z]

end Valid

end Three.Parabolic.Lens.Rig

/-!
## The physical cycle

We finish the one-step analysis by measuring the moment in the remote
formulation of the triple, so that even at infinity it is a continuous
function of launch data and step time. At the base it is simply the
horizontal moment of two sites, times one period. For orders at least
two the two-site formula is nonzero; only its magnitude, not its
argument, depends on the (scaled) radius of the base point. Thus on
a whole neighborhood we have estimates with a common phase.
-/

namespace Three.Parabolic

open Two Final Triple NC Compact Filter Topology
open Harmonic

variable {d : ℕ}

namespace Moment

theorem harmonic_smul (j : ℕ) (m : M) (r : ℝ) (q : Config (Fin 3) d) :
    harmonic j m (r • q) = (r ^ j) • harmonic j m q := by
  simp only [harmonic, Pi.smul_apply, map_smul, Complex.real_smul, Complex.ofReal_pow,
    mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-! ### Extension in remote variables -/

def sites (w : RemoteData d) (t : ℝ) :=
  Split.B.remotePos w.1 w.2.1
    ((Split.B.remote w.1 w.2.1 d).flowPhys t w.2.2.1).1

/-- Moment in terms of remote variables, including at the limit. -/
def reading (j : ℕ) (w : RemoteData d) :=
  ∫ t in 0..w.2.2.2, harmonic j w.1 (sites w t)

variable {w : RemoteData d}

theorem eventually_valid (hw : RemoteValid w) :
    ∀ᶠ u in 𝓝 w, RemoteValid u := by
  obtain ⟨hm, _, hp⟩ := hw
  have h := (Split.B.remote_familyOn d).eventually_passOrd (a := (w.1, w.2.1)) hm hp
  have t : ContinuousAt (fun w => ((w.1, w.2.1), w.2.2.2, w.2.2.1)) w := by fun_prop
  filter_upwards [t.eventually h, continuousAt_fst (Mass.isOpen_pos.mem_nhds hm)]
    with u hp hm
  exact ⟨hm, _, hp⟩

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContinuousAt.route {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (g ∘ f) x := hg.comp hf

theorem continuous_sites (hw : RemoteValid w) {t}
    (ht : t ∈ Set.uIcc 0 w.2.2.2) :
    ContinuousAt (Function.uncurry sites) (w, t) := by
  obtain ⟨hm, _, hp⟩ := hw
  have h := (Split.B.remote_familyOn d).continuousAt_flowPhys (g := fun _ z => z.1)
    (a := (w.1, w.2.1)) hm
    (fun _ _ _ z _ => show z.1 + 0 = z.1 from add_zero _) (by intros; exact continuousAt_snd.fst)
    hp ht
  have s : ContinuousAt (fun x => ((x.1.1, x.1.2.1), x.2, x.1.2.2.1)) (w, t) := by fun_prop
  have pos := (Split.B.ncAt_remotePos hm w.2.1 d).continuousAt
  exact ((ContinuousAt.route s.fst) pos).clm_apply ((ContinuousAt.route s) h)

theorem integral_cont {X : Type} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ → ℂ} {T : X → ℝ}
    (ht : Continuous T)
    (hf : ∀ x ∈ s, ∀ t ∈ Set.uIcc 0 (T x), ContinuousAt (Function.uncurry f) (x, t)) :
    ContinuousOn (fun x => ∫ t in 0..T x, f x t) s := by
  let clip x t := max (min 0 (T x)) (min (max 0 (T x)) t)
  let g (x : s) (t : ℝ) := f x (clip x t)
  have hg : Continuous (Function.uncurry g) := by
    rw [continuous_iff_continuousAt]
    intro p
    have h := hf p.1 p.1.2 (clip p.1 p.2)
      ⟨le_max_left .., max_le (min_le_left .. |>.trans (le_max_left ..)) (min_le_left ..)⟩
    have v : ContinuousAt (fun q => (q.1.val, clip q.1 q.2)) p := by unfold clip; fun_prop
    exact h.tendsto.comp v
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := 0) (μ := MeasureTheory.volume) hg (ht.comp continuous_subtype_val)).congr ?_
  intro x
  refine intervalIntegral.integral_congr (fun t h => ?_)
  have hm : t ≤ max 0 (T x) := h.2
  have hl : min 0 (T x) ≤ t := h.1
  dsimp only [g, clip]
  rw [min_eq_right hm, max_eq_right hl]

theorem continuous_reading (hw : RemoteValid w) (j : ℕ) :
    ContinuousAt (reading j) w := by
  refine ContinuousOn.continuousAt (s := {w | RemoteValid w}) ?_ (eventually_valid hw)
  refine integral_cont continuous_snd.snd.snd ?_
  intro x hx t ht
  have v := (continuous_harmonic j).continuousAt.tendsto.comp
    (continuousAt_fst.fst.prodMk (continuous_sites (w := x) hx ht))
  exact v

variable {m : M} {σ t : ℝ} {x y : Pt d}

theorem reading_eq (hw : RemoteValid (m, σ, shrink σ x, t)) (hs : 0 < σ) (j : ℕ) :
    reading j (m, σ, shrink σ x, t) = (σ ^ j) • stepMoment j m x t := by
  obtain ⟨hm, _, hp⟩ := hw
  rw [stepMoment, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  have h := (Split.B.morphism_unshrink hm hs d).flowPhys hp hu
  dsimp only at h
  rw [shrink_inv_shrink hs.ne', div_one, one_mul] at h
  let z := (Split.B.reg m d).flowPhys u x
  have hz : shrink σ z = (Split.B.remote m σ d).flowPhys u (shrink σ x) := by
    rw [show z = _ from h, shrink_shrink_inv hs.ne']
  dsimp only [sites]
  rw [← hz, shrink_apply, Split.remotePos_scaled, harmonic_smul]
  rfl

theorem remote_pass (hp : Split.B.Pass m t x y)
    (hw : RemoteValid (m, σ, shrink σ x, t)) (hs : 0 < σ) :
    (Split.B.remote m σ d).PassOrd (shrink σ x) (shrink σ y) t := by
  obtain ⟨hm, z, hz⟩ := hw
  have h := Split.B.pass_unshrink hm hs hz
  dsimp only at h
  rw [shrink_inv_shrink hs.ne'] at h
  rw [hp.unique h hm, shrink_shrink_inv hs.ne']
  exact hz

/-! ### Two sites -/

theorem weight {m M R S : ℝ} (hm : 0 < m) (hM : m < M)
    (hr : 0 < R) (hs : 0 < S) {j : ℕ} (hj : 2 ≤ j) :
    M * (R / M * S) ^ j < m * (R / m * S) ^ j := by
  obtain _ | n := j
  · omega
  have e (x : ℝ) (hx : 0 < x) :
      x * (R / x * S) ^ (n + 1) = (R * S) * (R / x * S) ^ n := by
    rw [pow_succ', ← mul_assoc, ← mul_assoc x, mul_div_cancel₀ _ hx.ne']
  have h := hm.trans hM
  rw [e M h, e m hm]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hr hm hM) hs)
    (mul_nonneg (div_pos hr h).le hs.le) (by omega)) (mul_pos hr hs)

theorem term_norm {v : V d} {a : ℝ} (ha : 0 < a) (P : ℝ) (j : ℕ) :
    ‖(a : ℂ) * plus ((P / a) • v) ^ j‖ =
      a * (|P| / a * ‖plus v‖) ^ j := by
  rw [map_smul, Complex.real_smul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos ha]

-- With unequal singleton-vs-binary masses there is no cancellation:
-- the lighter one's contribution is larger in norm (power > 1).
theorem two_sites {v : V d} (hv : plus v ≠ 0)
    (s : Split) (hm : m.Pos) (h : m s.c < m s.a + m s.b)
    {j : ℕ} (hj : 2 ≤ j) :
    harmonic j m (s.writeQ m (v, 0)) ≠ 0 := by
  rw [harmonic, s.sum_labels, Split.writeQ_a, Split.writeQ_b, Split.writeQ_c]
  simp only [smul_zero, add_zero]
  rw [← add_mul, ← Complex.ofReal_add]
  intro he
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left he)
  have r := Real.sqrt_pos_of_pos (s.xMode_red_pos hm)
  rw [norm_neg, term_norm (add_pos (hm _) (hm _)), term_norm (hm _), abs_mul, abs_neg,
    abs_mul, Split.abs_sign, one_mul, abs_of_pos r] at hn
  exact (weight (hm _) h r (norm_pos_iff.mpr hv) hj).ne hn

theorem plus_ray {p : Param} {z : Center d} (hd : d = 2 ∨ d = 3)
    (hz : Profile p z) :
    plus (ray p z).1.1 ≠ 0 := by
  have u : Geographic.ReducedOK p.1 z := fun _ => hz.area.trans_le (le_abs_self _)
  have h := Geographic.longitudeOK_reduced hd u 0
  rw [Geographic.LongitudeOK, neg_zero, azimuth_zero] at h
  intro he
  have hr := congrArg Complex.re he
  simp only [plus_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hr
  exact h.ne' hr

open Lens

variable (D : Rig d)

def unitSites :=
  Split.B.writeQ D.p.mass ((ray D.p D.z).1.1, 0)

def target (j : ℕ) := harmonic j D.p.mass (unitSites D)

def phase (j : ℕ) : ℂ →L[ℝ] ℝ := innerSL ℝ (target D j)

variable {D} (h : D.Valid)
include h

theorem target_ne {j} (hj : 2 ≤ j) : target D j ≠ 0 :=
  two_sites (plus_ray h.dim h.profile) _ h.params.2
    (lt_of_le_of_lt (h.profile.order (show Split.B.c ≤ Split.B.a by decide))
      (lt_add_of_pos_right _ (h.params.2 _))) hj

def baseData (D : Rig d) (b : Bool) (a : Arg d) : RemoteData d :=
  (D.p.mass, 0, slow 0 (D.launch b a), period D.p)

variable {a : Arg d}

theorem valid (ha : D.Base a) (b : Bool) :
    RemoteValid (baseData D b a) := by
  obtain ⟨_, hp, _⟩ := h.remote_ref ha b Set.right_mem_uIcc
  exact ⟨h.params.2, _, hp⟩

theorem at_base (ha : D.Base a) (b : Bool) {s}
    (hs : s ∈ Set.uIcc 0 (period D.p)) :
    sites (baseData D b a) s = (localPort b a).2.1 • unitSites D := by
  obtain ⟨y, hp, he⟩ := h.remote_ref ha b hs
  dsimp only [sites, baseData]
  rw [hp.flowPhys_eq (Split.B.remote_valid h.params.2 0 d), Split.remotePos_apply,
    zero_smul, he, unitSites, ← map_smul, Prod.smul_mk, smul_zero]

theorem phase_pos (ha : D.Base a) (b : Bool) {j : ℕ} (hj : 2 ≤ j) :
    0 < phase D j (reading j (baseData D b a)) := by
  have f : reading j (baseData D b a) =
      ∫ _ : ℝ in 0..period D.p, ((localPort b a).2.1 ^ j) • target D j := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [at_base h ha b hs, harmonic_smul]
    rfl
  rw [f, intervalIntegral.integral_const, sub_zero, map_smul, map_smul]
  refine mul_pos (period_pos h.params) (mul_pos (pow_pos ((h.clear ha).xpos b) _) ?_)
  change 0 < inner ℝ (target D j) (target D j)
  rw [real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (target_ne h hj)) _

end Moment

/-! ### Assembly of one cycle

We now work over a neighborhood of the compact base, fitting
the zoomed and physical views together. Shrinking a common
margin (`δ` in `machine`, unrelated to the auxiliary step
variable), we can take it and its reciprocal as the lower
and upper bounds for time and scaled moments.
-/

theorem endpoint_pass (hd : d = 2 ∨ d = 3)
    {c : EpochCut} {x y : Loc d} {t l : ℝ} (h : OnOrbit c c x y t l) (θ : ℝ) :
    Split.B.Pass x.1.mass t (endpoint c θ x) (endpoint c (θ + l) y) := by
  have hm := h.start.param.2
  have p := (Split.A.pass_change_iff .B hm).mpr h.pass
  rw [Split.change_mapPt] at p
  rw [endpoint, endpoint, atCut, atCut, h.params]
  have q := (Split.B.pass_map_iff hm (isRot_azimuth hd θ).isOrth.norm_map).mpr p
  rw [mapPt_mapPt] at q
  rw [azimuth_add hd]
  exact q

theorem chrono_pass (hd : d = 2 ∨ d = 3)
    {c : EpochCut} {x y : Loc d} {t l : ℝ} (h : OnOrbit c c x y t l) (θ : ℝ) (b : Bool) :
    Split.B.Pass x.1.mass (orient b t)
      (endpoint c θ (if b then x else y))
      (endpoint c (θ + orient b l) (if b then y else x)) := by
  cases b
  · have p := (endpoint_pass hd h (θ + -l)).symm h.start.param.2
    rw [neg_add_cancel_right] at p
    exact p
  · exact endpoint_pass hd h θ

namespace Lens.Rig

variable (D : Rig d)

def input (x : StepArg d) : Arg d := (x.1, x.2.1, x.2.2.1)

def logbook (b : Bool) (x : StepArg d) :=
  D.chron b (input x) x.2.2.2

def duration (b : Bool) (x : StepArg d) :=
  (D.logbook b x).2.2

def logData (b : Bool) (x : StepArg d) : RemoteData d :=
  (x.1.mass, x.2.1 ^ 2, (D.logbook b x).1, D.duration b x)

def base : Set (StepArg d) :=
  {D.p} ×ˢ ({0} ×ˢ (profile (rate D.p) D.z ×ˢ {0}))

def shell (δ : ℝ) := Metric.cthickening δ D.base

def machine (δ : ℝ) : Cycle d where
  e := D.engine
  cut := D.cut
  chron := D.logbook
  δ := δ
  low := δ
  high := 1 / δ
  phase := Moment.phase D
  footprint := ⋃ b, D.logData b '' D.shell δ
  shell := D.shell δ

def Framed (b : Bool) (a : Arg d) : Prop :=
  ∀ θ, D.frame b a θ = shrink (a.2.1 ^ 2) (endpoint D.cut θ (loc b a))

structure Truth (b : Bool) (a : Arg d) : Prop where
  orbit : OnOrbit D.cut D.cut (loc b a) (loc b (D.after b a))
    (D.hit b (diag a)) (D.yaw b (diag a))
  frame : D.Framed b a
  frame' : D.Framed b (D.after b a)

structure Works (N : ℕ) (δ : ℝ) (x : StepArg d) (b : Bool) : Prop where
  nc : NCAt (D.logbook b) x
  time : D.duration b x ∈ Set.Icc δ (1 / δ)
  valid : RemoteValid (D.logData b x)
  moment : ∀ j ∈ Set.Icc 2 N,
    δ ≤ Moment.phase D j (Moment.reading j (D.logData b x)) ∧
    ‖Moment.reading j (D.logData b x)‖ ≤ 1 / δ
  truth : x.2.1 ≠ 0 → D.Truth b (input x)

theorem compact_base : IsCompact D.base :=
  isCompact_singleton.prod (isCompact_singleton.prod
    ((isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)).prod isCompact_singleton))

variable {D} {δ : ℝ} {x : StepArg d}

theorem mem_shell {p ε y θ}
    (hp : dist p D.p < δ) (he : ε ∈ Set.Ioo 0 δ)
    (hy : Good (rate D.p) D.z δ (rate p) y) (ht : |θ| < δ) :
    (p, ε, y, θ) ∈ D.shell δ := by
  obtain ⟨z, hz, h⟩ := hy.1
  refine Metric.mem_cthickening_of_dist_le _ (D.p, 0, z, 0) _ D.base ⟨rfl, rfl, hz, rfl⟩ ?_
  rw [Prod.dist_eq]
  refine max_le hp.le ?_
  dsimp only
  rw [Prod.dist_eq]
  dsimp only
  rw [Real.dist_0_eq_abs, abs_of_pos he.1]
  refine max_le he.2.le ?_
  rw [Prod.dist_eq]
  dsimp only
  rw [Real.dist_0_eq_abs]
  exact max_le h.le ht.le

theorem logData_cont {b} (h : NCAt (D.logbook b) x) :
    ContinuousAt (D.logData b) x :=
  ((ContinuousAt.route continuousAt_fst) nc_mass.continuousAt).prodMk
    ((continuousAt_snd.fst.pow _).prodMk (h.continuousAt.fst.prodMk h.continuousAt.snd.snd))

theorem buffer_bounds {X : Type} [TopologicalSpace X] {x : X}
    {f g : X → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hp : 0 < f x) :
    ∀ᶠ y in 𝓝 ((0 : ℝ), x), 0 < y.1 → y.1 ≤ f y.2 ∧ g y.2 ≤ 1 / y.1 := by
  have a : ContinuousAt Prod.fst ((0 : ℝ), x) := continuousAt_fst
  have b : ContinuousAt Prod.snd ((0 : ℝ), x) := continuousAt_snd
  have h : g x * 0 < 1 := (mul_zero _).trans_lt zero_lt_one
  filter_upwards [a.eventually_lt ((ContinuousAt.route b) hf) hp,
    (((ContinuousAt.route b) hg).mul a).eventually_lt continuousAt_const h] with y h₁ h₂
  intro hy
  exact ⟨h₁.le, (le_div_iff₀ hy).mpr h₂.le⟩

namespace Valid

variable (h : D.Valid) (ep : EpochCut.API d)
include h ep

theorem eventually_truth {a} (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 a, x.2.1 ≠ 0 → D.Truth b x := by
  have u := h.eventually_frame ep ha b
  filter_upwards [h.eventually_orbit ep ha b, u, (h.tendsto_after ep ha b).eventually u]
    with x ho hf hg
  intro he
  exact ⟨ho he, hf he, hg he⟩

theorem eventually_works (N : ℕ) (hx : x ∈ D.base) (b : Bool) :
    ∀ᶠ y in 𝓝 ((0 : ℝ), x), 0 < y.1 → D.Works N y.1 y.2 b := by
  obtain ⟨hp, he, hy, ht⟩ := hx
  change x.1 = D.p at hp
  change x.2.1 = 0 at he
  change x.2.2.2 = 0 at ht
  have ha : D.Base (input x) := ⟨hp, he, hy⟩

  have na : NCAt input x := by unfold input; nc
  have rb : NCAt (D.logbook b) x := by
    have nt : NCAt (fun x => x.2.2.2) x := by nc
    have u := h.nc_chron ep ha b
    rw [← ht] at u
    exact (na.pair nt).andThen u
  have ref : D.logData b x = Moment.baseData D b (input x) := by
    rw [logData, hp, he, duration, logbook, ht, h.chron_ref ep ha b, zero_pow two_ne_zero]
    rfl

  have p : 0 < D.duration b x := by
    change 0 < (D.logData b x).2.2.2
    rw [ref]
    exact period_pos h.params
  have t : ContinuousAt (D.duration b) x := rb.continuousAt.snd.snd

  have valid : RemoteValid (D.logData b x) := by rw [ref]; exact Moment.valid h ha b
  have cont := logData_cont rb
  have estm : ∀ᶠ y in 𝓝 ((0 : ℝ), x), ∀ j ∈ Set.Icc 2 N, 0 < y.1 →
      y.1 ≤ Moment.phase D j (Moment.reading j (D.logData b y.2)) ∧
      ‖Moment.reading j (D.logData b y.2)‖ ≤ 1 / y.1 := by
    refine (eventually_all_finite (Set.finite_Icc ..)).mpr ?_
    intro j hj
    have mc := (ContinuousAt.route cont) (Moment.continuous_reading valid j)
    have mp : 0 < Moment.phase D j (Moment.reading j (D.logData b x)) := by
      rw [ref]; exact Moment.phase_pos h ha b hj.1
    exact buffer_bounds ((ContinuousAt.route mc) (Moment.phase D j).continuous.continuousAt) mc.norm mp

  have v : Tendsto Prod.snd (𝓝 ((0 : ℝ), x)) (𝓝 x) := continuousAt_snd
  filter_upwards [v.eventually rb.eventually, buffer_bounds t t p,
    v.eventually (cont.eventually (Moment.eventually_valid valid)), estm,
    v.eventually (na.continuousAt.eventually (h.eventually_truth ep ha b))]
    with y hn ht hv hm ht'
  intro hδ
  exact ⟨hn, ht hδ, hv, fun j hj => hm j hj hδ, ht'⟩

theorem exists_buffer (N : ℕ) :
    ∃ δ > 0, ∀ x ∈ D.shell δ, ∀ b, D.Works N δ x b := by
  have hg : {(0 : ℝ)} ×ˢ D.base ⊆
      interior {y | ∀ b, 0 < y.1 → D.Works N y.1 y.2 b} := by
    rintro ⟨_, x⟩ ⟨rfl, hx⟩
    exact mem_interior_iff_mem_nhds.mpr (eventually_all.mpr (h.eventually_works ep N hx))
  rcases (isCompact_singleton.prod D.compact_base).exists_cthickening_subset_open
    isOpen_interior hg with ⟨δ, hδ, he⟩
  refine ⟨δ, hδ, ?_⟩
  intro x hx b
  rw [shell, D.compact_base.cthickening_eq_biUnion_closedBall hδ.le] at hx
  obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.mp hx
  have hd : dist (δ, x) (0, z) ≤ δ := by
    rw [Prod.dist_eq]
    dsimp only
    rw [Real.dist_0_eq_abs, abs_of_pos hδ]
    exact max_le le_rfl hx
  exact interior_subset
    (he (Metric.mem_cthickening_of_dist_le _ (0, z) _ _ ⟨rfl, hz⟩ hd)) b hδ

end Valid

theorem Truth.chron_eq {b} {a} (h : D.Truth b a) (θ : ℝ) :
    D.chron b a θ =
      (shrink (a.2.1 ^ 2)
        (endpoint D.cut θ (if b then loc b a else loc b (D.after b a))),
       shrink (a.2.1 ^ 2)
        (endpoint D.cut (θ + orient b (D.yaw b (diag a)))
          (if b then loc b (D.after b a) else loc b a)),
       orient b (D.hit b (diag a))) := by
  cases b
  · exact Prod.ext (h.frame' θ) (Prod.ext (h.frame _) rfl)
  · exact Prod.ext (h.frame θ) (Prod.ext (h.frame' _) rfl)

variable {N : ℕ}

theorem Works.record {b} {p ε y θ} (h : D.Works N δ (p, ε, y, θ) b)
    (hm : (p, ε, y, θ) ∈ D.shell δ) (he : ε ≠ 0)
    {x x' t} (hp : Split.B.Pass p.mass t x x')
    (hc : D.logbook b (p, ε, y, θ) = (shrink (ε ^ 2) x, shrink (ε ^ 2) x', t)) :
    (D.machine δ).StepRecord N b p ε y θ x x' t := by
  have hd : D.logData b (p, ε, y, θ) = (p.mass, ε ^ 2, shrink (ε ^ 2) x, t) := by
    rw [logData, duration, hc]
  have hv := h.valid
  rw [hd] at hv
  have hs := sq_pos_of_ne_zero he
  refine ⟨⟨?_, Moment.remote_pass hp hv hs⟩, hm, hc, ?_⟩
  · rw [← hd]
    exact Set.mem_iUnion.mpr ⟨b, _, hm, rfl⟩
  · intro j hj
    have u := h.moment j hj
    rw [hd, Moment.reading_eq hv hs, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos hs j), map_smul] at u
    exact u

theorem Valid.exists_cycle (h : D.Valid) (ep : EpochCut.API d) (k : ℕ) :
    ∃ c : Cycle d, c.Ready k D.p D.z := by
  obtain ⟨δ, hδ, hw⟩ := h.exists_buffer ep k
  have hc : IsCompact (D.shell δ) := D.compact_base.cthickening
  refine ⟨D.machine δ, h.split, h.mem, h.engine_ready ep, rfl, hδ, hδ, one_div_pos.mpr hδ,
    ?_, ?_, hc, fun b x hx => (hw x hx b).nc, ?_⟩
  · exact isCompact_iUnion fun b =>
      hc.image_of_continuousOn (fun x hx => (logData_cont (hw x hx b).nc).continuousWithinAt)
  · intro z hz
    obtain ⟨b, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
    exact (hw x hx b).valid
  · intro b p ε y hp he hy
    have hw0 := hw _ (mem_shell hp he hy (show |(0 : ℝ)| < δ by rwa [abs_zero])) b
    have ht : D.Truth b (p, ε, y) := hw0.truth he.1.ne'
    refine ⟨ht.orbit, hw0.time, ?_⟩
    intro θ hθ
    have hm := mem_shell hp he hy hθ
    exact (hw _ hm b).record hm he.1.ne' (chrono_pass h.dim ht.orbit θ b) (ht.chron_eq θ)

end Lens.Rig

public theorem cycle (api : Two.EpochAPI) : CycleTheorem := by
  intro d hd N p z h
  obtain ⟨c, hc⟩ := Lens.Rig.exists_valid hd h
  exact hc.exists_cycle (api.atDim hd) N

end Three.Parabolic

end

end OAI.MathematicalPhysics.NewtonianGravity
