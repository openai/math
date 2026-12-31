module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig.Fare
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora

open Stabilization

/-!
# East sky

Proof of long sky geometry: slow-deterioration ray tubes in the expanding chamber
for IV (in either pass). This file concludes `Sky`, adding a horizon
separation estimate via the tube control itself.

## Guide to long beams & ray solvers

These are ingredients of the laser, in particular “Outgoing waves near the
receiving horizon” (IV N3). The construction uses the same mechanism:
cones from the shrinking side, mild exponential costs of ray charts deep into
the expanding side, much stronger exponential decay of transport, and
logarithmic age cutoff. These are fixed **base** rays; here we are not
moving optical coordinates in a family or asserting exact eikonal phases
for perturbed metrics.

### Charts (cf. optical coordinates)

* `Sky.Dawn`: in the expanding chamber, use the continuation of rays through
  the belt for a filled metric, via `PRS.Flight`. It agrees with actual
  metric in the region needed. Arrange chronology of launches on all copies,
  rather than putting all nodes on one line. Get disjointness even modulo
  echoes (one can then work with a single periodic optical phase).
* `Sky.Path`: local diffeomorphisms from (launch labels, time) to spacetime,
  by the cone-rank and contact properties. Read off optical phase as
  first label; also make beam radius (trimmed label cost) and age (time
  before period shift). The bundle can have late accumulation; we only
  require closedness at bounded age. High regularity of paths bootstraps
  from matching in the belt, where we already have the shrinking-side charts.
* `Sky.Cruise`, `Sky.Fare`: use flight bounds for first variation, then chunks
  to higher jets, and invert, paying only polynomial in the requested order
  in the exponential rates. Export rate q⁻³² at order q. By Dawn
  gap to horizon is positive; here (`Sky.East`) to make it *quantitative*, if gap
  is too small walk radially to horizon, using tired-but-still-good jet
  bounds to ensure we cannot exit the bundle. Contradiction.
* The result is a `Road` (`Laser.Next.Lane`) for outgoing propagation,
  matching shrinking-side beam radius and phase on the belt. In both chambers treat a road
  as abstract geometry for transport: a lane with eikonal phase φ, ray
  vector v = a dφ for principal matrix a, and coordinates (time, label).
  Age increases at exactly unit rate in time. Away from singularities,
  shrinking-side roads used for exterior continuation are short by compactness.

### Ray solvers (cf. recursion at the base)

These go into `Laser.Next.Screen` for approximate WKB; solver proofs
in `Laser.Next`:

* `Return`: on-lane retarded transport solver in the active region, vanishing
  in an initial shadow rather than posing boundary data. Solve backwards-ray
  ODE normalized by age, with smooth stop in the shadow. For sources
  vanishing there nothing after entering shadow costs. Integration never
  needs infinite time since age is bounded below here.
* `Fare`: estimate solver jets. Trajectory derivatives while illuminated
  are cheap from the coordinates. For the matrix transport kernel use
  Duhamel on jets (cf. `Laser.Long.Jet`), assuming tests that just control
  value-level propagation on subintervals. Mild exponential losses in final
  age, retaining also the propagation decay in elapsed time.
* `Heat`: amplitude tests. On long roads use the thermal hypothesis on
  half-density transport along bicharacteristics. Converting to ordinary
  amplitude propagation adds a ratio of factors sqrt |J / v⁰|, J the
  Jacobian to (time, label); cheap by the same charts. Thus obtain elapsed-time
  exponential decay here with rate 1 up to mild loss.
* `Shutter`: cut off at age ~ 10⁶ q log K, already in defining the
  WKB solvers, not just on evaluation. Amplitude transport solved exactly
  on a younger window and phase transport even on an enlarged window.
  Late amplitude is tiny: use weight charging decay rate 1/2 to amplitudes,
  allowing very mild growth for phase and to cover solver losses.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

-- Keep a common API context across a stage.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray

open Set Filter Stabilization.Branching.Cal SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Cyl Stabilization.Branching.Cyl Bichar SmoothBranching.Ultra Stabilization.Branching.Ultra Geometry
open PRS PRS.Flight
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

namespace Rig.Ready

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]
variable {a : Rig} (h : a.Ready) {q : ℕ}

def daylight (a : Rig) (x : V 4) := a.shell.rev.sheet.gap (revT x)

lemma light (x) :
    daylight a x = rad (sp x) - a.shell.rev.sheet.r (-x 0) (angle (sp x)) := by
  simp [daylight, Sheet.gap, RadGraph.gap, RadGraph.base, Sheet.radGraph]

include h in
lemma light_step (x k) : daylight a (x + a.step k) = daylight a x := by
  let f := a.shell.rev.sheet.r
  have hp := h.header.rev.front.setting_f.periodic.sheet
  have e : Function.Periodic (fun t => f t (angle (sp x))) a.shell.P :=
    fun t => congrArg (fun s => s.r t (angle (sp x))) hp
  rw [h.period_eq] at e
  rw [light, light, sp_add, step, Fleet.sp_step, add_zero, Pi.add_apply]
  rw [show -(x 0 + a.fleet.step k 0) = -x 0 + (-k) • a.s.P by
    change -(x 0 + k * a.s.P) = _
    rw [neg_smul, zsmul_eq_mul, neg_add]]
  exact congrArg (_ - ·) (e.zsmul (-k) _)

include h in
lemma bright (x : V 4) (lo : a.beam.ρ x ≤ 2) : 0 < daylight a x := by
  obtain ⟨i, k, g, e⟩ := h.found ((low (by norm_num : (2:ℝ) ≤ 13) lo).1.trans_lt (by norm_num))
  rw [e, path, h.light_step]
  exact h.outside g

open SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next

lemma spare (lo : 10^9 ≤ q) : Tiny q * Long q < 0.125 := by
  have p : (10^9 : ℝ) ≤ q := by exact_mod_cast lo
  have pos : 0 < (q:ℝ) := by positivity
  unfold Tiny Long
  field_simp
  calc
    _ < ((10^9 : ℝ) * 0.125) := by norm_num
    _ ≤ _ := by
      gcongr
      exact p.trans (le_self_pow₀ (by linarith only [p]) (by decide))

lemma savings (lo : 10^9 ≤ q) (C : ℝ) :
    ∀ᶠ K : ℝ in atTop,
      C * Real.exp (Tiny q * (Long q * Real.log K + 1)) * K ^ (-0.125 : ℝ) < 1 := by
  let e := tendsto_rpow_neg_atTop (sub_pos.mpr (spare lo)) |>.const_mul
    (C * Real.exp (Tiny q))
  rw [mul_zero] at e
  filter_upwards [e.eventually (eventually_lt_nhds zero_lt_one), eventually_gt_atTop 0]
    with K lt pos
  rw [Real.rpow_def_of_pos pos, mul_assoc, ← Real.exp_add]
  rw [Real.rpow_def_of_pos pos, mul_assoc, ← Real.exp_add] at lt
  rw [show Tiny q * (Long q * Real.log K + 1) + Real.log K * -0.125 =
    Tiny q + Real.log K * -(0.125 - Tiny q * Long q) by ring]
  exact lt

/-- Travel a short way in a region of bounded derivatives. -/
lemma near_invoice (lo : 1 ≤ q) (f : V 4 → ℝ) (y : ℝ → V 4)
    {v : V 4} {C t M : ℝ} (t₀ : 0 ≤ t) (small : C*t < 1)
    (d : ∀ s, HasDerivAt y v s) (v₀ : ‖v‖ ≤ 1) (start : f (y 0) ≤ M)
    (ok : ∀ s ∈ Icc 0 t, ContDiffAt ℝ q f (y s) ∧ jnorm q f (y s) ≤ C) :
    ∀ᶠ s in 𝓝 t, f (y s) ≤ M + 1 := by
  have fd (s) (hs : s ∈ Icc 0 t) : HasDerivAt (f ∘ y) (fderiv ℝ f (y s) v) s :=
    ((ok s hs).1.differentiableAt (by exact_mod_cast (Nat.ne_zero_of_lt lo))).hasFDerivAt.comp_hasDerivAt
      s (d s)
  have cost s hs : ‖fderiv ℝ f (y s) v‖ ≤ C :=
    ((fderiv ℝ f (y s)).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) v₀).trans
      ((fderiv_le_jnorm lo).trans (ok s hs).2))
  have b := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (fd s hs).hasDerivWithinAt) cost (left_mem_Icc.mpr t₀) (right_mem_Icc.mpr t₀)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg t₀] at b
  have lt := (le_abs_self _).trans_lt (b.trans_lt small)
  have lt' : (f ∘ y) t < M + 1 := by
    change (f ∘ y) 0 ≤ M at start
    linarith only [lt, start]
  exact (fd t (right_mem_Icc.mpr t₀)).continuousAt.eventually (eventually_le_nhds lt')

def dirIn (x : V 4) : V 4 := -tx 0 (angle (sp x))

include h

lemma inward {x : V 4} (r : 0.114 ≤ radF (sp x)) {s} (hs : s ∈ Icc 0 (daylight a x)) :
    0.114 ≤ radF (sp (x + s • dirIn x)) ∧
      daylight a (x + s • dirIn x) = daylight a x - s := by
  rw [light] at hs
  have p := h.header.rev.front.setting_f.valid.pos (-x 0) (angle (sp x))
  have rp : 0 < rad (sp x) - s := by linarith only [hs.2, p]
  have e : sp (x + s • dirIn x) = (rad (sp x) - s) • angle (sp x) := by
    rw [dirIn, sp_add, sp_smul, sp_neg, sp_tx, sub_smul, rad_smul_angle, smul_neg, sub_eq_add_neg]
  have t : (x + s • dirIn x) 0 = x 0 := by simp [dirIn]
  rw [le_radF_iff (by norm_num) (by norm_num)] at r ⊢
  rw [light, light, e, rad_smul, abs_of_pos rp, rad_angle, mul_one, t, angle_smul rp, angle_angle]
  exact ⟨(sub_le_self _ hs.1).trans r, by ring⟩

lemma gap (lo : 10^9 ≤ q) (hi : q ≤ a.φ.θ.L^2) :
    ∀ᶠ K : ℝ in atTop, ∀ x : V 4, 0.114 ≤ radF (sp x) →
      a.beam.ρ x ≤ 1 → a.beam.age x ≤ Long q * Real.log K →
      K ^ (-0.125 : ℝ) ≤ daylight a x := by
  have one : 1 ≤ q := by omega
  obtain ⟨C, pos, ok⟩ := h.paved one hi (beamSymbol a.east)
  filter_upwards [savings lo C] with K price x r lane aged
  by_contra! small
  let M := Long q * Real.log K
  let B := C * Real.exp (Tiny q * (M+1))
  let r₂ := (1:ℝ)+1
  have two : r₂ = 2 := by norm_num [r₂]
  let T := daylight a x
  have positive : 0 < T := h.bright x (lane.trans (by norm_num))
  let y (s : ℝ) := x + s • dirIn x
  have zero : y 0 = x := by simp [y]
  rw [← zero] at lane aged
  have d s : HasDerivAt y (dirIn x) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (dirIn x)).const_add x
  have v : ‖dirIn x‖ ≤ 1 := by
    rw [dirIn, norm_neg, norm_tx]
    exact max_le (by simp) ((norm_le_rad _).trans (rad_angle _).le)
  let S := {s | a.beam.ρ (y s) ≤ r₂ ∧ a.beam.age (y s) ≤ M+1}
  have cl : IsClosed S := (h.closed (by norm_num [r₂] : r₂ ≤ 13) (M+1)).preimage
    (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt)
  have endT : T ∈ Icc 0 T := ⟨positive.le, le_rfl⟩
  suffices Icc 0 T ⊆ S by
    exact (h.bright _ ((this endT).1.trans two.le)).ne'
      ((h.inward r endT).2.trans (sub_self T))
  refine (cl.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    ⟨lane.trans (by norm_num [r₂]), aged.trans (le_add_of_nonneg_right zero_le_one)⟩ ?_
  intro t ht sub
  have early : B*t < 1 :=
    (mul_le_mul_of_nonneg_left (ht.2.trans small).le (show 0 ≤ B by unfold B; positivity)).trans_lt price
  have p s (hs : s ∈ Icc 0 t) := (ok _ (h.inward r (s := s) ⟨hs.1, hs.2.trans ht.2.le⟩).1 rfl
    ((sub hs).1.trans (by norm_num [r₂])))
  have b s (hs : s ∈ Icc 0 t) : C * Real.exp (Tiny q * a.beam.age (y s)) ≤ B := by
    have : 0 ≤ Tiny q := by unfold Tiny; positivity
    unfold B
    gcongr
    exact (sub hs).2
  exact mem_nhdsWithin_of_mem_nhds ((near_invoice one _ _ ht.1 early d v lane (fun s hs =>
    ⟨(p s hs).cd_ρ, (p s hs).j_ρ.trans (b s hs)⟩)).and (near_invoice one _ _ ht.1 early d v aged
    (fun s hs => ⟨(p s hs).cd_age, (p s hs).j_age.trans (b s hs)⟩)))

theorem sky {w} (hw : Wears a.fleet w) : LongSky a.s w :=
  Classical.epsilon_spec (p := LitSky a.s w) ⟨a.beam, {
    compat := h.compat hw
    road lo hi := h.road (by omega) hi
    gap := h.gap
  }⟩

end Rig.Ready

open Stabilization.Branching.Stab.Port.Control

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]

theorem east [Lor.PathTheory] [LocalTheory] [Node.Theory]
    [Stage] [Control.Base] [Requested] [SiteData] [StoryAPI] [RenderBaseAPI] [PoolAPI] [PoolPairsAPI] :
    EastAPI where
  sky {_} he {_ _} hJ d :=
    (pool_ready he (RenderBaseAPI.rendered he).bare.story.posture.header hJ d).mono
      fun h => h.sky h.route.safe.jacket.toWears

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Ray.Aurora.east

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora
