module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Pot.Interval
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Pot

/-!
# Central ray primitives

For the delay potentials (Mm1) we start with the primitive along
a ray at label zero. Parametrize by t from 0 to 1. The primitive
is a function of full synthetic coordinates y but ignores the
time coordinate. Here:
* `Ray` at y: path estimates through `window`, admissibility of
  the tilt (`solo`: fixed-t path is regular on y-scale ρ).
* `raw`: primitive of the `source` along the ray, radial derivative.
* Two kinds of spaced fees for foreign pulses. `ageFee` pays an
  inverse foreign age (even with subpower loss, if we include
  factor ρ in the charge). `thinFee` pays inverse foreign thickness
  for non-adjacent sites. Spacing for the latter comes from
  transversality: near any expensive lit point there's a
  `Crossing` and the foreign label sweeps at ordinary speed.
  Any direction in y can be tilted (by some rate dt) to keep
  foreign label stationary to first order (`tangent`).
* For adjacent encounters (`Neighbor`), tilting isn't needed:
  y slice directions at scale `sj` cost O(1) against foreign
  pulse estimates at aperture `nibWidth`, by alignment.
* Integrating a foreign pulse (`note`):
  - `pulse_size` at most polynomial times ρ; also
    `pulse_base` subpower, even ≲ b off adjacency, since
    linear pulse contribution is negligible there.
  - `pulse_adj` gradient/Hessian paid at endpoint glint,
    via aligned slices.
  - `pulse_cross` off adjacency. Gradient polynomial.
    For Hessian use the tilt in transverse encounters;
    gives a boundary cost at endpoint (foreign thin fee).
* `rawAll`: pulse-sourced potential. Reassemble as sum over
  `list` in our region. `stylus`: linear part, explicit
  radial component `stylus_ray`.
* `Patch`: costs in a mollification patch, through a
  Taylor estimate for rawAll. Bring the endpoint costs under
  control using glint and crossing fees at the original point.
  If the crossing fee is already at its worst we don't need
  the Hessian bound off adjacency.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.EAlg Filter
open SmoothBranching.Cyl hiding back
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology ContDiff

sb_fix_matrix

local macro:max "H" : term => `(Ten ℝ)
local macro:max "X" : term => `(V 4)
local macro:max "Z" : term => `(V 4 × ℝ)

variable [Zoom] [Depth] [Bench]

def span : Hy (X → ℝ) := fun y => ρ y - 32 * r
def wheel : Hy (Z → ℝ) := fun p => p.2 * span p.1 + 32 * r
def conePt : Hy (Half → Z → X) := fun h p =>
  put h 0 (wheel p) (bearing h p.1)
def path : Hy (Kit → Lift → Half → Z → X) := fun d i h p =>
  (chart d i).ψ (conePt h p)
def wall : Hy (Kit → Lift → Half → Z → Mat 10 10) := fun d i h p =>
  (h.sign * span p.1) • temper d i h (path d i h p) • readout d i (path d i h p)
def contents : Hy (Kit → Lift → Half → Fabric → Z → H) := fun d i h f p =>
  wall d i h p *ᵥ f (path d i h p)
def raw : Hy (Kit → Lift → Half → Fabric → Fabric) :=
  fun d i h f => jar (contents d i h f)

/-- Admissible-ray hypotheses at y, forced in a mollification patch. -/
structure Ray (d : Hy Kit) (i : Hy Lift) (h : Hy Half) (y : Hy X) : Prop where
  hd : Spot d
  hi : Ev (d.has i)
  loc : Ev (y ∈ (tube d i (7 / 2)).region)
  cone : Ev (OnCone h r y)
  far : r ≺ ρ y

variable [Early] [Slow] [Brief]
variable {d : Hy Kit} {i j : Hy Lift} {h : Hy Half} {y : Hy X} {t u v : Hy ℝ}

local macro:max "Pₜ" : term => `((y,t))
local macro:max "χ" : term => `(path d i h)
local macro:max "xₜ" : term => `(χ Pₜ)
local macro:max "Rᵢ" : term => `(age d i xₜ)

namespace Ray
open SmoothBranching.Extensions

variable (l : Ray d i h y)
include l

lemma tick : Ev (0 < r ∧ r ≤ ρ y ∧ 0 < span y) ∧
    span y ≐ ρ y ∧ R r y ≐ ρ y ∧ ρ y ≲[subp] 1 := by
  have m : Ev (y ∈ Ω d i) :=
    (in_Ω.and l.loc).mono fun h => h.1 _ _ _ (by norm_num) h.2
  unfold span; ugrow [l.far, cone_sizes r_pos l.cone, r_pos, Ω_R m]

variable (ht : Here t)
include ht

lemma wheel_pos : Ev (0 < wheel Pₜ ∧ 16 * soft r 0 < wheel Pₜ ∧ wheel Pₜ ≤ ρ y) := by
  filter_upwards [ht, l.tick.1] with _ ht w
  have e : soft r 0 = r := by simp [soft, Real.sqrt_sq w.1.le]
  rw [e]; dsimp [wheel]
  have g := mul_nonneg ht.1 w.2.2.le
  have f := mul_le_mul_of_nonneg_right ht.2 w.2.2.le
  unfold span at *
  constructor
  · linarith
  constructor <;> linarith

lemma step : Ev (conePt h Pₜ ∈ (tube d i (7 / 2)).region ∧ OnCone h r (conePt h Pₜ)) := by
  filter_upwards [l.wheel_pos ht, l.cone, l.loc] with _ w c m using
    Rectangular.step (Tube.rectangular _ _) m c (by simp) w.2.2 w.2.1

lemma window : Ev (Window d i xₜ) :=
  screen_ψ (l.hd.prism l.hi) l.hi (.of_forall (by norm_num)) ((l.step ht).mono And.left)

lemma mem : Ev (conePt h Pₜ ∈ Ω d i) :=
  (in_Ω.and (l.step ht)).mono fun h => h.1 _ _ _ (by norm_num) h.2.1

lemma inv : Ev (back d i xₜ = conePt h Pₜ) :=
  ((back_chart (l.hd.prism l.hi)).and (l.mem ht)).mono fun h => h.1 h.2

lemma sight : Sight d i xₜ := l.hd.venue.sight (l.window ht)

lemma central : Ev (Cone d i h xₜ) := by
  filter_upwards [l.inv ht, l.step ht] with _ e g
  rw [Cone, e]; exact g.2

lemma polar : Ev (ρ (back d i xₜ) = wheel Pₜ ∧ label d i h xₜ = 0 ∧
    sky d i h xₜ = bearing h y) := by
  filter_upwards [l.inv ht, l.wheel_pos ht, l.cone] with _ e w c
  rw [label, sky, e]
  exact ⟨ρ_put w.1.le c.unit, s_put w.1.le c.unit, bearing_put w.1 c.unit⟩

lemma sizes :
    Rᵢ ≐ wheel Pₜ ∧ Rᵢ ≐ t * ρ y + r ∧ thin d i xₜ ≐ r := by
  have e : Ev (wheel Pₜ = t * span y + 32 * r) := .of_forall rfl
  have k := (l.polar ht).mono fun g => And.intro g.1 g.2.1
  ugrow [e, k, l.tick, ht.ev, cone_sizes r_pos (l.central ht),
    (l.sight ht).soft_label (l.central ht), soft_tick r (label d i h xₜ)]

lemma plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Hy (E → Z)) (he : Ev (a 0 = Pₜ))
    (hy : AllJetAt subp (R r y) (fun z => (a z).1) 0)
    (ht' : AllJetAt subp (Rᵢ / ρ y) (fun z => (a z).2) 0) :
    AllJetAt subp (Rᵢ * rad xₜ) (fun z => χ (a z) - xₜ) 0 ∧
    AllJetAt subp (ρ y) (fun z => wall d i h (a z)) 0 := by
  have sign : Ev (|h.sign| = 1) := .of_forall (sign_abs h)
  have e := he.mono fun g => congrArg Prod.fst g
  have jb := (reg_bearing subp r_pos l.cone).plot (p := fun z => (a z).1) r_pos e hy
  have js : AllJetAt subp (ρ y) (fun z => span (a z).1) 0 := by
    unfold span
    pjet [(reg_ρ subp r_pos l.cone).plot (p := fun z => (a z).1) r_pos e hy, l.tick]
  have jw : AllJetAt subp Rᵢ (fun z => wheel (a z)) 0 := by
    unfold wheel; pjet [js, ht', (l.sight ht).ticks]
  have jy : AllJetAt subp Rᵢ (fun z => conePt h (a z)) 0 := by
    unfold conePt put; pjet [jw, sign, jb]
  have k := l.sight ht
  have jp := (k.ψ_diff (.refl _)).plot (g := fun z => conePt h (a z))
    (by ugrow [k.ticks]) (jy.sub (.const (by ugrow [reach r (back d i xₜ)])))
    ((he.and (l.inv ht)).mono fun g => (congrArg _ g.1).trans g.2.symm)
  refine ⟨jp, ?_⟩
  have eg := he.mono fun g => congrArg χ g
  have nz : Ev (Rᵢ * rad xₜ ≠ 0) := by ugrow [k.ticks]
  have t1 := k.solo_readout.plot (g := fun z => χ (a z)) nz jp eg
  have t2 := (k.solo_temper (l.central ht)).plot (g := fun z => χ (a z)) nz jp eg
  unfold wall; pjet [t1, t2, js, sign]

lemma solo :
    Band subp (Rᵢ * rad xₜ) (ρ y) (fun z => χ (z, t) - xₜ) y ∧
    Band subp (ρ y) (ρ y) (fun z => wall d i h (z, t)) y := by
  apply l.plot ht (fun z => (y + ρ y • z, t)) (.of_forall (by simp))
  · dsimp; pjet [reach r y, l.tick]
  · exact .const (by ugrow [l.tick, ht.ev, l.sizes ht])

lemma band :
    Band subp (Rᵢ * rad xₜ) Rᵢ (fun z => χ z - xₜ) Pₜ ∧
    Band subp (ρ y) Rᵢ (wall d i h) Pₜ := by
  apply l.plot ht (fun z => Pₜ + Rᵢ • z) (.of_forall (by simp))
  · change AllJetAt subp _ (fun z : Z => y + Rᵢ • z.1) _
    pjet [reach r y, l.tick, l.sizes ht, ht.ev]
  · change AllJetAt subp _ (fun z : Z => t + Rᵢ • z.2) _
    pjet [l.tick, l.sizes ht, ht.ev]

lemma cd (n : ℕ) : Ev (ContDiffAt ℝ n χ Pₜ) := by
  filter_upwards [(l.band ht).1.cd (by ugrow [(l.sight ht).ticks]) n] with _ c
  simpa using c.add (contDiffAt_const (c := xₜ))

omit [Early] [Slow] [Brief] ht in
lemma cone_cd : Ev (ContDiffAt ℝ ∞ (conePt h) Pₜ ∧ ContDiffAt ℝ ∞ wheel Pₜ) := by
  filter_upwards [l.cone] with _ c
  have w : ContDiffAt ℝ ∞ wheel Pₜ :=
    (contDiffAt_snd.mul (((smooth_ρ c.pos).comp (f := Prod.fst) Pₜ contDiffAt_fst).sub
      contDiffAt_const)).add
      contDiffAt_const
  have a := (contDiffAt_const (c := h.sign)).mul w
  exact ⟨(contDiffAt_const.add a).tx (a.smul ((smooth_bearing h c.pos).comp
    (f := Prod.fst) Pₜ contDiffAt_fst)), w⟩

lemma central_germ : Ev (∀ᶠ z in 𝓝 Pₜ, label d i h (χ z) = 0) := by
  filter_upwards [l.mem ht, l.cone, l.cone_cd (t := t), l.wheel_pos ht,
      back_chart (l.hd.prism l.hi), Ω_open] with _ m c k w e op
  filter_upwards [k.1.continuousAt.eventually ((op _ _).mem_nhds m),
    k.2.continuousAt.eventually (Ioi_mem_nhds w.1), continuousAt_fst (p := Pₜ) |>.eventually
      c.eventually] with z m w c
  rw [label, path, e m]
  exact s_put (le_of_lt w) c.unit

omit [Early] [Slow] [Brief] ht in
lemma ray_unit : ‖ray (bearing h y)‖ ≐ 1 := by
  have e : Ev (rad (ray (bearing h y)) ^ 2 = 1 ^ 2 + 1 ^ 2) := by
    filter_upwards [l.cone] with _ c
    rw [rad_sq', ray, tx_zero, ρ, sp_tx, c.unit]
  ugrow [e, radius_tick (ray (bearing h y))]

omit ht in
lemma cone_diff : ‖conePt h (y, v) - conePt h Pₜ‖ ≐ ρ y * (v - t) := by
  have e : Ev (‖conePt h (y, v) - conePt h Pₜ‖ =
      |(v - t) * span y| * ‖ray (bearing h y)‖) := by
    refine .of_forall ?_
    intro
    have e (u : ℝ) : conePt h (y, u) =
        (h.sign * wheel (y, u)) • ray (bearing h y) := by
      rw [conePt, put, ray, ← tx_smul, mul_one, zero_add]
    have f : wheel (y, v) - wheel (y, t) = (v - t) * span y := by dsimp [wheel]; ring
    rw [e, e, ← sub_smul, ← mul_sub, f, norm_smul, Real.norm_eq_abs, abs_mul, sign_abs, one_mul]
  ugrow [l.ray_unit, l.tick, e]

lemma gap (hv : Here v) (g : v - t ≺[subp] 1) :
    ‖χ (y, v) - xₜ‖ ≐[subp] rad xₜ * ρ y * (v - t) := by
  have p := l.sight ht
  have e := l.cone_diff (t := t) (v := v)
  have eqn : Ev (‖conePt h (y, v) - back d i xₜ‖ = ‖conePt h (y, v) - conePt h Pₜ‖ ∧
      ‖back d i (χ (y, v)) - back d i xₜ‖ = ‖conePt h (y, v) - conePt h Pₜ‖) := by
    filter_upwards [l.inv ht, l.inv hv] with _ a b
    rw [a, b]; exact ⟨rfl, rfl⟩
  have m := p.ψ_lip (z := conePt h (y, v)) (by norm_num) (l.window ht)
    (by ugrow [eqn, e, g, l.tick, mac_subp])
  change ‖χ (y, v) - xₜ‖ ≲[subp] _ at m
  have n := p.lip (y := χ (y, v)) (by norm_num) (by norm_num) (l.window ht)
    (by ugrow [m, eqn, e, g, l.tick, p.ticks])
  ugrow [n, m, eqn, e, p.ticks]

lemma velocity : Ev (pitch d i h xₜ • fderiv ℝ χ Pₜ (0, 1) =
    -(span y * h.sign * (rad xₜ * pace d i h xₜ)) • ((met d.g xₜ)⁻¹ *ᵥ reed d i h xₜ)) := by
  have p := l.sight ht
  have len := l.hd.venue.lift_length l.hi
  filter_upwards [l.cd ht 1, ψ_reg_at p.prism (l.mem ht) 1, l.inv ht, l.polar ht,
    p.ray_physical len (l.central ht), p.raise len (l.central ht)] with _ c cψ e sky ray f
  have dc := (c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))
  have dw : HasDerivAt (fun u => wheel (y, u)) (span y) t := by
    simpa only [one_mul, wheel] using ((hasDerivAt_id' t).mul_const (span y)).add_const (32 * r)
  have dz := (deriv_put_ρ h 0 _ (bearing h y)).scomp t dw
  have dx := (cψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun u => conePt h (y, u)) t dz
  rw [dc.unique dx, map_smul, map_smul, ← sky.2.2, ← jacmat_mulVec, ← e, ray, f]
  simp only [smul_smul, smul_neg, neg_mul, neg_smul, neg_neg]
  congr 1
  ring

omit ht in
lemma well {f : Hy Fabric}
    (hf : ∀ (t' : Hy ℝ), Here t' → ∀ n : ℕ, Ev (ContDiffAt ℝ n f (χ (y, t')))) :
    Well (contents d i h f) y := by
  refine ⟨fun n {t'} ht' => ?_⟩
  filter_upwards [hf t' ht' n, l.cd ht' n,
    (l.band ht').2.cd (by ugrow [(l.sight ht').ticks]) n] with _ hf dp w
  exact w.matrix_mulVec (hf.comp _ dp)

end Ray

open intervalIntegral

section
omit [Early] [Slow] [Brief]
variable [UIdx] {d : Kit} {i : Lift} {h : Half} {y : X} {f : Fabric}

lemma contents_source (d : Kit) (i : Lift) (h : Half) (f : Fabric) (p : Z) :
    contents d i h f p = (h.sign * span p.1) • source d i h f (path d i h p) := by
  rw [contents, wall, Matrix.smul_mulVec, Matrix.smul_mulVec]; rfl

lemma radial (hy : 0 < ρ y) (s0 : span y ≠ 0)
    (c : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (contents d i h f) (y, t)) :
    fderiv ℝ (raw d i h f) y (ray (bearing h y)) = source d i h f (path d i h (y, 1)) := by
  let g t := contents d i h f (y, t)
  let z u := put h (s h y) (wheel (y, u)) (bearing h y)
  have w : wheel (y, 1) = ρ y := by simp [wheel, span]
  have dw : HasDerivAt (fun u => wheel (y, u)) (span y) 1 := by
    simpa only [wheel, one_mul] using ((hasDerivAt_id' (1 : ℝ)).mul_const (span y)).add_const (32 * r)
  have e : (fun u => raw d i h f (z u)) =ᶠ[𝓝 1] fun u => ∫ t in (0 : ℝ)..u, g t := by
    filter_upwards [dw.continuousAt.eventually (Ioi_mem_nhds (w.symm ▸ hy : 0 < wheel (y, 1)))] with u hu
    have hρ : ρ (z u) = wheel (y, u) := ρ_put (le_of_lt hu) (rad_bearing h hy)
    have hb : bearing h (z u) = bearing h y := bearing_put hu (rad_bearing h hy)
    have sp : span (z u) = u * span y := by rw [span, hρ, wheel, add_sub_cancel_right]
    have eq : (fun t => contents d i h f (z u, t)) = fun t => u • g (u * t) := by
      funext t
      have qw : wheel (z u, t) = wheel (y, u * t) := by dsimp only [wheel]; rw [sp]; ring
      have q : path d i h (z u, t) = path d i h (y, u * t) := by
        dsimp only [path, conePt]; rw [qw, hb]
      rw [contents_source, q]
      dsimp only [g]
      rw [sp, mul_left_comm h.sign, mul_smul, contents_source]
    rw [raw, jar, eq, integral_smul, smul_integral_comp_mul_left, mul_zero, mul_one]
  have cf (t) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ContDiffAt ℝ 1 g t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (c t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have h1 := cf 1 Set.right_mem_uIcc
  obtain ⟨set, hs, op, m⟩ := mem_nhds_iff.mp (h1.eventually (by decide))
  have cs : ContinuousOn g set :=
    fun x hx => (show ContDiffAt ℝ 1 g x from hs hx).continuousAt.continuousWithinAt
  have ci : ContinuousOn g (Set.uIcc (0 : ℝ) 1) :=
    fun t ht => (cf t ht).continuousAt.continuousWithinAt
  have de := (integral_hasDerivAt_right ci.intervalIntegrable
    (cs.stronglyMeasurableAtFilter op 1 m) h1.continuousAt).congr_of_eventuallyEq e
  have z1 : z 1 = y := by unfold z; rw [w, put_s]
  have dz : HasDerivAt z (span y • h.sign • ray (bearing h y)) 1 := (deriv_put_ρ _ _ _ _).scomp 1 dw
  have df : DifferentiableAt ℝ (raw d i h f) (z 1) := by
    rw [z1]; exact (jar_cd c (by decide)).differentiableAt (by simp)
  have eq := (df.hasFDerivAt.comp_hasDerivAt 1 dz).unique de
  unfold g at eq
  rw [z1, map_smul, map_smul, smul_smul, mul_comm (span y), contents_source] at eq
  exact smul_right_injective _ (mul_ne_zero (abs_pos.mp ((sign_abs h).symm ▸ one_pos)) s0) eq

lemma endpoint : path d i h (y, 1) = (chart d i).ψ (setS h y 0) := by
  simp [path, conePt, wheel, span, setS_eq]
end

/-! ## Foreign-site fees -/

open Classical in
def ageFee : Hy (Kit → Lift → Lift → Half → X → ℝ → ℝ) :=
  fun d i j h y t =>
    let x := path d i h (y, t)
    if Lit d j x then 1 + ρ y / age d j x else 1

open Classical in
def thinFee : Hy (Kit → Lift → Lift → Half → X → ℝ → ℝ) :=
  fun d i j h y t =>
    let x := path d i h (y, t)
    if Lit d j x then 1 + (thin d j x)⁻¹ else 1

local macro:max "Rⱼ" : term => `(age d j xₜ)
local macro:max "dⱼ" : term => `(thin d j xₜ)
local macro:max "wa" : term => `(ageFee d i j h y)
local macro:max "wt" : term => `(thinFee d i j h y)
variable {k : Hy Half}
local macro:max "Λ" : term => `(label d j k ∘ χ)

omit [Early] [Slow] [Brief] in
lemma fees_on (hj : Ev (Lit d j xₜ)) :
    Ev (wa t = 1 + ρ y / Rⱼ ∧ wt t = 1 + dⱼ⁻¹) :=
  hj.mono fun e => by simp only [ageFee, thinFee, ite_eq_left e, true_and]

omit [Early] [Slow] [Brief] in
lemma fees_off (hj : ¬Ev (Lit d j xₜ)) :
    Ev (wa t = 1 ∧ wt t = 1) :=
  (ev_not.mpr hj).mono fun e => by simp only [ageFee, thinFee, ite_eq_right e, true_and]

namespace Ray

variable (l : Ray d i h y)
include l

lemma fees (j : Hy Lift) (t : Hy ℝ) :
    Ev (1 ≤ ageFee d i j h y t ∧ 1 ≤ thinFee d i j h y t) ∧
    ageFee d i j h y t ≲[subp] r⁻¹ ∧ thinFee d i j h y t ≲[subp] r⁻¹ := by
  by_cases hj : Ev (Lit d j (χ (y, t)))
  · ugrow [l.tick, fees_on hj, (l.hd.venue.sight hj).ticks]
  · ugrow [l.tick, fees_off hj]

lemma age_spaced : Spaced subp wa where
  one {u} _ := (l.fees j u).1.mono And.left
  upper {u} _ := (l.fees j u).2.1
  gap {v t} hv ht g := by
    have f := l.fees j v
    have h₁ := l.fees j t
    by_cases a : Ev (Lit d j (χ (y, v)))
    swap; · ugrow [g, f, h₁, fees_off a]
    by_cases b' : Ev (Lit d j (χ (y, t)))
    swap; · ugrow [g, f, h₁, fees_off b']
    have p := l.hd.venue.sight a
    have q := l.hd.venue.sight b'
    have tri : Ev (‖χ (y, v) - χ (y, t)‖ ≤
        ‖χ (y, v) - (d.vertex j).x‖ + ‖χ (y, t) - (d.vertex j).x‖) :=
      .of_forall (by intro; rw [norm_sub_rev (χ (y, t))]; apply norm_sub_le_norm_sub_add_norm_sub)
    ugrow [g, l.gap ht hv g, l.tick, p.ticks, q.ticks, fees_on a, fees_on b',
      p.displacement_age, q.displacement_age, radius_diff (χ (y, t)) (χ (y, v)), tri]

lemma age_poly : Spaced poly wa where
  one ht := l.age_spaced.one ht
  upper ht := (l.age_spaced.upper ht).mono subp_poly
  gap hv ht g := (l.age_spaced.gap hv ht (by ugrow [g, subp_poly])).mono subp_poly

omit l in
lemma window_of_lit {x : Hy X} (h : Ev (Lit d j x)) : Ev (Window d j x) :=
  screen_nest (.of_forall (by norm_num)) (.of_forall (by norm_num)) h

variable [Deep]

lemma encounter (ht : Here t) (hj : Ev (Window d j xₜ)) (dj : dⱼ ≺[poly] 1) :
    Encounter d i j xₜ :=
  ⟨l.window ht, hj, by ugrow [l.sizes ht, r_poly], dj⟩

variable [PairAPI]

lemma foreign_ord (ho : Ev (Off d i j)) (ht : Here t) (hj : Ev (Lit d j xₜ)) :
    Rⱼ ≐[poly] 1 := by
  by_cases dj : dⱼ ≺[poly] 1
  · exact (PairAPI.across l.hd (l.encounter ht (window_of_lit hj) dj) ho).right
  · ugrow [(l.hd.venue.sight hj).ticks, dj, subp_poly]

lemma foreign_age (ne : Ev (i ≠ j)) (ht : Here t) (hj : Ev (Lit d j xₜ)) :
    Rⱼ⁻¹ ≲[poly] wa t := by
  have p := (l.hd.venue.sight hj).ticks
  have w := l.fees j t
  by_cases a : Ev (Adj d i j)
  swap; · ugrow [l.foreign_ord (ne.and (ev_not.mpr a)) ht hj, w]
  by_cases dj : dⱼ ≺[poly] 1
  swap; · ugrow [p, w, dj]
  rcases PairAPI.aligned l.hd (l.encounter ht (window_of_lit hj) dj) a with h | h
  · ugrow [p, fees_on hj, h.ord, l.sizes ht, l.tick, ht.ev]
  · ugrow [w, h.ord]

lemma start (ho : Ev (Off d i j)) : wt 0 ≲[poly] 1 := by
  by_cases hj : Ev (Lit d j (χ (y, 0)))
  swap; · ugrow [fees_off hj]
  by_cases dj : thin d j (χ (y, 0)) ≺[poly] 1
  · have g := PairAPI.across l.hd (l.encounter here0 (window_of_lit hj) dj) ho
    ugrow [g.left, l.sizes here0, r_poly]
  · ugrow [fees_on hj, dj]

end Ray

omit [Early] [Slow] [Brief] in
lemma reed_d [UIdx] (d : Kit) (i : Lift) (h : Half) (x v : X) :
    rad x * fderiv ℝ (label d i h) x v = reed d i h x ⬝ᵥ v := by
  rw [fderiv_apply_eq_sum_pd, Finset.mul_sum]
  simp only [reed, rpd, smul_eq_mul, dotProduct]
  congr 1; funext; ring

lemma cone_label {x : Hy X} (p : Sight d j x) (hc : Ev (Cone d j k x)) :
    Ev (DifferentiableAt ℝ (label d j k) x) ∧ label d j k x ≲ thin d j x :=
  ⟨(Band.cd (p.solo_label hc) (by ugrow [p.ticks]) 1).mono fun h =>
      h.differentiableAt (by simp), by ugrow [cone_sizes r_pos hc]⟩

/-! ## Transverse passages -/

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma Band.weaken {E Y : Type} [NormedAddCommGroup E] [NormedAddCommGroup Y]
    [NormedSpace ℝ E] [NormedSpace ℝ Y] {F : Hy (Y → E)} {A s : Hy ℝ} {y : Hy Y} {p q : Budget}
    (f : Band p A s F y) (h : p ≤ q) : Band q A s F y :=
  f.mono_budget h

structure Crossing (d : Hy Kit) (i j : Hy Lift) (h k : Hy Half) (y : Hy X) (t : Hy ℝ) : Prop
    extends Ray d i h y where
  here : Here t
  off : Ev (Off d i j)
  window : Ev (Window d j (path d i h (y, t)))
  coneJ : Ev (Cone d j k (path d i h (y, t)))
  tiny : thin d j (path d i h (y, t)) ≺[poly] 1

local macro:max "Q₁" : term => `(glint d i (χ (y,1)))
local macro:max "sj" : term => `(√(Rⱼ*dⱼ))
local macro:max "σⱼ" : term => `(nibWidth d j xₜ)
local macro:max "zⱼ" : term => `(back d j xₜ)

section
variable [Deep] [PairAPI]

namespace Crossing

variable (c : Crossing d i j h k y t)
include c

omit [Slow] [Deep] [PairAPI] in
lemma sightJ : Sight d j xₜ := c.hd.venue.sight c.window

lemma across : Across d i j xₜ :=
  PairAPI.across c.hd (c.encounter c.here c.window c.tiny) c.off

lemma ord : Rᵢ ≐[poly] 1 ∧ Rⱼ ≐[poly] 1 ∧ ρ y ≐[poly] 1 := by
  ugrow [c.across.left, c.across.right, c.sizes c.here, c.tick, c.here.ev, subp_poly]

lemma speed : fderiv ℝ Λ Pₜ (0, 1) ≐[poly] 1 := by
  have p := c.sight c.here
  have hc := c.central c.here
  have l := c.hd.venue.lift_length c.hi
  have e : Ev (rad xₜ * (pitch d i h xₜ * fderiv ℝ Λ Pₜ (0, 1)) =
      -(span y * h.sign * (rad xₜ * pace d i h xₜ)) *
        bil (met d.g xₜ)⁻¹ (reed d i h xₜ) (reed d j k xₜ)) := by
    filter_upwards [c.velocity c.here, c.cd c.here 1, (cone_label c.sightJ c.coneJ).1] with _ e dc dj
    rw [fderiv_comp _ dj (dc.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      ← smul_eq_mul (a := pitch d i h xₜ), ← map_smul, e, reed_d, dotProduct_smul]
    have s : Matrix.IsSymm (met d.g xₜ)⁻¹ := (isSymm_mat _).inv
    rw [bil_comm s]; rfl
  have g : Ev (|h.sign| = 1) := .of_forall (sign_abs h)
  ugrow [p.pace_unit l hc, p.pitch_unit l hc, c.tick, c.ord, c.across.cross hc c.coneJ, g, e, p.ticks,
    subp_poly]

lemma pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Hy (X → E)}
    {A : Hy ℝ} (f : Solo subp A (Rⱼ * rad xₜ) F xₜ) :
    Band poly A 1 (F ∘ χ) Pₜ := by
  have hi := (c.sight c.here).ticks
  have hj := c.sightJ.ticks
  apply Solo.plot (g := fun z => χ (Pₜ + 1 • z)) (f.mono_budget subp_poly)
    (by ugrow [hj]) _ (.of_forall (by simp))
  exact (Band.narrow (t := 1) ((c.band c.here).1.weaken subp_poly)
    (by ugrow [hi]) (by ugrow [c.ord])).mono (by ugrow [c.ord])

lemma label_band : Band poly 1 1 Λ Pₜ :=
  (c.pull (c.sightJ.solo_label c.coneJ)).mono (by ugrow [c.ord])

lemma near (lit : Ev (Lit d j xₜ)) (hv : Here v) (g : v - t ≺[poly] 1) :
    Crossing d i j h k y v := by
  have p := c.sightJ
  have e := c.gap c.here hv (by ugrow [g, subp_poly])
  have b' : ‖χ (y, v) - xₜ‖ ≺[subp] rad xₜ := by ugrow [e, c.tick, p.ticks, g, subp_poly]
  refine ⟨c.toRay, hv, c.off, p.margin (by norm_num) (by norm_num) (by norm_num) lit b', ?_, ?_⟩
  · exact cone_near r_pos (by ugrow [c.tiny, c.ord]) c.coneJ
      (by ugrow [p.lip (by norm_num) (by norm_num) lit b', e, c.ord, g, subp_poly])
  · ugrow [p.size_diff (by norm_num) (by norm_num) lit b', e, c.ord, c.tiny, g, subp_poly]

open Set

omit c [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] [PairAPI] in
private lemma mvt (f k : ℝ → ℝ) (a b : ℝ) (h : ∀ u ∈ uIcc a b, HasDerivAt f (k u) u) :
    ∃ u ∈ uIcc a b, f b - f a = (b - a) * k u := by
  wlog le : a ≤ b generalizing a b
  · rw [uIcc_comm] at h ⊢
    obtain ⟨u, hu, e⟩ := this b a h (lt_of_not_ge le).le
    exact ⟨u, hu, by linarith⟩
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨a, left_mem_uIcc, by simp⟩
  rw [uIcc_of_le lt.le] at h ⊢
  obtain ⟨u, hu, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f k lt
    (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    (fun u hu => h u (Ioo_subset_Icc_self hu)) id (fun _ => 1)
    continuousOn_id (fun u _ => hasDerivAt_id u)
  exact ⟨u, Ioo_subset_Icc_self hu, by simpa using e.symm⟩

lemma between (lit : Ev (Lit d j xₜ)) (hv : Here v) (g : v - t ≺[poly] 1)
    (F : Hy (Z → ℝ))
    (hf : ∀ {s : Hy ℝ}, Crossing d i j h k y s → Band poly 1 1 F (y, s)) :
    ∃ s : Hy ℝ, Crossing d i j h k y s ∧
     Ev (F (y, v) - F Pₜ = (v - t) * fderiv ℝ F (y, s) (0, 1)) := by
  have near (s : Hy ℝ) (hs : Ev (s ∈ uIcc t v)) : Crossing d i j h k y s :=
    c.near lit (((c.here.and hv).and hs).mono fun e => uIcc_subset_Icc e.1.1 e.1.2 e.2)
      (by ugrow [hs.mono abs_sub_left_of_mem_uIcc, g])
  have df : Ev (∀ s ∈ uIcc t v, HasDerivAt (fun z => F (y, z)) (fderiv ℝ F (y, s) (0, 1)) s) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      ((hf (near s hs)).cd (.of_forall one_pos) 1).mono fun e =>
        (e.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))
  obtain ⟨s, w⟩ := ev_exists.mp (df.mono fun e => mvt _ _ _ _ e)
  exact ⟨s, near s (w.mono And.left), w.mono And.right⟩

lemma shift (lit : Ev (Lit d j xₜ)) (hv : Here v) (g : v - t ≺[poly] 1) :
    v - t ≲[poly] thin d j (χ (y, v)) + dⱼ := by
  obtain ⟨s, w, e⟩ := c.between lit hv g Λ fun w => w.label_band
  have c' := c.near lit hv g
  simp only [Function.comp_apply] at e
  ugrow [e, w.speed, (cone_label c.sightJ c.coneJ).2, (cone_label c'.sightJ c'.coneJ).2,
    c.sightJ.ticks, c'.sightJ.ticks]

lemma tangent (lit : Ev (Lit d j xₜ)) (w : Hy X) (hw : Ev (‖w‖ ≤ 1)) :
    ∃ a : Hy ℝ, a ≲[poly] 1 ∧
      ∀ {v : Hy ℝ}, Here v → (v - t ≺[poly] 1) →
        fderiv ℝ Λ (y, v) (w, a) ≲[poly] v - t := by
  have one : Ev (0 < (1 : ℝ)) := .of_forall one_pos
  let a : Hy ℝ := - fderiv ℝ Λ Pₜ (w, 0) / fderiv ℝ Λ Pₜ (0, 1)
  have small : a ≲[poly] 1 := by
    unfold a; vgrow [hw, c.speed, (c.label_band.derivative one).val]
  have nz : Ev (fderiv ℝ Λ Pₜ (0, 1) ≠ 0) := by ugrow [c.speed]
  let F : Hy (Z → ℝ) := fun p => fderiv ℝ Λ p (w, a)
  have val : Ev (F Pₜ = 0) := by
    filter_upwards [nz] with _ n
    unfold F
    rw [show (w, a) = (w, 0) + a • (0, 1) by ext <;> simp, map_add, map_smul, smul_eq_mul]
    unfold a; rw [div_mul_cancel₀ _ n, add_neg_cancel]
  have hf {s : Hy ℝ} (cs : Crossing d i j h k y s) : Band poly 1 1 F (y, s) :=
    ((cs.label_band.derivative one).clm_apply_const (B := 1) (by vgrow [hw, small])).mono (by ugrow [])
  refine ⟨a, small, fun {v} hv g => ?_⟩
  obtain ⟨s, cs, e⟩ := c.between lit hv g F hf
  change F (y, v) ≲[poly] v - t
  vgrow [((hf cs).derivative one).val, e, val]

end Crossing

lemma Ray.cross (l : Ray d i h y) (ho : Ev (Off d i j)) (ht : Here t)
    (big : ¬ wt t ≲[poly] 1) :
    Ev (Lit d j xₜ) ∧ ∃ k : Hy Half, Crossing d i j h k y t := by
  by_cases p : Ev (Lit d j xₜ)
  swap; · exfalso; ugrow [big, fees_off p]
  have dj : dⱼ ≺[poly] 1 := by ugrow [big, fees_on p]
  obtain ⟨k, hk⟩ := cone_exists r_pos (x := back d j xₜ)
    (by ugrow [dj, l.foreign_ord ho ht p])
  exact ⟨p, k, l, ht, ho, Ray.window_of_lit p, hk, dj⟩

lemma Ray.thin_spaced (l : Ray d i h y) (ho : Ev (Off d i j)) :
    Spaced poly wt where
  one {u} _ := (l.fees j u).1.mono And.right
  upper {u} _ := (l.fees j u).2.2.mono subp_poly
  gap {v t} hv ht g := by
    have f := l.fees j v
    have p := l.fees j t
    by_cases b₁ : wt t ≲[poly] 1
    · ugrow [f, p, g, b₁]
    by_cases b₂ : wt v ≲[poly] 1
    · ugrow [f, p, g, b₂]
    obtain ⟨lit, k, c⟩ := l.cross ho ht b₁
    ugrow [f, p, c.shift lit hv g, fees_on lit, fees_on (l.cross ho hv b₂).1, b₁, b₂]

/-! ## Slicing at fixed integration parameter -/

namespace Ray

omit [Deep] [PairAPI]
variable (l : Ray d i h y) (ht : Here t)
include l ht

variable {B : Hy ℝ} (hb : B ≲[poly] 1)
include hb

lemma wall_solo : Band poly (ρ y) (ρ y * B) (fun z => wall d i h (z, t)) y :=
  Band.narrow (Band.weaken (l.solo ht).2 subp_poly)
    (by ugrow [l.tick]) (by ugrow [hb])

lemma displ : Band poly (B * rad xₜ) (ρ y * B) (fun z => χ (z, t) - xₜ) y :=
  Band.sharpen (Band.weaken (l.solo ht).1 subp_poly)
    (by ugrow [l.tick]) (by ugrow [hb]) (by simp; ugrow [])
    (by ugrow [l.tick, (l.sight ht).ticks, subp_poly])

lemma pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hy (X → E)} {A s : Hy ℝ}
    (f : Solo subp A (s * rad xₜ) F xₜ)
    (hs : Ev (0 < s)) (b' : B ≲[poly] s) :
    Band poly A (ρ y * B) (fun z => F (χ (z, t))) y := by
  apply Solo.plot (g := fun z => χ (y + (ρ y * B) • z, t)) (f.mono_budget subp_poly)
    (by ugrow [hs, (l.sight ht).ticks])
    ((l.displ ht hb).mono (by ugrow [b'])) (.of_forall (by simp))

end Ray

/-! ## Aligned rays -/

/-- A lit encounter with an adjacent site. -/
structure Neighbor (d : Hy Kit) (i j : Hy Lift) (h : Hy Half) (y : Hy X) (t : Hy ℝ) : Prop
    extends Ray d i h y where
  here : Here t
  adj : Ev (Adj d i j)
  lit : Ev (Lit d j (path d i h (y, t)))

namespace Neighbor

variable (n : Neighbor d i j h y t)
include n

omit [Slow] [Deep] [PairAPI] in
lemma near : Sight d j xₜ := n.hd.venue.sight n.lit

lemma pair (dj : dⱼ ≺[poly] 1) :
    AlignedPair d i j xₜ ∨ AlignedPair d j i xₜ :=
  PairAPI.aligned n.hd (n.encounter n.here (Ray.window_of_lit n.lit) dj) n.adj

omit [Deep] [PairAPI] in
lemma ticks : Ev (0 < sj) ∧ sj ≲[poly] Rⱼ ∧ sj ≲[poly] 1 ∧ sj ≲[poly] σⱼ * Rⱼ := by
  have p := n.near
  ugrow [p.rates, p.nib_tick, p.ratio, subp_poly]

/-- Either we can afford differentiated costs in powers of
1/sj because of a bad angle at the original site, or the foreign
site is regular and has axial savings at least sj². -/
lemma either :
    sj⁻¹ ≲[poly] Q₁ ∨
      Rⱼ ≐[poly] 1 ∧ σⱼ ≲[poly] sj ∧ ∃ k : Hy Half, Ev (Cone d j k xₜ) := by
  have p := n.near
  have g := (n.sight here1).rates
  by_cases dj : dⱼ ≺[poly] 1
  swap; · left; ugrow [dj, p.ticks, g]
  rcases n.pair dj with a | a
  · left
    have q := n.sight n.here
    have c := q.glint_cover n.adj a.cone
    have e : Ev (‖sky d i h (χ (y, 1)) - sky d i h xₜ‖ = 0) := by
      filter_upwards [n.polar here1, n.polar n.here] with _ e f
      simp [e.2.2, f.2.2]
    have g' := q.glint_slide (n.sight here1) (n.central n.here) (n.central here1)
    ugrow [p.ticks, g, a.ord, a.sky, q.rates, c, e, g', n.sizes here1, n.sizes n.here, n.tick,
      n.here.ev, angle_nonneg d i j xₜ]
  · right; refine ⟨a.ord, ?_, _, a.cone⟩
    ugrow [a.ord, a.sky, p.glint_cover a.adj a.cone, p.rates, p.nib_tick, p.ratio,
      angle_nonneg d j i xₜ, n.sizes n.here, (n.sight n.here).ticks, subp_poly]

lemma angle_err (dj : dⱼ ≺[poly] 1) (k0 : Ev (Cone d j k xₜ)) :
    ∃ a b' : Hy ℝ, a ≐[poly] 1 ∧
      ‖a • reed d j k xₜ - b' • reed d i h xₜ‖ * Rᵢ ≲[poly] dⱼ / sj := by
  have u := n.central n.here
  rcases n.pair dj with p | p
  · obtain ⟨a, c, g⟩ := p.error k0
    refine ⟨a, 1, c, ?_⟩
    have e : Ev (‖a • reed d j k xₜ - (1 : ℝ) • reed d i h xₜ‖ =
        ‖reed d i (aim d i j).half xₜ - a • reed d j k xₜ‖) := by
      filter_upwards [u, p.cone] with _ u t
      rw [u.unique t, one_smul, norm_sub_rev]
    ugrow [g, e, n.near.ticks, p.ord, n.sizes n.here]
  · obtain ⟨a, c, g⟩ := p.error u
    refine ⟨1, a, by ugrow [], ?_⟩
    have e : Ev (‖(1 : ℝ) • reed d j k xₜ - a • reed d i h xₜ‖ =
        ‖reed d j (aim d j i).half xₜ - a • reed d i h xₜ‖) := by
      filter_upwards [k0, p.cone] with _ h t
      rw [h.unique t, one_smul]
    ugrow [g, e, n.near.ticks, p.ord, n.sizes n.here, (n.sight n.here).ticks, subp_poly]

local macro:max "P" : term => `(fun z => χ (z,t))

lemma slope (dj : dⱼ ≺[poly] 1) (k0 : Ev (Cone d j k xₜ)) :
    ‖fderiv ℝ (label d j k ∘ P) y‖ ≲[poly] dⱼ / (sj * ρ y) := by
  have p := n.near
  have q := n.sight n.here
  have dx := (Band.derivative (n.solo n.here).1 (by ugrow [n.tick])).val
  simp only [fderiv_sub_const] at dx
  obtain ⟨a, b', ca, g⟩ := n.angle_err dj k0
  refine clm_test fun v hv => ?_
  have e : Ev (rad xₜ * (a * fderiv ℝ (label d j k ∘ P) y v) =
      (a • reed d j k xₜ - b' • reed d i h xₜ) ⬝ᵥ fderiv ℝ P y v) := by
    filter_upwards [(cone_label p k0).1, (cone_label q (n.central n.here)).1, n.cd n.here 1,
      n.central_germ n.here] with _ hj hi c e
    have cp : DifferentiableAt ℝ P y :=
      (c.differentiableAt (by simp)).comp (f := fun z => (z, t)) y
        (differentiableAt_id.prodMk (differentiableAt_const t))
    have eq : label d i h ∘ P =ᶠ[𝓝 y] fun _ => 0 :=
      (continuousAt_id.prodMk continuousAt_const).eventually e
    have f : fderiv ℝ (label d i h) xₜ (fderiv ℝ P y v) = 0 := by
      change ((fderiv ℝ (label d i h) xₜ).comp (fderiv ℝ P y)) v = 0
      rw [← fderiv_comp y hi cp, eq.fderiv_eq]
      simp
    rw [fderiv_comp y hj cp, ContinuousLinearMap.comp_apply, mul_left_comm, reed_d, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, ← reed_d d i, f, mul_zero, smul_zero, sub_zero, smul_eq_mul]
  vgrow [e, g, dx, hv, n.tick, p.ticks, q.ticks, ca, subp_poly,
    Ev.of_forall (norm_dotProduct_le (a • reed d j k xₜ - b' • reed d i h xₜ) (fderiv ℝ P y v))]

/-- The aligned figure of merit sj suffices for slicing, including the
jump jet whose axial gain uses a narrower than usual tangential scale. -/
lemma looks : Looks poly r σⱼ zⱼ (fun z => back d j (P (y + (ρ y * sj) • z))) 0 := by
  have p := n.near
  have g := p.ticks
  have yp : Ev (0 < Rⱼ) := by ugrow [g]
  have pull (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Hy (X → E)}
      (f : Solo subp Rⱼ (Rⱼ * rad xₜ) F xₜ) :
      Band poly Rⱼ (ρ y * Rⱼ) (F ∘ P) y :=
    n.pull n.here (by ugrow [g, subp_poly]) f yp (.refl _)
  have big : Ev (0 < ρ y * Rⱼ) := by ugrow [yp, n.tick]
  have small : ρ y * sj ≲[poly] ρ y * Rⱼ := by ugrow [n.ticks]
  have b₀ := (pull _ p.solo_back).narrow big small
  have e : Ev (back d j (P (y + (ρ y * sj) • 0)) = zⱼ) := .of_forall (by simp)
  simp only [Band, Function.comp_apply] at b₀
  refine ⟨e, by pjet [b₀], ?_, ?_⟩
  · by_cases hR : Rⱼ ≲[poly] dⱼ
    · apply plot_tick r_pos _ b₀ ((jet_Q b₀).mono (by ugrow [hR])); exact e
    obtain ⟨k, c⟩ := cone_exists r_pos (x := zⱼ) (by ugrow [hR])
    have bj := pull _ (p.solo_label c)
    have j' := bj.sharpen₂ (B := dⱼ) big small (by ugrow [n.tick, n.ticks])
      (by change ‖label d j k xₜ‖ ≲[poly] _; ugrow [(cone_label p c).2])
      (by ugrow [n.slope (by ugrow [hR, g, subp_poly]) c])
      (by ugrow [g, n.tick])
    exact AllJetAt.congr j'
      (c.mono fun c => .of_forall fun _ => tick_cone c _)
  · have b₁ := (pull _ (p.back_diff (.refl _))).sharpen (B := sj) big small
      (by simp; ugrow []) (by ugrow [g, n.tick])
    simp only [← sp_sub, tran]
    simp only [Band, Function.comp_apply] at b₁
    pjet [b₁, n.ticks]

end Neighbor

end

/-- Raw pulse input divided by r. -/
def note : Hy (Suite → Lift → Fabric) := fun s j x => r⁻¹ • s.h j x

variable {keys : Hy Keys} {s : Hy Suite}
local macro:max "F" : term => `(contents d i h (note s j))
local macro:max "F₁" : term => `(contents d i h (fun x => r⁻¹ • (amp d j.1) • s.h₁ j x))
local macro:max "P₀" : term => `(raw d i h (note s j))

variable (c : Choir d keys s) (hw : weak = false) (l : Ray d i h y)

/-! ## Values of primitives -/

section
include c

omit [Early] [Slow] [Brief] c in
lemma silent {x : Hy X} {f : Hy (Fans H)} (p : Plays d f)
    (hj : ¬Ev (Lit d j x)) : Ev (f j =ᶠ[𝓝 x] 0) :=
  (p.and (ev_not.mpr hj)).mono fun h => h.1 _ _ h.2

lemma silent_note {x : Hy X} (hj : ¬Ev (Lit d j x)) :
    Ev (note s j =ᶠ[𝓝 x] 0) :=
  silent (c.plays.amplify (fun _ => r⁻¹)) hj

include hw

lemma pulse_band {x : Hy X} (p : Sight d j x) :
    Solo subp (age d j x)⁻¹ (thin d j x * rad x) (note s j) x :=
  (((c.fluted hw p).size.const_smul (.refl r⁻¹)).mono
    (by unfold volume; ugrow [b_tick])).solo

lemma pulse_rem {x : Hy X} (p : Sight d j x) :
    ‖note s j x - r⁻¹ • amp d j.1 • s.h₁ j x‖ ≲[subp] b / age d j x := by
  have pol := (c.tone p).full_rem hw
  have g := p.fluted (f := s.h j - amp d j.1 • s.h₁ j) (pol.congr
    (.of_forall (.of_forall fun _ => by
      simp [framed, Matrix.mulVec_sub, Matrix.mulVec_smul])))
  have e := g.size.val
  dsimp only [ε, Pi.sub_apply, Pi.smul_apply] at e
  simp only [note, ← smul_sub, norm_smul]
  ugrow [e, c.hd.amp_strong hw p.has, b_tick, mac_subp]

include l

lemma pulse_well : Well F y := by
  refine l.well fun u _ n => ?_
  by_cases hj : Ev (Lit d j (χ (y, u)))
  · have p := c.venue.sight hj
    exact (pulse_band c hw p).cd (by ugrow [p.ticks]) n
  · exact (silent_note c hj).mono fun h =>
      contDiffAt_const.congr_of_eventuallyEq h

omit hw in
lemma first_well : Well F₁ y := by
  refine l.well fun u _ n => ?_
  have cd : Ev (ContDiffAt ℝ n (s.h₁ j) (χ (y, u))) := by
    by_cases hj : Ev (Lit d j (χ (y, u)))
    · have p := c.venue.sight hj
      exact (c.rapid p 1).solo.cd (by ugrow [p.ticks]) n
    · exact (silent c.plays₁ hj).mono fun h =>
        contDiffAt_const.congr_of_eventuallyEq h
  exact cd.mono fun e => (contDiffAt_const (c := r⁻¹)).smul ((contDiffAt_const (c := amp d j.1)).smul e)

omit hw in
lemma pulse_zero (ht : Here t) (hj : ¬Ev (Lit d j xₜ)) : Ev (F =ᶠ[𝓝 Pₜ] 0) := by
  filter_upwards [silent_note c hj, l.cd ht 1] with _ e cd
  filter_upwards [cd.continuousAt.eventually e] with z ez
  change note s j (χ z) = 0 at ez
  rw [contents, ez, Matrix.mulVec_zero]; rfl

lemma pulse_cost (ht : Here t) (hj : Ev (Lit d j xₜ)) :
    ‖F Pₜ‖ ≲[subp] ρ y * Rⱼ⁻¹ := by
  have p := c.venue.sight hj
  unfold contents
  ugrow [Ev.of_forall (norm_mulVec_le (wall d i h Pₜ) (note s j xₜ)),
    (pulse_band c hw p).val, (l.band ht).2.val]

lemma rem_cost (ht : Here t) : ‖F Pₜ - F₁ Pₜ‖ ≲[subp] b * wa t := by
  simp only [contents, ← Matrix.mulVec_sub]
  have e := Ev.of_forall (norm_mulVec_le (wall d i h Pₜ)
    (note s j xₜ - r⁻¹ • amp d j.1 • s.h₁ j xₜ))
  by_cases hj : Ev (Lit d j xₜ)
  · have p := c.venue.sight hj
    ugrow [e, pulse_rem c hw p, (l.band ht).2.val, p.ticks, l.tick, fees_on hj]
  · have g : Ev (note s j xₜ = 0 ∧ s.h₁ j xₜ = 0) :=
      ((silent_note c hj).and (silent c.plays₁ hj)).mono
        fun h => ⟨h.1.self_of_nhds, h.2.self_of_nhds⟩
    vgrow [e, g.mono And.left, g.mono And.right]

lemma pulse_base : ‖P₀ y‖ ≲[subp] 1 := by
  refine (l.age_spaced (j := j)).integral le_rfl (.of_forall one_pos) (pulse_well c hw l).cont
    fun {u} hu => ?_
  by_cases hj : Ev (Lit d j (χ (y, u)))
  · ugrow [pulse_cost c hw l hu hj, (c.venue.sight hj).ticks, l.tick, fees_on hj]
  · have e : Ev (F (y, u) = 0) := (pulse_zero c l hu hj).mono fun e => e.self_of_nhds
    vgrow [e]

variable [Deep] [PairAPI]

lemma pulse_size (ne : Ev (i ≠ j)) : ‖P₀ y‖ ≲[poly] ρ y := by
  refine (l.age_poly (j := j)).integral subp_poly (by ugrow [l.tick]) (pulse_well c hw l).cont
    fun {u} hu => ?_
  by_cases hj : Ev (Lit d j (χ (y, u)))
  · ugrow [pulse_cost c hw l hu hj, l.foreign_age ne hu hj, subp_poly]
  · have e : Ev (F (y, u) = 0) := (pulse_zero c l hu hj).mono fun e => e.self_of_nhds
    vgrow [e]

lemma first_cost (ho : Ev (Off d i j)) (ht : Here t) : ‖F₁ Pₜ‖ ≲[poly] r * wt t := by
  unfold contents
  have e := Ev.of_forall (norm_mulVec_le (wall d i h Pₜ)
    (r⁻¹ • amp d j.1 • s.h₁ j xₜ))
  by_cases hj : Ev (Lit d j xₜ)
  · have p := c.venue.sight hj
    vgrow [e, (l.band ht).2.val, (c.rapid p 1).val, c.hd.amp_strong hw p.has,
      l.foreign_ord ho ht hj, fees_on hj, p.ticks, l.tick, b_tick, mac_subp, subp_poly]
  · have g : Ev (s.h₁ j xₜ = 0) := (silent c.plays₁ hj).mono fun e => e.self_of_nhds
    vgrow [e, g]

lemma pulse_off (ho : Ev (Off d i j)) : ‖P₀ y‖ ≲[subp] b := by
  have cf := (pulse_well c hw l (j := j)).cont
  have cg := (first_well c l (j := j)).cont
  have sm : ‖jar F₁ y‖ ≲[poly] r :=
    (l.thin_spaced ho).integral subp_poly r_pos cg fun ht => first_cost c hw l ho ht
  have m : ‖jar (F - F₁) y‖ ≲[subp] b :=
    (l.age_spaced (j := j)).integral le_rfl (by ugrow [b_tick])
      ((cf.and cg).mono fun h => h.1.sub h.2) fun ht => rem_cost c hw l ht
  have e : Ev (P₀ y = jar (F - F₁) y + jar F₁ y) := by
    filter_upwards [cf, cg] with _ f g
    rw [← Set.uIcc_of_le zero_le_one] at f g
    simp only [raw, jar, Pi.sub_apply]
    rw [intervalIntegral.integral_sub f.intervalIntegrable g.intervalIntegrable, sub_add_cancel]
  vgrow [e, m, sm, r_poly, b_tick]

end

variable [Deep] [PairAPI]

local macro:max "Sl" : term => `(fun z => F (z,t))
local macro:max "Bck" : term => `(fun p => back d j (χ p))
local macro:max "orig" : term => `(original d s j)

def layer : Hy (Kit → Lift → Lift → Half → (Z → H) → Z → H) :=
  fun d i j h f p => wall d i h p *ᵥ (r⁻¹ • (project d j (path d i h p) *ᵥ f p))

local macro:max "Lr" : term => `(layer d i j h)

section
omit [Deep] [PairAPI]
include l

lemma layer_raw (ht : Here t) (p : Sight d j xₜ) : Ev (F =ᶠ[𝓝 Pₜ] Lr (orig ∘ Bck)) := by
  filter_upwards [l.cd ht 1, p.eventually_carried (s.h j)] with _ cd e
  filter_upwards [cd.continuousAt.eventually e] with z e
  rw [contents, note, e]; rfl

include c

lemma free_price (ht : Here t) (hj : ¬Ev (Lit d j xₜ)) (A B : Hy ℝ) :
    Price poly A B Sl y := by
  have f : Band poly 0 1 (fun _ => (0 : H)) y := AllJetAt.zero
  refine (f.price (.of_forall one_pos) (by ugrow []) (by ugrow [])).congr ?_
  exact (pulse_zero c l ht hj).mono fun e => e.comp_tendsto
    (continuous_id.prodMk continuous_const).continuousAt

end

/-! ## Adjacent site -/

namespace Neighbor

local macro:max "Lay" : term => `(fun f z => Lr (f ∘ Bck) (z,t))

variable (n : Neighbor d i j h y t)
include n

omit [Deep] [PairAPI] in
lemma layer_price {f : Hy Fabric} {A B : Hy ℝ}
    (hb : Ev (0 < B)) (hb' : B ≲[poly] Rⱼ)
    (j0 : Band poly A (ρ y * B) (fun z => f (Bck (z, t))) y)
    (ha : A / B ≲[poly] r * Q₁ / Rⱼ)
    (ha' : A / B ^ 2 ≲[poly] r * Q₁ ^ 2 / Rⱼ) :
    Price poly (Q₁ / Rⱼ) (Q₁ ^ 2 / (Rⱼ * ρ y)) (Lay f) y := by
  have p := n.near
  have b' : B ≲[poly] 1 := by ugrow [hb', p.ticks, subp_poly]
  have m : Band poly (ρ y * A / r) (ρ y * B) (Lay f) y := by
    unfold layer; simp only [Function.comp_apply]
    pjet [n.wall_solo n.here b', n.pull n.here b' p.solo_project (by ugrow [p.ticks]) hb', j0]
  exact m.price (by ugrow [n.tick, hb])
    (by ugrow [n.tick, ha]) (by ugrow [n.tick, ha'])

include c hw

lemma adj_price : Price poly (Q₁ / Rⱼ) (Q₁ ^ 2 / (Rⱼ * ρ y)) Sl y := by
  have p := n.near
  refine Price.congr (G := Lay orig) ?_ ((layer_raw n.toRay n.here p).mono fun e =>
    e.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt)
  rcases n.either with a | ⟨o, w, k, hk⟩
  · have j0 : Thin poly r (volume d j xₜ) orig zⱼ :=
      (c.polar hw p).thin.mono_budget subp_poly
    exact n.layer_price n.ticks.1 n.ticks.2.1
      (Thin.plot j0 r_pos (n.looks.aperture (p.width.upper.mono subp_poly)))
      (by unfold volume; ugrow [a, b_tick]) (by unfold volume; ugrow [a, b_tick])
  have yp : Ev (0 < Rⱼ) := by ugrow [p.ticks]
  have q := (n.sight here1).rates
  have jc := n.pull n.here (by ugrow [o]) (p.solo_reg (c.stable hw p hk)) yp (.refl _)
  have jj : ThinAt poly r σⱼ (volume d j xₜ * σⱼ ^ 2) (jump k orig) zⱼ :=
    (c.jumping hw p hk).mono_budget subp_poly
  refine (Price.add (n.layer_price yp (.refl _) jc (by unfold volume; ugrow [o, q, b_tick])
    (by unfold volume; ugrow [o, q, b_tick]))
    (n.layer_price n.ticks.1 n.ticks.2.1 (ThinAt.plot jj r_pos p.width.pos n.looks)
      (by unfold volume; ugrow [w, q, b_tick, n.ticks])
      (by unfold volume; ugrow [w, q, b_tick]))).congr ?_
  exact .of_forall (.of_forall fun z => by
    simp only [layer, Pi.add_apply, Function.comp_apply, cinder, jump, Matrix.mulVec_sub, smul_sub,
      add_sub_cancel])

end Neighbor

include l c hw in
lemma pulse_adj (ne : Ev (i ≠ j)) (ha : Ev (Adj d i j)) :
    Price poly Q₁ (Q₁ ^ 2 / ρ y) P₀ y := by
  have w := pulse_well c hw l (j := j)
  have q := (l.sight here1).rates
  have sl {u : Hy ℝ} (hu : Here u) :
      Price poly (Q₁ * wa u) (Q₁ ^ 2 / ρ y * wa u) (fun z => F (z, u)) y := by
    by_cases hj : Ev (Lit d j (χ (y, u)))
    swap; · exact free_price c l hu hj _ _
    have g := Neighbor.adj_price c hw ⟨l, hu, ha, hj⟩
    have a := l.foreign_age ne hu hj
    exact ⟨g.cd, by ugrow [a, g.grad], by ugrow [a, g.hess]⟩
  have cd {u : Hy ℝ} (hu : Here u) : Ev (ContDiffAt ℝ 2 F (y, u)) := by simpa using w.cd 2 hu
  exact ⟨by simpa [raw] using w.smooth 2,
    w.grad l.age_poly subp_poly (by ugrow [q]) (fun hu => (sl hu).slope (cd hu)),
    w.hess l.age_poly subp_poly (by ugrow [q, l.tick]) (fun hu => (sl hu).bend (cd hu))⟩

/-! ## Non-adjacent site -/

include l c hw in
lemma off_price (ho : Ev (Off d i j)) (ht : Here t) :
    Price poly (wt t) ((wt t) ^ 2 / ρ y) Sl y := by
  by_cases hj : Ev (Lit d j xₜ)
  swap; · exact free_price c l ht hj _ _
  have o := l.foreign_ord ho ht hj
  have p := l.hd.venue.sight hj
  have dp : dⱼ ≲[poly] 1 := by ugrow [o, p.ticks]
  have j0 : Band poly (ρ y) (ρ y * dⱼ) Sl y := by
    unfold contents
    pjet [l.wall_solo ht dp, l.pull ht dp (pulse_band c hw p) (by ugrow [p.ticks]) (.refl _), o]
  exact j0.price (by ugrow [l.tick, p.ticks])
    (by ugrow [fees_on hj, p.ticks]) (by ugrow [fees_on hj, p.ticks, l.tick])

namespace Crossing

variable (w : Crossing d i j h k y t)
include w

omit [Deep] [PairAPI] in
lemma cheap : ‖Pₜ‖ ≲[poly] 1 := by
  vgrow [w.tick, w.here.ev, reach r y, subp_poly]

include c hw

/-- One thickness gain for directions tangential to the
foreign label. Isolate all the expensive behavior as dependence
on the extra variable (label divided by thickness). -/
lemma hess (a v : Hy Z) (ha : ‖a‖ ≲[poly] 1) (hv : ‖v‖ ≲[poly] 1)
    (d' : fderiv ℝ Λ Pₜ a ≲[poly] dⱼ) :
    ‖hessian F Pₜ a v‖ ≲[poly] dⱼ⁻¹ := by
  let L : Hy (Z → Z × ℝ) := fun p => (p, dⱼ⁻¹ * Λ p)
  let set : Hy (Z × ℝ → X) := fun q => setS k (Bck q.1) (dⱼ * q.2)
  let K : Hy (Z × ℝ → H) := fun q => Lr (fun _ => orig (set q)) q.1
  have p := w.sightJ
  have dp : Ev (0 < dⱼ) := by ugrow [p.ticks]
  have un : Ev (∀ z, set (L z) = Bck z) := dp.mono fun h z => by
    dsimp only [set, L]; rw [mul_inv_cancel_left₀ h.ne']; exact setS_self ..
  have b0 : ‖L Pₜ‖ ≲[poly] 1 := by
    unfold L; simp only [Function.comp_apply]
    vgrow [w.cheap, (cone_label p w.coneJ).2]
  have jL : Band poly dⱼ⁻¹ 1 L Pₜ := by
    unfold L; pjet [w.label_band, w.tiny, w.cheap, dp]
  refine mixed dp (by ugrow [w.tiny]) L K jL b0 ?_ ?_ a v ha hv ?_
  · have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Z → E)} {A : Hy ℝ}
        (j0 : Band poly A 1 f Pₜ) : AllJetAt poly A (fun q => f q.1) (L Pₜ) := by
      apply (all_comp (g := fun q => q.1 - Pₜ) j0 (by pjet [b0, w.cheap])
        (.of_forall (sub_self Pₜ))).congr
      exact .of_forall (.of_forall fun _ => by simp)
    have jb := lift (w.pull p.solo_back)
    have jp := lift (w.pull p.solo_project)
    simp only [Function.comp_apply] at jb jp
    have jw := lift (((w.band w.here).2.weaken subp_poly).narrow
      (by ugrow [(w.sight w.here).ticks]) (by ugrow [w.ord]))
    have view : Looks poly r 1 zⱼ set (L Pₜ) := by
      refine .of_cone w.coneJ (un.mono fun g => g Pₜ) ?_ ?_
      · simp only [set, sp_setS]; pjet [jb]
      · simp only [set, s_setS]; pjet [b0]
    have jo : Thin poly r (√b * r / Rⱼ) orig zⱼ :=
      (c.polar hw p).thin.mono_budget subp_poly
    unfold K layer
    pjet [jp, jw, Thin.plot jo r_pos view, w.ord, b_tick]
  · filter_upwards [layer_raw (s := s) w.toRay w.here p, un] with _ e un
    refine e.trans (.of_forall fun z => ?_)
    dsimp only [layer, K, Function.comp_apply]; rw [un]
  · have e : Ev (fderiv ℝ L Pₜ a = (a, dⱼ⁻¹ * fderiv ℝ Λ Pₜ a)) := by
      filter_upwards [w.label_band.cd (.of_forall one_pos) 1] with _ e
      have g := (e.differentiableAt (by simp)).hasFDerivAt.const_smul dⱼ⁻¹
      exact congrArg (fun M : Z →L[ℝ] Z × ℝ => M a) ((hasFDerivAt_id Pₜ).prodMk g).fderiv
    vgrow [e, d', ha]

end Crossing

include c hw l in
lemma pulse_cross (ho : Ev (Off d i j)) : Price poly 1 (wt 1 / ρ y) P₀ y := by
  have w := pulse_well c hw l (j := j)
  have cd {u : Hy ℝ} (hu : Here u) : Ev (ContDiffAt ℝ 2 F (y, u)) := by simpa using w.cd 2 hu
  have fee := l.thin_spaced ho
  have tick := l.tick
  refine ⟨by simpa [raw] using w.smooth 2, ?_, ?_⟩
  · refine w.grad fee subp_poly (.of_forall one_pos) fun hu v hv => ?_
    simpa only [one_mul] using (off_price c hw l ho hu).slope (cd hu) v hv
  · suffices g : ‖hessian (jar F) y‖ ≲[poly] (ρ y)⁻¹ * (wt 0 + wt 1) by
      unfold raw; ugrow [g, l.start ho, fee.one here0, fee.one here1]
    apply w.transverse fee subp_poly (by ugrow [tick])
    · intro t ht v hv
      ugrow [(off_price c hw l ho ht).slope (cd ht) v hv, tick, subp_poly]
    intro m hm u v hu hv
    by_cases low : wt m ≲[poly] 1
    · refine ⟨0, by ugrow [], fun ht _ g _ => ?_⟩
      ugrow [(off_price c hw l ho ht).bend (cd ht) u v hu hv, g, low]
    obtain ⟨lit, k, x⟩ := l.cross ho hm low
    obtain ⟨a, cheap, dg⟩ := x.tangent lit u hu
    refine ⟨a, cheap, fun {t} ht near _ gap => ?_⟩
    by_cases hj : Ev (Lit d j (χ (y, t)))
    · have x' := x.near lit ht near
      have h₂ := x'.hess c hw (u, a) (v, 0) (by vgrow [hu, cheap]) (by vgrow [hv])
        (by ugrow [dg ht near, gap, fees_on hj, x'.sightJ.ticks])
      ugrow [h₂, fees_on hj, x'.ord, x'.sightJ.ticks]
    · have e : Ev (hessian F (y, t) (u, a) (v, 0) = 0) := by
        filter_upwards [pulse_zero c l ht hj] with _ e
        rw [hessian, (e.fderiv (𝕜 := ℝ)).fderiv_eq]; simp
      vgrow [e]

/-! ## Reassembling the pulse primitive -/

def packet : Hy (Suite → Lift → Fabric) := fun s i => stream s.h 0 i

def rawAll : Hy (Kit → Suite → Lift → Half → Fabric) := fun d s i h => raw d i h (packet s i)

def list : Hy (Kit → Lift → Finset Lift) := fun d i =>
    (rollCall d.slots period (ell (d.vertex i).x) (33 * T)).erase i

def stylus : Hy (Kit → Suite → Lift → Half → X → (X →L[ℝ] H)) := fun d s i h y =>
    ∑ j ∈ list d i, fderiv ℝ (raw d i h (note s j)) y

local macro:max "Fs" : term => `(contents d i h (packet s i))
local macro:max "All" : term => `(rawAll d s i h)
local macro:max "Each" : term => `(fun j => raw d i h (note s j))

section
omit [Deep] [PairAPI]

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma sum_fee {p : Budget} {A : Hy ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Hy (Finset Lift)) (v : Hy (Lift → E))
    (h : ∀ j : Hy Lift, Ev (j ∈ S) → ‖v j‖ ≲[p] A) :
    ‖∑ j ∈ S, v j‖ ≲[p] S.card * A :=
  (all_sum (f := fun j (_ : ℝ) => v j) (x := 0) (fun j hj => .const (h j hj))).val

omit [Early] [Slow] [Brief] in
lemma ne_slot (hj : Ev (j ∈ list d i)) : Ev (i ≠ j) :=
  hj.mono fun h => (Finset.ne_of_mem_erase h).symm

include c

lemma list_fee (i : Hy Lift) : (list d i).card ≲[subp] b⁻¹ := by
  have g : Ev (0 ≤ ((list d i).card : ℝ) ∧
      ((list d i).card : ℝ) ≤ d.slots.card * (2 * (33 * T) / Real.log 2 + 1)) := by
    filter_upwards [period_pos, T_tick.1] with _ hp ht
    exact ⟨Nat.cast_nonneg _, le_trans
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset ..)))
      (card_rollCall _ hp _ (by positivity))⟩
  ugrow [c.venue.count, g, T_tick, count_tick]

lemma list_sum {A : Hy ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Hy (Lift → E))
    (h : ∀ j : Hy Lift, Ev (i ≠ j) → ‖v j‖ ≲[poly] A) :
    ‖∑ j ∈ list d i, v j‖ ≲[poly] A := by
  ugrow [sum_fee (list d i) v (fun j hj => h j (ne_slot hj)),
    list_fee c i, b_tick, subp_poly]

lemma packet_at {x : Hy X} (p : Sight d i x) :
    Ev (packet s i x = ∑ j ∈ list d i, note s j x) := by
  have inl (k : Hy Lift) (hx : Ev (Lit d k x)) :
      Ev (k ∈ insert i (list d i)) := by
    have v := c.venue
    have q := v.sight hx
    have ht : Ev (|ell (d.v k.1).x| ≤ T) := by ugrow [v.rep_ell q.has, T_tick]
    filter_upwards [period_pos, v.period_eq, q.has, (v.rep_rad q.has).1, p.ell_span, q.ell_span, ht]
      with _ hp ep hk hv e f ht
    rw [list, Finset.mem_insert]
    by_cases ne : k = i
    · exact .inl ne
    right; refine Finset.mem_erase.mpr ⟨ne, ?_⟩
    rw [← ep, show 33 * T = 32 * T + T by ring]
    exact rollCall_of_vertex (ep.symm ▸ hp) hk hv.1 ht
      ((abs_sub_le _ (ell x) _).trans (by rw [abs_sub_comm _ (ell x)]; linarith))
  have g : Ev (∀ k, Lit d k x → k ∈ insert i (list d i)) :=
    ev_forall.mpr fun k => ev_imp.mpr (inl k)
  filter_upwards [g, c.plays.point] with _ g e
  change r⁻¹ • (0 + (chorus s.h x - s.h i x)) = _
  have no : i ∉ list d i := Finset.notMem_erase _ _
  rw [chorus_eq (fun k hk => e k x (mt (g k) hk)), Finset.sum_insert no,
      add_sub_cancel_left, zero_add, Finset.smul_sum]
  rfl

include l

lemma aggregate (ht : Here t) :
    Ev (Fs =ᶠ[𝓝 Pₜ] fun p => ∑ j ∈ list d i, contents d i h (note s j) p) := by
  have g : Ev (∀ᶠ x in 𝓝 xₜ, packet s i x =∑ j ∈ list d i, note s j x) :=
    (l.sight ht).around fun _ => packet_at c
  filter_upwards [g, l.cd ht 1] with _ g cd
  filter_upwards [cd.continuousAt.eventually g] with z e
  simp only [contents, e, Matrix.mulVec_sum]

include hw

lemma packet_well : Well Fs y := by
  refine ⟨fun n {u} hu => ?_⟩
  have g : Ev (∀ j, ContDiffAt ℝ n (contents d i h (note s j)) (y, u)) :=
    ev_forall.mpr fun _ => (pulse_well c hw l).cd n hu
  filter_upwards [g, aggregate c l hu] with _ g e
  exact (ContDiffAt.sum fun j _ => g j).congr_of_eventuallyEq e

open intervalIntegral in
lemma raw_sum :
    Ev (All y = ∑ j ∈ list d i, Each j y) := by
  have eq : Ev (∀ u ∈ Set.Icc (0 : ℝ) 1, Fs (y, u) = ∑j ∈ list d i, contents d i h (note s j) (y, u)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hu => (aggregate c l hu).mono (·.self_of_nhds)
  have g : Ev (∀ j, ContinuousOn (fun u => contents d i h (note s j) (y, u)) (Set.Icc 0 1)) :=
    ev_forall.mpr fun _ => (pulse_well c hw l).cont
  filter_upwards [eq, g] with _ e g
  rw [← Set.uIcc_of_le zero_le_one] at e g
  exact (integral_congr e).trans (integral_finsetSum (fun j _ => (g j).intervalIntegrable))

lemma stylus_ray :
    Ev (stylus d s i h y (ray (bearing h y)) = source d i h (packet s i) (χ (y, 1))) := by
  have g : Ev (∀ j, fderiv ℝ (Each j) y (ray (bearing h y)) =
      source d i h (note s j) (χ (y, 1))) := by
    refine ev_forall.mpr fun j => ?_
    filter_upwards [l.cone, l.tick.1, (pulse_well c hw l (j := j)).fiber 1] with _ g e t
    exact radial g.pos e.2.2.ne' (by simpa using t)
  filter_upwards [g, packet_at c (l.sight here1)] with _ g e
  simp only [stylus, sum_apply, g, source, e, Matrix.mulVec_sum, Finset.smul_sum]

end

section
include c hw l

lemma raw_size : ‖All y‖ ≲[poly] ρ y := by
  vgrow [raw_sum c hw l, list_sum c (fun j => Each j y) (fun _ => pulse_size c hw l)]

lemma raw_base : ‖All y‖ ≲[subp] 1 := by
  classical
  let A : Hy (Finset Lift) := (list d i).filter (Adj d i)
  let B : Hy (Finset Lift) := (list d i).filter (fun j => ¬Adj d i j)
  have e : Ev (All y = (∑ j ∈ A, Each j y) + (∑ j ∈ B, Each j y)) := by
    filter_upwards [raw_sum c hw l] with _ g
    rw [g]; unfold A B; rw [Finset.sum_filter_add_sum_filter_not]
  have ca : Ev (0 ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ budget) := by
    filter_upwards [tests c.hd hw] with _ g
    exact ⟨by positivity, g.degree i _ (fun j hj => (Finset.mem_filter.mp hj).2.2)⟩
  have cb : Ev (0 ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (list d i).card) :=
    .of_forall ⟨by positivity, Nat.cast_le.mpr (Finset.card_filter_le ..)⟩
  have off (j : Hy Lift) (hj : Ev (j ∈ B)) : Ev (Off d i j) := by
    have t := hj.mono Finset.mem_filter.mp
    exact (ne_slot (t.mono And.left)).and (t.mono And.right)
  vgrow [e, sum_fee A (fun j => Each j y) (fun _ _ => pulse_base c hw l),
    sum_fee B (fun j => Each j y) (fun _ hj => pulse_off c hw l (off _ hj)),
    ca, cb, list_fee c i, b_tick, budget_tick, mac_subp]

lemma stylus_size : ‖stylus d s i h y‖ ≲[poly] Q₁ := by
  refine list_sum c _ fun j ne => ?_
  by_cases ha : Ev (Adj d i j)
  · exact (pulse_adj c hw l ne ha).grad
  · ugrow [(pulse_cross c hw l (ne.and (ev_not.mpr ha))).grad, (l.sight here1).rates]

end

/-! ## Taylor estimate on a patch

All central rays through a smoothing patch. -/

structure Patch (d : Hy Kit) (i : Hy Lift) (h : Hy Half) (x : Hy X) : Prop where
  hd : Spot d
  view : Ev (View d i x)
  gate : Ev (Gate h (back d i x))

variable {x : Hy X}

local macro:max "z₀" : term => `(back d i x)
local macro:max "R₀" : term => `(age d i x)
local macro:max "d₀" : term => `(thin d i x)
local macro:max "eₓ" : term => `(aspect d i x)
local macro:max "q₀" : term => `(glint d i x)
local macro:max "Q₀" : term => `(crossing d i x)
local macro:max "M₀" : term => `(cost d i x)

namespace Patch

variable (p : Patch d i h x)
include p

section
omit [Deep] [PairAPI]

omit [Slow] in
lemma sight : Sight d i x := p.hd.venue.sight p.view

omit [Slow] [Brief] in
lemma cone : Ev (Cone d i h x) := (gate_cone p.gate).1

omit [Slow] [Brief] in
lemma tiny : d₀ ≺[subp] R₀ := (gate_cone p.gate).2

lemma reach_y (hy : ‖y - z₀‖ ≲[subp] d₀) :
    Ray d i h y ∧ ρ y ≐[subp] R₀ := by
  have r0 := p.sight.rates
  have g := cone_near (y := y) r_pos (by ugrow [p.tiny]) p.cone (by ugrow [p.tiny, hy])
  have o : ρ y ≐[subp] R₀ := by
    ugrow [cone_sizes r_pos g, R_diff r z₀ y, p.tiny, hy, r0]
  have m := p.sight.room p.view (z := y) (by ugrow [hy, p.tiny, r0, mac_subp])
  refine ⟨⟨p.hd, p.sight.has, ?_, g, by ugrow [p.tiny, r0, o]⟩, o⟩
  filter_upwards [m.1] with _ m
  exact m.2.2 ▸ m.2.1.2.2.1

lemma ray : Ray d i h z₀ := (p.reach_y (by simp; ugrow [])).1

lemma glint_y (g : eₓ * q₀ ≺[poly] 1) (hy : ‖y - z₀‖ ≲[subp] d₀) :
    Q₁ ≲[poly] q₀ := by
  obtain ⟨l, _⟩ := p.reach_y hy
  have e := (l.sight here1).glint_slide p.sight (l.central here1) p.cone
  have eq : Ev (‖sky d i h x - sky d i h (χ (y, 1))‖ =
      ‖bearing h y - bearing h z₀‖) :=
    (l.polar here1).mono fun g => by rw [g.2.2, norm_sub_rev]
  ugrow [p.sight.rates, e, eq, g, (l.sight here1).rates, hy,
    cone_bearing r_pos p.cone l.cone, subp_poly]

lemma endpoint_near (hy : ‖y - z₀‖ ≲[subp] d₀) :
    ‖χ (y, 1) - x‖ ≲[subp] d₀ * rad x := by
  have e : Ev (setS h y 0 - z₀ = (-Pulse.s h y) • e₀ + (y - z₀)) :=
    .of_forall (by
      intro; rw [← add_sub_assoc]
      congr 1; funext j
      cases j using Fin.cases
      · simp [setS, e₀, Pulse.s]
      · simp [setS, e₀, sp])
  have g : ‖setS h y 0 - z₀‖ ≲[subp] d₀ := by
    vgrow [e, hy, s_diff h z₀ y, cone_sizes r_pos p.cone, p.sight.ticks]
  simp only [endpoint]
  ugrow [(p.sight.room p.view (z := setS h y 0)
    (by ugrow [g, p.tiny, p.sight.ticks, mac_subp])).2, g]

lemma cross_y (g : eₓ * Q₀ ≺[poly] 1) (ho : Ev (Off d i j))
    (hy : ‖y - z₀‖ ≲[subp] d₀) :
    wt 1 ≲[poly] Q₀ := by
  have co := p.sight.cost_rate p.hd.venue
  by_cases hj : Ev (Lit d j (χ (y, 1)))
  swap; · ugrow [co, fees_off hj]
  have pj := p.hd.venue.sight hj
  have near : ‖x - χ (y, 1)‖ ≲[subp] d₀ * rad x := by
    simpa only [norm_sub_rev] using p.endpoint_near hy
  have t := p.sight.rates
  have rd := radius_diff (χ (y, 1)) x
  have tiny : ‖x - χ (y, 1)‖ ≺[subp] rad (χ (y, 1)) := by
    ugrow [near, p.tiny, t, rd]
  have vw : Ev (View d j x) :=
    pj.margin (by norm_num) (by norm_num) (by norm_num) hj tiny
  ugrow [t, co, pj.ticks, p.hd.venue.crossing_cover p.view ho vw, g,
    (p.hd.venue.sight vw).ticks, pj.size_diff (by norm_num) (by norm_num) hj tiny,
    tiny, rd, near, fees_on hj, subp_poly]

end

variable (g : aspect d i x * glint d i x ≺[poly] 1)
include c hw g

lemma grad_diff (ne : Ev (i ≠ j)) (hy : ‖y - z₀‖ ≲[subp] d₀) :
    ‖fderiv ℝ P₀ y - fderiv ℝ P₀ z₀‖ ≲[poly] eₓ * M₀ := by
  have tick := p.sight.rates
  have co := p.sight.cost_rate p.hd.venue
  by_cases cheap : Ev (Off d i j) ∧ ¬ eₓ * Q₀ ≺[poly] 1
  · vgrow [(pulse_cross c hw (p.reach_y hy).1 cheap.1).grad,
      (pulse_cross c hw p.ray cheap.1).grad, tick, co, cheap.2]
  have e : ‖fderiv ℝ P₀ y - fderiv ℝ P₀ z₀‖ ≲[poly] M₀ / R₀ * ‖y - z₀‖ := by
    refine ball_bound fun a h0 => ?_
    have ha : ‖a - z₀‖ ≲[subp] d₀ := by ugrow [h0, hy]
    obtain ⟨l, rho⟩ := p.reach_y ha
    change _ ∧ ‖hessian P₀ a‖ ≲[poly] _
    by_cases adj : Ev (Adj d i j)
    · have k := pulse_adj c hw l ne adj
      exact ⟨k.cd.mono fun e => (d_cd e).differentiableAt (by simp),
        by ugrow [k.hess, tick, co, p.glint_y g ha, rho, subp_poly]⟩
    · have ho := ne.and (ev_not.mpr adj)
      have tiny : eₓ * Q₀ ≺[poly] 1 := by_contra fun e => cheap ⟨ho, e⟩
      have k := pulse_cross c hw l ho
      exact ⟨k.cd.mono fun e => (d_cd e).differentiableAt (by simp),
        by ugrow [k.hess, tick, co, p.cross_y tiny ho ha, rho, subp_poly]⟩
  ugrow [e, tick, hy, subp_poly]

lemma taylor1 (ne : Ev (i ≠ j)) (hy : ‖y - z₀‖ ≲[subp] d₀) :
    ‖P₀ y - P₀ z₀ - fderiv ℝ P₀ z₀ (y - z₀)‖ ≲[poly] d₀ * (eₓ * M₀) := by
  let G : Hy Fabric := fun z => P₀ z - fderiv ℝ P₀ z₀ z
  have e : ‖G y - G z₀‖ ≲[poly] eₓ * M₀ * ‖y - z₀‖ := by
    refine ball_bound fun a h0 => ?_
    have ha : ‖a - z₀‖ ≲[subp] d₀ := by ugrow [h0, hy]
    have df : Ev (HasFDerivAt G (fderiv ℝ P₀ a - fderiv ℝ P₀ z₀) a) :=
      ((pulse_well c hw (p.reach_y ha).1 (j := j)).smooth 1).mono fun e =>
        (e.differentiableAt (by simp)).hasFDerivAt.sub (fderiv ℝ P₀ z₀).hasFDerivAt
    exact ⟨df.mono (·.differentiableAt),
      by vgrow [df.mono (·.fderiv), p.grad_diff c hw g ne ha]⟩
  have eq : Ev (P₀ y - P₀ z₀ - fderiv ℝ P₀ z₀ (y - z₀) = G y - G z₀) :=
    .of_forall (by intro; rw [map_sub]; unfold G; abel)
  vgrow [eq, e, hy, subp_poly]

lemma stylus : ‖Pot.stylus d s i h z₀‖ ≲[poly] q₀ := by
  ugrow [stylus_size c hw p.ray, p.glint_y g (y := z₀) (by simp; ugrow [])]

lemma taylor (hy : ‖y - z₀‖ ≲[subp] d₀) :
    ‖All y - All z₀ - Pot.stylus d s i h z₀ (y - z₀)‖ ≲[poly] d₀ * (eₓ * M₀) := by
  have e : Ev (All y - All z₀ - Pot.stylus d s i h z₀ (y - z₀) =
      ∑ j ∈ list d i, (Each j y - Each j z₀ - fderiv ℝ (Each j) z₀ (y - z₀))) := by
    filter_upwards [raw_sum c hw p.ray, raw_sum c hw (p.reach_y hy).1] with _ a b'
    rw [a, b', Pot.stylus, sum_apply, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  vgrow [e, list_sum c (fun j => Each j y - Each j z₀ - fderiv ℝ (Each j) z₀ (y - z₀))
    (fun j ne => p.taylor1 c hw g ne hy)]

end Patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Pot
