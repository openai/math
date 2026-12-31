module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Dense
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasConservation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# From physical single-mode variations to cylinder seeds

At an exact gas solution with signed root, differentiate the physical residual
and transport. These operators become the cylinder operators, even over zero
brightness. We do not differentiate a square-root map.

The key compatibility `plate_wave`: each physical exponential-mode solution
for a Ricci source gives a cylinder response for the corresponding
contravariant-density source. This works with an outward weight on both
solution and source. The brightness uniqueness hypothesis (from
`Cone.Carve`) applies on the whole cylinder.

Then `Arena.approx` reduces the weighted twisted-density conclusion to
a single-mode solver whose input sources can vanish at both centers.
Uses the flexibility in `Sphere.Linear.Dense`. At the end, two
consequences for the unweighted cylinder: physical density and a
lifting lemma used for steering.

Cf. PRS I.C, especially I.C.6 (returning from physical fields to launch data;
center clearing). Here, as in `Sphere.Linear.Dense`, center solution by
flat wave formula, not analytic Cauchy theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Cyl Render Render.Gas
open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Spec Cone.Carve
open Sphere.Linear Sphere.Linear.Vary EAlg

/-! ## Nonlinear identities -/

@[expose] public def motion (g : Tensor) (b : Light) : Motion :=
  fun x => (met g x, promote 1 b x)

section
open SmoothBranching.Extensions
variable {g h : Tensor} {b v : Light} {x : V 4} {p : V 3}

lemma line (g h : Tensor) (b v : Light) (s : ℝ) :
    motion g b + s • motion h v = motion (g + s • h) (b + s • v) := by
  funext y
  change (met g y + s • met h y, promote 1 b y + s • promote 1 v y) =
    (met (g + s • h) y, promote 1 (b + s • v) y)
  simp only [met, Pi.add_apply, Pi.smul_apply, map_add, map_smul, Prod.mk.injEq, true_and]
  funext q
  simp only [promote, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]

lemma ein [GeometryAPI] (hg : IsCd 2 g) (hb : IsPhase 1 1 b)
    (hx : x ≠ 0) (hs : Sliced (met g x)) :
    (motion g b).E x = paint g x (grav g x - stressOf g (b ^ 2) x) := by
  have hf : Profile 2 ((b ^ 2) x) := by rw [sq]; exact (hb.mul hb).profile x
  rw [map_sub, paint_grav hx (hg.contDiffAt hx) hs.det_ne, stressOf_apply _ _ hx,
    paint_stress hx hs hf, promote_sq]; rfl

lemma diff (hb : IsPhase 1 1 b) (hx : x ≠ 0) :
    DifferentiableAt ℝ (Function.uncurry b) (x,p) :=
  (hb.contDiffAt hx).differentiableAt (by decide)

lemma operator_eq (hg : IsCd 2 g) (hb : IsPhase 1 1 b) (hx : x ≠ 0)
    (hp : p ≠ 0) (hs : Sliced (met g x)) :
    operator 1 (met g) b x p =
      chi (rad p)^1 * rad x^(1+1) * rad p^(2*1) * (motion g b).L x p := by
  have hd : DifferentiableAt ℝ (met g) x :=
    mat.differentiableAt.comp x ((hg.contDiffAt hx).differentiableAt (by decide))
  exact operator_eq_liouville hd
    (hd.continuousAt.eventually_sliced hs (.of_forall fun _ => isSymm_mat _))
    hx (.of_forall hb.profile) (fun _ _ => diff hb hx) hp 1

lemma transport_mul (hb : IsPhase 1 1 b) (hv : IsPhase 1 1 v) (hx : x ≠ 0) :
    transport (met g) (b * v) x p =
      b x p * operator 1 (met g) v x p + v x p * operator 1 (met g) b x p := by
  unfold transport operator
  rw [show Function.uncurry (b * v) = Function.uncurry b * Function.uncurry v from rfl,
    fderiv_mul (diff hb hx) (diff hv hx), add_apply]
  simp only [smul_apply, Function.uncurry_apply_pair, smul_eq_mul, Pi.mul_apply,
    Nat.cast_one]
  rarith

lemma transport_sq (hb : IsPhase 1 1 b) (hx : x ≠ 0) :
    transport (met g) (b ^ 2) x p = 2 * b x p * operator 1 (met g) b x p := by
  rw [sq, transport_mul hb hb hx]
  rarith

public lemma sq_mem {n k : ℕ} {f : Phase n}
    (h : (phaseGauge 1 k).mem f) : (phaseGauge 2 k).mem (f ^ 2) := by
  obtain ⟨_, hf⟩ := h
  rw [sq]
  exact ⟨_, PhaseBall.mul hf hf⟩

public theorem makeRawAPI [GeometryAPI] : RawAPI where
  raw {d b} hg hc hb ht hl he := by
    have hf : IsPhase 1 1 b := let ⟨_, h⟩ := hb; h.1
    refine ⟨⟨sq_mem hb, by rw [ht]; intro; rfl, fun x p hx hp => ?_⟩, ?_⟩
    · have hz : (motion d.1 b).L x p = 0 := hl x p hx hp
      rw [transport_sq hf hx, operator_eq hc hf hx hp (hg x hx), hz, mul_zero, mul_zero]
      rfl
    · funext x
      by_cases hx : x = 0
      · rw [hx, grav_at_zero, stressOf_at_zero]
      have hs := hg x hx
      rw [← sub_eq_zero]
      apply paint_injective hx hs.det_ne
      rw [← ein hc hf hx hs, map_zero]
      exact sub_eq_zero.mpr (he x hx)

/-! ## Variation identities -/

lemma sliced (hs : Sliced (met g x)) (h : Tensor) :
    ∀ᶠ t : ℝ in 𝓝 0, Sliced (met (g + t • h) x) :=
  ((mat.continuous.tendsto _).comp (Varies.line (g x) (h x)).tendsto).eventually_sliced hs
    (.of_forall fun _ => isSymm_mat _)

lemma varies_sq (a b : ℝ) :
    Varies (fun t => (a + t • b)^2) (a ^ 2) (2 * (a * b)) := by
  simp only [sq, show 2 * (a*b) = b*a+a*b by rarith]
  exact (Varies.line a b).smul (Varies.line a b)

lemma varies_stress (hb : IsPhase 1 1 b) (hv : IsPhase 1 1 v) (hx : x ≠ 0)
    (hs : Sliced (met g x)) (h : Tensor) :
    Varies (fun t => stressOf (g + t • h) ((b + t • v) ^ 2) x) (stressOf g (b ^ 2) x)
      (dStressOf g (b ^ 2) h ((2:ℝ) • (b*v)) x) := by
  refine ⟨by rw [zero_smul, zero_smul, add_zero, add_zero], ?_⟩
  let f (t : ℝ) (p : V 3) :=
    (b x p + t • v x p)^2 • kernelTen (g x + t • h x) p
  have hf : InShell 1 f 0 := by
    constructor
    · intro t p hp
      exact smul_eq_zero_of_right _ (not_not.mp fun hne => hp (Ioo_subset_Icc_self
        (kernelTen_support hne)))
    · intro p _
      have hc : ContDiffAt ℝ 1 (fun z : ℝ × V 3 => g x + z.1 • h x) (0,p) :=
        contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)
      have hk := cd_kernelTen hc contDiffAt_snd
        (by simp only [zero_smul, add_zero]; exact hs) (by simp)
      have hp : ContDiffAt ℝ 1 (fun z : ℝ × V 3 => (x,z.2)) (0,p) :=
        contDiffAt_const.prodMk contDiffAt_snd
      exact ((((hb.contDiffAt hx).comp (0,p) hp).add
        (contDiffAt_fst.smul ((hv.contDiffAt hx).comp (0,p) hp))).pow 2).smul hk
  simp_rw [stressOf_apply _ _ hx]
  suffices deriv (fun t => ∫ p, f t p) 0 = dStressOf g (b^2) h ((2:ℝ) • (b*v)) x by
    rw [← this]
    exact hf.hasFDerivAt_integral.differentiableAt.hasDerivAt
  rw [deriv, hf.fderiv_integral, dStressOf_apply _ _ _ _ hx]
  refine MeasureTheory.integral_congr_ae (.of_forall fun p => ?_)
  have hk : ContDiffAt ℝ 1 (fun z => kernelTen z p) (g x) :=
    cd_kernelTen contDiffAt_id contDiffAt_const hs (by simp)
  exact ((varies_sq (b x p) (v x p)).smul ((Varies.line (g x) (h x)).map
    (hk.differentiableAt (by decide)))).deriv.deriv

section

variable (hg : IsCd 2 g) (hh : IsCd 2 h) (hb : IsPhase 1 1 b)
  (hv : IsPhase 1 1 v) (hx : x ≠ 0) (hs : Sliced (met g x))

include hg hh hb hv hx hs in
lemma dEin [GeometryAPI] (he : grav g = stressOf g (b ^ 2)) :
    (motion g b).dE (motion h v) x =
      paint g x (gravLin g h x - dStressOf g (b ^ 2) h ((2:ℝ) • (b*v)) x) := by
  have hd := varies_paint hx hs.det_ne h
    ((varies_grav hx hg hs.det_ne hh).sub (varies_stress hb hv hx hs h))
  rw [he, sub_self, dPaint_zero, zero_apply, zero_add] at hd
  apply HasDerivAt.deriv
  refine (hd.congr ?_).deriv
  filter_upwards [sliced hs h] with t ht
  rw [line, ein (hg.add (hh.const_smul t)) (hb.add (hv.smul t)) hx ht]

variable (hp : p ≠ 0)

include hg hh hx hs hp in
lemma operator_diff (u : Light) :
    DifferentiableAt ℝ (fun t : ℝ => operator 1 (met (g + t • h)) u x p) 0 := by
  let G (t : ℝ) := met (g + t • h)
  have hG : ContDiffAt ℝ (1+1) (Function.uncurry G) (0,x) :=
    mat.contDiff.contDiffAt.comp _ (((hg.contDiffAt hx).comp (0,x) contDiffAt_snd).add
      (contDiffAt_fst.smul ((hh.contDiffAt hx).comp (0,x) contDiffAt_snd)))
  have hm : ContDiffAt ℝ 1 (fun t => G t x) 0 :=
    (hG.of_le (show 1 ≤ (1:ℕ∞ω)+1 by decide)).comp (0:ℝ) (f := fun t => (t,x))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hj := cd_jet_family hG (z := fun _ => x) contDiffAt_const hx
  have hs' : Sliced (G 0 x) := by simp only [G, zero_smul, add_zero]; exact hs
  have hp' : ContDiffAt ℝ 1 (fun _ : ℝ => p) 0 := contDiffAt_const
  have ht := (Bichar.cd_tang hs' hp).comp (f := fun t => (G t x,p)) 0 (hm.prodMk hp')
  apply ContDiffAt.differentiableAt (n := 1) _ (by decide)
  unfold operator
  apply ContDiffAt.sub
  · exact contDiffAt_const.clm_apply ((ht.const_smul _).prodMk (cd_turn hm hj hp' hs' hp))
  · exact (contDiffAt_const.mul (cd_rate hm hj contDiffAt_const hp' hs' hp)).mul contDiffAt_const

lemma operator_smul (n : ℕ) (t : ℝ) :
    operator n (met g) (t • b) x p = t * operator n (met g) b x p := by
  unfold operator
  rw [show Function.uncurry (t • b) = t • Function.uncurry b from rfl, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  rarith

include hb hv hx in
lemma operator_add :
    operator 1 (met g) (b + v) x p =
      operator 1 (met g) b x p + operator 1 (met g) v x p := by
  unfold operator
  rw [show Function.uncurry (b + v) = Function.uncurry b + Function.uncurry v from rfl,
    fderiv_add (diff hb hx) (diff hv hx), add_apply, Pi.add_apply, Pi.add_apply]
  rarith

include hg hh hb hv hx hs hp

lemma dOperator (hl : (motion g b).dL (motion h v) x p = 0) :
    deriv (fun t : ℝ => operator 1 (met (g + t • h)) b x p) 0 + operator 1 (met g) v x p = 0 := by
  let A (u : Light) (t : ℝ) := operator 1 (met (g + t • h)) u x p
  have he : (fun t => A b t + t * A v t) =ᶠ[𝓝 0]
      (fun t => chi (rad p)^1 * rad x^(1+1) * rad p^(2*1) *
        (motion g b + t • motion h v).L x p) := by
    filter_upwards [sliced hs h] with t ht
    rw [line, ← operator_eq (hg.add (hh.const_smul t)) (hb.add (hv.smul t)) hx hp ht,
      operator_add hb (hv.smul t) hx, operator_smul]
  have hd (u) : DifferentiableAt ℝ (A u) 0 := operator_diff hg hh hx hs hp u
  have hd' := ((hd b).hasDerivAt.add ((hasDerivAt_id' (0:ℝ)).mul
    (hd v).hasDerivAt)).deriv
  have he' := hd'.symm.trans he.deriv_eq
  unfold Motion.dL at hl
  rw [deriv_const_mul_field, hl, mul_zero] at he'
  simpa only [one_mul, zero_mul, add_zero, A, zero_smul] using he'

lemma dTransport (hz : (motion g b).L x p = 0)
    (hl : (motion g b).dL (motion h v) x p = 0) :
    transport (met g) ((2:ℝ) • (b * v)) x p = dForceLight g (b ^ 2) h x p := by
  rw [← operator_two, operator_smul, operator_two, transport_mul hb hv hx,
    operator_eq hg hb hx hp hs, hz, mul_zero, mul_zero, add_zero, dForceLight_apply _ _ _ hx hp]
  simp_rw [transport_sq hb hx]
  rw [deriv_const_mul_field, eq_neg_of_add_eq_zero_left (dOperator hg hh hb hv hx hs hp hl)]
  rarith

end

/-! ## Brightness uniqueness -/

variable {d f e : Seed} {u : Light} {Ω : V 4 → ℝ} {C : ℝ} {j k : ℕ} {n : ℕ∞ω}

lemma phased (h : (phaseGauge j k).mem u) : IsPhase j k u :=
  let ⟨_, hf⟩ := h
  hf.1

lemma phase_dress (hΩ : ∀ x, x ≠ 0 → ContDiffAt ℝ n Ω x)
    (h : IsPhase j n u) : IsPhase j n (Ω • u) where
  at_zero := by change Ω 0 • u 0 = _; rw [h.at_zero, smul_zero]
  profile x := (h.profile x).smul _
  contDiffAt hx := ((hΩ _ hx).comp _ contDiffAt_fst).mul (h.contDiffAt hx)

lemma reading (hΩ : OutwardWeight 8 Ω C) {B : Launch} {F : Light}
    (hu : (phaseGauge 2 1).mem u) (ht : ∀ y, (Ω • u) (tx 0 y) = B y)
    (hf : ∀ x p, x ≠ 0 → p ≠ 0 → transport (met g) (Ω • u) x p = F x p) :
    ShellReading g B F (Ω • u) where
  diff x p hx _ := ((phase_dress (hΩ.lower (show 1 ≤ 8 by decide)).reg
    (phased hu)).contDiffAt hx).differentiableAt (by decide)
  trace y p _ _ := congrFun (ht y) p
  forced x p hx hp := hf x p hx (rad_pos_iff.mp (hp.symm ▸ one_pos))
  bounded L := by
    obtain ⟨r, hr⟩ := hu
    obtain ⟨y, hy⟩ := exists_ne (0 : V 4)
    refine ⟨Real.exp (C * max 0 (L - ell y)) * Ω y * r, fun x p hx hL _ => ?_⟩
    change |Ω x * u x p| ≤ _
    rw [abs_mul, abs_of_pos (hΩ.pos x)]
    apply mul_le_mul_of_nonneg _ (PhaseBall.abs_le hr) (hΩ.pos x).le (PhaseBall.nonneg hr)
    refine (hΩ.growth x y hx hy).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (hΩ.pos y).le)
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right hL _)) hΩ.nonneg

lemma unique (law : HavenLaw d f) {B : Launch} {F : Light}
    (hu : IsPhase 2 1 u) (hv : IsPhase 2 1 v)
    (hu' : ShellReading d.1 B F u) (hv' : ShellReading d.1 B F v) : u = v := by
  funext x
  by_cases hx : x = 0
  · rw [hx, hu.at_zero, hv.at_zero]
  funext p
  rw [hu.profile x p, hv.profile x p]
  by_cases hp : p = 0
  · simp [hp]
  rw [law.unique hu' hv' x _ hx (rad_dir hp)]

lemma unique_halo (law : HavenLaw d f) (hΩ : OutwardWeight 8 Ω C)
    (he : (srcG 1 8).mem e) (hu : SolRel Ω d e u) :
    Ω • halo Ω d e = Ω • u := by
  have hr := (hΩ.lower (show 1 ≤ 8 by decide)).reg
  have a := law.response hΩ
  exact unique law (phase_dress hr (phased (a.solved he).reg))
    (phase_dress hr (phased hu.reg)) (a.reading he) (reading hΩ hu.reg hu.trace hu.forced)

lemma shell {B : Launch} (h : Sol g B u) : ShellReading g B 0 u := by
  rw [← one_smul (V 4 → ℝ) u]
  exact reading OutwardWeight.one h.reg (by rw [one_smul]; exact h.trace)
    (by rw [one_smul]; exact h.forced)

/-- A CSS station will meet these conditions. No scale invariance is needed here. -/
public structure Plate (d : Seed) (b : Light) : Prop where
  law : HavenLaw d d
  good : Good d.1
  cd : IsCd 2 d.1
  root : (phaseGauge 1 1).mem b
  trace : d.2 = fun y => b (tx 0 y)
  L : ∀ x p, x ≠ 0 → p ≠ 0 → (motion d.1 b).L x p = 0
  output_eq : (output 1 d).1 = b ^ 2
  ein : grav d.1 = stressOf d.1 (b ^ 2)

public lemma makePlate [RawAPI] (law : HavenLaw d d) (hg : Good d.1) (hc : IsCd 2 d.1)
    (hb : (phaseGauge 1 1).mem b) (ht : d.2 = fun y => b (tx 0 y))
    (hl : ∀ x p, x ≠ 0 → p ≠ 0 → (motion d.1 b).L x p = 0)
    (he : ∀ x, x ≠ 0 →
      Coord.ricci (met d.1) x = tensor (met d.1 x) (promote 1 b x ^ 2)) :
    Plate d b := by
  obtain ⟨hs, he⟩ := RawAPI.raw (d := d) hg hc hb ht hl he
  exact ⟨law, hg, hc, hb, ht, hl, unique law law.solved.phase hs.phase
    (shell law.solved) (shell hs), he⟩

public lemma Plate.light_eq (h : Plate d b) : light d.1 (d.2 ^ 2) = b ^ 2 := by
  simpa only [output_one] using h.output_eq

public lemma Plate.exact_eq (h : Plate d b) : grav d.1 = stressSeed d := by
  rw [stressSeed, stressField, h.light_eq]
  exact h.ein

lemma metric_dress (hΩ : ∀ x, x ≠ 0 → ContDiffAt ℝ n Ω x)
    (hg : IsCd n g) : IsCd n (Ω • g) where
  at_zero := by change Ω 0 • g 0 = _; rw [hg.at_zero, smul_zero]
  contDiffAt hx := (hΩ _ hx).smul (hg.contDiffAt hx)

/-- At this stage we just need a bounded normalized candidate in
cylinder variables; no dilation laws assumed. -/
lemma realize [GeometryAPI] (h : Plate d b) (hΩ : OutwardWeight 8 Ω C)
    (he : (srcG 1 8).mem e) (hv : (phaseGauge 1 1).mem v)
    (ht : e.2 = fun y => v (tx 0 y)) {T : Bichar.Met}
    (hs : ∀ x, x ≠ 0 →
      (motion d.1 b).SolvesAt k (motion (Ω • e.1) (Ω • v)) T x)
    (hx : x ≠ 0) :
    paint d.1 x (gravLin d.1 (Ω • e.1) x - Ω x • dg Ω d e x) = T x := by
  have hc := phased h.root
  have hu := phase_dress (hΩ.lower (show 1 ≤ 8 by decide)).reg (phased hv)
  have hg : IsCd 2 (Ω • e.1) :=
    let ⟨_, hm⟩ := (srcG_mem.mp he).1
    (metric_dress hΩ.reg hm.1).of_le (by decide)
  have eq : Ω • ((2:ℝ) • (b*v)) = (2:ℝ) • (b * (Ω • v)) := by
    funext y p
    change Ω y * (2 * (b y p * v y p)) = 2 * (b y p * (Ω y * v y p))
    rarith
  have hr : SolRel Ω d e ((2:ℝ) • (b*v)) := by
    constructor
    · obtain ⟨_, hr⟩ := h.root
      obtain ⟨_, hv⟩ := hv
      exact phaseGauge_valid.smul_mem _ ⟨_, PhaseBall.mul hr hv⟩
    · intro y
      simp only [eq, dInput, ite_true, h.trace, Cone.Carve.dress, ht]; rfl
    · intro y p hy hp
      rw [eq, h.output_eq]
      exact dTransport h.cd hg hc hu hy (h.good _ hy) hp (h.L _ _ hy hp) ((hs _ hy).L p hp)
  have hd := congrFun (dg_eq hΩ.pos d e) x
  rw [unique_halo h.law hΩ he hr, eq, h.output_eq] at hd
  rw [show Ω x • _ = _ from hd, ← dEin h.cd hg hc hu hx (h.good _ hx) h.ein, (hs x hx).E]

/-! ## Perturbations supported in vacuum -/

lemma transport_local (he : g =ᶠ[𝓝 x] h) (u : Light) (p) :
    transport (met g) u x p = transport (met h) u x p := by
  have hm : met g =ᶠ[𝓝 x] met h := he.fun_comp mat
  unfold transport Gas.jet pd
  rw [hm.eq_of_nhds, hm.fderiv_eq]

/-- Turning on a metric perturbation only in regions without radiation
creates no first-order stress. -/
public lemma quiet (h : Plate d b) (hΩ : OutwardWeight 8 Ω C)
    (he : (srcG 1 8).mem e) (ht : e.2 = 0)
    (hs : ∀ x, x ≠ 0 → b x = 0 ∨ e.1 x = 0) :
    dg Ω d e = 0 := by
  have hz : SolRel Ω d e 0 := by
    refine ⟨phaseGauge_valid.zero_mem, ?_, ?_⟩
    · simp [dInput, Cone.Carve.dress, ht]
    intro x p hx hp
    have hem : transport (met d.1) (Ω • (0 : Light)) x p = 0 := by
      rw [smul_zero, ← operator_two, ← zero_smul ℝ (0 : Light), operator_smul, zero_mul]
    rw [hem, dForceLight_apply _ _ _ hx hp, h.output_eq]
    by_cases hb : b x p = 0
    · simp only [transport_sq (phased h.root) hx, hb, mul_zero, zero_mul, deriv_const', neg_zero]
    have hb' : ContinuousAt (fun y => b y p) x :=
      (diff (p := p) (phased h.root) hx).continuousAt.comp
        (f := fun y => (y,p)) (continuousAt_id.prodMk_nhds continuousAt_const)
    have hm (t : ℝ) : d.1 + t • Ω • e.1 =ᶠ[𝓝 x] d.1 := by
      filter_upwards [eventually_ne_nhds hx, hb'.eventually_ne hb] with y hy hp
      have hz := (hs y hy).resolve_left fun h => hp (congrFun h _)
      change d.1 y + t • Ω y • e.1 y = _
      rw [hz, smul_zero, smul_zero, add_zero]
    simp only [fun t => transport_local (hm t), deriv_const', neg_zero]
  have hd := dg_eq hΩ.pos d e
  rw [unique_halo h.law hΩ he hz, smul_zero, h.output_eq] at hd
  funext x
  by_cases hx : x = 0
  · rw [hx, Pi.zero_apply, dg_at_zero]
  change _ = 0
  rw [← smul_eq_zero_iff_right (hΩ.pos x).ne']
  change (Ω • dg Ω d e) x = _
  rw [hd, dStressOf_apply _ _ _ _ hx]
  rcases hs x hx with hb | hg
  · simp [hb]
  · have hz : (Ω • e.1) x = 0 := by
      change Ω x • e.1 x = _
      rw [hg, smul_zero]
    simp [hz]

/-! ## Wave normalization -/

variable {w σ : ℝ}

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {f' : Duo (V 4 → E)}

@[expose] public def freq (σ w : ℝ) : ℂ := σ + w * Complex.I

public lemma wave_iff : Wave w f' ↔ ∀ x, IsWave (freq 0 w) f' x := by
  have he (t : ℝ) : Complex.exp (freq 0 w * t) = (Circle.exp (w * t) : ℂ) := by
    rw [Circle.coe_exp, freq, Complex.ofReal_zero, zero_add, Complex.ofReal_mul]
    congr 1
    ring
  rw [wave_field]
  simp only [IsWave, he]
  exact ⟨fun h x t i => h t i x, fun h t i x => h x t i⟩

/-- Pass a physical wave through a homogeneous linear map. -/
public lemma wave_map {z z' : ℂ} (h : IsWave z f' x) (L : V 4 → E →ₗ[ℝ] F) (a : ℝ)
    (ha : z' = a + z)
    (hL : ∀ (t : ℝ) (u : E),
      L (Real.exp t • x) u = Real.exp (a*t) • L x u) :
    IsWave z' (fun i y => L y (f' i y)) x := by
  intro t i
  beta_reduce
  rw [hL, h, map_cscale, ha, add_mul, Complex.exp_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, cscale_mul, cscale_real]
  rfl

lemma wave_punctured (h0 : ∀ i, f' i 0 = 0)
    (h : ∀ x, x ≠ 0 → IsWave (freq 0 w) f' x) : Wave w f' := by
  rw [wave_iff]
  intro x
  by_cases hx : x = 0
  · subst x
    intro t i
    rw [smul_zero, h0, show (fun j => f' j 0) = 0 from funext h0, map_zero]
    rfl
  · exact h x hx

end

def weft (m : Motion) : Tensor := puncture fun y => ten (m.g y)

def thread (m : Motion) : Light := demote 1 m.B

variable {m : Motion}

lemma weft_ne (hx : x ≠ 0) : weft m x = ten (m.g x) := by simp [weft, puncture, hx]

lemma weft_zero : weft m 0 = 0 := by simp [weft, puncture]

lemma thread_zero : thread m 0 = 0 := by funext p; simp [thread, demote]

lemma reassemble (hr : m.Reg k x) (hx : x ≠ 0) :
    m x = motion (weft m) (thread m) x := by
  apply Prod.ext
  · change m.g x = mat (weft m x)
    rw [weft_ne hx, mat_ten_of_isSymm hr.symm]
  · funext p
    change m.B x p = promote 1 (demote 1 m.B) x p
    by_cases hp : p = 0
    · rw [hp, hr.at_zero]; simp [promote]
    exact (promote_demote (k := 1) (B := m.B) hx hr.homo hp).symm

lemma weft_cd (hr : ∀ x, x ≠ 0 → m.Reg k x) : IsCd k (weft m) where
  at_zero := weft_zero
  contDiffAt hx := (ten.contDiff.contDiffAt.comp _ (hr _ hx).metric).congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ hy => weft_ne hy)

lemma thread_phase (hr : ∀ x, x ≠ 0 → m.Reg k x) : IsPhase 1 k (thread m) where
  at_zero := thread_zero
  profile := demote_profile 1 m.B
  contDiffAt hx :=
    contDiffAt_demote hx (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) one_ne_zero fun hp =>
      (hr _ hx).root _ (dir_eq_zero.not.mpr hp)

variable {M : Duo Motion} {z : ℂ}

lemma weft_wave (hw : Motion.Wave z M x) (hx : x ≠ 0) :
    IsWave z (fun i => weft (M i)) x :=
  (hw.1.map ten.toLinearMap).congr fun t _ =>
    (weft_ne (smul_ne_zero (Real.exp_pos t).ne' hx)).symm

def threadMap (x : V 4) : (V 3 → ℝ) →ₗ[ℝ] (V 3 → ℝ) where
  toFun B := demote 1 (fun _ => B) x
  map_add' a b := by funext p; simp [demote, mul_add]
  map_smul' a b := by funext p; simp [demote]; rarith

lemma thread_wave (hw : Motion.Wave z M x) :
    IsWave z (fun i => thread (M i)) x := by
  refine wave_map (z' := z) hw.2 threadMap 1 (by push_cast; ring) ?_
  intro t u; funext p
  simp [threadMap, demote, rad_smul, abs_of_pos (Real.exp_pos t)]
  rarith

lemma unweight_wave {E : Type} [AddCommGroup E] [Module ℝ E] {F : Duo (V 4 → E)}
    (hΩ : ∀ t x, x ≠ 0 → Ω (Real.exp t • x) = Real.exp (σ*t) * Ω x)
    (h0 : ∀ i, F i 0 = 0) (hw : ∀ x, x ≠ 0 → IsWave (freq σ w) F x) :
    Wave w (fun i => Ω⁻¹ • F i) := by
  apply wave_punctured
  · intro i; change (Ω 0)⁻¹ • F i 0 = _; rw [h0, smul_zero]
  intro x hx
  refine wave_map (z' := freq 0 w) (hw x hx) (fun y => LinearMap.lsmul ℝ E (Ω y)⁻¹)
    (-σ) (by unfold freq; push_cast; ring) ?_
  intro t u
  change (Ω (Real.exp t • x))⁻¹ • u = Real.exp (-σ*t) • (Ω x)⁻¹ • u
  rw [hΩ t x hx, mul_inv, mul_smul, neg_mul, Real.exp_neg]

public lemma phase_trace (hu : IsPhase 1 k u) :
    IsPhase 1 k (fun y => u (tx 0 y)) where
  at_zero := by rw [tx_zero_zero, hu.at_zero]
  profile _ := hu.profile _
  contDiffAt {y p} hy := by
    have h : tx 0 y ≠ 0 := fun he => hy (by rw [← sp_tx 0 y, he]; rfl)
    exact (hu.contDiffAt h).comp (y,p) (f := fun z => (tx 0 z.1, z.2))
      ((contDiffAt_const.tx contDiffAt_fst).prodMk contDiffAt_snd)

lemma wave_trace {u : Duo Light} (hw : Wave w u) :
    Wave w (fun i y => u i (tx 0 y)) := by
  rw [wave_field]
  intro t i y
  have he : tx 0 (Real.exp t • y) = Real.exp t • tx 0 y := by rw [← tx_smul, mul_zero]
  rw [he, hw.eval]

lemma cancel {E : Type} [AddCommGroup E] [Module ℝ E] (hp : ∀ x, 0 < Ω x) (f : V 4 → E) :
    Ω • Ω⁻¹ • f = f := funext fun x => smul_inv_smul₀ (hp x).ne' _

/-- A physical WaveSolution with matching exponent gives a cylinder
solution. No quantitative or angular conditions on this solution.
We record the metric identification as well for use in steering. -/
public theorem plate_wave [GeometryAPI] (h : Plate d b) (hk : 8 ≤ k)
    (hΩ : OutwardWeight k Ω C)
    (hscale : ∀ t x, x ≠ 0 → Ω (Real.exp t • x) = Real.exp (σ*t) * Ω x)
    {T : Duo Bichar.Met} (hs : WaveSolution k (freq σ w) (motion d.1 b) T M) :
    ∃ H, ModeSeed k w H ∧
      (∀ i x, x ≠ 0 → met (Ω • (H i).1) x = (M i).g x) ∧
      ∀ i x, x ≠ 0 →
        paint d.1 x (gravLin d.1 (Ω • (H i).1) x - Ω x • dg Ω d (H i) x) = T i x := by
  let G i := Ω⁻¹ • weft (M i)
  let U i := Ω⁻¹ • thread (M i)
  let H : Duo Seed := fun i => (G i, fun y => U i (tx 0 y))
  have hr i x hx := (hs.solves i x hx).toReg
  have hi : ∀ x, x ≠ 0 → ContDiffAt ℝ k Ω⁻¹ x := fun x hx =>
    (hΩ.reg x hx).inv (hΩ.pos x).ne'
  have hu i : IsPhase 1 k (U i) := phase_dress hi (thread_phase (hr i))
  have hw : Wave w U := unweight_wave hscale (fun _ => thread_zero) fun x hx =>
    thread_wave (hs.wave x hx)
  have hH : ModeSeed k w H :=
    ⟨fun i => metric_dress hi (weft_cd (hr i)), fun i => phase_trace (hu i),
      wave_prod.mpr ⟨unweight_wave hscale (fun _ => weft_zero) fun x hx =>
        weft_wave (hs.wave x hx) hx, wave_trace hw⟩⟩
  have he i x (hx : x ≠ 0) : M i x = motion (Ω • (H i).1) (Ω • U i) x := by
    change _ = motion (Ω • Ω⁻¹ • _) (Ω • Ω⁻¹ • _) x
    rw [cancel hΩ.pos, cancel hΩ.pos]
    exact reassemble (hr i x hx) hx
  refine ⟨H, hH, fun i x hx => congrArg Prod.fst (he i x hx).symm, fun i x hx =>
    realize (k := k) h (hΩ.lower hk) ((hH.of_le hk).src i)
      (phase_mem_lower (hw.phase_mem one_ne_zero hu i) (by omega))
      rfl (T := T i) (fun y hy => ?_) hx⟩
  exact (hs.solves i y hy).congr .rfl ((eventually_ne_nhds hy).mono (he i))

end

/-! ## The weighted density reduction

We apply the two-cutoff argument of Sphere.Linear.Dense
(temporal and angular cutoff). The center step uses both axes;
the off-center step uses physical scattering.
-/

open Sphere Sphere.Linear.Density Sphere.Linear.Density.Retarded

/-- The conjugated operator on seeds. -/
@[expose] public def readout (Ω : V 4 → ℝ) (d e : Seed) : Tensor :=
  Ω⁻¹ • gravLin d.1 (Ω • e.1) - dg Ω d e

/-- Hypotheses needed for the density reduction. The two cones can
even have different Minkowski parameters. -/
public structure Arena (k : ℕ) (d : Seed) (b : Light) (c : Bool → RaySpeed)
    (σ : ℝ) (Ω : V 4 → ℝ) (C : ℝ) : Prop where
  plate : Plate d b
  round : Round d.1 2
  many : 8 ≤ k
  cd : IsCd (1002+k : ℕ) d.1
  nonneg : 0 ≤ σ
  out : OutwardWeight k Ω C
  reg : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ Ω x
  scale : ∀ t x, x ≠ 0 → Ω (Real.exp t • x) = Real.exp (σ*t) * Ω x
  rotate : ∀ (R : SO) x, Ω (R.spin *ᵥ x) = Ω x
  opposite : (c false).sign = -(c true).sign
  minkowski : ∀ i, ∃ a, a ≠ 0 ∧ ∀ x ∈ cone (c i) 0.35, d.1 x = mink a (c i).val
  dark : ∀ i, ∀ x ∈ cone (c i) 0.36, b x = 0
  solve : ∀ w m T, WaveSource (1000+k) m (freq σ w) (met d.1) T →
    (∀ j i, ∀ x ∈ cone (c i) 0.35, T j x = 0) →
    ∃ M, WaveSolution k (freq σ w) (motion d.1 b) T M

variable {k : ℕ} {d e : Seed} {b : Light} {c : Bool → RaySpeed} {σ C : ℝ} {Ω : V 4 → ℝ}

namespace Arena

variable {x : V 4}

lemma region_mem (hx : x ≠ 0) : x ∈ region 2 :=
  ⟨hx, ((div_le_one (rad_pos_iff.mpr hx)).mpr
    ((le_abs_self _).trans ((norm_le_pi_norm x 0).trans (norm_le_rad x)))).trans_lt (by norm_num)⟩

lemma core_open (s : RaySpeed) : IsOpen (cone s 0.35) :=
  isOpen_lt (continuous_rad.comp continuous_sp)
    (continuous_const.mul (continuous_const.mul s.continuous_axial))

lemma core_past {s : RaySpeed} (hx : x ∈ cone s 0.35) : x ∈ past s :=
  cone_past (by norm_num) hx

variable (h : Arena k d b c σ Ω C)

def sector : Sector where
  top := 2
  g := d.1
  symm := h.round
  Ω := Ω
  σ := σ
  increasing := h.nonneg
  pos := h.out.pos
  reg := h.reg _
  scale t := h.scale t _
  rotate := h.rotate
  core := {x | ∃ i, x ∈ cone (c i) 0.35}
  inv := by
    rintro x ⟨i,hx⟩ R
    refine ⟨i, ?_⟩
    change rad (sp _) < 0.35 * (_ * (c i).axial _)
    rw [SO.spin_mulVec, sp_tx, SO.rad_mulVec, RaySpeed.axial, tx_zero]
    exact hx
  L := readout Ω d
  goal := univ

include h

lemma patch (i) : ∃ a, Patch (c i) a (cone (c i) 0.35) h.sector := by
  obtain ⟨a, ha, he⟩ := h.minkowski i
  exact ⟨a, core_open _, fun _ hx => region_mem (past_ne (core_past hx)), Subset.rfl,
    ha, fun hx => ((core_open _).eventually_mem hx).mono he⟩

lemma disjoint (hx : x ∈ past (c false)) (hy : x ∈ past (c true)) : False := by
  have e : (c false).axial x = -(c true).axial x := by
    rw [RaySpeed.axial, RaySpeed.axial, h.opposite]; rarith
  exact not_lt_of_ge (e.trans_le (neg_nonpos.mpr (le_of_lt hy))) hx

lemma dress_cd {j : ℕ} {v : Tensor} (hv : IsCd j v) : IsCd j (Ω • v) :=
  h.sector.cd hv

lemma dress_two {v : Tensor} (hv : IsCd 2 v) : IsCd 2 (Ω • v) :=
  h.dress_cd (j := 2) hv

omit h

/-- Dressed pure gravitational operator. -/
def bend (Ω : V 4 → ℝ) (d : Seed) (v : Tensor) : Tensor :=
  Ω⁻¹ • gravLin d.1 (Ω • v)

variable {w : ℝ} {u : Duo Tensor}
include h

lemma bend_linear : Gravity.Linear 2 (bend Ω d) where
  add hu hv := by
    unfold bend
    rw [smul_add, (gravLin_linear _).add (h.dress_two hu) (h.dress_two hv), smul_add]
  smul a v := by
    unfold bend
    rw [smul_comm Ω, (gravLin_linear _).smul, smul_comm]

lemma dress_dilate (t : ℝ) {v : Tensor} (hz : v 0 = 0) :
    dilate (Real.exp t) (Ω • v) = Real.exp (σ*t) • Ω • dilate (Real.exp t) v := by
  funext x
  change Ω (Real.exp t • x) • v (Real.exp t • x) = Real.exp (σ*t) • Ω x • v (Real.exp t • x)
  by_cases hx : x = 0
  · simp [hx, hz]
  rw [h.scale _ x hx, mul_smul]

lemma bend_dress (v : Tensor) : Ω • bend Ω d v = gravLin d.1 (Ω • v) :=
  cancel h.out.pos _

lemma dress_injective : Function.Injective (fun v : Tensor => Ω • v) :=
  fun _ _ he => funext fun x => smul_right_injective _ (h.out.pos x).ne' (congrFun he x)

lemma bend_dilate (t : ℝ) {v : Tensor} (hz : v 0 = 0) :
    dilate (Real.exp t) (bend Ω d v) = bend Ω d (dilate (Real.exp t) v) := by
  have hz' : bend Ω d v 0 = 0 := by
    change (Ω 0)⁻¹ • gravLin _ _ _ = _
    rw [gravLin_at_zero, smul_zero]
  apply h.dress_injective
  apply smul_right_injective _ (Real.exp_pos (σ*t)).ne'
  beta_reduce
  rw [← h.dress_dilate t hz', h.bend_dress, h.bend_dress, ← gravLin_dilate (Real.exp_pos t),
    h.round.css _ (Real.exp_pos t), h.dress_dilate t hz, (gravLin_linear _).smul]

lemma bend_wave (hw : Wave w u) (hc : ∀ i, IsCd 2 (u i)) :
    Wave w (fun i => bend Ω d (u i)) := by
  intro t i
  rw [h.bend_dilate _ (hc i).at_zero, hw, spin_sum, spin_sum, Fin.sum_univ_two, Fin.sum_univ_two,
    h.bend_linear.add ((hc 0).const_smul _) ((hc 1).const_smul _), h.bend_linear.smul,
    h.bend_linear.smul]

lemma bend_cd {v : Tensor} (hv : IsCd ((1000+k)+2 : ℕ) v) :
    IsCd (1000+k : ℕ) (bend Ω d v) := by
  have hc := h.cd
  rw [show 1002+k = (1000+k)+2 by omega] at hc
  have hh := h.dress_cd hv
  rw [Nat.cast_add, Nat.cast_ofNat] at hc hh
  exact metric_dress
    (fun x hx => ((h.reg x hx).of_le (WithTop.coe_le_coe.mpr le_top)).inv (h.out.pos x).ne')
    (gravLin_isCd h.plate.good hc hh)

omit h in
lemma bend_local {v w : Tensor} (he : v =ᶠ[𝓝 x] w) :
    bend Ω d v x = bend Ω d w x := by
  have he' : Ω • v =ᶠ[𝓝 x] Ω • w := he.mono fun y hy => congrArg (Ω y • ·) hy
  exact congrArg ((Ω x)⁻¹ • ·) (gravLin_congr .rfl he')

lemma low (he : (srcG 1 k).mem e) : (srcG 1 8).mem e :=
  he.imp (fun _ => srcG_lower h.many)

lemma two (he : (srcG 1 k).mem e) : IsCd 2 e.1 :=
  let ⟨_, h⟩ := (srcG_mem.mp (h.low he)).1
  h.1.of_le (by decide)

lemma response : Response d Ω := h.plate.law.response (h.out.lower h.many)

lemma readout_eq (e : Seed) :
    Ω • readout Ω d e = gravLin d.1 (Ω • e.1) - Ω • dg Ω d e := by
  rw [readout, smul_sub, cancel h.out.pos]

lemma readout_add {e f : Seed} (he : (srcG 1 k).mem e) (hf : (srcG 1 k).mem f) :
    readout Ω d (e + f) = readout Ω d e + readout Ω d f := by
  change bend Ω d (e.1 + f.1) - dg Ω d (e + f) = _
  rw [h.bend_linear.add (h.two he) (h.two hf), h.response.add (h.low he) (h.low hf),
    add_sub_add_comm]; rfl

lemma center_pure (hu : Raw (1010+k) w h.sector u) :
    ∃ H, ModeSeed ((1000+k)+2) w H ∧
      (∀ j, (H j).2 = 0) ∧
      (∀ j x, b x ≠ 0 → (H j).1 x = 0) ∧
      ∀ j x, x ∈ h.sector.core → bend Ω d (H j).1 x = u j x := by
  have hu' : Raw (((1000+k)+2)+2) w h.sector u :=
    { hu with cd := fun j => (hu.cd j).of_le (Nat.cast_le.mpr (by omega)) }
  choose H hH ht hs he using (fun i => (h.patch i).choose_spec.solve_grav hu' (by omega))
  have hz i j x (hb : b x ≠ 0) : (H i j).1 x = 0 := hs i j x (fun hx => hb (h.dark i x hx))
  refine ⟨H false + H true, (hH false).add (hH true),
    by simp [ht], fun j x hb => ?_, ?_⟩
  · change (H false j).1 x + (H true j).1 x = _
    rw [hz false j x hb, hz true j x hb, add_zero]
  rintro j x ⟨i,hx⟩
  have hl : ((H false + H true) j).1 =ᶠ[𝓝 x] (H i j).1 := by
    filter_upwards [isOpen_past.eventually_mem (core_past hx)] with y hy
    change (H false j).1 y + (H true j).1 y = _
    cases i
    · rw [hs true j y (fun he => h.disjoint hy (cone_past (by norm_num) he)), add_zero]
    · rw [hs false j y (fun he => h.disjoint (cone_past (by norm_num) he) hy), zero_add]
  rw [bend_local hl]
  have he' : gravLin d.1 (Ω • (H i j).1) x = Ω x • u j x := he i j x hx
  change (Ω x)⁻¹ • gravLin d.1 (Ω • (H i j).1) x = _
  rw [he', inv_smul_smul₀ (h.out.pos x).ne']

lemma center (hu : Raw (1010+k) w h.sector u) :
    ∃ H, ModeSeed k w H ∧ Raw (1000+k) w h.sector (fun j => readout Ω d (H j)) ∧
      ∀ j x, x ∈ h.sector.core → readout Ω d (H j) x = u j x := by
  obtain ⟨H,hH,ht,hz,he⟩ := h.center_pure hu
  have hk := hH.of_le (show k ≤ _ by omega)
  have hm j := h.low (hk.src j)
  have hr j : readout Ω d (H j) = bend Ω d (H j).1 := by
    rw [readout, quiet h.plate (h.out.lower h.many) (hm j) (ht j)
      (fun x _ => or_iff_not_imp_left.mpr (hz j x)), sub_zero]
    rfl
  refine ⟨H, hk, ⟨fun j => hr j ▸ h.bend_cd (hH.cd j), ?_, ?_⟩, by simp_rw [hr]; exact he⟩
  · simp_rw [hr]
    exact h.bend_wave (wave_prod.mp hk.wave).1 (fun j => h.two (hk.src j))
  · intro j x _
    change divert d.1 (Ω • readout Ω d (H j)) x = _
    rw [h.readout_eq, h.response.ward (hm j) h.plate.exact_eq]
    rfl

lemma paint_scale (t : ℝ) (hx : x ≠ 0) (v : Ten ℝ) :
    paint d.1 (Real.exp t • x) (Ω (Real.exp t • x) • v) =
      Real.exp ((σ - 2) * t) • paint d.1 x (Ω x • v) := by
  rw [map_smul, map_smul, h.scale _ _ hx, paint_apply, paint_apply, rad_smul,
    abs_of_pos (Real.exp_pos t), mul_pow, mul_inv]
  have hg : d.1 (Real.exp t • x) = d.1 x := congrFun (h.round.css _ (Real.exp_pos t)) x
  rw [hg, sub_mul, Real.exp_sub, two_mul t, Real.exp_add, ← sq, div_eq_mul_inv]
  simp only [← mul_smul]
  congr 1
  rarith

lemma paint_wave (hw : Wave w u) (hx : x ≠ 0) :
    IsWave (freq σ w - 2) (fun i => h.sector.paintField (u i)) x :=
  wave_map (wave_iff.mp hw x)
    (fun y => (paint d.1 y).toLinearMap.comp (LinearMap.lsmul ℝ _ (Ω y)))
    (σ - 2) (by unfold freq; push_cast; ring) (fun t => h.paint_scale t hx)

lemma source [GeometryAPI] {m : ℕ} (hu : Raw (1000+k) w h.sector u)
    (hp : ∀ i x, x ∈ region 2 → APoly m (orbit (h.sector.paintField (u i)) x)) :
    WaveSource (1000+k) m (freq σ w) (met d.1) (fun i => h.sector.paintField (u i)) where
  cd i x hx := by
    have hg : ContDiffAt ℝ (1000+k : ℕ) d.1 x :=
      (h.cd.contDiffAt hx).of_le (Nat.cast_le.mpr (by omega))
    exact (cd_paint (g := fun _ => d.1) (f := id) hg contDiffAt_id hx (h.round.det hx)).clm_apply
      ((h.dress_cd (hu.cd i)).contDiffAt hx)
  symm i x _ := isSymm_paint d.1 x _
  conserved i x hx := by
    have hc := (h.dress_cd (hu.cd i)).of_le
      (Nat.cast_le.mpr (show 1 ≤ _ by omega))
    exact (divert_paint hx (h.round.cd hx) (h.round.det hx) (hc.contDiffAt hx)).mp
      (hu.cons i x (region_mem hx))
  poly i x hx := hp i x (region_mem hx)
  wave _ hx := h.paint_wave hu.wave hx

lemma ready [GeometryAPI] : Density.Ready k h.sector where
  add := h.readout_add
  center _ _ hu := h.center hu
  mode m w u hu hp hz := by
    have hz' (j i x) (hx : x ∈ cone (c i) 0.35) : h.sector.paintField (u j) x = 0 := by
      change paint d.1 x (Ω x • u j x) = 0
      rw [hz j x ⟨i,hx⟩, smul_zero, map_zero]
    obtain ⟨M,hs⟩ := h.solve w m _ (h.source hu hp) hz'
    obtain ⟨H,hH,-,he⟩ := plate_wave h.plate h.many h.out h.scale hs
    refine ⟨H, hH, fun i x _ => ?_⟩
    apply smul_right_injective _ (h.out.pos x).ne'
    change (Ω • readout Ω d (H i)) x = Ω x • u i x
    rw [h.readout_eq]
    by_cases hx : x = 0
    · subst x
      rw [(hu.cd i).at_zero, smul_zero, Pi.sub_apply, gravLin_at_zero]
      change 0 - Ω 0 • dg Ω d (H i) 0 = 0
      rw [dg_at_zero, smul_zero, sub_zero]
    exact paint_injective hx (h.round.det hx) (he i x hx)

end Arena

/-- Approximate twisted conserved source by conjugated response. -/
public theorem Arena.approx [GeometryAPI]
    (h : Arena (900+baseLevel) d b c σ Ω C)
    (z : Circle) (R : Fin 2 → Tensor)
    (ht : LoopTwist 1 z R) (hr : ∀ i, IsCd (1000000+baseLevel : ℕ) (R i))
    (hd : ∀ i, divert d.1 (Ω • R i) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ x T, LoopTwist 1 z x ∧ (∀ i, (seedC (gasMode 2) (900+baseLevel)).mem (x i)) ∧
      LoopTwist 1 z T ∧ (∀ i, cdGauge (800+baseLevel) (T i) ε) ∧
      ∀ i, readout Ω d (x i) = R i + T i := by
  obtain ⟨x,T,hx,hm,hT,hb,he⟩ := h.ready.approx 2 ht hr hd hε
  exact ⟨x, T, hx, hm, hT, hb, fun i => funext fun y => he i y (mem_univ _)⟩

public lemma Plate.dg_one (h : Plate d b) (he : (srcG 1 8).mem e) :
    dg 1 d e = dStressSeed d e := by
  simpa using (h.law.response OutwardWeight.one).ordinary he (by simpa using he)

public lemma Plate.readout_one (h : Plate d b) (he : (srcG 1 8).mem e) :
    readout 1 d e = stressLin d e := by
  rw [readout, inv_one, one_smul, one_smul, h.dg_one he, stressLin]

public theorem Arena.physical [GeometryAPI]
    (h : Arena (900+baseLevel) d b c 0 1 C) :
    PhysicalDense (gasMode 2) 1 d := by
  intro z R ht hr hd ε hε
  obtain ⟨x,T,hx,hm,hT,hb,he⟩ := h.approx z R ht hr (by simpa using hd) ε hε
  refine ⟨x, T, hx, hm, hT, hb, fun i => ?_⟩
  rw [← h.plate.readout_one (h.low (seedC_srcG.mem (hm i))), he, add_sub_cancel_left, sub_self]
  intro _ _; rfl

/-! ## Steering corollary -/

/-- With zero frequency and a direct brightness probe as the Ricci
source, the cylinder variation lifts precisely its direct stress. -/
public lemma Plate.probe [GeometryAPI] (h : Plate d b) (hk : 8 ≤ k)
    {B : Launch} {T : Duo Bichar.Met} {M : Duo Motion}
    (hp : ∀ x, Profile 2 (light d.1 B x))
    (ht : ∀ x, x ≠ 0 → T 0 x = tensor (met d.1 x) (phys (light d.1 B) x))
    (hs : WaveSolution k 0 (motion d.1 b) T M) :
    ∃ e, (seedC (gasMode 2) k).mem e ∧ IsCSS e ∧
      stressLin d e = stressField d.1 B ∧ ∀ x, x ≠ 0 → met e.1 x = (M 0).g x := by
  rw [show (0:ℂ) = freq 0 0 from by simp [freq]] at hs
  obtain ⟨H,hH,hm,he⟩ := plate_wave h hk OutwardWeight.one (by simp) hs
  refine ⟨H 0, hH.mem 2 0, wave_zero_iff.mp hH.wave 0, ?_, by simpa using hm 0⟩
  rw [stressLin, ← h.dg_one ((hH.of_le hk).src 0)]
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have hg := h.good x hx
  apply paint_injective hx hg.det_ne
  rw [stressField_apply _ _ hx, paint_stress hx hg (hp x), ← ht x hx]
  simpa using he 0 x hx

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Wrap.makeRawAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap
