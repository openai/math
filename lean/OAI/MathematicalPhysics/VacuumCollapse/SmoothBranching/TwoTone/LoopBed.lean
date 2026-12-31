module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SteerMotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Sky
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic

/-!
# Angular readings and the calibration problem

* knobs and retuning
* equation corrector for a pulse
* steering and shaping interfaces

For the two shrinking chambers we want north/south dynamics,
including wind jets and gravity values at the poles. The knobs target
jets/values in normalization so we can work right up to a family
of spherical stages. The two successful steps will be

1. equation tangents, with probe brightness, achieving these targets,
2. calibration for exact effective solutions.

See `Shaping` for their construction given the reference line of stages.
See `Room` for the requirements of the final family ("cabinet") and
`Auditorium` for the reference construction and obtaining the cabinet
from calibration.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-!
# Shared dials for the two chambers

The setting consists of

* primary parameter, controlling the spherical reference stage
  and thereby both base gravity readings;
* amplitude parameter for steering (actual amplitude the square);
* normalized asymmetry d (north wind linearization) and gravity
  gap e (south minus north).
-/

section

abbrev Dial := ℝ × ℝ
abbrev Console := (ℝ × ℝ) × Dial

def stops : Set Dial := Icc (-0.1) 0.1 ×ˢ Icc (-0.1) 0.1

lemma stops_compact : IsCompact stops := isCompact_Icc.prod isCompact_Icc

lemma stops_d {d : Dial} (h : d ∈ stops) : |d.1| < 1 :=
  (abs_le.mpr h.1).trans_lt (by norm_num)

/-- Both base gravity readings as functions of the primary parameter. -/
abbrev Octave := Bool → ℝ → ℝ

structure Pitch (β : Octave) : Prop where
  cont (b) : Continuous (β b)
  pos (b p) : 0 < β b p
  tiny (ε) : 0 < ε → ∃ p, ∀ b, β b p < ε
  cross (b : Bool) : ∃ p, β b p < β (!b) p

open Render

/-- A cabinet of gas seeds. -/
structure Cabinet where
  β : Octave
  cost : Octave
  seed : Console → Seed

namespace Cabinet

variable (c : Cabinet)

def g (u : Console) := (c.seed u).1

def μ (u : Console) := u.1.2 ^ 2

def κ (b) (u : Console) := c.β b u.1.1 + μ u * c.cost b u.1.1

end Cabinet

end

/-!
# Angular readings and marks

A pattern of winds and gravities records *marks* at the two poles of
each chamber. At goal marks we also want strict angular Lyapunov
(DSS horizon dynamics will be stabilized around north-south models).

Use families of trial patterns depending on parameters and a mark-knob.
Suppose that at a particular parameter, knob settings hit the
requested marks and meet the Lyapunov constraint at goal settings.
Then we can smoothly retune to continue hitting marks nearby, including
meeting the constraint at goals. This is ordinary implicit solution
(`Sphere.nearZero`) in **all** marks, followed by Lyapunov persistence
at the goals. We do this step both on tangents and actual solutions.

These arguments are analogous to `Sphere.Steer`, except there we have
polynomial angular responses at zero throughout the nonlinear step,
whereas here the exact polynomials are only used at specific anchors.
-/

section

open PRS.Steer.Tune
open Sphere Sphere.Steer

namespace Readings

def aim (d : Dial) : Marks := fun _ => Pole.goal d.1 d.2

def goals : Set Marks := aim '' stops

lemma aim_cd (k : ℕ∞ω) : ContDiff ℝ k aim :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    Pole.goal_cd contDiffAt_fst contDiffAt_snd

lemma goals_compact : IsCompact goals := stops_compact.image (aim_cd 0).continuous

lemma aims {d : Dial} (hd : d ∈ stops) : aim d ∈ goals := ⟨d, hd, rfl⟩

abbrev temp (P : Pattern) (b : Bool) (x) := (P b x).1
abbrev wind (P : Pattern) (b : Bool) (x) := (P b x).2

def tally (P : Pattern) : Marks := fun b => Pole.marks (temp P b) (wind P b)

def Diff (P : Pattern) : Prop :=
  ∀ b j, DifferentiableAt ℝ (wind P b) (Pole.pt j)

def Tangent (P : Pattern) : Prop :=
  ∀ b x, rad x = 1 → x ⬝ᵥ wind P b x = 0

def Strict (P : Pattern) : Prop :=
  ∀ b x, rad x = 1 → (∀ j, x ≠ Pole.pt j) → wind P b x 0 < 0

structure Hits (m : Marks) (P : Pattern) : Prop where
  diff : Diff P
  tangent : Tangent P
  exact : tally P = m
  strict {d : Dial} : |d.1| < 1 → m = aim d → Strict P

variable {m : Marks} {P Q : Pattern}

lemma Hits.ready {d : Dial} (hd : |d.1| < 1) (h : Hits (aim d) P) (b) :
    Pole.Ready d.1 d.2 (temp P b) (wind P b) :=
  Pole.ready_of_marks (h.tangent b) (h.diff b) (congrFun h.exact b)
    fun _ => h.strict hd rfl b

lemma Hits.congr (h : Hits m P) (hq : Diff Q)
    (he : ∀ b x, rad x = 1 → Q b x = P b x) : Hits m Q where
  diff := hq
  tangent b x hx := by simpa [wind, he b x hx] using h.tangent b x hx
  exact := Eq.trans (funext fun b =>
    Pole.marks_congr (fun x hx => Prod.mk.inj (he b x hx)) (hq b) (h.diff b)) h.exact
  strict hd hm b x hx := by simpa [wind, he b x hx] using h.strict hd hm b x hx

lemma designed (m) : Hits m (design m) where
  diff b j :=
    (Pole.wind_cd (k := 1) contDiffAt_const contDiffAt_id).differentiableAt one_ne_zero
  tangent b x _ := Pole.dot_wind (m b) x
  exact := funext fun _ => Pole.design_marks _
  strict := by
    rintro d hd rfl b x hx hn
    exact Pole.goal_lyap hd d.2 hx fun he =>
      let ⟨j, hj⟩ := Pole.sp_zero hx he
      hn j hj

lemma wind_mix (r s : ℝ) (P Q : Pattern) (b) :
    wind (r • P + s • Q) b = r • wind P b + s • wind Q b := rfl

lemma tally_mix (hp : Diff P) (hq : Diff Q) (r s : ℝ) :
    tally (r • P + s • Q) = r • tally P + s • tally Q := by
  funext b j
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change sp (fderiv ℝ (wind (r • P + s • Q) b) _ _) = _
  rw [wind_mix, fderiv_add ((hp b j).const_smul _) ((hq b j).const_smul _),
    fderiv_const_smul_field, fderiv_const_smul_field]
  rfl

lemma Hits.mix (hp : Hits m P) (hq : Hits m Q)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (e : r + s = 1) : Hits m (r • P + s • Q) where
  diff b j := ((hp.diff b j).const_smul r).add ((hq.diff b j).const_smul s)
  tangent b x hx := by
    rw [wind_mix, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dotProduct_add,
      dotProduct_smul, dotProduct_smul, hp.tangent b x hx, hq.tangent b x hx,
      smul_zero, smul_zero, add_zero]
  exact := by rw [tally_mix hp.diff hq.diff, hp.exact, hq.exact, ← add_smul, e, one_smul]
  strict hd hm b x hx hn :=
    convex_Iio (0 : ℝ) (hp.strict hd hm b x hx hn) (hq.strict hd hm b x hx hn) hr hs e

/-! ## Linear design -/

private theorem lift_add (m m' : Pole.Mark) x :
    Pole.lift (m + m') x = Pole.lift m x + Pole.lift m' x := by
  rw [Pole.lift, Pole.lift, Pole.lift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← smul_add, add_add_add_comm (m b).2.1]
  simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add, smul_add, Finset.sum_add_distrib]

private theorem lift_smul (r : ℝ) (m : Pole.Mark) x :
    Pole.lift (r • m) x = r • Pole.lift m x := by
  rw [Pole.lift, Pole.lift, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_comm r, smul_add r, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => smul_comm (sp x i) r ((m b).2.2 i)

def designs : Marks →ₗ[ℝ] Pattern where
  toFun := design
  map_add' m m' := by
    funext b x
    refine Prod.ext ?_ ?_
    · simp only [design, Pi.add_apply, Prod.fst_add, Pole.heat, mul_add, Finset.sum_add_distrib]
    · simp only [design, Pi.add_apply, Prod.snd_add, Pole.wind, lift_add, dotProduct_add,
        smul_add, neg_add, tx_add]
  map_smul' r m := by
    funext b x
    change _ = r • design m b x
    refine Prod.ext ?_ ?_
    · simp only [design, Pi.smul_apply, Prod.smul_fst, Pole.heat, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ r _
    · simp only [design, Pi.smul_apply, Prod.smul_snd, Pole.wind, lift_smul, dotProduct_smul]
      rw [smul_comm (x 0), smul_eq_mul, ← mul_neg, tx_smul]

/-! ## Retuning -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Sweeps (k : ℕ∞ω) (F : E → Pattern) (p : E) : Prop where
  tangent : Tangent (F p)
  cd (b) (x) : rad x = 1 → ContDiffAt ℝ k (fun y => F y.1 b y.2) (p, x)

lemma Sweeps.diff {k : ℕ∞ω} {F : E → Pattern} {p} (h : Sweeps k F p)
    (hk : k ≠ 0) : Diff (F p) := fun b j =>
  (((h.cd b _ (Pole.rad_pt j)).comp _ (contDiffAt_const.prodMk contDiffAt_id)).snd).differentiableAt hk

lemma Sweeps.tally_cd {k : ℕ∞ω} {F : E → Pattern} {p} (h : Sweeps (k+1) F p) :
    ContDiffAt ℝ k (fun q => tally (F q)) p :=
  contDiffAt_pi.mpr fun b => Pole.marks_cd
    (fun j => (h.cd b _ (Pole.rad_pt j)).fst.of_le le_self_add)
    (fun j => (h.cd b _ (Pole.rad_pt j)).snd)

/-- Strictness at nearby goal marks follows from Lyapunov persistence. -/
lemma near_hits {k : ℕ∞ω} {F : E → Pattern} {p}
    (h : ∀ᶠ q in 𝓝 p, Sweeps (k+1) F q)
    (hm : m ∈ goals) (h0 : Hits m (F p)) :
    ∀ᶠ q in 𝓝 p, Hits (tally (F q)) (F q) := by
  obtain ⟨d, hd, rfl⟩ := hm
  have ht (b) (x) (hx : rad x = 1) :
      TendsCAt 1 (𝓝 p) (fun q => wind (F q) b) (wind (F p) b) x :=
    ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post
      ((h.self_of_nhds.cd b x hx).snd.of_le le_add_self)
  have lv := eventually_all.mpr fun b =>
    Pole.lyap_marks (ht b) (stops_d hd) (congrFun h0.exact b) (h0.strict (stops_d hd) rfl b)
  filter_upwards [lv, h] with q l hq
  have hz := hq.diff (by simp)
  refine ⟨hz, hq.tangent, rfl, fun _ he b => ?_⟩
  exact (Pole.ready_of_marks (hq.tangent b) (hz b) (congrFun he b) (fun ho x hx hn =>
    l b x hx hn ho (hq.tangent b x hx))).lyap

def err (F : E × Marks → Pattern) (p : (E × Marks) × Marks) :=
  tally (F (p.1.1, p.1.2 + p.2)) - p.1.2

def retune (F : E × Marks → Pattern) (q : E × Marks) : E × Marks :=
  (q.1, q.2 + nearZero (err F) q)

lemma retuned [CompleteSpace E] {k : ℕ∞ω} (hk : 1 ≤ k) {F : E × Marks → Pattern} {p}
    (h : ∀ᶠ q in 𝓝 (p, m), Sweeps (k+1) F q)
    (hm : m ∈ goals) (hu : ∀ᶠ n in 𝓝 m, Hits n (F (p, n))) :
    retune F (p, m) = (p, m) ∧ ContDiffAt ℝ k (retune F) (p, m) ∧
      ∀ᶠ q in 𝓝 (p, m), Hits q.2 (F (retune F q)) := by
  have e : (fun v => err F ((p, m), v)) =ᶠ[𝓝 0] id := by
    have ht : Tendsto (m + ·) (𝓝 0) (𝓝 m) := by
      have h : Continuous (m + ·) := continuous_const.add continuous_id'
      simpa only [add_zero] using h.tendsto 0
    filter_upwards [ht.eventually hu] with v hv
    exact sub_eq_iff_eq_add'.mpr hv.exact
  have hc : ContDiffAt ℝ k (err F) ((p, m), 0) :=
    (ContDiffAt.comp (f := fun x => (x.1.1, x.1.2 + x.2))
      (g := fun q => tally (F q)) ((p, m), 0)
      (by simpa only [add_zero] using h.self_of_nhds.tally_cd)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add contDiffAt_snd))).sub contDiffAt_fst.snd
  obtain ⟨cd, he, _⟩ := nearZero_contDiff hc hk e.self_of_nhds (by
    rw [e.fderiv_eq, fderiv_id]; exact ⟨ContinuousLinearEquiv.refl .., rfl⟩)
  have r : retune F (p, m) = (p, m) := by rw [retune, nearZero_zero e.self_of_nhds, add_zero]
  have c : ContDiffAt ℝ k (retune F) (p, m) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add cd)
  have t := c.continuousAt.tendsto
  rw [r] at t
  refine ⟨r, c, ?_⟩
  filter_upwards [he, t.eventually (near_hits h hm hu.self_of_nhds)] with q hq h
  have hz : tally (F (retune F q)) = q.2 := sub_eq_zero.mp hq
  rwa [← hz]

end Readings

end

/-!
# Pulse, possibly with unfixed brightness tangent

A variant of `Sphere.Steer.System.Step.correct_first` at lower
order. We only steer once (no fourth-order insertion), allow
a cubic cross term, and need not start with a valid tangent. After
correction the seed is a solution, and the new second-order term
always gives a valid tangent to the equation in brightness variables.
At any single parameter where the old one already gave a valid
tangent, it is preserved: just freeze that parameter when checking
the order of the error. All correction is regular with finite losses.

Thus we have not only the nonlinear move, but also smooth
continuation of *tangents* along the reference family.
-/

section

open Render Sphere Sphere.Steer _root_.System Sphere.Steer.System

namespace Pulse

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

section
variable (s : System) (a : P × ℝ → ℝ) (x : P × ℝ → Seed)
  (f : P × ℝ → Launch) (y : P × ℝ → Seed)

/-- Seed family x, probe f, second-order term y. Variable after P is amplitude. -/
def output (z : P × ℝ) := pulse (x z) (y z) (f z) z.2

def coeff (z : P × ℝ) := bend (x z) (y z) ((f z + z.2 • (y z).2)^2)

structure Trial (k : ℕ) (p : P) : Prop where
  cd : ContDiffAt ℝ k a (p, 0)
  seed : SeedAt 1 k x (p, 0)
  probe : PhaseAt 1 k f (p, 0)
  second : SeedAt 1 k y (p, 0)
  base : x (p, 0) = s.base (a (p, 0))
  solves : ∀ᶠ z in 𝓝 (p, 0), s.Solves (x z)
  avoids : ∀ᶠ z in 𝓝 (p, 0), (x z).2 * f z = 0

def Valid (p : P) : Prop := s.Admits (x (p, 0)) (y (p, 0)) (f (p, 0)^2)

structure Fixed (k : ℕ) (p : P) : Prop extends Trial s a x f y k p where
  exact : ∀ᶠ z in 𝓝 (p, 0), s.Solves (output x f y z)

end

variable {s : System} {a : P × ℝ → ℝ} {x : P × ℝ → Seed}
  {f : P × ℝ → Launch} {y : P × ℝ → Seed} {p : P} {i k l : ℕ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma valid_iff : Valid s x f y p ↔ s.Tangent (lit (x (p, 0))) (coeff x f y (p, 0)) := by
  simp only [coeff, zero_smul, add_zero]; rfl

lemma Trial.of_le (h : Trial s a x f y k p) (le : l ≤ k) : Trial s a x f y l p :=
  { h with
    cd := h.cd.of_le (by exact_mod_cast le)
    seed := h.seed.of_le le, probe := h.probe.of_le le, second := h.second.of_le le }

def freeze (p : P) (z : P × ℝ) := (p, z.2)

lemma Trial.slice (h : Trial s a x f y k p) :
    Trial s (a ∘ freeze p) (x ∘ freeze p) (f ∘ freeze p) (y ∘ freeze p) k p := by
  have c : ContDiffAt ℝ k (freeze p) (p, 0) := contDiffAt_const.prodMk contDiffAt_snd
  exact ⟨h.cd.comp (f := freeze p) (p, 0) c, h.seed.comp (m := freeze p) (q := (p, 0)) c,
    h.probe.comp (m := freeze p) (q := (p, 0)) c,
    h.second.comp (m := freeze p) (q := (p, 0)) c, h.base,
    c.continuousAt.eventually h.solves, c.continuousAt.eventually h.avoids⟩

lemma Trial.reg (h : Trial s a x f y k p) : SeedAt 1 k (output x f y) (p, 0) :=
  pulse_reg h.seed h.second h.probe

lemma Trial.origin (h : Trial s a x f y k p) :
    output x f y (p, 0) = s.base (a (p, 0)) := by
  simpa [output, pulse] using h.base

lemma Trial.coeff_reg (h : Trial s a x f y k p) : SeedAt 2 k (coeff x f y) (p, 0) :=
  h.seed.bend h.second (h.probe.add (h.second.snd.smul contDiffAt_snd)).sq

private lemma lit_exact (x y : Seed) (f : Launch) (t : ℝ) (he : x.2 * f = 0) :
    lit (pulse x y f t) = lit x + t^2 • bend x y ((f + t • y.2)^2) := by
  apply Prod.ext
  · simp [lit, pulse, bend]
  · funext u v
    have h : x.2 u v * f u v = 0 := congrFun (congrFun he u) v
    simp only [lit, pulse, bend, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    linear_combination (2*t)*h

lemma Trial.formula (h : Trial s a x f y k p) :
    lit ∘ output x f y =ᶠ[𝓝 (p, 0)] fun z => lit (x z) + z.2^2 • coeff x f y z :=
  h.avoids.mono fun _ he => lit_exact _ _ _ _ he

lemma higher {d : P × ℝ → Seed} (h : Divides k 3 (d ∘ freeze p) p) :
    ampQuot 2 d (p, 0) = 0 := by
  obtain ⟨q, hq, e⟩ := h
  have h := hq.smul contDiffAt_snd
  have ae : ampQuot 2 (d ∘ freeze p) (p, 0) = (0 : ℝ) • q (p, 0) :=
    ampQuot_eq (e.mono fun z ez => by rw [ez, show z.2^3 = z.2^2*z.2 from pow_succ _ _, mul_smul])
      h.continuousAt
  rw [zero_smul] at ae
  exact ae

variable [FiniteDimensional ℝ P]

lemma Trial.defect (h : Trial s a x f y k p) (hs : s.Smooth i k) :
    s.Defect i 2 (lit ∘ output x f y) p :=
  (hs.perturb (defect_of_solves h.solves) (by decide) h.seed.lit h.coeff_reg
    (congrArg lit h.base)).congr h.formula

lemma Trial.extra (h : Trial s a x f y k p) (hs : s.Smooth i k)
    (hv : ∀ᶠ q in 𝓝 p, Valid s x f y q) : s.Defect i 3 (lit ∘ output x f y) p :=
  (hs.extra (m := 2) (defect_of_solves h.solves) (by decide) h.seed.lit h.coeff_reg
    (congrArg lit h.base) (hv.mono fun _ => valid_iff.mp)).congr h.formula

lemma Fixed.valid (h : Fixed s a x f y k p) (hs : s.Smooth i l) (hl : l ≤ k) :
    Valid s x f y p := by
  have hb := h.of_le hl
  apply valid_iff.mpr
  refine hs.tangent (m := 2) (by decide) hb.seed.lit hb.coeff_reg (congrArg lit hb.base) ?_
  filter_upwards [h.solves, h.exact, h.formula] with z hx he hr
  exact ⟨hx, hr ▸ he⟩

theorem correct (hs : s.Step k l) (a : P × ℝ → ℝ)
    (x : P × ℝ → Seed) (f : P × ℝ → Launch) (y : P × ℝ → Seed) :
    ∃ y', ∀ p, Trial s a x f y l p →
      Fixed s a x f y' k p ∧ (Valid s x f y p → y' (p, 0) = y (p, 0)) := by
  have hk := hs.le
  obtain ⟨j, hr, hu⟩ := hs
  obtain ⟨v, hv⟩ := hr.exists_corrector
  let d z := v (a z) (output x f y z)
  refine ⟨fun z => y z + ampQuot 2 d z, fun p h => ⟨?_, fun ht => ?_⟩⟩
  · have hj := h.of_le hu.le
    have accept : s.Accepts k 2 (output x f y) d p :=
      hv hj.cd (by decide) hj.reg hj.origin (h.defect hu)
    obtain ⟨reg, e⟩ := accept.divides.canonical
    have hb := h.of_le hk
    refine ⟨{ hb with second := hb.second.add reg }, ?_⟩
    filter_upwards [e, accept.exact_near] with z eq h
    rw [output, pulse, smul_add, ← eq, ← add_assoc]
    exact h.1
  · have hc := h.slice
    have hj := hc.of_le hu.le
    have hd : Divides k 3 (d ∘ freeze p) p :=
      (hv hj.cd (by decide) hj.reg hj.origin (hc.extra hu (.of_forall fun _ => ht))).divides
    simp only [higher hd, add_zero]

end Pulse

end

/-!
# The reference line and tangent steering problem

We need mark-hitting tangents of the effective equation at spherical
stages, smoothly with respect to the stage and a mark knob (near goals).
They must also meet the strict angular Lyapunov constraint at goal
marks.

Here is the setup and interface. The effective equation on both
chambers is implemented by the gas system on domain with cut 2
(the whole cylinder). The input, besides regularity of the stages,
is *pointwise* (not family) existence of signed tangent responses
with prescribed angular patterns; see Rich. The output includes
positive stencil and a cost in gravity constant per stage; see Voice.

All regularity costs are uniform (losses in derivatives, not budgeted
by the downstream tempo choices).
-/

section

open Render Sphere Sphere.Steer
open PRS.Steer.Tune
open PRS.Steer (Stencil pedestal)
open Readings

/-- A line of reference seeds, with base gravities. -/
structure Bed where
  y : ℝ → Seed
  β : Octave

namespace Bed

variable (L : Bed)

def motor := Motor.motor 2 L.y

structure Sound (n : ℕ) : Prop extends Motor.Reference n 2 L.y where
  crown (p b x) : rad x = 1 → PRS.Eye.Crown (L.y p).1 b x
  tangent (p g) : Tangent (answer (L.y p).1 g)
  dark (p) : (L.y p).2 * pedestal = 0

/-- Seed response and stencil. -/
abbrev Signal := Seed × Launch

def extra (s : Signal) := pedestal ^ 2 * s.2

def Allowed (p) (s : Signal) :=
  L.motor.Admits (L.y p) s.1 (extra s)

def read (p : ℝ) (s : Signal) : Pattern :=
  answer (L.y p).1 s.1.1

def Positive (s : Signal) := ∀ x v, 0 < s.2 x v

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Clean (k : ℕ) (f : P → Signal) (q : P) : Prop where
  seed : SeedAt 1 k (fun r => (f r).1) q
  stencil : Stencil (f q).2
  cd (x v) : x ≠ 0 → ContDiffAt ℝ k (fun z => (f z.1).2 z.2.1 z.2.2) (q, x, v)

/-- Tangent at stage p, with smoothness at q. -/
structure Sends (k : ℕ) (p : ℝ) (f : P → Signal) (q : P) : Prop extends Clean k f q where
  allows : L.Allowed p (f q)

structure Emits (k : ℕ) (p : ℝ) (f : P → Signal) (q : P) (A : Pattern) : Prop
    extends L.Sends k p f q where
  reading (b x) : rad x = 1 → L.read p (f q) b x = A b x

end

structure Rich (n : ℕ) : Prop extends L.Sound n where
  designable (p m) : ∃ s, L.Emits n p (fun _ : ℝ => s) 0 (design m)
  flat (p) : ∃ c s, L.Emits n p (fun _ : ℝ => s) 0 (iso c) ∧ s.2 = 1

abbrev Knobs := ℝ × Marks
abbrev Color := Bool → ℝ

/-- Family indexed by stage. The first entry (cost) does not use the knob. -/
abbrev Chord := ℝ → Color × (Marks → Signal)

def cost (c : Chord) (p) := (c p).1
def signal (c : Chord) (q : Knobs) := (c q.1).2 q.2

def stroke (c : Chord) (q : Knobs) : Pattern :=
  L.read q.1 (signal c q) - iso (cost c q.1)

/-- Smoothness and positivity. -/
structure Tone (k : ℕ) (c : Chord) (q : Knobs) : Prop extends Clean k (signal c) q where
  cost_cd : ContDiffAt ℝ k (cost c) q.1
  positive : Positive (signal c q)

structure Rings (k : ℕ) (c : Chord) (q : Knobs) : Prop extends Tone k c q where
  allows : L.Allowed q.1 (signal c q)
  hits : Hits q.2 (L.stroke c q)

/-- A global family of successful tangents. -/
def Voice (k : ℕ) (c : Chord) : Prop :=
  ∀ p, ∀ m ∈ goals, ∀ᶠ q in 𝓝 (p, m), L.Rings k c q

class VoiceAPI : Prop where
  make (k : ℕ) : ∀ᶠ n in atTop, ∀ L : Bed, L.Rich n → ∃ c, L.Voice k c

/-! ## Launch the pulse -/

abbrev Raw := Knobs × ℝ

def ad (z : Raw) := z.1.1
def start (z : Raw) := L.y (ad z)
def flash (c : Chord) (z : Raw) := PRS.Wrap.flash (signal c z.1).2

/-- The pulse with a new second-order term, preserving the old one
on settings where the equation tangent was already valid. -/
structure Fixed (k : ℕ) (c : Chord) (t : Raw → Seed) (q : Knobs) : Prop
    extends Pulse.Fixed L.motor ad L.start (flash c) t k q where
  agrees : L.Allowed q.1 (signal c q) → t (q, 0) = (signal c q).1

variable {L} {n k l : ℕ} {c : Chord} {q : Knobs}

lemma Tone.sq (h : Tone k c q) : flash c (q, 0) ^ 2 = extra (signal c q) :=
  PRS.Wrap.flash_sq ⟨h.stencil, h.positive⟩

lemma Sound.solves (h : L.Sound n) (p) : L.motor.Solves (L.y p) :=
  (Motor.solves ..).mpr (h.reg p).exactSeed

lemma Sound.play (h : L.Sound n) (hs : L.motor.Step k l) (hl : l ≤ n) (c : Chord) :
    ∃ t, ∀ q, (∀ᶠ r in 𝓝 q, Tone l c r) → L.Fixed k c t q := by
  let y (z : Raw) := (signal c z.1).1
  obtain ⟨t, ht⟩ := Pulse.correct hs ad L.start (flash c) y
  refine ⟨t, fun q he => ?_⟩
  have hb := he.self_of_nhds
  have hd : ContDiffAt ℝ l ad (q, 0) := contDiffAt_fst.fst
  have hf := PRS.Wrap.phase_flash (he.mono fun _ u => u.stencil) hb.cd hb.positive
  have u : Pulse.Trial L.motor ad L.start (flash c) y l q :=
    ⟨hd, ((h.baseAt _).of_le hl).comp hd,
      hf.comp (m := Prod.fst) (q := (q, 0)) contDiffAt_fst,
      hb.seed.comp (m := Prod.fst) (q := (q, 0)) contDiffAt_fst,
      rfl, .of_forall fun _ => h.solves _,
      .of_forall fun z => by rw [start, flash, PRS.Wrap.flash, ← mul_assoc, h.dark, zero_mul]⟩
  obtain ⟨hv, eq⟩ := ht q u
  refine ⟨hv, fun ha => eq ?_⟩
  rw [Pulse.Valid, hb.sq]
  exact ha

end Bed

end

/-! Chamber change for jointly smooth CSS families. -/

section
open SmoothBranching.Extensions

open Cyl hiding face
open PRS Sphere Sphere.Steer

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → Fabric} {p : P} {n : ℕ}

lemma G_add (g h : Fabric) (b) : Eye.G (g + h) b = Eye.G g b + Eye.G h b := by
  rw [Eye.G, face_add, gi, back_add]
  rfl

lemma G_smul (g : Fabric) (r : ℝ) (b) : Eye.G (r • g) b = r • Eye.G g b := by
  rw [Eye.G, face_smul, gi, back_smul]
  rfl

lemma reg_face (h : RegAt n g p) (b) : RegAt n (fun z => face b (g z)) p where
  smooth {x} hx := by
    have t := contDiffAt_turn b hx
    have j := ((t.jacmat (show ∞ + 1 ≤ ∞ by simp)).of_le (Stage.nat_le_top n)).comp
      (p, x) contDiffAt_snd
    have v := (h.smooth ((turn_mem (b := b)).mpr hx)).comp
      (f := fun z => (z.1, turn b z.2)) (p, x)
      (contDiffAt_fst.prodMk ((t.of_le (Stage.nat_le_top n)).comp _ contDiffAt_snd))
    have a := EAlg.mat.contDiff.comp_contDiffAt _ v
    apply (EAlg.ten.contDiff.comp_contDiffAt _
      ((j.matrix_transpose.matrix_mul a).matrix_mul j)).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto (p, x)).eventually (eventually_ne_nhds hx)] with z hz
    exact face_apply _ _ hz
  prop := h.prop.mono fun z hz => by
    refine ⟨(face_at_zero ..).trans hz.1, fun r hr => funext fun x =>
      (face_smul_coord _ _ hr x).trans (congrArg (fun f => face b f x) (hz.2 r hr))⟩

lemma reg_chamber (h : RegAt n g p) (b) : ChamberAt n (fun z => Eye.G (g z) b) p :=
  chamberAt_back (f := fun z => face b (g z)) (fun _ => (reg_face h b).smooth) .i

lemma reg_center (h : RegAt n g p) (b) : ContDiff ℝ n (Eye.G (g p) b) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (reg_chamber h b x).comp _ (contDiffAt_const.prodMk contDiffAt_id)

end

/-!
# Shaping a cabinet

Interface for the nonlinear tuning step. Besides richness (for tangent
control) we ask for the reference pitch and horizon data (Opening).
We should get a calibrated cabinet: regular effective solutions,
extending the reference, with star property on the canonical horizons
for small positive amplitude. At this level the horizons are defined
by persistence as in SB.

We will later recover the other properties of the cabinet from further
hypotheses on the reference and this result.
-/

section

namespace Bed

open Render Sphere Sphere.Steer
open PRS.Steer.Tune
open PRS.Steer (Stencil pedestal)
open Readings

open Geometry Geometry.Sheet Cyl Bichar PRS

def center (L : Bed) (p) (b) := Eye.G (L.y p).1 b

structure Opening (L : Bed) : Prop where
  pitch : Pitch L.β
  css (p b) : roundI.CSS (L.center p b)
  still (p b) : roundI.wind (L.center p b) = 0
  grav (p b x) : rad x = 1 → roundI.grav (L.center p b) x = L.β b p

open Cabinet

def Starred (c : Cabinet) (u : Console) :=
  ∀ b, (Sky.sky (Eye.G (c.g u) b)).Star (Eye.G (c.g u) b) (c.κ b u)
    (Tempo.rates u.2.1 (μ u)) (c.κ b u + μ u * u.2.2) (μ u)

def Shaped (L : Bed) (k : ℕ) (c : Cabinet) : Prop :=
  c.β = L.β ∧ (∀ b, Continuous (c.cost b)) ∧ ∀ p, ∀ d ∈ stops,
    let v : Console := ((p, 0), d)
    c.seed v = L.y p ∧ SeedAt 1 k c.seed v ∧
    ∀ᶠ u in 𝓝 v, ExactSeed 2 (c.seed u) ∧ (0 < u.1.2 → Starred c u)

class ShapeAPI : Prop where
  make (k : ℕ) (hk : 1 ≤ k) : ∀ᶠ n in atTop, ∀ L : Bed, L.Rich n → L.Opening →
    ∃ c, L.Shaped k c

variable {L : Bed}

lemma Opening.sky (h : L.Opening) (p b) :
    Sky.sky (L.center p b) = roundI :=
  Sky.sky_round (h.css p b)

lemma Opening.strict [CSSAPI] (h : L.Opening) (p b j) :
    roundI.Strict (L.center p b) (-1) j :=
  ((h.css p b).laws.round (d := -1)
    (fun x _ => congrFun (h.still p b) x) (h.grav p b) (by norm_num)
    (by simpa using h.pitch.pos b p)).2 j

lemma Opening.den (h : L.Opening) (p b x) (hx : rad x = 1) :
    2 * bil (L.center p b (roundI.pt 0 x)) (tx 1 0) (tx 0 (angle x)) ≠ 0 := by
  have e := h.grav p b x hx
  intro hz
  rw [Sheet.grav, hz, div_zero] at e
  exact (h.pitch.pos b p).ne e

lemma Opening.smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [ParameterAPI] [RayAPI] [CSSAPI] (h : L.Opening) {k : ℕ} (hk : 2 ≤ k)
    {g : P → Fabric} {q p} (hg : RegAt (k+3) g q) (he : g q = (L.y p).1) (b) :
    Sky.Smooth k (fun z => Eye.G (g z) b) q := by
  refine Sky.smooth_round (f := fun z => PRS.face b (g z)) hk
    (by rw [he]; exact h.css p b)
    (by rw [he]; exact h.strict p b _)
    (by rw [he]; exact h.den p b)
    (reg_chamber hg b) ?_
  exact (reg_face hg b).prop.mono fun _ hz _ ha x => congrFun (hz.2 _ ha) x

end Bed

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone
