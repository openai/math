module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-! ## Lift to Einstein charts

In launch coordinates we see the physical metric obtained by decoding
and applying the scale factor provided by the cumulative drift and the
background contraction. The phase-local solution uses exactly its
physical parameters, except for stress. A delayed condition suffices
to kill the latter; importantly, during transmission **all** the
sensing for that cell was in the same chart of the trajectory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter PDE EAlg EAlg.Reduced WJ
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z
local notation "Settings" => X → Ein.Settings

def sunset (c : ℝ → ℝ) (x : X) : ℝ := 2 * (- x 0 + c (x 0))

def dusk (_ : X) : X := (-2 : ℝ) • Pi.single 0 1

lemma sunset_grad {c} (hc : Differentiable ℝ c) (x) :
    grad (sunset c) x = dusk x + deriv c (x 0) • (2 : ℝ) • Pi.single 0 1 := by
  have h := ((hasDerivAt_id' (x 0)).neg.add (hc _).hasDerivAt).const_mul 2
  refine (Ha.Roll.grad_time h.differentiableAt).trans ?_
  rw [h.deriv, dusk, smul_smul, ← add_smul]
  congr 1
  ring

lemma grad_zero_drift : grad (sunset 0) = dusk := by
  funext x
  rw [sunset_grad (c := 0) (differentiable_const _), deriv_zero, Pi.zero_apply, zero_smul, add_zero]

lemma sunset_cd {c} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (sunset c) :=
  have h := contDiff_apply ℝ ℝ (0 : Fin 4) (n := ∞)
  contDiff_const.mul (h.neg.add (hc.comp h))

def negative (u r : Z) : Mat 4 4 :=
  mat ((-den u) • (lift u).mulVec r)

lemma negative_zero (u) : negative u 0 = 0 := by simp [negative]

/-- The portion of a physical parameter required to compute gauge. -/
structure Angle (p : Param) (S : Settings) (d : ℝ → ℝ) (x : X) : Prop where
  setting : p.1 = j1 S x
  scale : p.2.1 = j1 (grad (sunset d)) x
  lam : p.2.2.2 = 0

namespace Angle

variable [ReducedAPI] {p : Param} {u : Field} {x : X} {S : X → Ein.Settings} {d : ℝ → ℝ}

omit [ReducedAPI] in
lemma physical (d : ℝ → ℝ) (u : Field) :
    contracting d (decode ∘ u) = (fun y => mat (phys (sunset d y) (u y))) :=
  funext fun _ => (mat_phys ..).symm

lemma gauge (h : Angle p S d x) (hd : ContDiff ℝ ∞ d) (hu : ContDiffAt ℝ 2 u x)
    (hg : Good (u x)) : Ein.C S (contracting d (decode ∘ u)) x = C (p, j1 u x) := by
  rw [physical]
  exact (C_phys (congrArg Prod.fst h.setting) (congrArg Prod.fst h.scale)
    ((sunset_cd hd).differentiable (by decide) _) (hu.differentiableAt (by decide)) hg).symm

lemma wave (h : Angle p S d x) (hd : ContDiff ℝ ∞ d) (hu : ContDiffAt ℝ 2 u x)
    (hg : Good (u x)) (ht : p.2.2.1 = 0) (Λ : ℝ) :
    let g := contracting d (decode ∘ u)
    Ein.F S g x + (2 * Λ) • g x = negative (u x)
      (form.resid (p + marker (Λ * Real.exp (sunset d x)), j2 u x)) := by
  rw [physical]
  intro g
  have hp : p + marker (Λ * Real.exp (sunset d x)) = params S (sunset d) 0 Λ x :=
    Prod.ext ((add_zero _).trans h.setting) <| Prod.ext ((add_zero _).trans h.scale)
      (Prod.ext ((add_zero _).trans ht) (by change p.2.2.2 + _ = _; rw [h.lam, zero_add]; rfl))
  have symm (x) : (g x).IsSymm := isSymm_mat _
  have eq : Ein.F S g x + (2 * Λ) • g x = Ein.FΛ Λ S g x := by
    rw [Ein.FΛ, symmMat_of_isSymm (symm x)]
  rw [eq, negative, ← ten_FΛ hp
    ((sunset_cd hd).contDiffAt.of_le (by decide)) hu hg, mat_ten,
    symmMat_of_isSymm (Ein.FΛ_symm Λ S (.of_forall symm))]

end Angle
namespace Console

def static (d : Console) : Settings := d.setup.localS.uncurry

lemma alarm_eq (d : Console) (δ u x) : d.alarm δ u x = C (d.env δ u x, j1 u x) := by
  change C (_, (Ground.curry u).j1.uncurry x) = _
  rw [Ground.uncurry_j1, Ground.uncurry_curry]
  rfl

lemma local_slots (d : Console) (x) :
    d.localEnv x = (j1 d.static x, j1 dusk x, 0, 0) := by
  refine Prod.ext (congrFun (Ground.uncurry_j1 d.setup.localS) _) (Prod.ext ?_ rfl)
  let ell := d.setup.shrink.paint.dell
  have eq : ell.uncurry = dusk := by
    funext x
    change (Pi.single 0 (2 * (-1 : ℝ)) : X) = _
    funext i
    simp [dusk, Pi.single_apply]
  rw [← eq]
  exact congrFun (Ground.uncurry_j1 ell) _

lemma Timing.static {d : Console} (h : d.Timing) (x n) :
    d.static (x + d.zv n) = d.static x := by
  simp only [Console.static, Ground.uncurry, sp_add, sp_zv, add_zero,
    Pi.add_apply, zv_time, h.per.localS.nat_mul n (x 0)]

namespace Cabinet

variable {d : Console} (h : d.Cabinet)
include h

lemma smooth_setting (δ u) : ContDiff ℝ ∞ (d.setting δ u) :=
  (h.smooth ..).fst.fst

lemma static_slots (δ u) (n : ℕ) {x : X} (hx : |x 0| ≤ d.o) :
    d.env δ u (x + d.zv n) = (j1 d.static x, j1 dusk x, 0, 0) := by
  rw [((h.ports ..).idle (h.idle n hx)).1, local_slots, ← j1_translate, ← j1_translate]
  simp only [h.static]
  rfl

lemma static_angle (δ u) (n : ℕ) {x : X} (hx : |x 0| ≤ d.o) :
    Angle (d.env δ u (x + d.zv n)) d.static 0 x := by
  rw [h.static_slots δ u n hx]
  exact ⟨rfl, by rw [grad_zero_drift], rfl⟩

end Cabinet

namespace Timing

variable {d : Console} (h : d.Timing)
include h

lemma timed (δ) : (d.deck δ).Timed (4 * d.o) :=
  h.valid.timed h.span.symm h.setup (by rarith [h.size']) _

lemma off {x : X} (hx : ¬ d.active (x 0)) {E : Type} [Zero E]
    {v : Ground E} (hv : Ha.Late d.setup.span (4 * d.o) v) :
    v.uncurry =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_apply 0).continuousAt (Metric.closedBall_mem_nhds _ h.pos)]
    with y hy
  exact not_not.mp fun he => hx (h.sender hv he (Real.dist_eq _ _ ▸ Metric.mem_closedBall.mp hy))

lemma off_jet {x : X} (hx : ¬ d.active (x 0)) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ground E} (hv : Ha.Late d.setup.span (4 * d.o) v) :
    j1 v.uncurry x = 0 := by
  rw [j1_congr (h.off hx hv)]
  exact Prod.ext rfl (funext fun i => by simp [j1, grad, pd])

end Timing

lemma Cabinet.dell {d : Console} (h : d.Cabinet) (δ u) (i : ℤ) (x z : X)
    {c} (hc : ContDiff ℝ ∞ c)
    (hi : d.active ((x + z) 0) → SmoothBranching.cycle d.T ((x + z) 0) = i)
    (he : ∀ᶠ y in 𝓝 x, deriv c (y 0) = d.roll.rate ((y + z) 0) * d.reading δ u i) :
    (d.env δ u (x + z)).2.1 = j1 (grad (sunset c)) x := by
  have e : grad (sunset c) =ᶠ[𝓝 x]
      fun y => (dusk + d.reading δ u i • d.roll.send.uncurry) (y + z) := by
    filter_upwards [he] with y hy
    rw [sunset_grad (hc.differentiable (by decide)), Pi.add_apply, hy, Pi.smul_apply,
      Ground.uncurry, Ha.Roll.send, smul_smul, smul_smul, mul_comm 2,
      ← mul_assoc, mul_comm (d.reading ..)]
    rfl
  rw [j1_congr e, j1_translate]
  rw [j1_add (f := dusk) (g := _ • d.roll.send.uncurry)
      contDiffAt_const ((h.valid.smooth_send.of_le
      (show 1 ≤ ∞ by decide)).contDiffAt.const_smul (d.reading δ u i)),
    Ha.Roll.j1_smul, (h.ports ..).scale, local_slots]
  by_cases ha : d.active ((x + z) 0)
  · rw [hi ha]
  · rw [h.off_jet ha (show Ha.Late _ _ d.roll.send from (h.timed δ).send),
      smul_zero, smul_zero]

end Console

namespace Camera

open Plant (Path)

lemma still_jet (c : Camera) (i w x) :
    j2 (c.still i w) x = j2 (c.Vabs i w) (x + c.zv i) := by
  rw [← j2_translate, funext (c.vabs_still i w)]

/-- Local equation, including the collars on both sides of the seam. -/
lemma still_solution {c : Camera} {q : Keys} {i l w} (hu : c.Warm i)
    (solved : (c.rig q).Solves i l w) {x : X} (hx : x 0 ∈ c.I) (hy : sp x ∈ disk) :
    Good (c.still i w x) ∧
    form.resid (c.env c.δ (c.Vabs i w) (x + c.zv i) + marker (c.pot i l w (x 0)),
      j2 (c.still i w) x) = 0 := by
  have rad := (show rad (sp x) < _ from hy).le.trans (by norm_num : (0.1304 : ℝ) ≤ 0.1315)
  constructor
  · have dom := solved.dom x hx
    change Good (c.U (shutter x + c.zv i) + _) at dom
    rw [shutter_eq rad] at dom
    exact dom
  · have sol := solved.equation x hx
    rw [resid_local q rad _ ((hu _ ⟨hx, radius (disk_sub hy)⟩).of_le (by decide))
        ((solved.regular.smooth.contDiffAt ((isOpen_Ioo.preimage
          (continuous_apply _)).mem_nhds hx)).of_le (by decide)),
        neg_eq_zero, ← still_jet] at sol
    exact sol

variable (c : Camera)

/-- From launch coordinates to absolute coordinates in shot k. -/
def offset (n : ℕ → ℕ) (k : ℕ) : X := c.zv (n k) - c.zv k

lemma offset_add (x : X) (n k) : x - c.zv k + c.zv (n k) = x + c.offset n k := by
  rw [offset]
  abel

lemma sp_offset (n k) : sp (c.offset n k) = 0 := by
  rw [offset, sp_sub, c.sp_zv, c.sp_zv, sub_self]

def shot (n : ℕ → ℕ) (p : Path) (k : ℕ) : Field :=
  c.Vabs (n k) (p.w k)

def stage (n : ℕ → ℕ) (p : Path) (k : ℕ) : Settings :=
  fun x => c.setting c.δ (c.shot n p k) (x + c.offset n k)

def backdrop (n : ℕ → ℕ) (p : Path) : Settings :=
  c.glue (c.stage n p)

def prop (n : ℕ → ℕ) (p : Path) (k : ℕ) (x : X) : Param :=
  c.env c.δ (c.shot n p k) (x + c.offset n k)

variable {c : Camera} {k : ℕ} {x : V 4} (h : c.Cabinet) (n : ℕ → ℕ) (p : Path)
include h

lemma stage_seam : c.Seam univ (c.stage n p) := by
  intro k x _ hx
  have ct : Continuous (fun y : X => y 0) := continuous_apply 0
  filter_upwards [ct.continuousAt (Metric.closedBall_mem_nhds _ h.pos)] with y hy
  have hb : |(y - c.zv (k+1)) 0| ≤ c.o := by
    rw [Pi.sub_apply, c.zv_time, Nat.cast_add, Nat.cast_one, ← hx]
    exact Real.dist_eq _ _ ▸ Metric.mem_closedBall.mp hy
  have eq : y + c.offset n k = y - c.zv (k+1) + c.zv (n k + 1) := by
    rw [offset, c.zv_add, c.zv_add]; abel
  rw [stage, stage, Console.setting, Console.setting,
    eq, ← c.offset_add y n (k+1), h.static_slots _ _ _ hb, h.static_slots _ _ _ hb]

lemma backdrop_germ (a : c.Here k (x 0)) :
    c.backdrop n p =ᶠ[𝓝 x] c.stage n p k :=
  h.germ (stage_seam h n p) (mem_univ _) a.covers

lemma backdrop_cd : ContDiffOn ℝ ∞ (c.backdrop n p) c.tube := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  refine ContDiffAt.congr_of_eventuallyEq ?_ (backdrop_germ h n p (h.here hx.1))
  exact (h.smooth_setting ..).contDiffAt.fun_comp _ (contDiffAt_id.add contDiffAt_const)

omit h in
lemma abs_radius (hx : sp x ∈ disk) :
    rad (sp (x + c.offset n k)) ≤ 0.133 := by
  rw [sp_add, c.sp_offset, add_zero]
  exact (radius (disk_sub hx)).trans (by norm_num)

lemma backdrop_eq (hx : x ∈ c.tube) (hr : x 0 < c.o ∨ 0.124 ≤ rad (sp x)) :
    c.backdrop n p x = c.static x := by
  rcases hr with hr | hr
  · have a : c.Here 0 (x 0) :=
      ⟨⟨.inl rfl, by norm_num; rarith [hr, h.period, h.pos]⟩, hx.1⟩
    have z : c.offset n 0 = c.zv (n 0) := by simp [offset, Console.zv]
    rw [(backdrop_germ h n p a).self_of_nhds, stage, Console.setting, z,
      h.static_slots _ _ _ (abs_le.mpr ⟨hx.1.le, hr.le⟩)]
    rfl
  · change c.setting _ _ (x + c.offset n (c.index x)) = _
    rw [((h.ports ..).outer ⟨by rwa [sp_add, c.sp_offset, add_zero], abs_radius n hx.2⟩).1]
    change c.static (x + _) = _
    rw [← c.offset_add, h.static]
    simpa using (h.static (x - c.zv (c.index x)) (c.index x)).symm

lemma angle (a : c.Here k (x 0)) :
    Angle (c.prop n p k x) (c.backdrop n p) (c.drift n p) x := by
  unfold prop
  refine ⟨?_, ?_, (h.ports ..).lam⟩
  · rw [j1_congr (backdrop_germ h n p a)]
    unfold stage
    rw [j1_translate, (h.ports ..).setting]
  have hx : (x - c.zv k) 0 ∈ c.I := h.sub (interior_subset (h.loc a))
  have he (y) : (y - c.zv k) 0 + ↑(n k) * c.T = (y + c.offset n k) 0 :=
    congrArg (fun z : X => z 0) (c.offset_add y n k)
  apply h.dell _ _ ↑(n k) _ _ (drift_cd h.toTiming ..)
  · rw [← he]; exact h.cycle_loc _ hx
  have ct : Continuous (fun y : X => (y - c.zv k) 0) :=
    (continuous_apply 0).comp (continuous_id.sub continuous_const)
  filter_upwards [ct.continuousAt (isOpen_Ioo.mem_nhds hx)] with y hy
  have der := deriv_cycle h.toTiming n p k hy
  have rate := rate_cycle h.toTiming (n k) hy
  rw [show (y - c.zv k) 0 + k * c.T = y 0 from sub_add_cancel ..] at der
  rw [der, ← rate, he]
  rfl

omit h in
lemma sensor_phase (h : c.Timing) (a : c.Here k (x 0))
    {y} (hy : y ∈ c.listens (x + c.offset n k)) :
    let z := y - c.offset n k
    c.Here k (z 0) ∧ z ∈ c.tube ∧ z 0 ∈ Ioo 0 (x 0 - c.o) ∧ rad (sp z) ≤ 0.1303 := by
  rw [← c.offset_add x n k] at hy
  let z := y - c.offset n k
  have r : rad (sp z) ≤ 0.120 := by
    rw [show sp z = sp y by simp [z, sp_sub, c.sp_offset]]
    exact hy.2.2
  have hx := h.sub (interior_subset (h.phase a))
  have loc := (h.sites_loc (n k) hx hy.1 hy.2).1
  have end_ := h.active_loc (n k) hx hy.1
  have off : y - c.zv (n k) = z - c.zv k := by unfold z offset; abel
  have eq : (y - c.zv (n k)) 0 = z 0 - k * c.T := by rw [off]; rfl
  rw [eq] at loc
  have hz : c.Here k (z 0) := by
    simpa using h.here_add k (t := z 0 - k * c.T)
      ⟨loc.1.le, by rarith [loc.2, end_.2, h.pos]⟩
  exact ⟨hz, ⟨hz.live, lt_of_le_of_lt r (by norm_num)⟩,
    ⟨by rarith [loc.1, mul_nonneg (Nat.cast_nonneg k) h.per.pos.le],
      by rarith [loc.2, h.pos]⟩,
    r.trans (by norm_num)⟩

lemma lift [ReducedAPI] [BiGauge] {q : Keys}
    (gauge : BiGauge.i = c.static)
    (l : c.Seamed n p) (hu : ∀ k, c.Warm (n k))
    (solves : ∀ k, (c.rig q).Solves (n k) (p.lam k) (p.w k))
    (upd : ∀ k, p.lam (k + 1) = p.lam k * c.gain (n k) (p.w k)) :
    c.Lift n p (p.lam 0) (c.backdrop n p) := by
  refine ⟨backdrop_cd h n p, gauge.symm ▸ fun x => backdrop_eq h n p, ?_⟩
  intro g
  have dr := drift_cd h.toTiming n p
  let metric := c.stitched n p
  have shot_ok {k x} (a : c.Here k (x 0)) (hx : sp x ∈ disk) :
      Ein.C (c.backdrop n p) g x = c.alarm c.δ (c.shot n p k) (x + c.offset n k) ∧
      ((c.prop n p k x).2.2.1 = 0 →
        Ein.F (c.backdrop n p) g x + (2 * p.lam 0) • g x = 0) := by
    have aθ := angle h n p a
    have hw := hu k
    have hm : ContDiffAt ℝ 2 metric x :=
      (l.stitched h.toTiming hw a hx).of_le (by decide)
    have hr := h.loc_region a (radius (disk_sub hx))
    obtain ⟨good', sol⟩ := still_solution hw (solves k) hr.1 (by rwa [sp_sub, c.sp_zv, sub_zero])
    have good : Good (metric x) := by
      unfold metric
      rw [(l.germ h.toTiming a hx).self_of_nhds]
      exact good'
    have hj : j2 metric x = j2 (c.still (n k) (p.w k)) (x - c.zv k) :=
      (j2_congr (l.germ h.toTiming a hx)).trans (j2_translate _ _ (-(c.zv k)))
    constructor
    · rw [still_jet, c.offset_add] at hj
      rw [shot, Console.alarm_eq, ← show j1 metric x = j1 _ _ from congrArg Prod.fst hj]
      exact aθ.gauge dr hm good
    intro ht
    refine (aθ.wave dr hm good ht _).trans ?_
    have pot := pot_lift h.toTiming n p upd k hr.1
    rw [show (x - c.zv k) 0 + k * c.T = x 0 from sub_add_cancel ..] at pot
    rw [c.offset_add, pot] at sol
    rw [hj]
    exact (congrArg _ sol).trans (negative_zero _)
  intro x hx cond
  have a := h.here hx.1
  apply (shot_ok a hx.2).2
  rcases cond with hr | prior
  · exact ((h.ports ..).outer
      ⟨by rwa [sp_add, c.sp_offset, add_zero], abs_radius n hx.2⟩).2
  refine (h.ports ..).stress fun y hy => ?_
  obtain ⟨ay, hz, zp, zr⟩ := sensor_phase n h.toTiming a hy
  simpa using (shot_ok ay hz.2).1.symm.trans (prior _ hz zp zr)

end Camera

/-! ## Master late-cycle conditions

The thresholds below concern just the prototype, through the region
disk of radius .132 (larger than actual service disk and shutter
range), and the stationary constants in the book.

Order choices: after j (above output reserve by at least 20), bound
prototype through j+2 at late cycles by an inverse d-th power of
the small parameter h; choose a ≥ (d+1) j. We use h^a as plant
parameter, and the seam launch tolerance exponent can be a(j+30).
Only now is a required prototype defect order specified.

A separate all-high-orders polynomial condition is for slow growth;
its exponents are **not** needed in setting other parameters.
-/

namespace Camera

def dial (h : ℕ → ℝ) (χ : V 3 → ℝ) (j a : ℕ) : Keys :=
  ⟨χ, j, fun i => h i ^ a⟩

@[instance_reducible]
def ticket (h : ℕ → ℝ) (j a : ℕ) : Scene :=
  ⟨h, j, a * (j + 30)⟩

variable [Target]

local notation "output" => Merger.reserve Target.r

structure Print (c : Camera) (b : Book) (h : ℕ → ℝ) (χ : V 3 → ℝ)
    (j d a : ℕ) (β : ℝ) : Prop extends book : b.Ok c.toConsole where
  cutoff : ContDiff ℝ ∞ χ ∧ IsPeriodic χ
  idle : ∀ y ∈ disk, χ y = 1
  late : Tendsto h atTop (𝓝[>] 0)
  order : output + 20 ≤ j
  power : (d + 1) * j ≤ a
  rate : β ∈ Ioc 0 1
  exposed : ∀ᶠ i in atTop, c.Exposed b.toStockroom i
  low : ∀ᶠ i in atTop, c.Window i output b.B
  reading : ∀ᶠ i in atTop, |c.b i 0| ≤ h i ^ β
  main : ∀ᶠ i in atTop, c.Window i (j + 2) (h i ^ d)⁻¹
  high : ∀ k, ∃ m : ℕ, ∀ᶠ i in atTop, c.Window i k (h i ^ m)⁻¹
  residual : ∀ᶠ i in atTop, ∀ x ∈ c.region,
    jnorm j (c.accel c.U) (x + c.zv i) ≤ h i ^ (a * 20 + 1)

namespace Print

variable {c : Camera} {b : Book} {h : ℕ → ℝ} {χ : V 3 → ℝ}
  {j d a : ℕ} {β : ℝ} (p : c.Print b h χ j d a β)

local notation "q" => dial h χ j a
local notation "s" => (c.rig q)

include p

lemma fifty : 50 ≤ j := (by unfold Merger.reserve; omega : 50 ≤ output + 20).trans p.order

lemma large : d + 1 ≤ a :=
  (Nat.le_mul_of_pos_right _ (show 0 < j by have := p.fifty; omega)).trans p.power

lemma positive : 0 < a := by have := p.large; omega

lemma tiny : ∀ᶠ i in atTop, h i ∈ Ioc (0 : ℝ) 1 :=
  p.late.eventually (Ioc_mem_nhdsGT zero_lt_one)

lemma scale : Tendsto (s).ε atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, p.tiny.mono fun _ hi => pow_pos hi.1 _⟩
  have hl := (p.late.mono_right nhdsWithin_le_nhds).pow a
  rw [zero_pow p.positive.ne'] at hl
  exact hl

lemma absorb (r : ℝ) : ∀ᶠ i in atTop, r * h i ≤ 1 := by
  have hl := (p.late.mono_right nhdsWithin_le_nhds).const_mul r
  exact hl.eventually (ge_mem_nhds (by simp))

lemma base_growth (k m : ℕ) (hm : ∀ᶠ i in atTop, c.Window i (k + 2) (h i ^ m)⁻¹) :
    ∀ᶠ i in atTop, ∀ x ∈ slab c.I,
      1 + jnorm k ((s).base i) x ≤ (h i ^ (m + 1))⁻¹ := by
  let W := max (b.wire k) 1
  filter_upwards [p.tiny, hm, p.exposed, p.absorb (1 + b.site k * W)]
    with i hi hw e ht x hx
  have one : 1 ≤ (h i ^ m)⁻¹ :=
    (one_le_inv₀ (pow_pos hi.1 _)).mpr (pow_le_one₀ hi.1.le hi.2)
  calc
    _ ≤ (h i ^ m)⁻¹ + b.site k * (W * (h i ^ m)⁻¹) := by
      apply add_le_add one
      apply (p.base_cost e q k hx).trans
      apply mul_le_mul_of_nonneg_left (max_le ?_ ?_) (p.site_pos _).le
      · exact (le_max_left _ _).trans (le_mul_of_one_le_right
          (le_max_of_le_right zero_le_one) one)
      · exact (hw _ (shutter_region hx)).trans
          (le_mul_of_one_le_left (zero_le_one.trans one) (le_max_right _ _))
    _ = (1 + b.site k * W) * (h i ^ m)⁻¹ := by ring
    _ ≤ _ := by
      rw [pow_succ, mul_inv_rev]
      exact mul_le_mul_of_nonneg_right (by simpa using (le_inv_mul_iff₀' hi.1).mpr ht)
        (zero_le_one.trans one)

lemma baseline : (s).BaseOK where
  regular := by
    filter_upwards [p.exposed] with i e
    exact (param_reg p.toCabinet q e.warm 0).param (l := 0)
      ⟨reg_zero _, fun _ _ => jnorm_zero_fun.le, abs_zero.le⟩
  compact := ⟨_, p.compact_set, p.compact_good,
    p.exposed.mono fun _ e _ hx => p.base_compact e q hx⟩
  low := by
    refine ⟨b.site 24 * max (b.wire 24) b.B, ?_⟩
    filter_upwards [p.low, p.exposed] with i hw e x hx
    exact (p.base_cost e q _ hx).trans (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl ((jnorm_mono (by unfold Merger.reserve; omega)).trans
        (hw _ (shutter_region hx)))) (p.site_pos _).le)
  bound := by
    filter_upwards [p.tiny, p.base_growth j d p.main] with i hi hg x hx
    apply (pow_le_pow_left₀ (add_nonneg zero_le_one (jnorm_nonneg ..)) (hg x hx) j).trans
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos hi.1 a) (pow_le_pow_of_le_one hi.1.le hi.2 p.power)
  high k := by
    obtain ⟨m, hm⟩ := p.high (k + 2)
    refine ⟨m + 1, ?_⟩
    filter_upwards [p.tiny, p.base_growth k m hm] with i hi hg x hx
    apply ((le_add_of_nonneg_left zero_le_one).trans (hg _ hx)).trans
    change _ ≤ ((h i ^ a) ^ _)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos hi.1 _) (pow_le_pow_of_le_one hi.1.le hi.2
      (Nat.le_mul_of_pos_left _ p.positive))
  residual := by
    filter_upwards [p.residual, p.exposed, p.tiny, p.absorb (b.site j)] with i hr e hi ha x hx
    calc
      _ ≤ b.site j * h i ^ (a * 20 + 1) := (p.defect_cost e q j hx).trans
        (mul_le_mul_of_nonneg_left (hr _ (shutter_region hx)) (p.site_pos _).le)
      _ = (b.site j * h i) * (h i ^ a) ^ 20 := by rw [pow_succ, pow_mul]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ha

lemma sound : (s).Sound where
  order := p.fifty
  margin := p.pos
  period := p.period
  cutoff := p.cutoff
  scale := p.scale
  baseline := p.baseline
  sensor := ⟨_, p.rpos, p.sensor q p.exposed⟩

theorem service [ReducedAPI] [PlantAPI] [BaseStation] [BiSeries] [BiGauge]
    (stable : (s).Sound → (s).Stable) (base : BaseStation.P = c.T)
    (proto : BiSeries.proto = decode ∘ c.U)
    (gauge : BiGauge.i = c.static) :
    let _ := ticket h j a
    ∃ _svc : Service, API := by
  intro sc
  have pair : c.Paired s := ⟨p.toTiming, rfl, rfl, p.idle⟩
  let stk : c.Stock s := {
    toPaired := pair
    a := a
    β := β
    B := max b.B 1
    exponent := p.positive.ne'
    rate := p.rate
    bound := le_max_right _ _
    base := base
    proto := proto
    launch := rfl
    reserve := Nat.le_sub_of_add_le p.order
    precision := rfl
    scale _ := rfl
    late := p.late
    warm := p.exposed.mono fun _ e => e.warm
    reading := p.reading
    low := p.low.mono fun _ hl x hx => le_max_of_le_left (hl x hx)
    main := by
      filter_upwards [p.main, p.tiny] with i hw hi x hx
      exact ((jnorm_mono (Nat.le_succ (j + 1))).trans (hw _ hx)).trans
        (inv_anti₀ (pow_pos hi.1 a) (pow_le_pow_of_le_one hi.1.le hi.2
          ((Nat.le_succ _).trans p.large)))
    high := p.high }
  refine stk.service p.sound (stable p.sound) ?_
  filter_upwards [eventually_forall_ge_atTop.mpr stk.warm] with n hu z w hl
  rw [← hl.lam]
  exact ⟨_, lift p.toCabinet (n + ·) (w.tail n) («q» := q)
    gauge (pair.loose hl).toSeamed (fun k => hu _ (Nat.le_add_right ..))
    (fun k => hl.solves _ (Nat.le_add_right ..)) (fun k => hl.update _ (Nat.le_add_right ..))⟩

end Print
end Camera

/-! ## Applications to base trajectories

An arbitrary console track can be given an absolute scale function
(for consistency conditions of differential identities). Right
at a seam we can of course just use the default contracting
factor. Here gauge equals the alarm and the physical wave defect
is (pointwise-linear) in the acceleration, convenient also for
estimates in jets.
-/

namespace Console

private def scan (a : ℤ → ℝ) (i : ℤ) : ℝ :=
  Int.inductionOn' (motive := fun _ => ℝ) i 0 0
    (fun k _ r => r + a (k + 1)) (fun k _ r => r - a k)

private lemma scan_diff (a i) : scan a i - scan a (i - 1) = a i := by
  unfold scan
  rcases le_or_gt i 0 with h | h
  · rw [Int.inductionOn'_sub_one h, sub_sub_cancel]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp⟩
    rw [Int.inductionOn'_add_one (by omega), add_sub_cancel_right, add_sub_cancel_left]

lemma Cabinet.global_dell {d : Console} (h : d.Cabinet) (δ u) :
    ∃ σ, ContDiff ℝ ∞ σ ∧ ∀ x, (d.env δ u x).2.1 = j1 (grad σ) x := by
  let b := scan (d.reading δ u)
  have hc := h.valid.smooth_trail b
  refine ⟨_, sunset_cd hc, fun x => ?_⟩
  let i := SmoothBranching.cycle d.T (x 0)
  rw [show d.env δ u x = _ from congrArg _ (add_zero x).symm]
  refine h.dell _ _ i x 0 hc (by rw [add_zero]; exact fun _ => rfl) ?_
  have ct : Continuous (fun y : X => y 0 - i * d.T) :=
    (continuous_apply 0).sub continuous_const
  filter_upwards [ct.continuousAt (isOpen_Ioo.mem_nhds (h.valid.phase_open (x 0)))]
    with y hy
  rw [h.valid.deriv_trail_local _ i hy, add_zero, scan_diff]

end Console

namespace Camera

def printout (c : Camera) (n : ℕ) : X → Mat 4 4 :=
  contracting 0 (decode ∘ c.plate n)

def siren (c : Camera) : X → X := c.alarm c.δ c.U

lemma printout_eq [ReducedAPI] {c : Camera} (h : c.Cabinet) (n : ℕ)
    {x : X} (hx : |x 0| ≤ c.o)
    (hu : ContDiffAt ℝ 2 c.U (x + c.zv n)) (hg : Good (c.U (x + c.zv n))) :
    Ein.C c.static (c.printout n) x = c.siren (x + c.zv n) ∧
    Ein.F c.static (c.printout n) x =
      negative (c.U (x + c.zv n)) (c.accel c.U (x + c.zv n)) := by
  have a := h.static_angle c.δ c.U n hx
  have hs : ContDiffAt ℝ 2 (c.plate n) x :=
    hu.fun_comp (f := fun y => y + c.zv n) _ (contDiffAt_id.add contDiffAt_const)
  constructor
  · refine (a.gauge contDiff_const hs hg).trans ?_
    unfold siren plate
    rw [Console.alarm_eq, j1_translate]
  have hw := a.wave contDiff_const hs hg (by rw [h.static_slots _ _ n hx]) 0
  simp only [mul_zero, zero_mul, zero_smul, marker_zero, add_zero] at hw
  unfold plate at hw
  rw [j2_translate] at hw
  rw [accel_eq]
  exact hw

end Camera

lemma negative_cd {z : Z × Z} (hz : Good z.1) :
    ContDiffAt ℝ ∞ (Function.uncurry negative) z :=
  mat.contDiff.contDiffAt.fun_comp _
    ((den_cd contDiffAt_fst hz).neg.smul ((lift_cd contDiffAt_fst).matrix_mulVec contDiffAt_snd))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior
