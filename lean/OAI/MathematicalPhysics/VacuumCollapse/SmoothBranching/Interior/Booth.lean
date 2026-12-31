module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.InteriorCamera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll.RollScene
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection

/-!
# The concrete plant and its sensors (Vu)

The plant caches background jets together with field-dependent environmental
parameters at a site clipped into the interior. It is the **deviation** that
solves our torus wave system. This lets us use the prototype equation for small
defect without devising a prototype satisfying the equation outside the disk.

`Cabinet` here describes apparatus properties, including quantitative environmental
bounds uniform for fields in a fixed compact range through first jets at sensor
sites while permitting any number of derivatives of the parameters.

We use these properties to prove reading estimates for the plant in terms of modest
bounds through first jets on the prototype.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter PDE WJ EAlg EAlg.Reduced
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z
local notation "Track" => ℤ → ℝ

namespace Console

variable (d : Console)

def deck (δ : Track) : Ha.Scene := d.roll.scene d.setup δ

def env (δ : Track) (u : Field) : X → Param :=
  ((d.deck δ).env (Ground.curry u)).uncurry

def denv (δ : Track) (u w : Field) : X → Param :=
  ((d.deck δ).denv (Ground.curry u) (Ground.curry w)).uncurry

def reading (δ : Track) (u : Field) (j : ℤ) : ℝ :=
  d.roll.listen (Ground.curry u) j - δ j

def alarm (δ : Track) (u : Field) : X → X :=
  ((d.deck δ).C (Ground.curry u)).uncurry

def setting (δ : Track) (u : Field) (x : X) : Ein.Settings :=
  (d.env δ u x).1.1

def listens (x : X) : Set X :=
  {y | d.active (x 0) ∧ y ∈ d.sites (d.cell (x 0))}

def Clear (x : X) (w : Field) : Prop :=
  ∀ y ∈ d.listens x, ContDiffAt ℝ 1 w y

def Dry (x : X) (K : Set (Jet1 Z)) (u : Field) : Prop :=
  d.Clear x u ∧ ∀ y ∈ d.listens x, j1 u y ∈ K

structure Cost (k : ℕ) (K : Set (Jet1 Z)) (B : ℝ) (δ : Track) (x : X) : Prop where
  env {u} : d.Dry x K u → (d.active (x 0) → |d.reading δ u (cycle d.T (x 0))| ≤ 1) →
    jnorm k (d.env δ u) x ≤ B
  lip {u v r} : d.Dry x K u → d.Dry x K v → 0 ≤ r →
    (∀ y ∈ d.listens x, ‖j1 u y - j1 v y‖ ≤ r) →
    jnorm k (d.env δ u - d.env δ v) x ≤ B * r
  taylor {u w r} : d.Dry x K u → d.Dry x K (u + w) → d.Clear x w → 0 ≤ r →
    (∀ y ∈ d.listens x, ‖j1 w y‖ ≤ r) →
    jnorm k (d.env δ (u + w) - d.env δ u - d.denv δ u w) x ≤ B * r ^ 2
  push {u w r} : d.Dry x K u → d.Clear x w → 0 ≤ r →
    (∀ y ∈ d.listens x, ‖j1 w y‖ ≤ r) → jnorm k (d.denv δ u w) x ≤ B * r
  add {u v w} : d.Dry x K u → d.Clear x v → d.Clear x w →
    d.denv δ u (v + w) x = d.denv δ u v x + d.denv δ u w x
  smul {u w} : d.Dry x K u → d.Clear x w → ∀ r : ℝ,
    d.denv δ u (r • w) x = r • d.denv δ u w x

def localEnv : X → Param := d.setup.shrink.envBase.uncurry

structure Ports (δ : Track) (u : Field) (x : X) : Prop where
  idle : ¬ d.active (x 0) →
    d.env δ u x = d.localEnv x ∧ ∀ w, d.denv δ u w x = 0
  setting : (d.env δ u x).1 = j1 (d.setting δ u) x
  scale : (d.env δ u x).2.1 = (d.localEnv x).2.1 +
    d.reading δ u (cycle d.T (x 0)) • j1 d.roll.send.uncurry x
  lam : (d.env δ u x).2.2.2 = 0
  outer : rad (sp x) ∈ Icc 0.124 0.133 →
    d.setting δ u x = d.setup.localS.uncurry x ∧ (d.env δ u x).2.2.1 = 0
  stress : (∀ y ∈ d.listens x, d.alarm δ u y = 0) → (d.env δ u x).2.2.1 = 0
  congr {v} : (∀ y ∈ d.listens x, j1 u y = j1 v y) → d.env δ u x = d.env δ v x

structure ReadyK (K : Set (Jet1 Z)) : Prop where
  compact : IsCompact K
  good : ∀ z ∈ K, Good z.1

structure Mounted : Prop extends d.Timing where
  right : d.setup.RightI ⊤ d.T

structure Cabinet : Prop extends d.Mounted where
  env : ∀ δ u, Ha.Profile ⊤ ((d.deck δ).env u)
  denv : ∀ δ u w, ContDiff ℝ ∞ (d.denv δ u w)
  ports : ∀ δ u x, d.Ports δ u x
  cost : ∀ k K, ReadyK K → ∃ B > 0, ∀ δ x, d.Cost k K B δ x

lemma Cabinet.smooth {d : Console} (h : d.Cabinet) (δ u) :
    ContDiff ℝ ∞ (d.env δ u) :=
  (h.env ..).cd

end Console

/-! ## Wave and plant -/

abbrev Cassette := Param × Jet2 Z

def recenter (z : (Cassette × Z) × (Fin 4 → Z)) : Cassette :=
  let ⟨((p, j), u), v⟩ := z
  (p, j.1 + (u, v), j.2)

def covariant (u : Z) : Mat 4 4 := den u • mat (body u)

lemma inv_covariant (u) : (covariant u)⁻¹ = psym u :=
  mat_inv_real_smul _ _

def joint (z : Cassette × Z) : Z := z.1.2.1.1 + z.2

lemma joint_cd : ContDiff ℝ ∞ joint :=
  contDiff_fst.snd.fst.fst.add contDiff_snd

lemma recenter_cd : ContDiff ℝ ∞ recenter :=
  contDiff_fst.fst.fst.prodMk ((contDiff_fst.fst.snd.fst.add
    (contDiff_fst.snd.prodMk contDiff_snd)).prodMk contDiff_fst.fst.snd.snd)

lemma sliced_covariant {u} (hu : Good u) : Sliced (covariant u) :=
  (sliced_smul_iff hu.den_pos).mpr hu.sliced

def booth : Wave Cassette Z where
  dom := {z | Good (joint z)}
  g := covariant ∘ joint
  F := form.resid ∘ recenter
  open_dom := isOpen_good.preimage joint_cd.continuous
  smooth_g _ hz := ((den_cd joint_cd.contDiffAt hz).smul
    (mat.contDiff.contDiffAt.fun_comp _ (body_cd joint_cd.contDiffAt))).contDiffWithinAt
  smooth_F _ hz := (form_resid_cd recenter_cd.contDiffAt hz.1).contDiffWithinAt
  sliced _ (hz : Good _) := sliced_covariant hz

lemma booth_wave (p : X → Cassette) (w : Field) (x : X) :
    booth.resid p w x = -form.resid ((p x).1, (p x).2 + j2 w x) := by
  change wavePrincipal (covariant _)⁻¹ _ _ - form.resid (_, _, _) = _
  rw [inv_covariant]
  let z := ((p x).1, (p x).2.1 + j1 w x)
  change boxJet (psym z.2.1) (hess w x) - form.resid (z.1, z.2, _) =
    -form.resid (z.1, z.2, (p x).2.2 + hess w x)
  rw [resid_eq z, resid_eq z]
  simp only [boxJet, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

def marker (a : ℝ) : Param := (0, 0, 0, a)

lemma marker_zero : marker 0 = 0 := rfl

lemma marker_sub (a b : ℝ) : marker a - marker b = marker (a - b) := by simp [marker]

def shutter (x : X) : X := tx (x 0) (clipRad 0.1315 0.1319 (sp x))

namespace Console
variable (d : Console)

def site (i : ℕ) (x : X) : X := shutter x + d.zv i

def shiftW (i : ℕ) (w : Field) (x : X) : Z := w (x - d.zv i)

def hardware : Hardware Cassette := ⟨d.T, d.o, booth⟩
end Console

namespace Camera
variable (c : Camera)

def rawEnv (i : ℕ) (w : Field) := c.env c.δ (c.Vabs i w) ∘ c.site i
def rawPush (i : ℕ) (w : Field) := c.denv c.δ c.U (c.shiftW i w) ∘ c.site i
def film (i : ℕ) := j2 c.U ∘ c.site i

def program : Program Cassette where
  param i l w x := (c.rawEnv i w x + marker (c.pot i l w (x 0)), c.film i x)
  push i w x := (c.rawPush i w x, 0)
  gain := c.gain

def accel (v : Field) : Field := (c.scene.F (Ground.curry v)).uncurry

structure Keys where
  χ : V 3 → ℝ
  j : ℕ
  ε : ℕ → ℝ

variable (q : Keys)

def rig : Plant Cassette := c.hardware.plant c.program q.χ q.j q.ε

lemma accel_eq (v : Field) (x : X) :
    c.accel v x = form.resid (c.env c.δ v x, j2 v x) := by
  have e : (Ground.curry v).j2.uncurry x = j2 v x := by simp
  rw [← e]
  rfl

lemma param_zero (i w x) : (c.rig q).param i 0 w x = (c.rawEnv i w x, c.film i x) := by
  change (_, _) = _
  rw [pot_zero, Pi.zero_apply, marker_zero, add_zero]

/-- Tangent parameter at an arbitrary Cycle field (at λ = 0). -/
def tangent (i : ℕ) (v w : Field) (x : X) : Cassette :=
  (c.denv c.δ (c.Vabs i v) (c.shiftW i w) (c.site i x), 0)

lemma tangent_zero (i w) : c.tangent i 0 w = (c.rig q).push i w := by
  unfold tangent
  rw [vabs_zero]
  rfl

lemma base (i x) : (c.rig q).base i x = (c.env c.δ c.U (c.site i x), c.film i x) := by
  rw [Plant.base, param_zero, rawEnv, vabs_zero]
  rfl

lemma principal (i x) : (c.rig q).a i x = psym (c.U (c.site i x)) := by
  rw [Plant.a, base]
  change (covariant (c.U _ + 0))⁻¹ = _
  rw [add_zero, inv_covariant]

private lemma recenter_zero (z : Cassette) : recenter ((z, 0), 0) = z :=
  Prod.ext rfl (Prod.ext (add_zero _) rfl)

lemma defect (i : ℕ) : (c.rig q).defect i = c.accel c.U ∘ c.site i := by
  funext x
  rw [Plant.defect, base, Function.comp_apply, accel_eq]
  change form.resid (recenter _) = _
  rw [recenter_zero]
  rfl

lemma resid (i l w x) : (c.rig q).W.resid ((c.rig q).param i l w) w x =
    -form.resid (c.rawEnv i w x + marker (c.pot i l w (x 0)), c.film i x + j2 w x) :=
  booth_wave ((c.rig q).param i l w) ..

end Camera

/-! ## Shutter and translation calculus -/

lemma shutter_cd : ContDiff ℝ ∞ shutter :=
  (contDiff_apply ℝ ℝ _).tx
    ((contDiff_clipRad (by norm_num) (by norm_num) (by norm_num)).comp contDiff_sp)

lemma shutter_time (x) : shutter x 0 = x 0 := rfl

lemma shutter_eq {x : X} (hx : rad (sp x) ≤ 0.1315) : shutter x = x := by
  rw [shutter, clipRad_eq (by norm_num) (by norm_num) (by norm_num) hx, tx_sp]

lemma shutter_add (x : X) (t : ℝ) :
    shutter (x + tx t 0) = shutter x + tx t 0 := by
  simp [shutter, ← tx_add, sp_add]

lemma shutter_region {d : Console} {x : X} (hx : x 0 ∈ d.I) : shutter x ∈ d.region :=
  ⟨hx, ((clipRad_lt (by norm_num) (by norm_num) _).trans (by norm_num)).le⟩

lemma shutter_per (t : ℝ) : IsPeriodic (slice shutter t) := by
  intro x n
  simp only [slice, shutter, tx_zero, sp_tx]
  rw [isPeriodic_clipRad _ _ x n]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma per_jet (k : ℕ) {f : X → E} (h : ∀ t, IsPeriodic (slice f t)) (t) :
    IsPeriodic (slice (jnorm k f) t) := by
  intro x n
  let d := tx 0 (fun i => (n i : ℝ))
  have e : (fun z => f (z + d)) = f := by
    funext z
    rw [← tx_sp z]
    simp only [d, ← tx_add, add_zero]
    exact h _ _ n
  unfold slice
  simpa only [d, ← tx_add, add_zero] using
    (jnorm_comp_add_right k f d (tx t x)).symm.trans (congrArg (fun g => jnorm k g (tx t x)) e)

lemma per_bound {k : ℕ} {f : X → E} (hf : ContDiff ℝ k f)
    (hp : ∀ t, IsPeriodic (slice f t)) {I : Set ℝ} (hI : IsCompact I) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, x 0 ∈ I → jnorm k f x ≤ B := by
  obtain ⟨B, hB, bd⟩ := jet_bound ((hI.prod (isCompact_closedBall (0 : V 3) (1 / 2))).image
    (continuous_fst.tx continuous_snd)) (fun _ _ => hf.contDiffAt)
  refine ⟨B, hB, fun x hx => ?_⟩
  rw [← tx_sp x]
  exact ((per_jet k hp _).reduce _).symm.trans_le
    (bd _ ⟨(_, _), ⟨hx, mem_closedBall_zero_iff.mpr (norm_reduce_le _)⟩, rfl⟩)

lemma Console.site_jet (d : Console) (k : ℕ) :
    ∃ B > (0 : ℝ), ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (i : ℕ) (x : X), x 0 ∈ d.I →
      ∀ f : X → E, ContDiffAt ℝ k f (d.site i x) →
        jnorm k (f ∘ d.site i) x ≤ B * jnorm k f (d.site i x) := by
  have hs : ContDiff ℝ k shutter := shutter_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hC, hb⟩ := per_bound hs shutter_per
    (isCompact_Icc (a := -2 * d.o) (b := d.T + 2 * d.o))
  refine ⟨k.factorial * max 1 C ^ k,
    mul_pos (Nat.cast_pos.mpr k.factorial_pos) (by positivity), ?_⟩
  intro F _ _ i x hx f hf
  have hg : ContDiffAt ℝ k (fun z => f (z + d.zv i)) (shutter x) :=
    hf.fun_comp (f := fun z => z + d.zv i) (shutter x) (contDiffAt_id.add contDiffAt_const)
  apply (jnorm_comp hg hs.contDiffAt).trans
  rw [jnorm_comp_add_right, mul_right_comm]
  change _ ≤ _ * jnorm k f (shutter x + d.zv i)
  gcongr
  · exact jnorm_nonneg ..
  exact hb _ (Ioo_subset_Icc_self hx)

variable {f : Vec ℝ → E} {x : Vec ℝ} {k : ℕ}

lemma jet_j1 (hf : ContDiffAt ℝ (k + 1) f x) :
    jnorm k (j1 f) x ≤ jnorm (k + 1) f x := by
  have hg : ContDiffAt ℝ k (grad f) x := (j1_cd hf le_rfl).snd
  unfold j1
  rw [jnorm_prodMk (hf.of_le le_self_add) hg, max_le_iff,
    jnorm_pi_le_iff hg (jnorm_nonneg ..)]
  exact ⟨jnorm_mono (by omega), fun i => jnorm_pd hf i⟩

lemma norm_j1 (hf : ContDiffAt ℝ 1 f x) :
    ‖j1 f x‖ ≤ jnorm 1 f x :=
  (norm_le_jnorm 0 _ _).trans (jet_j1 (by simpa using hf))

lemma jet_j2 (hf : ContDiffAt ℝ (k + 2) f x) :
    jnorm k (j2 f) x ≤ jnorm (k + 2) f x := by
  have hh := hess_cd hf (m := k) le_rfl
  have h1 : (k : ℕ∞ω) + 1 ≤ k + 2 := by gcongr; decide
  unfold j2
  rw [jnorm_prodMk (j1_cd hf h1) hh, max_le_iff, jnorm_pi_le_iff hh (jnorm_nonneg ..)]
  refine ⟨(jet_j1 (hf.of_le h1)).trans (jnorm_mono (by omega)), fun i => ?_⟩
  rw [jnorm_pi_le_iff (contDiffAt_pi.mp hh i) (jnorm_nonneg ..)]
  intro j
  exact (jnorm_pd (hf.pd j (by rw [add_assoc]; exact le_rfl)) i).trans
    (jnorm_pd (by simpa [add_assoc] using! hf) j)

lemma j1_translate (f : X → E) (x d : X) :
    j1 (fun y => f (y + d)) x = j1 f (x + d) :=
  Prod.ext rfl (funext fun _ => by simp [j1, grad, pd, fderiv_comp_add_right])

lemma j2_translate (f : X → E) (x d : X) :
    j2 (fun y => f (y + d)) x = j2 f (x + d) := by
  refine Prod.ext (j1_translate ..) ?_
  funext i j
  have e : pd j (fun y => f (y + d)) = fun y => pd j f (y + d) :=
    funext fun y => congrArg (fun z => z.2 j) (j1_translate f y d)
  change pd i (pd j _) _ = _
  rw [e]
  exact congrArg (fun z => z.2 i) (j1_translate (pd j f) x d)

lemma j2_add {g} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f + g) x = j2 f x + j2 g x := by
  have h := Ha.Roll.j2_sub (f := f + g) (hf.add hg) hg
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

lemma j1_add {g} (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    j1 (f + g) x = j1 f x + j1 g x :=
  Prod.ext rfl (funext fun _ => pd_add
    (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero))

lemma j1_sub {g} (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    j1 (f - g) x = j1 f x - j1 g x :=
  Prod.ext rfl (funext fun _ => pd_sub
    (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero))

end

lemma smooth_marker : ContDiff ℝ ∞ marker :=
  contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

lemma smooth_site (d : Console) (i : ℕ) : ContDiff ℝ ∞ (d.site i) :=
  shutter_cd.add contDiff_const

namespace Camera

variable {c : Camera} {i : ℕ}

lemma Warm.film_cd (h : c.Warm i) {x : X} (hx : x 0 ∈ c.I) :
    ContDiffAt ℝ ∞ (c.film i) x :=
  (j2_cd (h _ (shutter_region hx)) (by decide)).comp x (smooth_site ..).contDiffAt

variable (h : c.Cabinet) (q : Keys)
include h

lemma env_cd (w : Field) : ContDiff ℝ ∞ (c.rawEnv i w) :=
  (h.smooth ..).comp (smooth_site ..)

lemma push_cd (w : Field) : ContDiff ℝ ∞ (c.rawPush i w) :=
  (h.denv ..).comp (smooth_site ..)

lemma param_reg (hw : c.Warm i) (r) : (c.rig q).ParamRegular r i where
  param {l w} _ := {
    per := by
      intro t _ x n
      have e := shutter_per t x n
      unfold slice at *
      simp only [rig, Hardware.plant, program, rawEnv, film, Function.comp_apply,
        Console.site, e, tx_zero]
    smooth := fun _ hx => (((env_cd h w).contDiffAt.add
      (smooth_marker.comp ((pot_cd ..).comp (contDiff_apply ℝ ℝ 0))).contDiffAt).prodMk
        (hw.film_cd hx)).contDiffWithinAt }
  push {w} _ := {
    per := by
      intro t _ x n
      have e := shutter_per t x n
      unfold slice at *
      simp only [rig, Hardware.plant, program, rawPush, Function.comp_apply, Console.site, e]
    smooth := ((push_cd h w).prodMk contDiff_const).contDiffOn }

lemma matches_all (i l w w') : (c.rig q).Matches i l w w' := by
  intro x (hx : x 0 ∈ Ioo (-c.o) c.o)
  have ht : ¬c.active (c.site (i + 1) x 0) := h.idle (i + 1) (abs_lt.mpr hx).le
  have e : c.site i (x + tx c.T 0) = c.site (i + 1) x := by
    rw [Console.site, Console.site, shutter_add, add_assoc, Console.zv_succ]
  simp only [rig, Hardware.plant, Console.hardware, program, rawEnv, film, Function.comp_apply, e,
    ((h.ports ..).idle ht).1, Pi.add_apply, tx_zero]
  rw [pot_seam (w' := w') h.toTiming hx]

lemma matches_base (i : ℕ) {x : X} (hx : x 0 ∈ Ioo (-c.o) c.o) :
    (c.rig q).base i (x + tx c.T 0) = (c.rig q).base (i + 1) x := by
  have e := (matches_all h q i 0 0 0) (x := x) hx
  simpa only [zero_mul] using! e

lemma push_tail (w : Field) {x : X} (hx : x 0 ∈ Ioo (c.T - c.o) (c.T + c.o)) :
    (c.rig q).push i w x = 0 := by
  have ht : ¬c.active (c.site i x 0) := by
    convert h.idle (i + 1) (t := x 0 - c.T)
      (abs_le.mpr ⟨by rarith [hx.1], by rarith [hx.2]⟩) using 2
    change x 0 + i * c.T = _
    push_cast
    ring
  exact Prod.ext (((h.ports ..).idle ht).2 _) rfl

end Camera

/-! ## Agreement with absolute-time equation -/

namespace Camera

variable {c : Camera} {i : ℕ} {w : Vec ℝ → Ten ℝ} {x : Vec ℝ}

lemma resid_local (q : Keys) (hx : rad (sp x) ≤ 0.1315) (l : ℝ)
    (hf : ContDiffAt ℝ 2 c.U (x + c.zv i)) (hw : ContDiffAt ℝ 2 w x) :
    (c.rig q).W.resid ((c.rig q).param i l w) w x =
      -form.resid
        (c.env c.δ (c.Vabs i w) (x + c.zv i) + marker (c.pot i l w (x 0)),
          j2 (c.Vabs i w) (x + c.zv i)) := by
  rw [resid]
  simp only [rawEnv, film, Function.comp_apply, Console.site, shutter_eq hx]
  have e : (fun y => c.Vabs i w (y + c.zv i)) = _ := funext (c.vabs_local i w)
  rw [← j2_translate (c.Vabs i w), e]
  rw [show j2 (fun y => c.U (y + c.zv i) + w y) x = _ from
    j2_add (hf.fun_comp (f := fun y => y + c.zv i) x (contDiffAt_id.add contDiffAt_const)) hw,
    j2_translate]

def testRegion (c : Camera) : Set X := {x | x 0 ∈ c.I ∧ rad (sp x) < 0.1312}

lemma agrees (h : c.Cabinet) (q : Keys) (hw : Regular c.I w) (hf : c.Warm i)
    (v : Field) (he : ∀ y ∈ c.testRegion, w y = (v - c.U) (y + c.zv i)) (hx : x ∈ c.testRegion) :
    (c.rig q).W.resid ((c.rig q).param i 0 w) w x = -(c.accel v) (x + c.zv i) := by
  have hopen : IsOpen c.testRegion :=
    (isOpen_Ioo.preimage (continuous_apply _)).inter
      (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const)
  have hg {z} (hz : z - c.zv i ∈ c.testRegion) : c.Vabs i w =ᶠ[𝓝 z] v := by
    filter_upwards [(continuousAt_id.sub_const _).eventually (hopen.eventually_mem hz)]
      with y hy
    rw [Vabs, he (y - c.zv i) hy, sub_add_cancel, Pi.sub_apply, add_sub_cancel]
  have ee : c.env c.δ (c.Vabs i w) (x + c.zv i) = c.env c.δ v (x + c.zv i) := by
    apply (h.ports ..).congr
    intro y hy
    apply j1_congr ∘ hg
    exact ⟨(h.sites_loc i hx.1 hy.1 hy.2).2.2.1, by
      rw [sp_sub, Console.sp_zv, sub_zero]
      exact hy.2.2.trans_lt (by norm_num)⟩
  rw [accel_eq, resid_local q (hx.2.le.trans (by norm_num)), ee,
    pot_zero, Pi.zero_apply, marker_zero, add_zero, j2_congr (hg (by rwa [add_sub_cancel_right]))]
  · exact (hf x ⟨hx.1, hx.2.le.trans (by norm_num)⟩).of_le (by decide)
  · exact (hw.smooth.contDiffAt
      ((isOpen_Ioo.preimage (continuous_apply _)).mem_nhds hx.1)).of_le (by decide)

end Camera

/-! ## Sensor estimates

All constants can be issued from stationary control parameters, including
for arbitrarily high order. The prototype itself only enters the through-order-two
condition `Exposed`.
-/

open Console

structure Stockroom where
  val : Set (V 10)
  B : ℝ

structure Stockroom.Ok (s : Stockroom) : Prop where
  compact : IsCompact s.val
  good : ∀ z ∈ s.val, Good z
  Bpos : 0 ≤ s.B

structure Book extends Stockroom where
  K : Set (Jet1 (V 10))
  r : ℝ
  wire : ℕ → ℝ
  pot : ℕ → ℝ
  site : ℕ → ℝ

def SiteRate (d : Console) (k : ℕ) (B : ℝ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (i : ℕ) (x : X), x 0 ∈ d.I →
  ∀ f : X → E, ContDiffAt ℝ k f (d.site i x) →
    jnorm k (f ∘ d.site i) x ≤ B * jnorm k f (d.site i x)

structure Book.Ok (b : Book) (d : Console) : Prop
    extends d.Cabinet, b.toStockroom.Ok where
  thick {v w : Jet1 Z} : v.1 ∈ b.val → ‖v‖ ≤ b.B → ‖w‖ ≤ b.r → v + w ∈ b.K
  rpos : 0 < b.r
  small : b.r ≤ min (1 / 2) (d.T / 4)
  wire_pos : ∀ k, 0 < b.wire k
  cost_b : ∀ k δ x, d.Cost k b.K (b.wire k) δ x
  pot_pos : ∀ k, 0 < b.pot k
  pot_b : ∀ k, d.PotControl k (b.pot k)
  site_pos : ∀ k, 0 < b.site k
  site_b : ∀ k (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    SiteRate d k (b.site k) E

lemma Console.Cabinet.issue {d : Console} (h : d.Cabinet) {s : Stockroom}
    (hs : s.Ok) : ∃ b : Book, b.toStockroom = s ∧ b.Ok d := by
  let K₀ : Set (Jet1 Z) := Metric.closedBall 0 s.B ∩ (Prod.fst ⁻¹' s.val)
  have hK : IsCompact K₀ := (isCompact_closedBall ..).inter_right
    (hs.compact.isClosed.preimage continuous_fst)
  obtain ⟨a, ha, sub⟩ := hK.exists_cthickening_subset_open
    (isOpen_good.preimage continuous_fst) (fun _ hx => hs.good _ hx.2)
  let m := min (1 / 2) (d.T / 4)
  have hm : 0 < m := lt_min (by norm_num) (div_pos h.per.pos (by norm_num))
  have hh : ReadyK (Metric.cthickening a K₀) := ⟨hK.cthickening, fun _ hx => sub hx⟩
  choose B hb cost using fun k => h.cost k _ hh
  choose C hc pot using d.pot_control
  choose D hd site using d.site_jet
  refine ⟨⟨s, _, min a m, B, C, D⟩, rfl, h, hs, ?_, lt_min ha hm,
    min_le_right .., hb, cost, hc, pot, hd, site⟩
  intro v w hv vB (hw : ‖w‖ ≤ min a m)
  exact Metric.mem_cthickening_of_dist_le _ v _ _ ⟨mem_closedBall_zero_iff.mpr vB, hv⟩
    (by simpa [dist_eq_norm] using hw.trans (min_le_left ..))

structure Camera.Exposed (c : Camera) (s : Stockroom) (i : ℕ) : Prop where
  warm : c.Warm i
  val : ∀ x ∈ c.region, c.U (x + c.zv i) ∈ s.val
  jet : ∀ x ∈ c.region, jnorm 2 c.U (x + c.zv i) ≤ s.B
  scale : |c.b i 0| ≤ min (1 / 2) (c.T / 4)

namespace Book

variable (b : Book)

def compact : Set Cassette :=
  Metric.closedBall 0 (max (b.wire 0) b.B) ∩ {z | z.2.1.1 ∈ b.val}

def pulseCost (k : ℕ) := b.site k * b.wire k

def readingCost (k : ℕ) := b.pulseCost k + b.pot k

namespace Ok

section
variable {b : Book} {d : Console} (h : b.Ok d)
include h

lemma compact_set : IsCompact b.compact :=
  (isCompact_closedBall ..).inter_right
    (h.compact.isClosed.preimage continuous_snd.fst.fst)

lemma compact_good : ∀ z ∈ b.compact, (z, (0 : Z)) ∈ booth.dom := by
  intro z hz
  change Good (_ + 0)
  rw [add_zero]
  exact h.good _ hz.2

lemma pulse_pos (k) : 0 < b.pulseCost k := mul_pos (h.site_pos k) (h.wire_pos k)

lemma reading_pos (k) : 0 < b.readingCost k := add_pos (h.pulse_pos k) (h.pot_pos k)

end

open Camera

variable {b : Book} {c : Camera} {i : ℕ} {x y : Vec ℝ}
variable (h : b.Ok c.toConsole) (e : c.Exposed b.toStockroom i)
include h

private lemma locate (hx : x 0 ∈ c.I) (hy : y ∈ c.listens (c.site i x)) :
    y - c.zv i ∈ slab (Ioo c.o (x 0 - 3 * c.o)) ∧ y - c.zv i ∈ slab c.J ∧
    y - c.zv i ∈ c.region := by
  have ht := h.sites_loc i hx hy.1 hy.2
  refine ⟨⟨?_, ht.1.2⟩, ht.2⟩
  change _ < y 0 - i * c.T
  have lo := (h.cell_inside i hx hy.1).1
  have hi : 4 * c.o ≤ y 0 - c.cell (x 0 + i * c.T) * c.setup.span := hy.2.1.1
  rarith [lo, hi, h.pos]

private lemma clearW (hx : x 0 ∈ c.I) {w : Field} (hw : Regular c.I w) :
    c.Clear (c.site i x) (c.shiftW i w) := by
  intro y hy
  have hz := h.sub (h.locate hx hy).2.1
  exact ((hw.smooth.contDiffAt ((isOpen_Ioo.preimage (continuous_apply _)).mem_nhds hz)).of_le
    (by decide : (1 : ℕ∞ω) ≤ ∞)).fun_comp (f := fun z => z - c.zv i) y
      (contDiffAt_id.sub contDiffAt_const)

private lemma normW (hx : x 0 ∈ c.I) (hy : y ∈ c.listens (c.site i x))
    {w : Field} (hw : Regular c.I w) :
    ‖j1 (c.shiftW i w) y‖ ≤ jnorm 1 w (y - c.zv i) := by
  apply (norm_j1 (h.clearW hx hw y hy)).trans
  exact (jnorm_comp_add_right 1 w (-c.zv i) y).le

include e

private lemma thickU (hx : x 0 ∈ c.I) (hy : y ∈ c.listens (c.site i x)) :
    ContDiffAt ℝ 1 c.U y ∧
      ∀ z : Jet1 Z, ‖z‖ ≤ b.r → j1 c.U y + z ∈ b.K := by
  have hz := (h.locate hx hy).2.2
  rw [← sub_add_cancel y (c.zv i)]
  have hf := (e.warm _ hz).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)
  exact ⟨hf, fun _ => h.thick (e.val _ hz)
    ((norm_j1 hf).trans ((jnorm_mono (by decide : 1≤2)).trans (e.jet _ hz)))⟩

private lemma dryU (hx : x 0 ∈ c.I) :
    c.Dry (c.site i x) b.K c.U :=
  ⟨fun _ hy => (h.thickU e hx hy).1,
    fun _ hy => by simpa using! (h.thickU e hx hy).2 0 (by simpa using h.rpos.le)⟩

private lemma dry (hx : x 0 ∈ c.I) {q : Keys} {w l r} (hr : r ≤ b.r)
    (hw : (c.rig q).Small r l w) : c.Dry (c.site i x) b.K (c.Vabs i w) := by
  have hu := (h.dryU e hx).1
  have hv := h.clearW (i := i) hx hw.reg
  refine ⟨fun _ hy => (hu _ hy).add (hv _ hy), fun y hy => ?_⟩
  change j1 (c.U + c.shiftW i w) y ∈ _
  rw [j1_add (hu _ hy) (hv _ hy)]
  exact (h.thickU e hx hy).2 _ ((h.normW hx hy hw.reg).trans
    ((hw.jet _ (h.locate hx hy).2.1).trans hr))

variable (q : Keys)

private lemma env_bound (k : ℕ) (hx : x 0 ∈ c.I) :
    jnorm k (c.env c.δ c.U) (c.site i x) ≤ b.wire k := by
  apply (h.cost_b ..).env (h.dryU e hx)
  intro ha
  have ej : cycle c.T (c.site i x 0) = i := h.cycle_loc i hx ha
  rw [ej]
  have hm := (le_min_iff.mp e.scale).1.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  rw [Camera.b, vabs_zero] at hm
  exact hm

lemma base_compact (hx : x 0 ∈ c.I) : (c.rig q).base i x ∈ b.compact := by
  rw [base]
  have hz := shutter_region hx
  refine ⟨mem_closedBall_zero_iff.mpr ?_, e.val _ hz⟩
  rw [Prod.norm_def]
  apply max_le_max
  · exact (norm_le_jnorm 0 (c.env c.δ c.U) _).trans (h.env_bound e 0 hx)
  · apply (norm_le_jnorm 0 (j2 c.U) (c.site i x)).trans
    exact (jet_j2 ((e.warm _ hz).of_le (by decide))).trans (e.jet _ hz)

lemma base_cost (k : ℕ) (hx : x 0 ∈ c.I) :
    jnorm k ((c.rig q).base i) x ≤
      b.site k * max (b.wire k) (jnorm (k + 2) c.U (c.site i x)) := by
  rw [funext (c.base q i)]
  have hu := (e.warm _ (shutter_region hx)).of_le (show (k : ℕ∞ω) + 2 ≤ ∞ by
    rw [← Nat.cast_ofNat, ← Nat.cast_add]; exact WithTop.coe_le_coe.mpr le_top)
  have hf := j2_cd hu (m := k) le_rfl
  have hg : ContDiffAt ℝ k (c.env c.δ c.U) (c.site i x) :=
    (h.toCabinet.smooth ..).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  refine (h.site_b k Cassette i x hx _ (hg.prodMk hf)).trans
    (mul_le_mul_of_nonneg_left ?_ (h.site_pos k).le)
  change ContDiffAt ℝ k _ (c.site i x) at hf
  rw [jnorm_prodMk hg hf]
  exact max_le_max (h.env_bound e k hx) (jet_j2 hu)

lemma accel_cd {y} (hy : y ∈ c.region) :
    ContDiffAt ℝ ∞ (c.accel c.U) (y + c.zv i) := by
  rw [funext (c.accel_eq c.U)]
  exact form_resid_cd ((h.toCabinet.smooth ..).contDiffAt.prodMk
    (j2_cd (e.warm _ hy) (by decide))) (h.good _ (e.val _ hy))

lemma defect_cost (k) (hx : x 0 ∈ c.I) :
    jnorm k ((c.rig q).defect i) x ≤ b.site k * jnorm k (c.accel c.U) (c.site i x) := by
  rw [defect]
  exact h.site_b k Z i x hx _ ((h.accel_cd e (shutter_region hx)).of_le
    (WithTop.coe_le_coe.mpr le_top))

lemma gain_bound {w} (hw : (c.rig q).Small b.r 0 w) :
    |(c.rig q).gain i w| ≤ Real.exp (-c.T) :=
  gain_decay h.toTiming e.warm hw.reg (le_min_iff.mp e.scale).2
    fun x hx => (norm_le_jnorm 1 w x).trans ((hw.jet _ hx).trans (le_min_iff.mp h.small).2)

private lemma reading_bound {w l} (hw : (c.rig q).Small b.r l w) : |c.b i w| ≤ 1 :=
  (b_bound h.toTiming e.warm hw.reg (D := 1 / 2) fun x hx =>
    (norm_le_jnorm 1 w x).trans ((hw.jet _ hx).trans (le_min_iff.mp h.small).1)).trans
    (by rarith [(le_min_iff.mp e.scale).1])

lemma push_add {v w} (hv : Regular c.I v) (hw : Regular c.I w) (hx : x 0 ∈ c.I) :
    (c.rig q).push i (v + w) x = (c.rig q).push i v x + (c.rig q).push i w x :=
  Prod.ext ((h.cost_b 0 ..).add (h.dryU e hx) (h.clearW hx hv) (h.clearW hx hw))
    (add_zero 0).symm

lemma push_smul {w} (hw : Regular c.I w) (t : ℝ) (hx : x 0 ∈ c.I) :
    (c.rig q).push i (t • w) x = t • (c.rig q).push i w x :=
  Prod.ext ((h.cost_b 0 ..).smul (h.dryU e hx) (h.clearW hx hw) t)
    (smul_zero t).symm

end Ok

private lemma jet_pack {k : ℕ} {x} {f : X → Param}
    (hf : ContDiff ℝ ∞ f) :
    jnorm k (fun y => ((f y, 0) : Cassette)) x = jnorm k f x := by
  rw [jnorm_prodMk (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) contDiffAt_const]
  simp [jnorm_const, jnorm_nonneg]

private lemma jet_marker {k : ℕ} {x : X} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    jnorm k (fun y => marker (f (y 0))) x ≤ jnorm k f (x 0) := by
  let π : X →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one
    fun z => by simpa using! norm_le_pi_norm z 0
  have hg := hf.of_le (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))
  have hu : ContDiffAt ℝ k (fun y => f (y 0)) x :=
    (hg.comp π.contDiff).contDiffAt
  unfold marker
  rw [jnorm_prodMk contDiffAt_const (contDiffAt_const.prodMk (contDiffAt_const.prodMk hu)),
    jnorm_prodMk contDiffAt_const (contDiffAt_const.prodMk hu), jnorm_prodMk contDiffAt_const hu]
  have h := jnorm_comp_clm (k := k) (y := x) π hg.contDiffAt
  simpa only [jnorm_const, norm_zero, max_eq_right (jnorm_nonneg ..),
    max_eq_left hπ, one_pow, one_mul] using! h

namespace Ok
open Camera
variable {b : Book} {c : Camera} {i : ℕ} {x : Vec ℝ}
variable (h : b.Ok c.toConsole) (e : c.Exposed b.toStockroom i) (q : Keys) (k : ℕ)
include h

private lemma pulse_transfer (hx : x 0 ∈ c.I) {f : X → Param} (hf : ContDiff ℝ ∞ f)
    {r} (he : jnorm k f (c.site i x) ≤ b.wire k * r) :
    jnorm k (f ∘ c.site i) x ≤ b.pulseCost k * r := by
  rw [pulseCost, mul_assoc]
  exact (h.site_b k _ i x hx _ (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).trans
    (mul_le_mul_of_nonneg_left he (h.site_pos k).le)

include e

lemma push_cost {w} (hw : Regular c.I w) {t δ} (hd : 0 ≤ δ)
    (hs : ∀ y ∈ slab (Ioo c.o t), rad (sp y) ≤ 0.13039 → jnorm 1 w y ≤ δ)
    (hx : x 0 ∈ c.I) (ht : x 0 < t + 3 * c.o) :
    jnorm k ((c.rig q).push i w) x ≤ b.pulseCost k * δ := by
  refine (jet_pack (push_cd h.toCabinet w (i := i))).trans_le
    (h.pulse_transfer k hx (h.denv ..) ?_)
  apply (h.cost_b ..).push (h.dryU e hx) (h.clearW hx hw) hd
  intro y hy
  have hm := (h.locate hx hy).1
  refine (h.normW hx hy hw).trans (hs _ ⟨hm.1, hm.2.trans (by rarith [ht])⟩ ?_)
  rw [sp_sub, sp_zv, sub_zero]
  exact hy.2.2.trans (by norm_num)

omit e in
lemma tangent_cd (v w) :
    ContDiff ℝ ∞ (c.tangent i v w) :=
  ((h.denv ..).comp (smooth_site ..)).prodMk contDiff_const

lemma tangent_smul {v w} (hv : (c.rig q).Small b.r 0 v) (hw : Regular c.I w)
    (t : ℝ) (hx : x 0 ∈ c.I) :
    c.tangent i v (t • w) x = t • c.tangent i v w x :=
  Prod.ext ((h.cost_b 0 ..).smul (h.dry e hx le_rfl hv) (h.clearW hx hw) t)
    (smul_zero t).symm

/-- Quadratic parameter estimate, based anywhere in the smallness ball. -/
lemma tangent_error {δ v w} (hv : (c.rig q).Small b.r 0 v)
    (hu : (c.rig q).Small b.r 0 (v + w)) (hw : (c.rig q).Small δ 0 w)
    (hx : x 0 ∈ c.I) :
    jnorm k ((c.rig q).param i 0 (v + w) - (c.rig q).param i 0 v - c.tangent i v w) x
      ≤ b.pulseCost k * δ ^ 2 := by
  let f := c.env c.δ (c.Vabs i (v + w)) - c.env c.δ (c.Vabs i v) -
    c.denv c.δ (c.Vabs i v) (c.shiftW i w)
  have hf : ContDiff ℝ ∞ f :=
    ((h.toCabinet.smooth ..).sub (h.toCabinet.smooth ..)).sub (h.denv ..)
  have eq : (c.rig q).param i 0 (v + w) - (c.rig q).param i 0 v - c.tangent i v w =
      fun z => ((f ∘ c.site i) z, 0) := by
    funext z
    rw [Pi.sub_apply, Pi.sub_apply, param_zero, param_zero]
    refine Prod.ext rfl ?_
    change c.film i z - c.film i z - 0 = 0
    simp
  rw [eq, jet_pack (hf.comp (smooth_site ..))]
  refine h.pulse_transfer k hx hf ?_
  have add : c.Vabs i (v + w) = c.Vabs i v + c.shiftW i w :=
    funext fun z => (add_assoc (c.U z) _ _).symm
  have du := h.dry e hx le_rfl hu
  unfold f
  rw [add] at du ⊢
  exact (h.cost_b ..).taylor (h.dry e hx le_rfl hv)
    du (h.clearW hx hw.reg) ((abs_nonneg _).trans hw.lam)
    fun _ hy => (h.normW hx hy hw.reg).trans (hw.jet _ (h.locate hx hy).2.1)

private lemma quadratic {δ w} (hr : δ ≤ b.r) (hw : (c.rig q).Small δ 0 w)
    (hx : x 0 ∈ c.I) :
    jnorm k ((c.rig q).param i 0 w - (c.rig q).base i - (c.rig q).push i w) x
      ≤ b.pulseCost k * δ ^ 2 := by
  have hz : (c.rig q).Small b.r 0 0 :=
    ⟨reg_zero _, fun _ _ => jnorm_zero_fun.le.trans h.rpos.le, abs_zero.le.trans h.rpos.le⟩
  have hu : (c.rig q).Small b.r 0 (0 + w) := by
    rw [zero_add]
    exact ⟨hw.reg, fun _ hx => (hw.jet _ hx).trans hr, hw.lam.trans hr⟩
  have price := h.tangent_error e q k hz hu hw hx
  rw [zero_add, tangent_zero c q] at price
  exact price

private lemma lip {l l' w w'} (hw : (c.rig q).Small b.r l w) (hw' : (c.rig q).Small b.r l' w')
    {t δ} (hd : 0 ≤ δ) (hs : ∀ y ∈ slab (Ioo 0 t), jnorm 1 (w - w') y ≤ δ)
    (hx : x 0 ∈ c.I) (ht : x 0 < t + 3 * c.o) :
    jnorm k (c.rawEnv i w - c.rawEnv i w') x ≤ b.pulseCost k * δ := by
  have hv := h.dry e hx le_rfl hw
  have hv' := h.dry e hx le_rfl hw'
  refine h.pulse_transfer k hx
    (f := c.env c.δ (c.Vabs i w) - c.env c.δ (c.Vabs i w'))
    ((h.toCabinet.smooth ..).sub (h.toCabinet.smooth ..))
    ((h.cost_b ..).lip hv hv' hd ?_)
  intro y hy
  rw [← j1_sub (hv.1 y hy) (hv'.1 y hy)]
  apply (norm_j1 ((hv.1 y hy).sub (hv'.1 y hy))).trans
  have he : c.Vabs i w - c.Vabs i w' = fun z => (w - w') (z + -c.zv i) :=
    funext fun _ => add_sub_add_left_eq_sub ..
  change jnorm 1 (c.Vabs i w - c.Vabs i w') y ≤ _
  rw [he, jnorm_comp_add_right]
  have hy' := (h.locate hx hy).1
  exact hs _ ⟨h.pos.trans hy'.1, hy'.2.trans (by rarith [ht])⟩

lemma estimates : (c.rig q).ReadingEst b.r k (b.readingCost k) i where
  quadratic hr hw x hx := (h.quadratic e q k hr hw hx).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (h.pot_pos k).le) (sq_nonneg _))
  delay {l l' w w'} hw hw' t _ δ hd hs := by
    have hr := (le_min_iff.mp h.small).1.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    obtain ⟨hpot, hgain⟩ := pot_delay h.toTiming (h.pot_b k) e.warm hw.reg hw'.reg
      (h.reading_bound e q hw) (h.reading_bound e q hw') (hw.lam.trans hr) (hw'.lam.trans hr) hd
      (fun y hy => (norm_le_jnorm 1 (w - w') y).trans (hs y hy))
    have h0 := (abs_nonneg _).trans hd
    refine ⟨fun x hx ht => ?_, fun ht => (hgain ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (h.pulse_pos k).le) h0)⟩
    let p := c.pot i l w - c.pot i l' w'
    let f := c.rawEnv i w - c.rawEnv i w'
    let g := fun x : X => marker (p (x 0))
    have hp : ContDiff ℝ ∞ p := (pot_cd ..).sub (pot_cd ..)
    have hg : ContDiff ℝ ∞ g := smooth_marker.comp (hp.comp (contDiff_apply ℝ ℝ 0))
    have hf : ContDiff ℝ ∞ f := (env_cd h.toCabinet _).sub (env_cd h.toCabinet _)
    have he : (c.rig q).param i l w - (c.rig q).param i l' w' = fun z => ((f + g) z, 0) := by
      funext z
      simp only [rig, Hardware.plant, program, Pi.sub_apply, Prod.mk_sub_mk, add_sub_add_comm,
        marker_sub, sub_self, f, g, p, Pi.add_apply]
    rw [he, jet_pack (f := f + g) (hf.add hg), readingCost, add_mul]
    have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact (jnorm_add (hf.contDiffAt.of_le hk) (hg.contDiffAt.of_le hk)).trans
      (add_le_add (h.lip e q k hw hw' h0 hs hx ht) ((jet_marker hp).trans (hpot _ hx ht)))

omit e in
lemma sensor (hex : ∀ᶠ i in atTop, c.Exposed b.toStockroom i) :
    (c.rig q).SensorOK b.r where
  regular := hex.mono fun _ he => param_reg h.toCabinet q he.warm _
  seam := .of_forall fun _ _ _ _ _ _ => matches_all h.toCabinet q ..
  decay := ⟨_, Real.exp_lt_one_iff.mpr (neg_neg_of_pos h.per.pos),
    hex.mono fun _ he _ => h.gain_bound he q⟩
  estimates j := ⟨_, h.reading_pos j, hex.mono fun _ he => h.estimates he q j⟩
end Ok
end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior
