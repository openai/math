module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal.Etch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasConservation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Gas transport in the causal solver (PRS I.G.3)

For the low-norm estimate of the feedback, we exploit the conservative
transport structure: in the outgoing weight the brightness variation
vanishes on the launch surface and transport has strong damping. Integrating
the energy current over direction obtains exactly the balance used earlier
for spacetime systems.

We also exploit the transport to show vanishing order is propagated at launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith

section

open Filter Cyl
open scoped ContDiff Topology FastInstances
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Render Render.Gas Micro
local notation "X" => V 4
local notation "Y" => V 3
local notation "G" => EAlg.Ten ℝ

variable {j : ℕ} {g : Tensor} {U : Light} {a : ℝ} {T : Tensor → Tensor}

/-! ## Physical stress variation -/

structure World (j : ℕ) (g : Tensor) (U : Light) : Prop where
  hi : 200 ≤ j
  ground : Ground (10*j) g
  sky : (phaseGauge 2 (10*j)).mem U

def rain (a : ℝ) (T : Tensor → Tensor) (h : Tensor) :=
  (Cloak.power a).peel.symm (T ((Cloak.power a).peel h))

lemma Matter.rain_sky {k} (hm : Matter j g U a T)
    (hk : 20 ≤ k) (hl : k ≤ 10*j) {h : Tensor} (hh : Good (Cloak.power a) k h) :
    ∃ B, (phaseGauge 2 1).mem B ∧ IsPhase 2 ↑(k-5) B ∧
      (∀ y, B (shore y) = 0) ∧
      (∀ x p, x ≠ 0 → p ≠ 0 →
        transport (met g) (power a • B) x p = dForceLight g U h x p) ∧
      rain a T h = dStressOf g U h (power a • B) := by
  have hs := hm.sky k hk hl _ hh
  have e : power a • (Cloak.power a).peel h = h :=
    (Cloak.power a).peel.symm_apply_apply h
  simp only [shore_tx]
  rw [e] at hs
  exact hs

structure Price (a : ℝ) (T : Tensor → Tensor) (b : Bool) (d cost : ℝ) : Prop where
  bound : ∀ h, Good (Cloak.power a) 20 h → Good (Cloak.power a) 0 (rain a T h) →
    (side b).Keeps h →
      (side b).Keeps (rain a T h) ∧
      ∀ m, crate ((side b).hood d a) 0 (jet h) m →
        crate ((side b).hood d a) 0 (rain a T h) (cost * m)

structure Wet (j : ℕ) (g : Tensor) (U : Light) : Prop where
  van : ∀ a T, Matter j g U a T → ∀ h, Good (Cloak.power a) (3*j) h →
    ∀ k, k ≤ j+8 → launch.Van (k+2) h → launch.Van (k+1) (rain a T h)
  price : ∀ b, ∀ᶠ d in atTop, ∃ cost, ∀ᶠ a in atTop,
    ∀ T, Matter j g U a T → Price a T b d cost

namespace Sky

open MeasureTheory Bichar
open scoped FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {x : X} {p : Y} {k : ℕ} {C : ℝ} {h : Tensor}

lemma shell_le : shell ⊆ momentumShell :=
  Set.preimage_mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))

lemma in_shell (hu : IsPhase 2 1 U) (hx : x ≠ 0) : InShell 1 U x :=
  ⟨fun _ _ hp => eq_zero_off_shell (by decide) (hu.profile _) (fun h => hp (shell_le h)),
    fun _ _ => hu.contDiffAt hx⟩

/-! ## Bounds on coefficients, source and stress -/

abbrev State := Data1 4 G × (X × Y)
def state (g : Tensor) (x : X) (p : Y) : State := (jet g x, dir x, p)

def law (s : State) : (X × Y) × (ℝ × ℝ) :=
  let m := EAlg.mat s.1.1
  let d i := EAlg.mat (s.1.2 i)
  ((tang m s.2.2, turn m d s.2.2), rate m d s.2.1 s.2.2, gain m d s.2.2)

def laws (s : State) :=
  (law s, fderiv ℝ law s, kernelTen s.1.1 s.2.2, dKernelTen s.1.1 s.2.2)

lemma cd_law {s : State} (hs : Sliced (EAlg.mat s.1.1)) (hp : s.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ law s := by
  have hm : ContDiffAt ℝ ∞ (fun t : State => EAlg.mat t.1.1) s :=
    EAlg.mat.contDiff.contDiffAt.comp s contDiffAt_fst.fst
  have hd : ContDiffAt ℝ ∞ (fun t : State => fun i => EAlg.mat (t.1.2 i)) s :=
    contDiffAt_pi.mpr fun i =>
      EAlg.mat.contDiff.contDiffAt.comp s (contDiffAt_pi.mp contDiffAt_fst.snd i)
  have hq : ContDiffAt ℝ ∞ (fun t : State => t.2.2) s := contDiffAt_snd.snd
  exact ((contDiffAt_tang hm hq hs hp).prodMk (cd_turn hm hd hq hs hp)).prodMk
    ((cd_rate hm hd contDiffAt_snd.fst hq hs hp).prodMk (cd_gain hm hd hq hs hp))

lemma ct_laws {s : State} (hs : Sliced (EAlg.mat s.1.1)) (hp : s.2.2 ≠ 0) :
    ContinuousAt laws s := by
  have hm : ContDiffAt ℝ ∞ (fun t : State => dKernelTen t.1.1 t.2.2) s :=
    ContDiffAt.fderiv (x₀ := s) (m := ∞) (g := fun t => t.1.1) (f := fun t z => kernelTen z t.2.2)
      (cd_kernelTen contDiffAt_snd contDiffAt_fst.snd.snd hs le_rfl)
      contDiffAt_fst.fst (by simp)
  have hb := cd_kernelTen (x := s) contDiffAt_fst.fst contDiffAt_snd.snd hs le_rfl
  have hc := cd_law hs hp
  exact (hc.prodMk ((hc.fderiv_right (by simp)).prodMk
    ((cd_kernelTen contDiffAt_fst.fst contDiffAt_snd.snd hs le_rfl).prodMk hm))).continuousAt

structure Halo (g : Tensor) (U : Light) (C : ℝ) : Prop where
  big : 1 ≤ C
  ground : Ground 2 g
  sky : PhaseBall 2 1 U C
  laws {x : X} {p : Y} : x ≠ 0 → p ∈ momentumShell → ‖Sky.laws (state g x p)‖ ≤ C

lemma halo (w : World j g U) : ∃ C, Halo g U C := by
  have hj := w.hi
  have hg := w.ground
  obtain ⟨K,hK,hk,h⟩ := hg.tl
  obtain ⟨D,hD⟩ := (hg.field.slope (s := 1)).tame.bdd
  obtain ⟨L,hL⟩ := (Tame.dir (n := 4) (k := 1)).bdd
  have hc := (hK.prod (isCompact_closedBall (0 : Fin 4 → G) D)).prod
    ((isCompact_closedBall (0 : X) L).prod compact_shell)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := laws) fun s hs =>
    (ct_laws (s := s) (hk _ hs.1.1) (ne_shell hs.2.2)).continuousWithinAt
  obtain ⟨r,hr⟩ := w.sky
  exact ⟨max 1 (max M r), le_max_left .., hg.down,
    phaseGauge_valid.mono (hr.of_le (by omega)) ((le_max_right ..).trans (le_max_right ..)),
    fun {x p} hx hp => (hM (state g x p) ⟨⟨h _ hx, mem_closedBall_zero_iff.mpr (hD x)⟩,
      mem_closedBall_zero_iff.mpr (hL x), hp⟩).trans ((le_max_left ..).trans (le_max_right ..))⟩

lemma Halo.nn (w : Halo g U C) : 0 ≤ C := zero_le_one.trans w.big

lemma Halo.reg (w : Halo g U C) (hx : x ≠ 0) : Regular (met g) x :=
  ⟨EAlg.mat.contDiff.contDiffAt.comp x (by simpa using w.ground.field.cd hx),
    (eventually_ne_nhds hx).mono fun _ => w.ground.sliced⟩

def v (g : Tensor) (x : X) (p : Y) := tang (met g x) p
def t (g : Tensor) (x : X) := turn (met g x) (Gas.jet (met g) x)
def q (g : Tensor) (x : X) := rate (met g x) (Gas.jet (met g) x) (dir x)
def r (g : Tensor) (x : X) := gain (met g x) (Gas.jet (met g) x)

lemma law_eq (hg : DF g x) :
    law (state g x p) = ((v g x p, t g x p), q g x p, r g x p) := by
  have e : Gas.jet (met g) x = fun i => EAlg.mat ((jet g x).2 i) :=
    funext fun _ => D_map hg _
  rw [t,q,r,e]
  rfl

lemma Halo.info (w : Halo g U C) (hx : x ≠ 0) (hp : p ∈ momentumShell) :
    ‖v g x p‖ ≤ C ∧ |q g x p| ≤ C ∧ |r g x p| ≤ C := by
  have h := (norm_fst_le _).trans (w.laws hx hp)
  change ‖law _‖ ≤ C at h
  rw [law_eq w.ground.field.d] at h
  simp only [Prod.norm_def, max_le_iff] at h
  exact ⟨h.1.1,h.2⟩

def grad (U : Light) (x : X) (p : Y) : (X × Y) →L[ℝ] ℝ :=
  (fderiv ℝ (Function.uncurry U) (x,p)).comp
    ((rad x • ContinuousLinearMap.id ℝ X).prodMap (.id ℝ Y))

lemma Halo.grad_bound (w : Halo g U C) (hx : x ≠ 0) (p : Y) :
    ‖grad U x p‖ ≤ C := by
  let L := (rad x • ContinuousLinearMap.id ℝ X).prodMap (.id ℝ Y)
  have e : L (dir x,p) = (x,p) := Prod.ext (rad_smul_dir _) rfl
  have hd : DifferentiableAt ℝ (Function.uncurry U) (L (dir x,p)) := by
    rw [e]
    exact (w.sky.isPhase.contDiffAt hx).differentiableAt (by simp)
  have h : ‖fderiv ℝ (Function.uncurry U ∘ L) (dir x,p)‖ ≤ C :=
    (fderiv_le_jnorm le_rfl).trans (w.sky.bound hx)
  rw [fderiv_comp _ hd L.differentiableAt, e, L.fderiv] at h
  exact h

lemma transport_eq (hg : DF g x) :
    transport (met g) U x p = grad U x p (law (state g x p)).1 -
      (law (state g x p)).2.1 * U x p := by rw [law_eq hg]; rfl

lemma state_deriv (hg : DF g x) (hh : DF h x) :
    HasDerivAt (fun s : ℝ => state (g + s • h) x p) (jet h x, 0) 0 := by
  have e (s : ℝ) : jet (s • h) x = s • jet h x :=
    Prod.ext rfl (funext fun _ => D_map hh (s • ContinuousLinearMap.id ℝ G))
  simp_rw [state, jet_add hg (fun hx => (hh hx).const_smul _), e]
  exact HasDerivAt.prodMk
    (by simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (jet h x)).const_add (jet g x))
    (hasDerivAt_const ..)

lemma Halo.force_shell (w : Halo g U C) (hh : DF h x)
    (hx : x ≠ 0) (hp : p ∈ momentumShell) :
    |dForceLight g U h x p| ≤ 2*C^2 * ‖jet h x‖ := by
  rw [dForceLight_apply _ _ _ hx (ne_shell hp), abs_neg]
  have hm (s : ℝ) : DF (g + s • h) x :=
    fun hy => (w.ground.field.d (by decide) hy).add ((hh hy).const_smul s)
  simp_rw [transport_eq (hm _)]
  let f := fderiv ℝ law (state g x p)
  have hd : HasDerivAt (fun s : ℝ => law (state (g + s • h) x p)) (f (jet h x, 0)) 0 := by
    have hf : HasFDerivAt law f (state g x p) :=
      ((cd_law (s := state g x p) (w.ground.sliced hx) (ne_shell hp)).differentiableAt
        (by simp)).hasFDerivAt
    have hi : HasFDerivAt law f (state (g + (0:ℝ) • h) x p) := by simpa using hf
    exact hi.comp_hasDerivAt 0 (state_deriv w.ground.field.d hh)
  let fst := ContinuousLinearMap.fst ℝ (X × Y) (ℝ × ℝ)
  let snd := ContinuousLinearMap.snd ℝ (X × Y) (ℝ × ℝ)
  have ha : HasDerivAt (fun s : ℝ => grad U x p (law (state (g + s • h) x p)).1)
      (grad U x p (f (jet h x, 0)).1) 0 :=
    ((grad U x p).comp fst).hasFDerivAt.comp_hasDerivAt 0 hd
  have hb : HasDerivAt (fun s : ℝ => (law (state (g + s • h) x p)).2.1)
      (f (jet h x, 0)).2.1 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp snd).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [(ha.fun_sub (hb.mul_const _)).deriv]
  have hl : ‖f‖ ≤ C :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (w.laws hx hp))
  have hz : ‖f (jet h x, 0)‖ ≤ C * ‖jet h x‖ := by
    simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] using
      f.le_of_opNorm_le hl (jet h x, 0)
  rw [show 2*C^2 * ‖jet h x‖ = C * (C*‖jet h x‖) + (C*‖jet h x‖) * C by rarith]
  refine (norm_sub_le _ _).trans (add_le_add (((grad U x p).le_opNorm _).trans
    (mul_le_mul (w.grad_bound hx p) ((norm_fst_le _).trans hz) (norm_nonneg _) w.nn)) ?_)
  rw [norm_mul]
  exact mul_le_mul ((norm_fst_le _).trans ((norm_snd_le _).trans hz))
    w.sky.abs_le (norm_nonneg _) (mul_nonneg w.nn (norm_nonneg _))

lemma Halo.force (w : Halo g U C) (hh : DF h x) (hx : x ≠ 0) (hp : p ≠ 0) :
    |dForceLight g U h x p| ≤ 2*C^2 * ‖jet h x‖ := by
  by_cases e : p ∈ momentumShell
  · exact w.force_shell hh hx e
  have hi := in_shell (by simpa using w.sky.isPhase : IsPhase 2 1 U) hx
  have hz (m : Met) : transport m U x p = 0 := by
    rw [transport, (hi.out_near e x).fderiv_eq, fderiv_const_apply, hi.out x p e]
    simp
  simp only [dForceLight_apply _ _ _ hx hp, hz, deriv_const', neg_zero, abs_zero]
  positivity

variable {B : Light}

def size := volume.real momentumShell
lemma size_nn : 0 ≤ size := measureReal_nonneg

def fog (B : Light) (x : X) := ∫ p in momentumShell, |B x p|

lemma const_int (a : ℝ) : IntegrableOn (fun _ => a) momentumShell :=
  integrableOn_const compact_shell.measure_lt_top.ne

lemma Halo.stress (w : Halo g U C) (hx : x ≠ 0) (hb : InShell 1 B x) (h : Tensor) :
    ‖dStressOf g U h B x‖ ≤ C * fog B x + size * C^2 * ‖h x‖ := by
  have hu := in_shell (by simpa using w.sky.isPhase : IsPhase 2 1 U) hx
  have hi := hb.integrable.abs.integrableOn (s := momentumShell)
  rw [dStressOf_apply _ _ _ _ hx,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := momentumShell)
      (fun p hp => by rw [hu.out x p hp, hb.out x p hp, zero_smul, zero_smul, add_zero])]
  unfold fog size
  rw [mul_assoc (volume.real _), ← smul_eq_mul (volume.real _), ← setIntegral_const,
    ← integral_const_mul, ← integral_add (hi.const_mul _) (const_int _)]
  apply norm_integral_le_of_norm_le ((hi.const_mul C).add (const_int _))
  filter_upwards [ae_restrict_mem compact_shell.measurableSet] with p hp
  have hz := (norm_snd_le _).trans ((norm_snd_le _).trans (w.laws hx hp))
  have hk : ‖kernelTen (g x) p‖ ≤ C := (norm_fst_le _).trans hz
  have hd : ‖dKernelTen (g x) p‖ ≤ C := (norm_snd_le _).trans hz
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  · rw [norm_smul, sq, mul_assoc]
    exact mul_le_mul w.sky.abs_le (ContinuousLinearMap.le_of_opNorm_le _ hd _) (norm_nonneg _) w.nn

def mist (B : Light) (x : X) := ∫ p, B x p ^ 2

lemma square (h : InShell 1 B x) : InShell 1 (fun x p => B x p ^ 2) x :=
  ⟨fun y p hp => by rw [h.out y p hp]; simp, fun p _ => (h.cd p).pow _⟩

lemma fog_sq (h : InShell 1 B x) : fog B x ^ 2 ≤ size * mist B x := by
  have he (t : ℝ) : 0 ≤ size * (t*t) + (2*fog B x)*t + mist B x := by
    have hi := (h.integrable.abs.integrableOn (s := momentumShell)).const_mul (2*t)
    rw [mist, ← (square h).restrict x, size, ← smul_eq_mul, ← setIntegral_const,
      mul_right_comm 2, fog, ← integral_const_mul, ← integral_add (const_int _) hi,
      ← integral_add ?_ (square h).integrable.integrableOn]
    apply integral_nonneg
    intro p
    change 0 ≤ t*t + 2*t*|B x p| + B x p ^ 2
    rw [← sq_abs (B x p)]
    rarith [sq_nonneg (t + |B x p|)]
    exact (const_int _).add hi
  have hd := discrim_le_zero he
  unfold discrim at hd
  rarith [hd]

/-! ## Propagation of vanishing at launch -/

open Axis

lemma cross_van {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : Axis E} {f q : E → ℝ} {v : E → E}
    (hf : a.Cd k f) (hz : ∀ y ∈ a.s, a.t y = 0 → f y = 0)
    (hv : ∀ y ∈ a.s, ContinuousAt v y) (ht : ∀ y ∈ a.s, a.t (v y) ≠ 0)
    (hq : a.Van 0 q)
    (hs : a.Van k (fun y => fderiv ℝ f y (v y) - q y * f y)) :
    a.Van k f := by
  induction k with
  | zero => exact hf.v
  | succ k ih =>
    have h := ih hf.low hs.low
    let P : E →L[ℝ] E := .id ℝ E - a.t.smulRight a.u
    have d (z : E) : a.Van k (der (P z) f) := h.tan hf (by
      change a.t (z - a.t z • a.u) = 0
      simp [a.unit])
    have dp : a.Van k (fun y => fderiv ℝ f y (P (v y))) := by
      let b := Module.finBasis ℝ E
      have hc (i) : a.Van 0 (fun y => b.coord i (v y)) :=
        van_ct (fun y hy =>
          (b.coord i).toContinuousLinearMap.continuous.continuousAt.comp (hv y hy))
      refine (Van.sum (fun i => (d (b i)).scale (hc i))).eq fun y _ => ?_
      conv_rhs => rw [← b.sum_repr (v y)]
      simp only [map_sum, map_smul]
      rfl
    have hi : a.Van 0 (fun y => (a.t (v y))⁻¹) :=
      van_ct (fun y hy => (a.t.continuous.continuousAt.comp (hv y hy)).inv₀ (ht y hy))
    apply primitive hf.low hz
    refine (((hs.low.add (h.scale hq)).sub dp).scale hi).eq fun y hy => ?_
    change _ • (_ - fderiv ℝ f y (v y - a.t (v y) • a.u)) = _
    rw [smul_eq_mul (q y), sub_add_cancel, map_sub, sub_sub_cancel, map_smul,
      inv_smul_smul₀ (ht y hy)]
    rfl

def axis : Axis (X × Y) where
  t := launch.t.comp (.fst ℝ _ _)
  u := (launch.u, 0)
  unit := launch.unit
  s := launch.s ×ˢ ({0}ᶜ)
  op := launch.op.prod isOpen_compl_singleton

lemma fog_van
    (hv : axis.Van k (Function.uncurry B)) : launch.Van k (fog B) := by
  intro x hx hz
  let t y := |launch.t y| ^ k
  have ht (y) : 0 ≤ t y := pow_nonneg (abs_nonneg _) _
  have e : ∃ C ≥ 0, ∀ᶠ y in 𝓝 x, ∀ p ∈ momentumShell, ‖B y p‖ ≤ C * t y := by
    refine compact_shell.induction_on ?_ ?_ ?_ ?_
    · exact ⟨0,le_rfl, by simp⟩
    · rintro _ _ h ⟨C,hC,hi⟩
      exact ⟨C,hC,hi.mono fun _ hy p hp => hy p (h hp)⟩
    · rintro _ _ ⟨c,hc,i⟩ ⟨d,_,j⟩
      refine ⟨max c d, hc.trans (le_max_left ..), ?_⟩
      filter_upwards [i,j] with y hi hj p hp
      rcases hp with h|h
      · exact (hi p h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (ht y))
      · exact (hj p h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (ht y))
    · intro p hp
      obtain ⟨c,hc,hi⟩ := hv (x,p) ⟨hx,ne_shell hp⟩ hz
      rw [nhds_prod_eq] at hi
      obtain ⟨s,hs,u,hu,h⟩ := mem_prod_iff.mp hi
      exact ⟨u,mem_nhdsWithin_of_mem_nhds hu,c,hc,mem_of_superset hs
        (fun y hy p hp => h (a := (y,p)) ⟨hy,hp⟩)⟩
  obtain ⟨c,hc,i⟩ := e
  refine ⟨_, mul_nonneg size_nn hc, i.mono fun y hy => ?_⟩
  rw [mul_assoc, size, ← smul_eq_mul, ← setIntegral_const]
  refine norm_integral_le_of_norm_le (const_int _) ?_
  filter_upwards [ae_restrict_mem compact_shell.measurableSet] with p hp
  simpa using hy p hp

def strip (L : Cloak 4) (B : Light) : Light := fun x p => Real.exp (-L.p x) * B x p

structure Beam (g : Tensor) (U : Light) (a : ℝ) (h : Tensor) (B : Light) : Prop where
  df {x : X} : DF h x
  shell {x : X} : x ≠ 0 → InShell 1 B x
  trace {x : X} : x 0 = 0 → ∀ p, B x p = 0
  tr {x : X} {p : Y} : x ≠ 0 → p ≠ 0 →
    transport (met g) B x p = dForceLight g U h x p
  bd (L : Cloak 4) : L.Same (Cloak.power a) → ∃ C, ∀ x p, |strip L B x p| ≤ C

lemma beam (hm : Matter j g U a T) (hk : 20 ≤ k) (hl : k ≤ 10*j)
    (hh : Good (Cloak.power a) k h) :
    ∃ B, Beam g U a h B ∧ rain a T h = dStressOf g U h B ∧
      axis.Cd (k-5) (Function.uncurry B) := by
  obtain ⟨v,⟨D,hd⟩,hc,hz,tr,e⟩ := Matter.rain_sky hm hk hl hh
  let P : Cloak 4 := Cloak.power a
  let B := power a • v
  have he (x) (p) : B x p = Real.exp (P.p x) * v x p := rfl
  refine ⟨B, ⟨hh.d, ?_, ?_, fun hx hp => tr _ _ hx hp, ?_⟩, e, ?_⟩
  · intro x hx
    have h1 : ContDiffAt ℝ 1 P.p x := by simpa using P.cd (k := 1) hx
    exact (in_shell (by simpa using hd.1 : IsPhase 2 1 v) hx).smul
      (a := fun y _ => Real.exp (P.p y))
      (fun p _ => (h1.comp (x,p) contDiffAt_fst).exp)
  · intro x ht p
    rw [he, ← shore_land ht, hz, Pi.zero_apply, mul_zero]
  · intro L hL
    obtain ⟨A,hA⟩ := (hL.symm.ratio (k := 0)).bdd
    refine ⟨A*D, fun x p => ?_⟩
    rw [strip, he, ← mul_assoc, ← Real.exp_add, add_comm, ← sub_eq_add_neg, abs_mul]
    exact mul_le_mul (hA x) (PhaseBall.abs_le hd) (abs_nonneg _)
      ((abs_nonneg _).trans (hA x))
  · exact fun z hz => ((P.cd hz.1).exp.comp z contDiffAt_fst).mul (hc.contDiffAt (p := z.2) hz.1)

lemma Halo.cd (w : Halo g U C) (hx : x ≠ 0) (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (fun z : X × Y =>
      ((v g z.1 z.2, t g z.1 z.2), q g z.1 z.2, r g z.1 z.2)) (x,p) := by
  have hj : ContDiffAt ℝ 1 (jet g) x := by
    simpa using (w.ground.field.jet (s := 1)).cd hx
  have hs : ContDiffAt ℝ 1 (Function.uncurry (state g)) (x,p) :=
    (hj.comp (x,p) contDiffAt_fst).prodMk
      (((contDiffAt_dir hx).comp (x,p) contDiffAt_fst).prodMk contDiffAt_snd)
  have hc := cd_law (s := state g x p) (w.ground.sliced hx) hp
  exact ((hc.of_le (by simp)).comp (x,p) hs).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (law_eq w.ground.field.d).symm)

lemma Halo.van (w : Halo g U C) (b : Beam g U a h B)
    (hb : axis.Cd k (Function.uncurry B))
    (hj : launch.Van k (jet h)) :
    launch.Van k (dStressOf g U h B) := by
  have ht : axis.Van k (Function.uncurry B) := by
    let V (z : X × Y) := (rad z.1 • v g z.1 z.2, t g z.1 z.2)
    refine cross_van (v := V) (q := Function.uncurry (q g))
      hb (fun _ _ hz => b.trace hz _) ?_ ?_
      (van_ct (fun _ hz => (w.cd hz.1 hz.2).snd.fst.continuousAt)) ?_
    · intro z hz
      have hc := (w.cd hz.1 hz.2).fst.continuousAt
      exact ((continuous_rad.comp continuous_fst).continuousAt.smul hc.fst).prodMk_nhds hc.snd
    · intro z hz
      change rad z.1 * tang _ _ 0 ≠ 0
      rw [tang_time, mul_one]
      exact rad_eq_zero.not.mpr hz.1
    · have he : axis.Van k (fun z => jet h z.1) := by
        intro z hz hz'
        obtain ⟨D,hd,i⟩ := hj z.1 hz.1 hz'
        exact ⟨D,hd,continuousAt_fst.eventually i⟩
      refine he.bound (D := 2*C^2) (by positivity) (fun z hz => ?_)
      change |transport (met g) B z.1 z.2| ≤ _
      rw [b.tr hz.1 hz.2]
      exact w.force b.df hz.1 hz.2
  have hh : launch.Van k h := hj.mono (fun x _ => norm_fst_le (jet h x))
  exact (((fog_van ht).scale (.const C)).add (hh.norm.scale (.const (size*C^2)))).mono
    (fun _ hx => (w.stress hx (b.shell hx) h).trans (le_abs_self _))

/-! ## Momentum-integrated balance identity

Adapt the zeroth moment identity for Liouville transport (Hamilton field
on all momenta) to our transport on directions. The difference between the
vector fields, after scaling, is a momentum-radial field with coefficient
`gain` homogeneous of degree zero. Its divergence contributes the dimension
term below.
-/

variable {f : Light}

/-- Corrected phase derivative whose integral in p gives divergence of the
zeroth moment. -/
def drift (g : Tensor) (f : Light) (x : X) (p : Y) :=
  fderiv ℝ (Function.uncurry f) (x,p) (rad x • v g x p, t g x p) -
    3 * (r g x p * f x p)

def current (g : Tensor) (f : Light) (i : Fin 4) (x : X) :=
  ∫ p, v g x p i * f x p

def radialTerm (f : Light) (x : X) (p : Y) := 3 * f x p + fderiv ℝ (f x) p p

lemma radial_int (hf : InShell 1 f x) :
    Integrable (radialTerm f x) ∧ ∫ p, radialTerm f x p = 0 := by
  have hs (i : Fin 3) : InShell 1 (fun y p => p i * f y p) x :=
    hf.smul (a := fun _ p => p i) (fun _ _ => contDiffAt_pi.mp contDiffAt_snd i)
  have e : radialTerm f x = (fun p => ∑ i, pd i (fun z => z i * f x z) p) := by
    funext p
    have hi (i : Fin 3) : DifferentiableAt ℝ (fun z : Y => z i) p :=
      (ContinuousLinearMap.proj i : Y →L[ℝ] ℝ).differentiableAt
    simp only [radialTerm, fderiv_apply_eq_sum_pd,
      pd_fun_mul (hi _) hf.right.contDiffAt.differentiableAt_one,
      pd_proj, ↓reduceIte, one_mul, Finset.sum_add_distrib]
    norm_num
  have hi (i) := (hs i).integrable_pd_right i
  rw [e, integral_finsetSum _ (fun i _ => hi i)]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i),
    Finset.sum_eq_zero (fun i _ => (hs i).integral_pd i)⟩

lemma chain_radial (hf : InShell 1 f x)
    (hw : InShell 1 (fun y p => r g y p * f y p) x) (p : Y) :
    fderiv ℝ (fun z => r g x z * f x z) p p =
      r g x p * fderiv ℝ (Function.uncurry f) (x,p) (0,p) := by
  have hp : HasDerivAt (fun s : ℝ => s • p) p 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const p
  have ha := pathDiff hw.right.contDiffAt.differentiableAt_one hp
  have hb := pathDiff₂ (hf.cd _).differentiableAt_one (hasDerivAt_const _ x) hp
  rw [one_smul] at ha hb
  exact ha.unique ((hb.const_mul _).congr_of_eventuallyEq
    ((lt_mem_nhds zero_lt_one).mono fun _ hs => congrArg (· * _) (gain_smul _ _ p hs)))

lemma Halo.moment (w : Halo g U C) (hx : x ≠ 0) (hf : InShell 1 f x) :
    Integrable (drift g f x) ∧
    ∑ i, rpd i (Sky.current g f i) x = ∫ p, drift g f x p := by
  have hw : InShell 1 (fun y p => r g y p * f y p) x :=
    hf.smul (a := r g) fun _ hp => (w.cd hx hp).snd.snd
  obtain ⟨hw',h0⟩ := radial_int hw
  have hg := w.reg hx
  obtain ⟨hl,he⟩ := continuity_identity hg hf
  have e : drift g f x =ᵐ[volume] fun p =>
      rad x * liouville (met g) f x p - radialTerm (fun y p => r g y p * f y p) x p := by
    filter_upwards [show ∀ᵐ p : Y, p ≠ 0 by simp [ae_iff]] with p hp
    rw [drift, radialTerm, chain_radial hf hw p, liouville,
      sub_add_eq_sub_sub_swap, sub_left_inj, ← smul_eq_mul (rad x), ← smul_eq_mul (r g x p),
      ← map_smul, ← map_smul, ← map_sub, Prod.smul_mk, Prod.smul_mk,
      Prod.mk_sub_mk, smul_zero, sub_zero, ← push_jet
        (hg.cd.differentiableAt (by decide)) hg.sliced_near hp]
    rfl
  refine ⟨((hl.const_mul _).sub hw').congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_sub (hl.const_mul _) hw', h0, sub_zero,
    integral_const_mul, ← he, Finset.mul_sum]
  rfl

/-! ## Half-space energy estimate -/

variable {b : Bool} {L : Cloak 4}

lemma sign_norm (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

lemma Beam.strip_shell (hB : Beam g U a h B) (L : Cloak 4) (hx : x ≠ 0) :
    InShell 1 (strip L B) x :=
  (hB.shell hx).smul (a := fun x _ => Real.exp (-L.p x)) fun p _ =>
    (((by simpa using L.cd (k := 1) hx : ContDiffAt ℝ 1 L.p x).comp
      (x,p) contDiffAt_fst).neg.exp)

lemma Beam.strip_zero (hB : Beam g U a h B) (L : Cloak 4) (hx : x 0 = 0) (p : Y) :
    strip L B x p = 0 := by rw [strip, hB.trace hx, mul_zero]

lemma mist_nn (B : Light) (x : X) : 0 ≤ mist B x := integral_nonneg fun _ => sq_nonneg _

lemma Beam.mist_zero (hB : Beam g U a h B) (L : Cloak 4) (hx : x 0 = 0) :
    mist (strip L B) x = 0 := by simp [mist,hB.strip_zero L hx]

lemma Beam.mist_cd (hB : Beam g U a h B) (L : Cloak 4) :
    IsCd 1 (mist (strip L B)) :=
  ⟨hB.mist_zero L rfl, fun hx => (square (hB.strip_shell L hx)).cd_integral (by simp)⟩

lemma Beam.mist_hot (hB : Beam g U a h B) (he : L.Same (Cloak.power a)) :
    Hot (mist (strip L B)) := by
  obtain ⟨C,hC⟩ := hB.bd L he
  refine ⟨(hB.mist_cd L).down, mist_nn _, size * C^2, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx,(hB.mist_cd L).at_zero]
    exact mul_nonneg size_nn (sq_nonneg _)
  have hs := square (hB.strip_shell L hx)
  rw [mist, ← hs.restrict x, size, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono hs.integrable.integrableOn (const_int _) fun p =>
    sq_le_sq' (abs_le.mp (hC x p)).1 (abs_le.mp (hC x p)).2

def fee (C : ℝ) := 2 * C^2 * size
def toll (C : ℝ) := 2 * (size * C^2)^2
lemma fee_nn (C : ℝ) : 0 ≤ fee C := mul_nonneg (by positivity) size_nn
lemma toll_nn (C : ℝ) : 0 ≤ toll C := mul_nonneg (by positivity) (sq_nonneg _)

lemma Halo.stress_sq (w : Halo g U C) (hB : Beam g U a h B)
    (L : Cloak 4) (hx : x ≠ 0) :
    ‖L.peel (dStressOf g U h B) x‖^2 ≤ fee C * mist (strip L B) x +
      toll C * ‖L.peel (jet h) x‖^2 := by
  have e : L.peel (dStressOf g U h B) x = dStressOf g U (L.peel h) (strip L B) x := by
    rw [Cloak.peel_apply, dStressOf_apply _ _ _ _ hx, dStressOf_apply _ _ _ _ hx,
      ← integral_smul]
    simp only [smul_add, strip, Cloak.peel_apply, map_smul, smul_smul, mul_comm (U x _)]
  rw [e, fee, toll]
  have hs := hB.strip_shell L hx
  have hb := pow_le_pow_left₀ (norm_nonneg _) (w.stress hx hs (L.peel h)) 2
  refine le_trans hb ?_
  have hn : ‖L.peel h x‖ ≤ ‖L.peel (jet h) x‖ := norm_fst_le (L.peel (jet h) x)
  rarith [sq_nonneg (C * fog (strip L B) x - size * C^2 * ‖L.peel h x‖),
    sq_nonneg C * fog_sq hs,
    sq_nonneg (size * C^2) * (pow_le_pow_left₀ (norm_nonneg _) hn 2)]

def flux (g : Tensor) (b : Bool) (f : Light) (i : Fin 4) : X → ℝ :=
  sign b • current g (fun y p => f y p ^ 2) i

lemma Halo.flux_cd (w : Halo g U C) (hB : Beam g U a h B)
    (b : Bool) (L : Cloak 4) (i : Fin 4) : IsCd 1 (flux g b (strip L B) i) := by
  apply IsCd.const_smul
  refine ⟨by simp [current,hB.strip_zero L (x := 0) rfl], fun {x} hx => ?_⟩
  exact ((square (hB.strip_shell L hx)).smul (a := fun y p => v g y p i)
    (fun _ hp => contDiffAt_pi.mp (w.cd hx hp).fst.fst i)).cd_integral (by simp)

lemma Halo.flux_bound (w : Halo g U C) (hB : Beam g U a h B)
    (b : Bool) (L : Cloak 4) (i : Fin 4) (x : X) :
    |flux g b (strip L B) i x| ≤ C * mist (strip L B) x := by
  by_cases hx : x = 0
  · rw [hx,(w.flux_cd hB b L i).at_zero,(hB.mist_cd L).at_zero,mul_zero,abs_zero]
  have hs := hB.strip_shell L hx
  rw [flux, Pi.smul_apply, smul_eq_mul, abs_mul, sign_norm, one_mul, current, mist,
    ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((square hs).integrable.const_mul _) ?_
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ momentumShell
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ i).trans (w.info hx hp).1) (sq_nonneg _)
  · simp [hs.out _ _ hp]

lemma quiet {m J : X → ℝ} (hm : IsCd 1 m) (hn : ∀ y, 0 ≤ m y)
    (hj : IsCd 1 J) (hb : ∀ y, |J y| ≤ C * m y)
    (hx : x ≠ 0) (hz : m x = 0) (i : Fin 4) : rpd i J x = 0 := by
  have hz' : J x = 0 := by simpa [hz] using hb x
  have hl : IsLocalMin m x := Eventually.of_forall fun y => (le_of_eq hz).trans (hn y)
  have hk : IsLocalMin (fun y => C * m y - J y) x := by
    apply Eventually.of_forall
    intro y
    change _ - _ ≤ _ - _
    rw [hz,hz',mul_zero,sub_zero]
    exact sub_nonneg.mpr (abs_le.mp (hb y)).2
  have hm' := (hm.contDiffAt hx).differentiableAt_one
  have he := hk.fderiv_eq_zero
  rw [fderiv_fun_sub (hm'.const_mul C) (hj.contDiffAt hx).differentiableAt_one,
    fderiv_const_mul hm', hl.fderiv_eq_zero, smul_zero, sub_eq_zero] at he
  simp [rpd,pd,← he]

def damp (g : Tensor) (L : Cloak 4) (x : X) (p : Y) :=
  fderiv ℝ L.p x (rad x • v g x p)

def Warm (g : Tensor) (L : Cloak 4) (b : Bool) (D : ℝ) : Prop :=
  ∀ x, x ≠ 0 → 0 < (side b).lat x → ∀ p ∈ momentumShell, D ≤ sign b * damp g L x p

lemma Halo.warm (w : Halo g U C) (b : Bool) (D : ℝ) :
    ∀ᶠ d in atTop, ∀ᶠ a in atTop, Warm g ((side b).hood d a) b D := by
  filter_upwards [(slack_tends.mul_const (2*C)).eventually
    (gt_mem_nhds (by rw [zero_mul]; norm_num : 0*(2*C) < 1/2))] with d hd
  obtain ⟨S,hS⟩ := ((side b).safe_tame d (k := 0)).bdd
  filter_upwards [eventually_ge_atTop (2 * |D| * S), eventually_ge_atTop 0]
    with a ha ha0 x hx hl p hp
  have e : damp g ((side b).hood d a) x p = a * (v g x p ⬝ᵥ (side b).aim d x) := by
    rw [damp, fderiv_apply_eq_sum_pd, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm a, ← (side b).hood_D d a i x hl.le]
    exact mul_right_comm _ _ _ |>.trans (mul_comm _ _)
  have vt : v g x p 0 = 1 := tang_time ..
  rw [e, Reach.aim, side_e b hx, dotProduct_smul, dotProduct_add, dotProduct_smul,
    dotProduct_single, vt, one_mul, dotProduct_smul]
  simp only [smul_eq_mul,mul_one]
  have hr : rad (v g x p) ≤ 2*C := by
    apply (rad_le _).trans
    norm_num
    exact mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) (w.info hx hp).1
      (norm_nonneg _) (by norm_num)
  have hi : |sign b * (slack d * (v g x p ⬝ᵥ dir x))| ≤ 1/2 := by
    rw [abs_mul,sign_norm,one_mul,abs_mul,abs_of_pos (slack_pos _)]
    refine le_trans ?_ (le_of_lt hd)
    refine mul_le_mul_of_nonneg_left ((abs_dotProduct_le _ _).trans ?_) (slack_pos _).le
    rwa [rad_dir hx,mul_one]
  have he : sign b * sign b = 1 := by cases b <;> simp [sign]
  rw [mul_left_comm a, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (safe_pos ..)]
  have hs : D * safe d ((side b).lat x) ≤ |D| * S :=
    mul_le_mul (le_abs_self _) ((le_abs_self _).trans (hS x)) (safe_pos ..).le (abs_nonneg _)
  rarith [hs,ha,ha0 * (abs_le.mp hi).1, ha0 * (ge_of_eq he)]

lemma Beam.energy (hB : Beam g U a h B)
    (L : Cloak 4) (hx : x ≠ 0) (hp : p ≠ 0) :
    drift g (fun y z => strip L B y z ^ 2) x p =
      (2*q g x p - 3*r g x p - 2*damp g L x p) * (strip L B x p)^2 +
      2 * strip L B x p * strip L (dForceLight g U h) x p := by
  have hd : fderiv ℝ (Function.uncurry B) (x,p) (rad x • v g x p,t g x p) =
      dForceLight g U h x p + q g x p * B x p :=
    sub_eq_iff_eq_add.mp (hB.tr hx hp)
  obtain ⟨y,rfl,hy⟩ := exists_curve x (rad x • v g x p)
  obtain ⟨z,rfl,hz⟩ := exists_curve p (t g (y 0) p)
  have hb := pathDiff₂ ((hB.shell hx).cd _).differentiableAt_one hy hz
  rw [hd] at hb
  have hs := pathDiff₂ ((square (hB.strip_shell L hx)).cd _).differentiableAt_one hy hz
  have hl := pathDiff (L.dp hx) hy
  rw [drift, hs.unique ((hl.neg.exp.fun_mul hb).pow 2)]
  norm_num [strip,damp]
  rarith

variable {θ : ℝ}

def fuel (C θ : ℝ) := (5*C + θ + 1)/2
def rateCost (C : ℝ) := (2*C^2)^2

lemma cost_nn (C : ℝ) : 0 ≤ rateCost C := sq_nonneg _

lemma Halo.loss (w : Halo g U C) (hB : Beam g U a h B)
    (hd : Warm g L b (fuel C θ))
    (hx : x ≠ 0) (hl : 0 < (side b).lat x) (hp : p ∈ momentumShell) :
    sign b * drift g (fun y z => strip L B y z ^ 2) x p +
      θ * strip L B x p ^ 2 ≤ rateCost C * ‖L.peel (jet h) x‖^2 := by
  have hg : sign b * (2*q g x p - 3*r g x p - 2*damp g L x p) + θ ≤ -1 := by
    obtain ⟨_,hq,hr⟩ := w.info hx hp
    have hb {z : ℝ} (hz : |z| ≤ C) : |sign b * z| ≤ C := by
      rw [abs_mul,sign_norm,one_mul]; exact hz
    have he := hd x hx hl p hp
    unfold fuel at he
    rarith [he,(abs_le.mp (hb hq)).2,(abs_le.mp (hb hr)).1]
  let F := strip L (dForceLight g U h) x p
  have hf : (sign b * F)^2 ≤ rateCost C * ‖L.peel (jet h) x‖^2 := by
    rw [rateCost, ← mul_pow, ← sq_abs (sign b * F)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [abs_mul,sign_norm,one_mul,Cloak.peel_apply,norm_smul,mul_left_comm]
    unfold F
    rw [strip,abs_mul]
    exact mul_le_mul_of_nonneg_left (w.force hB.df hx (ne_shell hp)) (abs_nonneg _)
  rw [hB.energy L hx (ne_shell hp)]
  unfold F at hf
  rarith [hg * sq_nonneg (strip L B x p), hf,
    sq_nonneg (strip L B x p - sign b * strip L (dForceLight g U h) x p)]

lemma Halo.loss_int (w : Halo g U C) (hB : Beam g U a h B)
    (hd : Warm g L b (fuel C θ)) (hx : x ≠ 0) (hl : 0 < (side b).lat x) :
    ∑ i, rpd i (flux g b (strip L B) i) x + θ * mist (strip L B) x ≤
      size * rateCost C * ‖L.peel (jet h) x‖^2 := by
  let f y z := strip L B y z ^ 2
  have hs : InShell 1 f x := square (hB.strip_shell L hx)
  obtain ⟨hi,he⟩ := w.moment hx hs
  have ez (p) (hp : p ∉ momentumShell) : drift g f x p = 0 := by
    rw [drift, (hs.out_near hp x).fderiv_eq, fderiv_const_apply, hs.out x p hp]; simp
  simp only [flux, rpd_const_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  change _ + θ * (∫ p, f x p) ≤ _
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero ez, ← hs.restrict x,
    ← integral_const_mul, ← integral_const_mul, mul_assoc, size,
    ← smul_eq_mul (volume.real _), ← setIntegral_const]
  have ha := (hi.integrableOn (s := momentumShell)).const_mul (sign b)
  have hb := (hs.integrable.integrableOn (s := momentumShell)).const_mul θ
  rw [← integral_add ha hb]
  apply integral_mono_ae (ha.add hb) (const_int _)
  filter_upwards [ae_restrict_mem compact_shell.measurableSet] with p hp
  exact w.loss hB hd hx hl hp

lemma Halo.mist_est (w : Halo g U C) (hb : Balance 4 C θ 1)
    (hB : Beam g U a h B) (he : L.Same (Cloak.power a))
    (hd : Warm g L b (fuel C θ))
    {u : X → ℝ} (hu : Hot u)
    (hna : ∀ x, x ≠ 0 → 0 < (side b).lat x → ‖L.peel (jet h) x‖^2 ≤ u x)
    {R : ℝ} (hr : ∀ i, slot i u ≤ R) :
    ∀ i, slot i ((side b).part (mist (strip L B))) ≤ size * rateCost C * R := by
  have hz (x : X) (_ : x ≠ 0) (hl : (side b).lat x = 0) :=
    hB.mist_zero L ((side_zero b).mp hl)
  have hm := hB.mist_hot he
  have hi := w.flux_cd hB b L
  have hj := w.flux_bound hB b L
  have hc := mul_nonneg size_nn (cost_nn C)
  intro i
  rw [← one_mul (slot _ _)]
  refine hb.half (side b) hm hz (hu.cd.const_smul (size * rateCost C))
    (fun x => mul_nonneg hc (hu.nn x)) _ hi hj ?_ ?_ ?_ i
  · intro n x hx hl
    exact quiet (hB.mist_cd L) hm.nn (hi n) (hj n) hx (hz x hx hl)
  · exact fun x hx hl => (w.loss_int hB hd hx hl).trans
      (mul_le_mul_of_nonneg_left (hna x hx hl) hc)
  · intro n
    rw [slot_smul]
    exact mul_le_mul_of_nonneg_left (hr n) hc

lemma Beam.hot (hB : Beam g U a h B) (he : L.Same (Cloak.power a)) (b : Bool) :
    Hot ((side b).part (mist (strip L B))) :=
  (side b).hot (hB.mist_hot he) (fun _ _ hz => hB.mist_zero L ((side_zero b).mp hz))

lemma Halo.keeps (w : Halo g U C) (hb : Balance 4 C θ 1)
    (hB : Beam g U a h B) (he : L.Same (Cloak.power a))
    (hd : Warm g L (!b) (fuel C θ)) (hs : (side b).Keeps h) :
    (side b).Keeps (dStressOf g U h B) := by
  have eq (x : X) : 0 < (side (!b)).lat x ↔ (side b).lat x < 0 := by
    cases b <;> simp [side, sign]
  have hz (x : X) (hl : (side b).lat x < 0) : L.peel (jet h) x = 0 :=
    L.peel_ker.mpr (Prod.ext (hs x hl) (funext fun i => hs.D i x hl))
  have hu : Hot (0 : X → ℝ) := ⟨.zero, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  have hi := w.mist_est hb hB he hd hu
    (fun x _ hl => by rw [hz x ((eq x).mp hl)]; simp)
    (R := 0) (fun i => by rw [slot,smul_zero,cInt_zero])
  simp only [mul_zero] at hi
  intro x hl
  by_cases hx : x = 0
  · simp [hx]
  have hm := (hB.hot he (!b)).eq_zero hi x
  rw [Reach.part, ite_eq_left ((eq x).mpr hl)] at hm
  have ht := w.stress_sq hB L hx
  rw [hm,hz x hl] at ht
  apply L.peel_ker.mp
  simpa using ht

def cost (C : ℝ) :=
  √(fee C * (size * rateCost C) + toll C) * frameCost (Data1 4 G)

lemma Halo.bill (w : Halo g U C) (hb : Balance 4 C θ 1)
    (hB : Beam g U a h B) (he : L.Same (Cloak.power a))
    (hd : Warm g L b (fuel C θ))
    (hs : (side b).Keeps (dStressOf g U h B))
    (hj : Good L 0 (jet h)) (hh : Good L 0 (dStressOf g U h B))
    {m : ℝ} (hj' : crate L 0 (jet h) m) :
    crate L 0 (dStressOf g U h B) (cost C * m) := by
  rw [crate_ball, sob_zero] at hj' ⊢
  have hu := (Good.plain.mpr hj).hot
  have hm := w.mist_est hb hB he hd hu (fun _ _ _ => le_rfl) hj'.cInt_l2
  have ht := (Good.plain.mpr hh).isCd.down
  have ha := ((hB.hot he b).cd.const_smul (fee C))
  have hc := hu.cd.const_smul (toll C)
  refine loc_of_cInt_l2 ht
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (frameCost_nonneg _)) hj'.nonneg) (fun i => ?_)
  refine (slot_mono i ht.norm_sq (ha.add hc) ?_).trans ?_
  · intro x hx
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply, smul_eq_mul,smul_eq_mul, Reach.part]
    rcases lt_trichotomy 0 ((side b).lat x) with hl|hl|hl
    · rw [ite_eq_left hl]
      exact w.stress_sq hB L hx
    · rw [ite_eq_right (not_lt_of_ge hl.symm.le), ← hB.mist_zero L ((side_zero b).mp hl.symm)]
      exact w.stress_sq hB L hx
    · rw [ite_eq_right (not_lt_of_ge hl.le), mul_zero, zero_add, L.peel_ker.mpr (hs x hl), norm_zero]
      simpa using mul_nonneg (toll_nn C) (sq_nonneg ‖L.peel (jet h) x‖)
  · have hn := add_nonneg (mul_nonneg (fee_nn C) (mul_nonneg size_nn (cost_nn C))) (toll_nn C)
    rw [slot_add _ ha hc, slot_smul,slot_smul,cost,mul_assoc _ _ m,mul_pow,Real.sq_sqrt hn,
      add_mul, mul_assoc (fee C)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm i) (fee_nn C))
      (mul_le_mul_of_nonneg_left (hj'.cInt_l2 i) (toll_nn C))

end Sky

open Sky in
theorem World.wet (h : World j g U) : Wet j g U := by
  have hj := h.hi
  obtain ⟨C,w⟩ := halo h
  constructor
  · intro a T hm v hv k hk hl
    obtain ⟨B,hB,e,hc⟩ := beam hm (by omega) (by omega) hv
    rw [e]
    exact w.van hB hc.low (hl.jet hv.low)
  · intro b
    obtain ⟨θ,hb⟩ := balance 4 C 1 w.nn zero_lt_one
    filter_upwards [w.warm b (fuel C θ), w.warm (!b) (fuel C θ)] with d h1 h2
    refine ⟨cost C, ?_⟩
    filter_upwards [h1,h2] with a hp hn T hm
    constructor
    intro v hv hr hs
    obtain ⟨B,hB,e,_⟩ := beam hm le_rfl (by omega) hv
    rw [e] at hr ⊢
    have ht := w.keeps hb hB ((side (!b)).same d a) hn hs
    have he := (side b).same d a
    exact ⟨ht, fun _ => w.bill hb hB he hp ht (hv.jet.same he.symm) (hr.same he.symm)⟩

end

/-!
# Completing the causal solver

For PRS I.G.3. Also proves the twisted vacuum variant by Cesàro
averaging. We conjugate the linearized operator by the weight, making
it equivariant, and use pointwise compactness in high cylinder balls.
-/

section

open Filter Cyl
open scoped ContDiff Topology FastInstances
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Render

variable {g : Tensor} {j : ℕ} {a : ℝ}

namespace Turning
open SmoothBranching.Extensions

def op (g : Tensor) (a : ℝ) (v : Tensor) : Tensor :=
  (Cloak.power a).peel (gravLin g ((Cloak.power a).peel.symm v))

lemma op_eq (g : Tensor) (a : ℝ) (v F : Tensor) :
    op g a v = F ↔ gravLin g (power a • v) = power a • F :=
  (Cloak.power a).peel.eq_symm_apply.symm

variable {v : Tensor}

lemma lift_recenter (a : ℝ) (p : ℤ) (h : v 0 = 0) :
    recenter p ((Cloak.power a).peel.symm v) =
      Real.exp (a * shift p) • (Cloak.power a).peel.symm (recenter p v) := by
  funext x
  simp only [recenter_apply, Cloak.lift_apply, Cloak.power_p, Pi.smul_apply]
  by_cases hx : x = 0
  · simp [hx, h]
  rw [ell_dy hx, mul_add, add_comm, Real.exp_add, mul_smul]

lemma lift_cd (a : ℝ) (h : IsCd 2 v) : IsCd 2 ((Cloak.power a).peel.symm v) :=
  ⟨(Cloak.lift_ker _).mpr h.at_zero, fun hx =>
    ((Cloak.power a).cd hx).exp.smul (h.contDiffAt hx)⟩

lemma op_zero (g : Tensor) (a : ℝ) (v : Tensor) : op g a v 0 = 0 :=
  (Cloak.peel_ker _).mpr (gravLin_at_zero ..)

lemma period {p : ℕ} (h : Echo p g) (a : ℝ) : PeriodOp 2 p (op g a) where
  at_zero _ := op_zero ..
  congr _ _ _ he := by
    rw [op, op, Cloak.peel_apply, Cloak.peel_apply]
    refine congrArg (_ • ·) (gravLin_congr (.refl ..) ?_)
    filter_upwards [he] with x hx
    rw [Cloak.lift_apply, Cloak.lift_apply, hx]
  map_add hf hg := by
    rw [op, op, op, map_add, (gravLin_linear _).add (lift_cd a hf) (lift_cd a hg), map_add]
  map_smul r _ := by rw [op, op, map_smul, (gravLin_linear _).smul, map_smul]
  comm {v} hv := by
    have e (u : Tensor) :
        gravLin (recenter p g) (recenter p u) = recenter p (gravLin g u) :=
      gravLin_dilate (a := 2 ^ (p : ℤ)) (by positivity) g u
    rw [(echo_iff_recenter _ _).mp h] at e
    apply (Cloak.power a).peel.symm.injective
    rw [op, LinearEquiv.symm_apply_apply]
    apply smul_right_injective _ (Real.exp_pos (a * shift p)).ne'
    dsimp only
    rw [← (gravLin_linear _).smul, ← lift_recenter a p hv.at_zero, e,
      ← lift_recenter a p (op_zero ..), op, LinearEquiv.symm_apply_apply]

lemma rj2_limit {ι : Type} {l : Filter ι} {f : ι → Tensor} {x : V 4}
    (h : TendsCAt 2 l f v x) :
    Tendsto (fun i => rj2 (f i) x) l (𝓝 (rj2 v x)) := by
  have hp (b : Fin 4) : TendsCAt 1 l (fun i => pd b (f i)) (pd b v) x :=
    (h.fderiv_right le_rfl).clm_apply tendsCAt_fixed
  have hq (b c : Fin 4) : TendsCAt 0 l (fun i => pd b (pd c (f i))) (pd b (pd c v)) x :=
    ((hp c).fderiv_right le_rfl).clm_apply tendsCAt_fixed
  have hx : Tendsto (fun i => (i,x)) l (l ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact ((h.tendsto.comp hx).prodMk_nhds
    ((tendsto_pi_nhds.mpr fun b => (hp b).tendsto.comp hx).const_smul (rad x))).prodMk_nhds
      ((tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun c =>
        (hq b c).tendsto.comp hx).const_smul (rad x ^ 2))

lemma op_limit (g : Tensor) (a : ℝ) {ι : Type} {l : Filter ι} {f : ι → Tensor}
    (h : TendsCOn 2 l f v ({0}ᶜ)) : Tendsto (fun i => op g a (f i)) l (𝓝 (op g a v)) := by
  refine tendsto_pi_nhds.mpr (fun x => ?_)
  by_cases hx : x = 0
  · simp only [hx, op_zero]
    exact tendsto_const_nhds
  have e : TendsCAt 2 l (fun i => (Cloak.power a).peel.symm (f i))
      ((Cloak.power a).peel.symm v) x := by
    have hp : ContDiffAt ℝ 2 (Cloak.power a).p x := (Cloak.power a).cd (k := 2) hx
    exact hp.exp.tendsCAt.smul (h x hx)
  simp only [op, Cloak.peel_apply, gravLin, puncture_eq _ hx]
  exact (((fderiv ℝ (EAlg.ein 0) (rj2 g x)).continuous.tendsto _).comp (rj2_limit e)).const_smul _

/-- Twisted shifts of a solution are solutions. Take Cesàro averages
to enforce the twist condition itself. -/
def avg (p : ℕ) (z : Circle) (u : Fin 2 → Tensor) (n : ℕ) :=
  (n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, twShift p z m u

variable {p : ℕ} {z : Circle} {u F : Fin 2 → Tensor} {r : ℝ} {n : ℕ}

lemma avg_eq (hg : Echo p g) (hu : ∀ i, IsCd 2 (u i))
    (hf : Twists p z F) (he : ∀ i, op g a (u i) = F i)
    (hn : 0 < n) (i : Fin 2) : op g a (avg p z u n i) = F i := by
  have ho := period hg a
  have hc (m : ℕ) (_ : m ∈ Finset.range n) := isCd_twShift p z m hu i
  have h : (fun i => op g a (u i)) = F := funext he
  rw [avg, Pi.smul_apply, Finset.sum_apply, ho.map_smul _ (IsCd.sum hc), ho.map_sum hc]
  simp only [ho.map_twShift hu, h, hf.fixed, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]

lemma avg_ball (p : ℕ) (z : Circle) (hu : ∀ i, CdBall j (u i) r)
    (hn : 0 < n) (i : Fin 2) : CdBall j (avg p z u n i) (2*r) := by
  have h := (cdGauge_valid j).sum
    (fun (m : ℕ) (_ : m ∈ Finset.range n) => cdBall_twShift p z m hu i)
  rw [avg, Pi.smul_apply, Finset.sum_apply]
  have e := (cdGauge_valid j).smul (n : ℝ)⁻¹ h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_of_pos (by positivity),
    inv_mul_cancel_left₀ (by positivity)] at e
  exact e

lemma val_bound (h : CdBall j v r) (x : V 4) : ‖v x‖ ≤ r := by
  by_cases hx : x = 0
  · rw [hx, h.isCd.at_zero, norm_zero]
    exact h.nonneg
  exact (norm_le_cnorm j v x).trans (h.bound hx)

lemma avg_limit_twist (hu : ∀ i, CdBall j (u i) r) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {w : Fin 2 → Tensor} (hw : Tendsto (avg p z u) l (𝓝 w)) : Twists p z w := by
  rw [twists_iff_fixed, ← sub_eq_zero]
  have ht : Tendsto (fun n => twShift p z 1 (avg p z u n)) l (𝓝 (twShift p z 1 w)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun x => ?_
    simp only [twShift_def, recenter_apply]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_cscale tendsto_const_nhds hw) i) _
  refine tendsto_nhds_unique (ht.sub hw) ?_
  have e (n : ℕ) : twShift p z 1 (avg p z u n) - avg p z u n =
      (n : ℝ)⁻¹ • (twShift p z n u - twShift p z 0 u) := by
    rw [avg, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (_ • ·) ?_
    simpa only [← twShift_add, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_comm (1 : ℤ)]
      using Finset.sum_range_sub (fun m => twShift p z m u) n
  simp only [e]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun x => ?_
  rw [Pi.zero_apply, Pi.zero_apply]
  refine squeeze_zero_norm (a := fun n : ℕ => (n : ℝ)⁻¹ * (2*r + 2*r)) (fun n => ?_) ?_
  · rw [Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    exact add_le_add (val_bound (cdBall_twShift p z n hu i) x)
      (val_bound (cdBall_twShift p z 0 hu i) x)
  · simpa only [zero_mul] using! ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hl)
      |>.inv_tendsto_atTop.mul_const (2*r + 2*r)

lemma compact {f : ℕ → Tensor} {l : Ultrafilter ℕ}
    (hf : ∀ᶠ n in (l : Filter ℕ), CdBall (j+1) (f n) r) :
    ∃ w, Tendsto f l (𝓝 w) ∧ TendsCOn j l f w ({0}ᶜ) ∧ (cdGauge j).mem w := by
  have hx (x : V 4) : ∃ v, Tendsto (fun n => f n x) l (𝓝 v) := by
    obtain ⟨v,_,h⟩ := (isCompact_closedBall 0 r).ultrafilter_le_nhds
      (l.map fun n => f n x) (le_principal_iff.mpr (show ∀ᶠ n in (l : Filter ℕ), _ from
        hf.mono (fun _ h => mem_closedBall_zero_iff.mpr (val_bound h x))))
    exact ⟨v,h⟩
  choose w hw using hx
  have ht := tendsto_pi_nhds.mpr hw
  have hc := cd_ascoli ht hf
  refine ⟨w,ht,hc,r,cdBall_of_tendsCOn hc ?_ (hf.mono (fun _ h => h.lower (by omega)))⟩
  exact tendsto_nhds_unique_of_eventuallyEq (hw 0) tendsto_const_nhds
    (hf.mono fun _ h => h.isCd.at_zero)

theorem enforce (hj : 2 ≤ j) (hg : Echo p g) (hf : Twists p z F)
    (hs : ∀ i, ∃ v, (cdGauge (j+1)).mem v ∧ op g a v = F i) :
    ∃ w, Twists p z w ∧ (∀ i, (cdGauge j).mem (w i)) ∧ ∀ i, op g a (w i) = F i := by
  choose u hu he using hs
  choose r hr using hu
  have hb (i) : CdBall (j+1) (u i) (Finset.univ.sup' Finset.univ_nonempty r) :=
    (hr i).mono (Finset.le_sup' r (Finset.mem_univ i))
  have hc (i) : IsCd 2 (u i) :=
    (hb i).isCd.of_le (by exact_mod_cast Nat.le_succ_of_le hj)
  have hp : ∀ᶠ n : ℕ in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), 0 < n :=
    (eventually_gt_atTop 0).filter_mono (Ultrafilter.of_le _)
  choose w hw ht hm using fun i => compact (hp.mono fun _ hn => avg_ball p z hb hn i)
  refine ⟨w, avg_limit_twist hb (Ultrafilter.of_le _) (tendsto_pi_nhds.mpr hw), hm, fun i => ?_⟩
  have hi := op_limit g a (fun x hx => (ht i x hx).of_le (by exact_mod_cast hj))
  exact tendsto_nhds_unique_of_eventuallyEq hi tendsto_const_nhds
    (hp.mono fun _ hn => avg_eq hg hc hf he hn i)

end Turning

/-! ## Vacuum -/

open Render.Gas Micro

lemma vacuum_matter [Gravity.API] (hg : Ground 3 g) (hv : grav g = 0) : Matter j g 0 a 0 where
  add _ _ _ _ := (add_zero _).symm
  ward h hh := by
    have hc : IsCd 3 (power a • h) := by
      simpa only [Nat.cast_ofNat] using!
        ((Good.lift (L := Cloak.power a) hh).low (l := 3)).isCd
    have hb := Gravity.API.bianchi_lin hg.good (by simpa using hg.field.isCd) hc
    rw [hv, (divertLin_linear_right _ _).map_zero, add_zero] at hb
    rw [Pi.zero_apply, smul_zero, sub_zero]
    exact hb
  sky _ _ _ _ _ := by
    refine ⟨0, ⟨_, phaseGauge_valid.zero⟩, .zero, fun _ => rfl, ?_, ?_⟩
    · intro x p hx hp
      rw [smul_zero, dForceLight_zero]
      exact (SolWith.zero g).forced x p hx hp
    · rw [Pi.zero_apply, smul_zero, smul_zero, dStressOf_zero]
  gain _ _ _ := ⟨_, ((loc_valid _).op (loc_valid _)).zero⟩

/-! ## Stress feedback on the reduced variable -/

local notation "X" => V 4
local notation "Y" => V 3
local notation "G" => EAlg.Ten ℝ

def spray (g : Tensor) (a : ℝ) (T : Tensor → Tensor) (u : Tensor) :=
  rain a T (shoot (metricSlot g) u)

variable {U : Light} {T : Tensor → Tensor} {u v : Tensor} {k : ℕ}

lemma Matter.rain_add (hm : Matter j g U a T)
    (hu : Good (Cloak.power a) 20 u) (hv : Good (Cloak.power a) 20 v) :
    rain a T (u + v) = rain a T u + rain a T v := by
  rw [rain, rain, rain, map_add, hm.add _ _ hu hv, map_add]

lemma Matter.spray_add (hm : Matter j g U a T) (hg : Ground 20 g)
    (hu : Good (Cloak.power a) 20 u) (hv : Good (Cloak.power a) 20 v) :
    spray g a T (u + v) = spray g a T u + spray g a T v := by
  rw [spray, map_add]
  exact hm.rain_add (hu.shoot hg.slot) (hv.shoot hg.slot)

lemma Matter.spray_sub (hm : Matter j g U a T) (hg : Ground 20 g)
    (hu : Good (Cloak.power a) 20 u) (hv : Good (Cloak.power a) 20 v) :
    spray g a T (u - v) = spray g a T u - spray g a T v := by
  rw [eq_sub_iff_add_eq]
  exact (hm.spray_add hg (hu.sub hv) hv).symm.trans
    (congrArg (spray g a T) (sub_add_cancel u v))

lemma Matter.rain_link (hm : Matter j g U a T) (hk : j ≤ k) (hle : k ≤ 10*j) :
    Link (crate (Cloak.power a) (k+1)) (crate (Cloak.power a) (k+1/1000)) (rain a T) := by
  obtain ⟨D,hD,h⟩ := hm.gain k hk hle
  refine ⟨D,hD,fun _ _ hu => ?_⟩
  rw [crate_ball, rain, LinearEquiv.apply_symm_apply]
  exact h (crate_ball.mp hu)

lemma Matter.rain_good (hm : Matter j g U a T)
    (hk : j ≤ k) (hle : k+4 ≤ 10*j)
    (hu : Good (Cloak.power a) (k+4) u) :
    Good (Cloak.power a) k (rain a T u) :=
  of_crate (by push_cast; rarith)
    ((hm.rain_link (k := k+3) (by omega) (by omega)).mem (hu.crateMem (by push_cast; rarith)))

lemma Matter.spray_good (hm : Matter j g U a T) (hg : Ground (10*j) g)
    (hk : j ≤ k) (hle : k+4 ≤ 10*j)
    (hu : Good (Cloak.power a) (k+4) u) :
    Good (Cloak.power a) k (spray g a T u) :=
  hm.rain_good hk hle (hu.shoot (hg.down hle).slot)

/-! ## Launch coefficient

Across weights and choices of feedback/alignment, the stress on the
launch surface is a fixed zeroth-order map. Recover its regularity and
additivity by probing the solved gas system on weighted-constant fields.
-/

def inscribe (g : Tensor) (U : Light) (y : Y) (z : G) :=
  dStressOf g U (fun x => metricSlot g x z) 0 (shore y)

lemma inscribe_zero (z : G) : inscribe g U 0 z = 0 := by simp [inscribe]

lemma inscribe_scale (g : Tensor) (U : Light) (y : Y) (c : ℝ) (z : G) :
    inscribe g U y (c • z) = c • inscribe g U y z := by
  by_cases h : y = 0
  · rw [h, inscribe_zero, inscribe_zero, smul_zero]
  simp only [inscribe, dStressOf_apply _ _ _ _ (shore_ne h), Pi.zero_apply,
    zero_smul, zero_add, map_smul, ← MeasureTheory.integral_smul]
  exact congrArg _ (funext fun _ => smul_comm _ c _)

lemma Matter.inscribed (hm : Matter j g U a T) (hg : Ground 20 g) (hj : 200 ≤ j)
    (hu : Good (Cloak.power a) 20 u) (y : Y) :
    spray g a T u (shore y) = inscribe g U y (u (shore y)) := by
  obtain ⟨B, _, _, hb, _, he⟩ := hm.rain_sky le_rfl (by omega) (hu.shoot hg.slot)
  rw [spray, he, inscribe]
  by_cases hy : shore y = 0
  · simp [hy]
  have hv : (power a • B) (shore y) = 0 := by
    change power a (shore y) • B (shore y) = 0
    rw [hb, smul_zero]
  rw [dStressOf_apply _ _ _ _ hy, dStressOf_apply _ _ _ _ hy, hv]
  rfl

lemma Matter.form (hm : Matter j g U a T) (hg : Ground (10*j) g) (hj : 200 ≤ j) :
    Form (9*j+3) (inscribe g U) := by
  let L : Cloak 4 := Cloak.power a
  let w (z : G) := L.peel.symm (puncture (fun _ => z))
  have hw (z : G) : Good L (9*j+3+4) (w z) := Good.lift (Tame.const z)
  have e (y : Y) (z : G) :
      inscribe g U y z = L.peel (spray g a T (w z)) (shore y) := by
    rw [L.peel_apply, hm.inscribed hg.down hj (hw z).low]
    by_cases hy : y = 0
    · rw [hy, inscribe_zero, inscribe_zero, smul_zero]
    dsimp only [w]
    rw [L.lift_apply, puncture_eq _ (shore_ne hy), inscribe_scale, Real.exp_neg,
      inv_smul_smul₀ (Real.exp_pos _).ne']
  refine ⟨?_, inscribe_scale g U, fun z =>
    (hm.spray_good hg (by omega) (by omega) (hw z)).peel.trace.congr
      (fun y _ => (e y z).symm)⟩
  intro y z v
  have hv : w (z+v) = w z + w v := by
    dsimp only [w]
    rw [← map_add]
    exact congrArg _ (puncture_ext (by simp) (fun x hx => by
      rw [Pi.add_apply, puncture_eq _ hx, puncture_eq _ hx]))
  rw [e, e y z, e y v, hv, hm.spray_add hg.down (hw z).low (hw v).low, map_add, Pi.add_apply]

/-! ## Solving on one side

Here we actually need the fractional gain, to run the feedback argument.
For this qualitative gain estimate, equivalent weights are interchangeable.
-/

variable [DilationAPI] [TorBoxAPI] {L : Cloak 4}

lemma Cloak.Same.crate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Cloak 4} (h : L.Same M)
    {s : ℝ} (hs : SobProd 4 k s s) :
    Link (crate L s) (crate M s) (id : (X → E) → _) := by
  obtain ⟨D,hD,hb⟩ := h.ratio.mult (.lsmul ℝ ℝ (E := E)) hs
  refine ⟨D,hD, fun _ _ hf => ?_⟩
  rw [crate_ball, M.peel_M L]
  exact hb (crate_ball.mp hf)

omit [DilationAPI] [TorBoxAPI] in
private lemma sob_prod (hj : 200 ≤ j) (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 2 * j) :
    SobProd 4 (10*j : ℕ) s s := by
  have hj' : (200 : ℝ) ≤ j := by exact_mod_cast hj
  left
  push_cast
  exact ⟨by positivity, by rarith [hj', h], le_rfl, by rarith [hj']⟩

lemma Matter.spray_gain (hm : Matter j g U a T) (hg : Ground (10*j) g)
    (hj : 200 ≤ j) (hl : L.Same (Cloak.power a)) :
    ∃ t > ((j+8 : ℕ) : ℝ), Link (crate L (↑(j+8) + 1)) (crate L t) (spray g a T) := by
  have hj' : (200 : ℝ) ≤ j := by exact_mod_cast hj
  have hin := sob_prod hj (↑(j+8) + 1) (by positivity) (by push_cast; rarith [hj'])
  have hout := sob_prod hj (↑(j+8) + 1/1000) (by positivity) (by push_cast; rarith [hj'])
  have ha := ((hl.symm.crate hout).comp
    (hm.rain_link (k := j+8) (by omega) (by omega))).comp (hl.crate hin)
  obtain ⟨D,hD,hs⟩ := hg.slot.sends hin
  exact ⟨_, by rarith, ha.comp (f := shoot (metricSlot g)) ⟨D,hD,fun _ _ => hs L⟩⟩

lemma Wet.load (hw : Wet j g U) (h : World j g U) (b : Bool) :
    ∀ᶠ d in atTop, ∃ cost, ∀ᶠ a in atTop, ∀ T, Matter j g U a T →
      Wave.Load (side b) ((side b).hood d a) (j+8) (j+5) cost (spray g a T) := by
  have hj := h.hi
  have hg := h.ground
  have hjf := ((hg.down (l := 3+1)).slot.jetForm)
  have hs : SobProd 4 (↑(3 : ℕ)) 0 0 := by left; norm_num
  obtain ⟨D,_,hd⟩ := hjf.coeff.sends hs
  filter_upwards [hw.price b] with d hrate
  obtain ⟨C,hc⟩ := hrate
  refine ⟨C*D, ?_⟩
  filter_upwards [hc] with a ha T hm
  have he := (side b).same d a
  let L := (side b).hood d a
  have hbound (u : Tensor) (hu : Good L (j+5) u) (hs : (side b).Keeps u) :=
    (ha T hm).bound _
      (((hu.same he).shoot (hg.down (l := j+5)).slot).low)
      ((hm.spray_good hg (k := j+1) (by omega) (by omega) (hu.same he)).low) (hs.shoot _)
  refine ⟨fun hu hv => hm.spray_sub hg.down (hu.same he).low (hv.same he).low,
    fun hu hs => (hbound _ hu hs).1, hm.spray_gain hg hj he, ?_⟩
  intro u m hu hs hu'
  have ej : jet (shoot (metricSlot g) u) =
      shoot (fun x => model (jetForm (metricSlot g) x)) (jet u) :=
    funext fun _ => (jet_app hg.slot.d hu.d).trans (hjf.eval _ _).symm
  rw [mul_assoc]
  exact (hbound u hu hs).2 _ (ej.symm ▸ hd _ hu')

lemma Wet.side_solve (hw : Wet j g U) (h : World j g U) (b : Bool) :
    ∀ᶠ a in atTop, ∀ T, Matter j g U a T → ∀ f, Good (Cloak.power a) (j+8) f →
      (side b).Keeps f → ∃ u, Good (Cloak.power a) (j+5) u ∧ (side b).Keeps u ∧
        (reduced g).op u - spray g a T u = f := by
  have hj := h.hi
  have hg := h.ground
  have hf := (hg.down (l := j+8+2)).sound.float (s := j+5)
    (hg.time _ rfl b) (by push_cast; rarith) (by omega)
  obtain ⟨d,hd,C,hc⟩ := (hf.and (hw.load h b)).exists
  filter_upwards [hd C, hc] with a ha hb T hm f hf hs
  have he := (side b).same d a
  obtain ⟨u,hu,h'⟩ := ha _ (hb T hm) f (hf.same he.symm) hs
  exact ⟨u,hu.same he,h'⟩

lemma Wet.sprays (hw : Wet j g U) (h : World j g U) :
    ∀ᶠ a in atTop, ∀ T, Matter j g U a T →
      Spray j g (fun y => model (inscribe g U y)) a (spray g a T) := by
  have hj := h.hi
  have hg := h.ground
  filter_upwards [eventually_all.mpr (hw.side_solve h)] with a ha T hm
  refine ⟨⟨fun hu hv => hm.spray_add hg.down hu.low hv.low,
    fun _ hk _ _ hu => hm.spray_good hg hk (by omega) hu,
    fun k hk _ hu hv => hw.van a T hm _ (hu.shoot hg.slot.low) k hk (hv.act hg.slot.v),
    fun b => ha b T hm⟩, ?_, ?_⟩
  · intro u hu y _
    rw [(hm.form hg hj).eval]
    exact hm.inscribed hg.down hj hu.low y
  · intro u hu
    have hs := hm.ward _ ((hu.shoot hg.slot.low).low (l := 20))
    have e (v : Tensor) : power a • (Cloak.power a).peel v = v :=
      (Cloak.power a).peel.symm_apply_apply v
    rw [e] at hs
    exact hs

/-! ## Conclusion -/

theorem Wet.solve (hw : Wet j g U) (h : World j g U) :
    ∀ᶠ a in atTop, ∀ T, Matter j g U a T →
      ∀ F, (cdGauge (10*j)).mem F → divert g (power a • F) = 0 →
        ∃ v, (cdGauge (j+1)).mem v ∧
          gravLin g (power a • v) - power a • T v = power a • F := by
  have hj := h.hi
  have hg := h.ground
  by_cases hi : Form (9*j+3) (inscribe g U)
  · filter_upwards [hw.sprays h, hg.solve hj hi.coeff] with a ha hb T hm F hf hd
    obtain ⟨u,hu,e⟩ := hb _ (ha T hm) _ (.lift hf) hd
    set v := shoot (metricSlot g) u
    have hv : Good (Cloak.power a) (j+1) v := (hu.shoot hg.slot.low).low
    have hve : power a • (Cloak.power a).peel v = v := (Cloak.power a).peel.symm_apply_apply v
    refine ⟨_, hv, ?_⟩
    rw [hve]
    exact e
  · exact Eventually.of_forall fun _ _ hm => (hi (hm.form hg hj)).elim

theorem finish [Gravity.API] : API where
  solve {j g U} hj ht hg hu := by
    have h : World j g U := ⟨hj, ⟨ht, Good.plain.mpr hg⟩, hu⟩
    filter_upwards [h.wet.solve h] with a ha T hm F hf hd
    obtain ⟨v,hv,e⟩ := ha T hm F hf hd
    exact ⟨v, Good.plain.mp (Good.plain.mpr hv).low, e⟩
  twist {j g} hj ht hg hv := by
    have h : World j g 0 :=
      ⟨hj, ⟨ht, Good.plain.mpr hg⟩, _, phaseGauge_valid.zero⟩
    filter_upwards [h.wet.solve h] with a ha p z he F hf hc hd
    simp only [← Turning.op_eq]
    refine Turning.enforce (by omega) he hf (fun i => ?_)
    obtain ⟨v,hv,e⟩ := ha _ (vacuum_matter h.ground.down hv) (F i) (hc i) (hd i)
    rw [Pi.zero_apply, smul_zero, sub_zero] at e
    exact ⟨_,hv,(Turning.op_eq ..).mpr e⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Carve.Causal.finish

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal
