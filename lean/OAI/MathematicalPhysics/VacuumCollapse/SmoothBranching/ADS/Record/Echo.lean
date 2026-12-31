module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box.Seeds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local phase reflection

Across the timelike face we reflect the starting covector by subtracting twice
its normal component. Launch the rays with those data. Transversality
lets us solve back to the face by finite-order local inversion.
Contact gives the eikonal identity without further differential equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Box
namespace Echo
open SmoothBranching.Extensions

open Eikonal

lemma algebra {M : Mat 4 4} (s : Sliced M) {k n : V 4}
    (w : Wav M k)
    (pos : 0 < bil M⁻¹ n n) (in_ : 0 < bil M⁻¹ n k) :
    let c := -(2 * bil M⁻¹ n k / bil M⁻¹ n n)
    let r := k + c • n
    c < 0 ∧ Wav M r ∧ bil M⁻¹ n r < 0 := by
  intro c r
  have h : c < 0 := neg_lt_zero.mpr (div_pos (mul_pos (by norm_num) in_) pos)
  have a : bil M⁻¹ n r = -bil M⁻¹ n k := by
    unfold r c
    rw [bil_add_right, bil_smul_right, neg_mul, div_mul_cancel₀ _ pos.ne']
    ring
  have b : bil M⁻¹ k r = c * bil M⁻¹ n k := by
    rw [bil_add_right, w.null, zero_add, bil_smul_right, bil_comm s.isSymm.inv k]
  have z : bil M⁻¹ r r = 0 := by
    change bil M⁻¹ (k + c • n) r = _
    rw [bil_add_left, b, bil_smul_left, a, mul_neg, add_neg_cancel]
  refine ⟨h, ⟨z, ?_⟩, a.trans_lt (neg_lt_zero.mpr in_)⟩
  by_contra! o
  have future : (Cone.ofSlice M).causal (M⁻¹ *ᵥ r) :=
    s.causal_iff.mpr ⟨(s.bil_raise ..).trans_le z.le, o⟩
  exact (b.trans_lt (mul_neg_of_neg_of_pos h in_)).not_ge (w.mono s _ future)

/-- Initial data, even through the face. -/
structure Datum (N : ℕ) (g : Met) (φ : V 4 → ℝ) (r : V 4 → V 4) (x : V 4) : Prop where
  reg : Regular g x
  cg : ContDiffAt ℝ (N+3:ℕ) g x
  cp : ContDiffAt ℝ (N+2:ℕ) φ x
  cr : ContDiffAt ℝ (N+2:ℕ) r x
  wav : Wav (g x) (r x)
  hit : bil (g x)⁻¹ (grad depth x) (r x) < 0
  bond : ∃ c : ℝ, c < 0 ∧ r x = grad φ x + c • grad depth x

variable {N : ℕ} {g : Met} {φ : V 4 → ℝ} {r : V 4 → V 4} {x q : V 4}

lemma data {e : ℝ} (s : Solution g φ q)
    (out : grad depth q ⬝ᵥ direction g φ q < 0)
    (h : ∀ᶠ y in 𝓝 q, Angles e g y ∧ ContDiffAt ℝ (N+3:ℕ) g y ∧ ContDiffAt ℝ (N+3:ℕ) φ y) :
    ∃ r, ∀ᶠ x in 𝓝 q, Datum N g φ r x := by
  let a := fun x => bil (g x)⁻¹ (grad depth x) (grad depth x)
  let b := fun x => bil (g x)⁻¹ (grad depth x) (grad φ x)
  have pos : 0 < b q := by
    rw [direction, dotProduct_smul, smul_eq_mul] at out
    exact ((mul_neg_iff.mp out).resolve_left fun p =>
      (inv_neg''.mpr (wave s).neg).not_ge p.1.le).2
  have n {x} : ContDiffAt ℝ (N+2:ℕ) (grad depth) x :=
    contDiff_depth.contDiffAt.grad le_rfl
  have cd : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ (N+2:ℕ) a x ∧ ContDiffAt ℝ (N+2:ℕ) b x := by
    filter_upwards [h] with x hx
    have m := (hx.2.1.of_le (cast_le (Nat.le_succ _))).matrix_inv hx.1.sliced.det_ne
    exact ⟨m.bil n n, m.bil n (hx.2.2.grad (k := (N+2:ℕ)) le_rfl)⟩
  refine ⟨fun x => grad φ x + (-(2 * b x / a x)) • grad depth x, ?_⟩
  filter_upwards [h, cd, cd.self_of_nhds.2.continuousAt.eventually (lt_mem_nhds pos),
    s.regular.eventually, s.optical_near] with x hx cx px reg wave
  obtain ⟨neg, wav, hit⟩ := algebra hx.1.sliced ⟨wave.1, wave.2⟩ hx.1.normal px
  refine ⟨reg, hx.2.1, hx.2.2.of_le (cast_le (Nat.le_succ _)), ?_, wav, hit, _, neg, rfl⟩
  exact (hx.2.2.grad (k := (N+2:ℕ)) le_rfl).add
    ((((contDiffAt_const.mul cx.2).div cx.1 hx.1.normal.ne').neg).smul n)

lemma ift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {a : E}
    (h : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ (N+2:ℕ) f x)
    (i : Function.Injective (fderiv ℝ f a)) :
    ∃ j, (∀ᶠ x in 𝓝 a, j (f x) = x) ∧
      ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ (N+2:ℕ) j y ∧ f (j y) = y := by
  have c := h.self_of_nhds
  have v : (fderiv ℝ f a).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ f a).toLinearMap
      ⟨i, LinearMap.surjective_of_injective i⟩).toContinuousLinearEquiv, rfl⟩
  have ev : ∀ᶠ x in 𝓝 a, (fderiv ℝ f x).IsInvertible :=
    (c.continuousAt_fderiv (by simp)).eventually (ContinuousLinearEquiv.isOpen.mem_nhds v)
  obtain ⟨D, e⟩ := v
  have d : HasFDerivAt f D.toContinuousLinearMap a := by
    rw [e]
    exact (c.differentiableAt (by simp)).hasFDerivAt
  let j := c.toOpenPartialHomeomorph f d (by simp)
  have src : a ∈ j.source := c.mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt := j.map_source src
  refine ⟨j.symm, (j.open_source.eventually_mem src).mono fun _ => j.left_inv, ?_⟩
  have t : Tendsto j.symm (𝓝 (j a)) (𝓝 a) := by
    simpa only [j.left_inv src] using (j.symm.continuousAt tgt).tendsto
  change ∀ᶠ y in 𝓝 (j a), _
  filter_upwards [t.eventually ev, t.eventually h, j.open_target.eventually_mem tgt]
    with y vy cy ty
  obtain ⟨D', e'⟩ := vy
  refine ⟨j.contDiffAt_symm (f₀' := D') ty ?_ cy, j.right_inv ty⟩
  rw [e']
  exact (cy.differentiableAt (by simp)).hasFDerivAt

abbrev Panel := ℝ × V 4

/-- Duration + starting event → initial depth + final event. -/
def phase (r : V 4 → V 4) (x : V 4) : Phase := (sp x, sp (r x))

def stop (u : Panel) := u.2 0 + u.1

def send (g : Met) (r : V 4 → V 4) (u : Panel) : Panel :=
  (depth u.2, event g (u.2 0) (phase r u.2) (stop u))

lemma diag : send g r (0, x) = (depth x, x) := by
  simp only [send, stop, add_zero, event_self, phase, tx_sp]

namespace Datum

variable (d : Datum N g φ r x)
include d

lemma sl : Sliced (g x) := d.reg.sliced

lemma nonzero : sp (r x) ≠ 0 := d.wav.sp_ne d.sl

lemma cov_eq : cov g (x 0) (phase r x) = r x := by
  unfold cov
  simp only [phase, tx_sp]
  exact (d.wav.eq d.sl).symm

lemma lives : Lives g (x 0) (phase r x) (x 0) := by
  refine lives_refl ⟨?_, d.nonzero⟩
  simpa only [phase, tx_sp] using d.reg

lemma cd_phase : ContDiffAt ℝ (N+2:ℕ) (phase r) x :=
  contDiff_sp.contDiffAt.prodMk (contDiff_sp.contDiffAt.comp x d.cr)

lemma trans : grad depth x ⬝ᵥ tang (g x) (sp (r x)) ≠ 0 := by
  intro z
  refine d.hit.ne ?_
  unfold bil
  nth_rw 1 [d.wav.eq d.sl]
  rw [raise_wav d.sl d.nonzero, dotProduct_smul, z, smul_zero]

end Datum

lemma cd_start {u : Panel} : ContDiffAt ℝ (N+2:ℕ) (fun v => v.2 0) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt.comp u
    contDiffAt_snd

lemma cd_stop {u : Panel} : ContDiffAt ℝ (N+2:ℕ) stop u :=
  cd_start.add contDiffAt_fst

lemma send_regular (h : ∀ᶠ x in 𝓝 q, Datum N g φ r x) :
    ∀ᶠ u in 𝓝 (0, q), ContDiffAt ℝ (N+2:ℕ) (send g r) u ∧ Datum N g φ r u.2 ∧
      Lives g (u.2 0) (phase r u.2) (stop u) := by
  let A (u : Panel) := (u.2 0, phase r u.2, stop u)
  have c {u : Panel} (d : Datum N g φ r u.2) : ContDiffAt ℝ (N+2:ℕ) A u :=
    cd_start.prodMk ((d.cd_phase.comp u contDiffAt_snd).prodMk cd_stop)
  obtain ⟨U, hu, o, m⟩ := mem_nhds_iff.mp h
  have t : Through g U (q 0) (phase r q) (stop (0, q)) := by
    simp only [stop, add_zero]
    refine ⟨h.self_of_nhds.lives, fun z hz => ?_⟩
    rw [uIcc_self, mem_singleton_iff] at hz
    simpa only [hz, ray_self, phase, tx_sp]
  filter_upwards [(c (u := (0, q)) h.self_of_nhds).continuousAt.eventually (t.eventually o),
    (continuous_snd.tendsto _).eventually h] with u through du
  have cd : ContDiffAt ℝ (N+2:ℕ) (inputs (ray g)) (A u) :=
    through.lives.cd at_least_one (by simp) (fun z hz => (hu (through.mem z hz)).cg)
  exact ⟨(contDiff_depth.contDiffAt.comp u contDiffAt_snd).prodMk
    (cd_stop.tx (cd.comp u (c du)).fst), du, through.lives⟩

lemma rank (d : Datum N g φ r q) (dif : DifferentiableAt ℝ (send g r) (0, q)) :
    Function.Injective (fderiv ℝ (send g r) (0, q)) := by
  let D := fderiv ℝ (send g r) (0, q)
  let v := tang (g q) (sp (r q))
  have dif' : HasFDerivAt (send g r) D (0, q) := dif.hasFDerivAt
  have X (w : V 4) : D (0, w) = (grad depth q ⬝ᵥ w, w) := by
    have c := dif'.comp (f := fun x => (0, x)) q
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id q))
    have z := (diff_depth q).hasFDerivAt.prodMk (hasFDerivAt_id q)
    rw [grad_dot]
    exact DFunLike.congr_fun (c.unique (z.congr_of_eventuallyEq
      (Eventually.of_forall fun _ => diag))) w
  have Y : D (1, 0) = (0, v) := by
    apply (dif'.comp_hasDerivAt (f := fun t => (t, q)) 0
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const ..))).unique
    have b : HasDerivAt (event g (q 0) (phase r q)) v (q 0 + 0) := by
      rw [add_zero]
      simpa only [ray_self, phase, tx_sp] using! d.lives.base_deriv
    exact (hasDerivAt_const 0 (depth q)).prodMk
      ((b.scomp (h := fun t => q 0 + t) 0 ((hasDerivAt_id 0).const_add _)).congr_deriv
        (one_smul ℝ _))
  refine (injective_iff_map_eq_zero D).mpr ?_
  rintro ⟨t, w⟩ k
  rw [show (t, w) = (0, w) + t • (1, 0) by simp,
    map_add, map_smul, X, Y] at k
  change (_, w + t • v) = (0, 0) at k
  obtain ⟨a, b⟩ := Prod.mk.inj k
  change grad depth q ⬝ᵥ w + t • (0 : ℝ) = _ at a
  rw [smul_zero, add_zero] at a
  have z := congrArg (grad depth q ⬝ᵥ ·) b
  rw [dotProduct_add, a, zero_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at z
  obtain rfl := (mul_eq_zero.mp z).resolve_right d.trans
  rw [zero_smul, add_zero] at b
  exact Prod.ext rfl b

def finalCov (g : Met) (r : V 4 → V 4) (u : Panel) : V 4 :=
  cov g (stop u) (ray g (u.2 0) (phase r u.2) (stop u))

lemma contact {J : V 4 → Panel} (d : Datum N g φ r (J x).2)
    (dj : DifferentiableAt ℝ J x)
    (l : Lives g ((J x).2 0) (phase r (J x).2) (stop (J x)))
    (eq : ∀ᶠ y in 𝓝 x, send g r (J y) = (0, y)) (v : V 4) :
    grad (fun y => φ (J y).2) x ⬝ᵥ v = finalCov g r (J x) ⬝ᵥ v := by
  obtain ⟨c, rfl, dc⟩ := exists_curve x v
  have du := dj.hasFDerivAt.comp_hasDerivAt 0 dc
  have du' := dj.snd.hasFDerivAt.comp_hasDerivAt 0 dc
  let w := fderiv ℝ (fun y => (J y).2) (c 0) v
  have path : HasDerivAt (fun t => send g r (J (c t))) (0, v) 0 :=
    ((hasDerivAt_const 0 0).prodMk dc).congr_of_eventuallyEq (dc.continuousAt.eventually eq)
  have z : grad depth (J (c 0)).2 ⬝ᵥ w = 0 := by
    rw [grad_dot]
    exact ((diff_depth _).hasFDerivAt.comp_hasDerivAt 0 du').unique path.fst
  have ds := ((cd_start (N := N)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 du
  have dt := ((cd_stop (N := N)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 du
  have de := (d.cd_phase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (J (c t)).2) 0 du'
  have k := Lives.contact_curve
    (s := fun t => (J (c t)).2 0) (e := fun t => phase r (J (c t)).2)
    (t := fun t => stop (J (c t))) (x := 0) l ds de dt path.snd
  have pos := (ds.tx de.fst).unique (du'.congr_of_eventuallyEq
    (Eventually.of_forall fun _ => tx_sp _))
  obtain ⟨_, _, e⟩ := d.bond
  rw [finalCov, k, pos, d.cov_eq, e]
  change _ = (_ + _ • _) ⬝ᵥ w
  rw [add_dotProduct, smul_dotProduct, z, smul_zero, add_zero,
    grad_dot, grad_dot]
  exact DFunLike.congr_fun (fderiv_comp (f := fun y => (J y).2) (c 0)
    (d.cp.differentiableAt (by simp)) dj.snd) v

lemma solved (wall : depth q = 0) (h : ∀ᶠ x in 𝓝 q, Datum N g φ r x) :
    ∃ ψ, ∀ᶠ y in 𝓝 q, ContDiffAt ℝ (N+2:ℕ) ψ y ∧ Wav (g y) (grad ψ y) ∧
      (depth y = 0 → ψ y = φ y ∧ grad ψ y = r y) := by
  have cd := (send_regular h).mono fun _ t => t.1
  obtain ⟨j, a, b⟩ := ift cd (rank h.self_of_nhds (cd.self_of_nhds.differentiableAt (by simp)))
  rw [diag, wall] at b
  let J := fun x => j (0, x)
  have tj : Tendsto J (𝓝 q) (𝓝 (0, q)) := by
    have eq := a.self_of_nhds
    rw [diag, wall] at eq
    rw [← eq]
    exact b.self_of_nhds.1.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have t : Tendsto (fun x => (0, x)) (𝓝 q) (𝓝 ((0 : ℝ), q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  let ψ := fun x => φ (J x).2
  refine ⟨ψ, ?_⟩
  filter_upwards [tj.eventually (send_regular h), t.eventually a, (t.eventually b).eventually_nhds]
    with y hy ay ey
  obtain ⟨-, d, l⟩ := hy
  obtain ⟨cy, sy⟩ := ey.self_of_nhds
  have cj : ContDiffAt ℝ (N+2:ℕ) J y :=
    cy.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have grad_eq : grad ψ y = finalCov g r (J y) := by
    funext i
    rw [← dotProduct_single_one (grad ψ y) i, ← dotProduct_single_one (finalCov g r (J y)) i]
    exact contact (J := J) d (cj.differentiableAt (by simp)) l (ey.mono fun _ e => e.2) _
  rw [grad_eq]
  refine ⟨d.cp.comp (f := fun x => (J x).2) y cj.snd, ?_, fun w => ?_⟩
  · have evt : (send g r (J y)).2 = y := congrArg Prod.snd sy
    rw [← congrArg g evt]
    exact wav_spec l.finish.1.sliced l.finish.2
  · rw [diag, w] at ay
    change J y = _ at ay
    rw [ay] at d
    rw [show ψ y = φ (J y).2 from rfl, ay]
    refine ⟨rfl, ?_⟩
    simp only [finalCov, stop, add_zero, ray_self]
    exact d.cov_eq

lemma works : EchoWorks := by
  intro N g φ q e wall s out h
  obtain ⟨r, d⟩ := data s out h
  obtain ⟨ψ, k⟩ := solved wall d
  refine ⟨ψ, ?_, ?_⟩
  · rw [direction, (k.self_of_nhds.2.2 wall).2, dotProduct_smul]
    exact mul_pos_of_neg_of_neg (inv_neg''.mpr d.self_of_nhds.wav.neg) d.self_of_nhds.hit
  filter_upwards [k, d] with y ky dy
  refine ⟨ky.1, ky.2.1, fun w => ⟨(ky.2.2 w).1, ?_⟩⟩
  rw [(ky.2.2 w).2]
  exact dy.bond

end Echo

end Box

public theorem phases [Eikonal.API] [Lor.PathTheory] : PhaseAPI :=
  Box.phases_of_echo Box.Echo.works

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.phases

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
