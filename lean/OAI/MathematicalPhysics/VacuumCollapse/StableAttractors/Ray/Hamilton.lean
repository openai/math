module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation -- internal
public import Mathlib.LinearAlgebra.Determinant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symplectic and contact identities

`Flows.symplectic` gives the differential identity, by evolution from the infinitesimal
statement (so only C¹ flow needed). `Flows.det` is volume preservation. We use a general
bilinear form argument to get the squared identity, and continuity along the path to fix
the sign.

In the null case, homogeneous symplectic evolution preserves the tautological one-form
as well. Going to directions, it is preserved up to frequency (an inverse-cocycle factor
for unit directional input); on its kernel so is the symplectic form, with the same factor.
Finally we also allow variations in the times, using extended forms on the mass shell.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Function Set Filter Topology

section
open scoped Est

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

/-! ## Symplectic identities -/

-- begin internal

private lemma omega_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Phase n} {x v : E} {a b a' b' : Phase n}
    (h : Moves f x v a a') (k : Moves g x v b b') :
    Moves (fun x => omega (f x) (g x)) x v (omega a b) (omega a' b + omega a b') := by
  unfold omega taut
  est <;> ring

private lemma move_df {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → E} {z : F} (h : CAt 2 f z) (v w : F) :
    Moves (fun x => fderiv ℝ f x w) z v (fderiv ℝ f z w)
      (fderiv ℝ (fderiv ℝ f) z v w) := by
  have d := (h.fderiv_c le_rfl).diff1
  exact ⟨d.clm_apply (differentiableAt_const w), rfl, fderiv_eval_const d v w⟩

-- end internal

/-- Exterior derivative of the pullback of the tautological form equals the pullback of
`omega`. We need C² regularity only for the position part of the map. -/
lemma omega_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Phase n} {x : E}
    (h : CAt 1 F x) (hb : CAt 2 (fun y => (F y).1) x) :
    let α u y := taut (F y) (fderiv ℝ F y u)
    (∀ w, DifferentiableAt ℝ (α w) x) ∧
    ∀ v w, omega (fderiv ℝ F x v) (fderiv ℝ F x w) =
      fderiv ℝ (α w) x v - fderiv ℝ (α v) x w := /-impl-/ by
  intro α
  let b y := (F y).1
  change CAt 2 b x at hb
  have m (v w : E) : Moves (α w) x v (α w x)
      ((F x).2 ⬝ᵥ fderiv ℝ (fderiv ℝ b) x v w +
       taut (fderiv ℝ F x v) (fderiv ℝ F x w)) := by
    have e : (fun y => (fderiv ℝ F y w).1) =ᶠ[𝓝 x] fun y => fderiv ℝ b y w :=
      (h.ev (by decide)).mono fun _ hy => (Moves.of_diff hy.diff1).fst.velocity.symm
    refine (Moves.of_diff h.diff1).snd.dot ?_
    rw [show (fderiv ℝ F x w).1 = _ from e.self_of_nhds]
    exact (move_df hb v w).congr e
  refine ⟨fun w => (m 0 w).diff, fun v w => ?_⟩
  rw [(m v w).velocity, (m w v).velocity, hb.isSymmSndFDerivAt (by simp) v w,
    add_sub_add_left_eq_sub]
  rfl

lemma symplectic_of_taut_fst {f : Phase n → Phase n}
    (hf : CAt 1 f z) (hb : CAt 2 (fun y => (f y).1) z)
    (ht : ∀ᶠ x in 𝓝 z, ∀ y, taut (f x) (fderiv ℝ f x y) = taut x y)
    (v w : Phase n) :
    omega (fderiv ℝ f z v) (fderiv ℝ f z w) = omega v w := /-impl-/ by
  have e (v w : Phase n) :
      fderiv ℝ (fun x => taut (f x) (fderiv ℝ f x w)) z v = taut v w := by
    have eq : (fun x => taut (f x) (fderiv ℝ f x w)) =ᶠ[𝓝 z] fun x => taut x w :=
      ht.mono fun _ h => h w
    rw [eq.fderiv_eq]
    simpa [taut] using ((Moves.id z v).snd.dot (Moves.const _ _ w.1)).velocity
  rw [(omega_pull hf hb).2 v w, e, e]
  rfl

lemma symplectic_of_taut {f : Phase n → Phase n} (hf : CAt 2 f z)
    (ht : ∀ᶠ x in 𝓝 z, ∀ y, taut (f x) (fderiv ℝ f x y) = taut x y)
    (v w : Phase n) :
    omega (fderiv ℝ f z v) (fderiv ℝ f z w) = omega v w := /-impl-/
  symplectic_of_taut_fst (hf.lower (by decide)) hf.fst ht v w

lemma inf_symplectic {f : Phase n → ℝ} (hf : CAt 2 f z) (v w : Phase n) :
    omega (fderiv ℝ (hamil f) z v) w + omega v (fderiv ℝ (hamil f) z w) = 0 := /-impl-/ by
  have g : CAt 1 (hamil f) z := by unfold hamil; est
  have d (v w : Phase n) := (omega_d (Moves.const z v w) (Moves.of_diff g.diff1)).eq
    (move_df hf v w) (.of_forall fun x => omega_hamil ..)
  simp only [omega_zero_L, zero_add] at d
  rw [omega_flip, d, d, hf.isSymmSndFDerivAt (by simp) v w, neg_add_cancel]

lemma Flows.deriv_fderiv (h : Flows G μ s t z) :
    HasDerivAt (fun r => fderiv ℝ (flow G μ s r) z)
      ((fderiv ℝ (rhs G μ t) (flow G μ s t z)).comp (fderiv ℝ (flow G μ s t) z)) t := /-impl-/
  h.ode.hasDerivAt_fderiv fun _ hu => joint_of_contDiffAt (h.mono hu).good.reg_rhs

lemma Flows.deriv_fderiv_apply (h : Flows G μ s t z) (w : Phase n) :
    HasDerivAt (fun r => fderiv ℝ (flow G μ s r) z w)
      (fderiv ℝ (rhs G μ t) (flow G μ s t z) (fderiv ℝ (flow G μ s t) z w)) t := /-impl-/ by
  simpa using h.deriv_fderiv.clm_apply (hasDerivAt_const t w)

lemma Flows.symplectic (h : Flows G μ s t z) (v w : Phase n) :
    omega (fderiv ℝ (flow G μ s t) z v) (fderiv ℝ (flow G μ s t) z w) = omega v w := /-impl-/ by
  let L u := fderiv ℝ (flow G μ s u) z
  have hd u (a : Flows G μ s u z) : HasDerivAt (fun r => omega (L r v) (L r w)) 0 u := by
    have k := (omega_d (Moves.of_deriv (a.deriv_fderiv_apply v))
      (Moves.of_deriv (a.deriv_fderiv_apply w))).to_deriv
    have b : CAt 2 (H G μ u) (flow G μ s u z) := a.good.reg_H.right
    exact k.congr_deriv (inf_symplectic b _ _)
  have d := isOpen_flows.is_const_of_deriv_eq_zero ordConnected_flows.isPreconnected
    (fun _ hu => (hd _ hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (hd _ hu).deriv) h h.start.flows
  simpa [L, show flow G μ s s = id from funext fun _ => flow_self] using d

/-! ## Volume -/

-- begin internal

private lemma sq_det {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (b : E →ₗ[ℝ] Module.Dual ℝ E) (hi : Injective b)
    (L : E →ₗ[ℝ] E) (h : ∀ x y, b (L x) (L y) = b x y) :
    L.det ^ 2 = 1 := by
  let B := b.linearEquivOfInjective hi Subspace.dual_finrank_eq.symm
  have e : L.dualMap ∘ₗ B.toLinearMap ∘ₗ L ∘ₗ B.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := B.surjective q
    change L.dualMap (B (L (B.symm (B x)))) = B x
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.ext fun w => h x w
  have d := congrArg LinearMap.det e
  rw [LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_dualMap, LinearMap.det_id] at d
  exact (sq _).trans d

-- end internal

lemma Flows.det (h : Flows G μ s t z) :
    LinearMap.det (fderiv ℝ (flow G μ s t) z).toLinearMap = 1 := /-impl-/ by
  let d u := (fderiv ℝ (flow G μ s u) z).det
  have c : ContinuousOn d (uIcc s t) := ContinuousLinearMap.continuous_det.comp_continuousOn
    (fun _ hu => (h.mono hu).deriv_fderiv.continuousAt.continuousWithinAt)
  have hi : Injective (omegaForm (n := n)) :=
    fun _ _ e => omega_ext_left (fun w => DFunLike.congr_fun e w)
  have q : MapsTo d (uIcc s t) {1, -1} :=
    fun _ hu => sq_eq_one_iff.mp (sq_det omegaForm hi _ (h.mono hu).symplectic)
  have e := isPreconnected_uIcc.constant_of_mapsTo ((finite_singleton _).insert _).isDiscrete
    c q right_mem_uIcc left_mem_uIcc
  simpa [d, ContinuousLinearMap.det,
    show flow G μ s s = id from funext fun _ => flow_self] using e

lemma bijective_of_symplectic {L : Phase n →L[ℝ] Phase n}
    (h : ∀ x y, omega (L x) (L y) = omega x y) : Bijective L := /-impl-/ by
  have d : Injective L := by
    intro x y he
    exact omega_ext fun w => by rw [← h, he, h]
  exact ⟨d, LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mp d⟩

/-! ## Null case: contact identities -/

-- begin internal

private lemma rad (z : Phase n) : Moves (fun a => dil a z) 1 1 z (0, z.2) := by
  unfold dil
  est <;> simp

-- end internal

lemma radial_of_homogeneous {f : Phase n → Phase n} (hf : DifferentiableAt ℝ f z)
    (hd : ∀ a, 0 < a → f (dil a z) = dil a (f z)) :
    fderiv ℝ f z (0, z.2) = (0, (f z).2) := /-impl-/
  ((rad z).trans (Moves.of_diff hf)).eq (rad _) ((eventually_gt_nhds zero_lt_one).mono hd)

lemma taut_of_symplectic {f : Phase n → Phase n} (hf : DifferentiableAt ℝ f z)
    (hs : ∀ v w, omega (fderiv ℝ f z v) (fderiv ℝ f z w) = omega v w)
    (hd : ∀ a, 0 < a → f (dil a z) = dil a (f z)) (w : Phase n) :
    taut (f z) (fderiv ℝ f z w) = taut z w := /-impl-/ by
  rw [← omega_radial, ← omega_radial, ← radial_of_homogeneous hf hd, hs]

lemma Flows.radial (h : Flows G 0 s t z) :
    fderiv ℝ (flow G 0 s t) z (0, z.2) = (0, (flow G 0 s t z).2) := /-impl-/
  radial_of_homogeneous h.differentiableAt fun _ => h.flow_dil

lemma Flows.contact (h : Flows G 0 s t z) (w : Phase n) :
    taut (flow G 0 s t z) (fderiv ℝ (flow G 0 s t) z w) = taut z w := /-impl-/
  taut_of_symplectic h.differentiableAt h.symplectic (fun _ => h.flow_dil) w

lemma Flows.dradial (h : Flows G 0 s t z) :
    fderiv ℝ (dflow G s t) z (0, z.2) = 0 := /-impl-/ by
  have g : DifferentiableAt ℝ (dflow G s t) z := h.dreg.right.right.diff1
  exact ((rad z).trans (Moves.of_diff g)).eq (Moves.const _ _ _)
    ((eventually_gt_nhds zero_lt_one).mono fun _ ha => h.dflow_dil ha)

-- begin internal

private lemma taut_dir (hz : z.2 ≠ 0) (w : Phase n) :
    freq z * taut (dir z) (fderiv ℝ dir z w) = taut z w := by
  simp [taut, fderiv_dir hz, dir, dil, smul_dotProduct, mul_inv_cancel_left₀ (freq_pos.mpr hz).ne']

private lemma omega_dir (hz : z.2 ≠ 0) {v w : Phase n}
    (hv : taut z v = 0) (hw : taut z w = 0) :
    freq z * omega (fderiv ℝ dir z v) (fderiv ℝ dir z w) = omega v w := by
  rw [fderiv_dir hz, fderiv_dir hz, omega_dil, mul_inv_cancel_left₀ (freq_pos.mpr hz).ne']
  unfold taut at hv hw
  simp [omega, taut, sub_dotProduct, smul_dotProduct, hv, hw]

private lemma Flows.dd (h : Flows G 0 s t z) (w : Phase n) :
    fderiv ℝ (dflow G s t) z w = fderiv ℝ dir (flow G 0 s t z) (fderiv ℝ (flow G 0 s t) z w) :=
  fderiv_chain ((dir_reg h.good.snd_ne).diff le_top) h.differentiableAt w

-- end internal

lemma Flows.dcontact (h : Flows G 0 s t z) (w : Phase n) :
    freq (flow G 0 s t z) *
      taut (dflow G s t z) (fderiv ℝ (dflow G s t) z w) = taut z w := /-impl-/ by
  rw [h.dd, dflow, taut_dir h.good.snd_ne, h.contact]

lemma Flows.domega (h : Flows G 0 s t z) {v w : Phase n}
    (hv : taut z v = 0) (hw : taut z w = 0) :
    freq (flow G 0 s t z) *
      omega (fderiv ℝ (dflow G s t) z v) (fderiv ℝ (dflow G s t) z w) = omega v w := /-impl-/ by
  rw [h.dd, h.dd, omega_dir h.good.snd_ne ((h.contact v).trans hv) ((h.contact w).trans hw),
      h.symplectic]

lemma radial_of_fderiv_dir_eq_zero (hz : z.2 ≠ 0) {v : Phase n}
    (hv : fderiv ℝ dir z v = 0) :
    v = ((z.2 ⬝ᵥ v.2) / freq z ^ 2) • ((0, z.2) : Phase n) := /-impl-/ by
  rw [fderiv_dir hz] at hv
  exact sub_eq_zero.mp ((dilEquiv (inv_ne_zero (freq_pos.mpr hz).ne')).map_eq_zero_iff.mp hv)

lemma Flows.dflow_ker (h : Flows G 0 s t z) (w : Phase n) :
    fderiv ℝ (dflow G s t) z w = 0 ↔ ∃ a : ℝ, w = (0, a • z.2) := /-impl-/ by
  have eq (a : ℝ) : ((0, a • z.2) : Phase n) = a • ((0, z.2) : Phase n) := by ext <;> simp
  constructor
  · rw [h.dd]
    intro e
    conv =>
      enter [1, a]
      rw [eq, ← (bijective_of_symplectic h.symplectic).1.eq_iff, map_smul, h.radial]
    exact ⟨_, radial_of_fderiv_dir_eq_zero h.good.snd_ne e⟩
  · rintro ⟨a, rfl⟩
    rw [eq, map_smul, h.dradial, smul_zero]

/-! ## Extended forms -/

/-- Extended canonical one-form in slice coordinates. -/
def theta (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (t : ℝ) (z : Phase n) (w : ℝ × Phase n) : ℝ :=
  taut z w.2 - H G μ t z * w.1

/-- Extended canonical two-form. -/
def omegaExt (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (t : ℝ) (z : Phase n) (v w : ℝ × Phase n) : ℝ :=
  omega v.2 w.2 - fderiv ℝ (uncurry (H G μ)) (t, z) v * w.1 +
    fderiv ℝ (uncurry (H G μ)) (t, z) w * v.1

lemma Good.ext_eq (h : Good G μ t z) (v w : ℝ × Phase n) :
    omegaExt G μ t z v w =
      omega (v.2 - v.1 • rhs G μ t z) (w.2 - w.1 • rhs G μ t z) := /-impl-/ by
  have d (v : ℝ × Phase n) :
      fderiv ℝ (uncurry (H G μ)) (t, z) v =
        omega v.2 (rhs G μ t z) + v.1 * fderiv ℝ (uncurry (H G μ)) (t, z) (1, 0) := by
    have e := fderiv_right (h.reg_H.diff (by decide)) v.2
    change fderiv ℝ (H G μ t) z v.2 = _ at e
    rw [rhs, omega_hamil, e, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [omegaExt, d v, d w]
  simp only [omega_sub_L, omega_sub_R, omega_smul_L, omega_smul_R, omega_self]
  rw [omega_flip (rhs ..) w.2]
  ring

lemma Flows.ext_symplectic (h : Flows G μ s t z) (v w : ℝ × ℝ × Phase n) :
    omegaExt G μ t (flow G μ s t z)
      (v.2.1, fderiv ℝ (fun q => flow G μ q.1 q.2.1 q.2.2) (s, t, z) v)
      (w.2.1, fderiv ℝ (fun q => flow G μ q.1 q.2.1 q.2.2) (s, t, z) w) =
    omegaExt G μ s z (v.1, v.2.2) (w.1, w.2.2) := /-impl-/ by
  rcases v with ⟨a, b, v⟩
  rcases w with ⟨c, d, w⟩
  rw [h.good.ext_eq, h.start.ext_eq, h.fderiv_all, h.fderiv_all]
  simp only [add_sub_cancel_left, h.symplectic]

-- begin internal

private lemma theta_eq (h : Good G 0 t z) (a : ℝ) (w : Phase n) :
    theta G 0 t z (a, w) = taut z (w - a • rhs G 0 t z) := by
  rw [theta, ← h.taut_rhs]
  simp [taut, dotProduct_sub, dotProduct_smul, mul_comm]

-- end internal

lemma Flows.ext_contact (h : Flows G 0 s t z) (ds dt : ℝ) (w : Phase n) :
    theta G 0 t (flow G 0 s t z)
      (dt, fderiv ℝ (fun q => flow G 0 q.1 q.2.1 q.2.2) (s, t, z) (ds, dt, w)) =
    theta G 0 s z (ds, w) := /-impl-/ by
  rw [theta_eq h.good, theta_eq h.start, h.fderiv_all, add_sub_cancel_left, h.contact]

lemma Flows.ext_dcontact (h : Flows G 0 s t z) (ds dt : ℝ) (w : Phase n) :
    freq (flow G 0 s t z) * theta G 0 t (dflow G s t z)
      (dt, fderiv ℝ (fun q => dflow G q.1 q.2.1 q.2.2) (s, t, z) (ds, dt, w)) =
    theta G 0 s z (ds, w) := /-impl-/ by
  have e := ((Moves.of_diff (v := (ds, dt, w)) h.reg.diff1).trans
    (Moves.of_diff ((dir_reg h.good.snd_ne).diff le_top))).velocity
  rw [← h.ext_contact ds dt]
  unfold theta dflow
  rw [e, mul_sub, taut_dir h.good.snd_ne]
  rw [dir, H_dil G (inv_pos.mpr h.freq_pos).le, ← mul_assoc, mul_inv_cancel_left₀ h.freq_pos.ne']

lemma theta_cov (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (t : ℝ) (z : Phase n) (w : ℝ × Phase n) :
    theta G μ t z w = cov (G (event t z)) (μ (event t z)) z.2 ⬝ᵥ event w.1 w.2 := /-impl-/ by
  unfold theta cov event
  rw [X.dot_cons, neg_mul, add_comm, ← sub_eq_add_neg]
  rfl

end

/-! ## Contact with parameters -/

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : X (n+1) → Mat (n+1)} {p : E} {z : E → Phase n} {s t : E → ℝ}

/-- Spacetime momentum pairs against variations of events by θ. -/
lemma momentum_event (G : X (n+1) → Mat (n+1))
    (ht : DifferentiableAt ℝ t p) (hz : DifferentiableAt ℝ z p) (v : E) :
    cov (G (event (t p) (z p))) 0 (z p).2 ⬝ᵥ fderiv ℝ (fun q => event (t q) (z q)) p v =
      theta G 0 (t p) (z p) (fderiv ℝ t p v, fderiv ℝ z p v) := /-impl-/ by
  rw [theta_cov]
  unfold event
  rw [X.fderiv_cons ht hz.fst, hz.hasFDerivAt.fst.fderiv]
  rfl

lemma flow_theta (hs : DifferentiableAt ℝ s p)
    (ht : DifferentiableAt ℝ t p) (hz : DifferentiableAt ℝ z p) (h : Flows G 0 (s p) (t p) (z p)) :
    let y := fun q => flow G 0 (s q) (t q) (z q)
    DifferentiableAt ℝ y p ∧
    ∀ v, theta G 0 (t p) (y p) (fderiv ℝ t p v, fderiv ℝ y p v) =
      theta G 0 (s p) (z p) (fderiv ℝ s p v, fderiv ℝ z p v) := /-impl-/ by
  have hf := hs.hasFDerivAt.prodMk (ht.hasFDerivAt.prodMk hz.hasFDerivAt)
  have dg := h.reg.diff1.hasFDerivAt.comp p hf
  refine ⟨dg.differentiableAt, fun v => ?_⟩
  simp only [comp_def] at dg
  rw [dg.fderiv]
  exact h.ext_contact ..

/-- Contact for rays shot from a slice, landing on target `x`. -/
lemma contact_slice {x : E → X (n+1)} {s : ℝ} (hx : DifferentiableAt ℝ x p)
    (hz : DifferentiableAt ℝ z p)
    (h : Flows G 0 s (x p 0) (z p))
    (hit : ∀ᶠ q in 𝓝 p, (flow G 0 s (x q 0) (z q)).1 = (x q).tail) (v : E) :
    cov (G (x p)) 0 (flow G 0 s (x p 0) (z p)).2 ⬝ᵥ fderiv ℝ x p v =
      (z p).2 ⬝ᵥ fderiv ℝ (fun q => (z q).1) p v := /-impl-/ by
  have ht := differentiableAt_pi.mp hx 0
  obtain ⟨hy, key⟩ := flow_theta (differentiableAt_const s) ht hz h
  have e : (fun q => event (x q 0) (flow G 0 s (x q 0) (z q))) =ᶠ[𝓝 p] x := by
    filter_upwards [hit] with q h
    rw [event, h, X.cons_tail]
  have r := (momentum_event G ht hy v).trans (key v)
  rw [hz.hasFDerivAt.fst.fderiv]
  rw [e.eq_of_nhds, e.fderiv_eq] at r
  simpa [theta] using! r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
