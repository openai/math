module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Install
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Pulse conversions

Elementary identities relating physical emission/reading to the tester coefficients.
In particular, there is a single choice of normalization matching the
DeWitt factor, Eulerian determinant, null-vector zeroth component
and ray-coordinate Jacobian. See Hi1 and V I.

Also wraps compact pulses periodically in space.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Branching.EAlg SmoothBranching.EAlg EAlg.Reduced SmoothBranching.Bichar Filter Set SmoothBranching.Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix
local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ}
open Matrix

private lemma ten_square (k : V 4) : mat (ten (vecMulVec k k)) = vecMulVec k k :=
  mat_ten_of_isSymm (transpose_vecMulVec ..)

private lemma raised {g : G} {k : V 4} (hk : Wav (mat g) k) :
    (2 : ℝ) • (dewitt g *ᵥ ten (vecMulVec k k)) =
      let v := -((mat g)⁻¹ *ᵥ k)
      dvol g • dualTen (vecMulVec v v) := by
  dsimp only
  rw [dewitt_mulVec, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, raise_mulVec]
  have h : tr g (ten (vecMulVec k k)) = 0 := by
    rw [tr_trace, ten_square, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact hk.null
  rw [rev, h, zero_div, zero_smul, sub_zero, ten_square, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, (isSymm_mat g).inv.eq, neg_vecMulVec, vecMulVec_neg, neg_neg]

lemma norm_emit {u : G} {g : Mat 4 4} {k : V 4} (hg : g = decode u)
    (hu : Good u) (hk : Wav g k) :
    normE u *ᵥ emit u k =
      let v := -(g⁻¹ *ᵥ k)
      Real.sqrt |g.det| • dualTen (vecMulVec v v) := by
  rw [emit_norm hu, ← dewitt_smul (Real.exp_pos (2 * size u)).ne']
  rw [decode, ← map_smul] at hg
  subst g
  exact raised hk

variable {b : Scope e n} {z : Sky} {t : ℝ}

section

local notation "a" => z.atTime b.g t
local notation "g" => b.g (Prod.fst a)
local notation "k" => Sky.cov b.g a
local notation "u" => b.τ.u.uncurry (Prod.fst a)

lemma emitCoef_eq (hg : g = decode u) (hu : Good u) (hk : Wav g k) :
    b.emitCoef z t =
      (Real.exp (2 * (t - z.t)) /
        (Real.sqrt |(g).det| * (a).nullVec b.g 0)) • emit u k := by
  apply mv_inj hu.normE_det
  unfold Scope.emitCoef
  dsimp only
  rw [mulVec_smul, mv_inv hu.normE_det, mulVec_smul, norm_emit hg hu hk]
  dsimp only
  rw [Sky.src, smul_smul, smul_smul, mul_sub, ← Sky.nullVec]
  congr 1
  have hv : (a).nullVec b.g 0 ≠ 0 := (neg_pos.mpr hk.neg).ne'
  have hslice : Sliced (g) := hg.symm ▸ (sliced_decode _).mpr hu
  have hdet : Real.sqrt |(g).det| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hslice.det_ne)).ne'
  field_simp

lemma receiveCoef_dot (v : G) :
    v ⬝ᵥ b.receiveCoef z t =
      -((a).src b.g ⬝ᵥ ten (fderiv ℝ decode u v)) := by
  have he : (∑ i, v i • Pi.single i 1 : G) = v := by
    ext
    simp [Pi.single_apply]
  unfold Scope.receiveCoef
  conv_rhs => rw [← he]
  simp only [map_sum, dotProduct_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, map_smul, dotProduct_smul,
    smul_eq_mul, mul_neg]

lemma receiveCoef_read (p : V 4 → G) :
    p (a).1 ⬝ᵥ b.receiveCoef z t =
      Sky.rhs b.g (Sky.variation b.τ.u.uncurry p) a :=
  receiveCoef_dot _

private lemma dualTen_square (v p : V 4) :
    dualTen (vecMulVec v v) ⬝ᵥ ten (vecMulVec p p) = (p ⬝ᵥ v)^2 := by
  rw [dualTen_dot, sq, dotProduct, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ * mat (ten _) i j = _
  rw [ten_square]
  simp only [vecMulVec_apply]
  ring

/-- Key coupling of a contact pair. -/
lemma coef_ne {z' : Sky} (he : (a).1 = (z'.atTime b.g t).1)
    (hg : g = decode u) (hu : Good u)
    (hk : Wav g k) (hk' : Wav (b.g (z'.atTime b.g t).1) ((z'.atTime b.g t).cov b.g))
    (transverse : k ⬝ᵥ (z'.atTime b.g t).nullVec b.g ≠ 0) :
    b.emitCoef z t ⬝ᵥ b.receiveCoef z' t ≠ 0 := by
  rw [emitCoef_eq hg hu hk, smul_dotProduct, smul_eq_mul]
  apply mul_ne_zero
  · have hv : (a).nullVec b.g 0 ≠ 0 := (neg_pos.mpr hk.neg).ne'
    have hslice : Sliced (g) := hg.symm ▸ (sliced_decode _).mpr hu
    have hdet : Real.sqrt |(g).det| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hslice.det_ne)).ne'
    exact div_ne_zero (Real.exp_pos _).ne' (mul_ne_zero hdet hv)
  rw [receiveCoef_dot, neg_ne_zero, ← he, fderiv_decode, map_smul, ten_mat,
    dotProduct_smul, smul_eq_mul]
  apply mul_ne_zero (Real.exp_pos _).ne'
  suffices (z'.atTime b.g t).src b.g ⬝ᵥ (den u • (lift u *ᵥ emit u k)) ≠ 0 by
    rw [dotProduct_smul, smul_eq_mul] at this
    exact right_ne_zero_of_mul this
  rw [emit_lift hu, Sky.src, smul_dotProduct, dotProduct_smul, dualTen_square,
    smul_eq_mul, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (neg_pos.mpr hk'.neg).ne'))
    (mul_ne_zero two_ne_zero (pow_ne_zero _ transverse))

end

/-! ## Conversion on lanes -/

section
open SmoothBranching.Extensions
open Branching.Stab.Laser SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray Laser.GlobalK

variable {K : Key} {x : V 4} {i : Fin K.count} {l : Label}

lemma map_det_ne {s : Half} (h : K.Core) (hx : x ∈ K.zone) (hl : K.fleet.On i s l x) :
    (jacmat (K.fleet.map i) (K.fleet.inv x)).det ≠ 0 := by
  have hi := (h.geometry.smoothD.inv hl.lanes hx).differentiableAt (by simp)
  have hm := (h.geometry.smoothD.map hl hx).differentiableAt (by simp)
  rw [← h.geometry.inv_eq hl] at hm
  intro he
  apply one_ne_zero (α := ℝ)
  rw [← det_one (n := Fin 4), ← jacmat_id (z := x),
    ← (h.geometry.germ_map_inv hl).jacmat_eq, jacmat_comp hm hi, det_mul, he, zero_mul]

lemma emission_coef (h : K.Core) (hg : K.fleet.g = b.g) (hu : K.base = b.τ.u.uncurry)
    (hx : x ∈ K.zone) (hl : K.fleet.On i .out l x) (Z : Label → ℝ) :
    |(jacmat (K.fleet.map i) (l.pack (x 0))).det| • K.emission i Z x =
      Z l • b.emitCoef (K.fleet.sky i l) (x 0) := by
  let a := (K.fleet.sky i l).atTime b.g (x 0)
  have hx' : a.1 = x := by unfold a; rw [← hg]; exact hl.eq
  have ha : b.g a.1 = decode (b.τ.u.uncurry a.1) := by
    rw [hx', ← hu, ← hg]; exact h.metric hx
  have hb : Good (b.τ.u.uncurry a.1) := by
    rw [hx', ← hu]; exact h.base_good hx
  have hk : a.cov b.g = K.fleet.k x := by
    unfold a; rw [← hg]; exact (h.geometry.k_fly hl).symm
  have hc : Wav (b.g a.1) (a.cov b.g) := by
    rw [hk, hx', ← hg]; exact h.geometry.wav hl.lanes
  rw [h.emission_on Z hl, emitCoef_eq ha hb hc, Sky.nullVec, hk, hx', ← hu, ← hg]
  change _ = _ • (_ / (K.fleet.volume x * K.fleet.nullVec x 0)) • _
  rw [smul_smul, smul_smul]
  congr 1
  rw [← h.geometry.inv_eq hl, Fleet.flux, Fleet.phase, h.geometry.on_label hl]
  rw [mul_comm _ (Z l), mul_left_comm, mul_div_assoc', mul_comm _ (Real.exp _), mul_div_mul_right]
  · rfl
  · exact abs_ne_zero.mpr (map_det_ne h hx hl)

end

/-! ## Spatial periodization -/

open SmoothBranching.PDE
open scoped Topology

/-- Wrap a pulse in space. -/
def wrap (f : V 4 → G) : Ground G :=
  fun t x => periodize4 f (tx t x)

lemma wrap_uncurry (f : V 4 → G) : (wrap f).uncurry = periodize4 f := by
  funext x
  rw [Ground.uncurry_apply, wrap, tx_sp]

lemma wrap_eq (f : V 4 → G) {x} (hx : rad (sp x) < 1 / 2) :
    (wrap f).uncurry x = f x := by
  rw [wrap_uncurry]
  exact periodize4_eq _ ((norm_le_rad _).trans_lt hx)

lemma wrap_profile {f : V 4 → G} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, 1 / 4 < rad (sp x) → f x = 0) :
    Ha.Profile ⊤ (wrap f) := by
  constructor
  · rw [wrap_uncurry]
    exact contDiff_periodize4 hf (show (1:ℝ)/4 < 1/2 by norm_num)
      (fun _ hx => hs _ (hx.trans_le (norm_le_rad _)))
  · intro t
    exact (perOn_periodize4 (I := univ) f) t trivial

lemma wrap_zero {f : V 4 → G} {t} (hf : ∀ x : V 4, x 0 = t → f x = 0) :
    wrap f t = 0 := by
  funext x
  apply hf
  rfl

private lemma wrap_germ {f : V 4 → G} (hs : ∀ x, 1 / 4 < rad (sp x) → f x = 0)
    (x : V 4) :
    ∃ v, (wrap f).uncurry =ᶠ[𝓝 x] fun y => f (y + v) := by
  obtain ⟨n, hn⟩ := exists_reduce4 x
  refine ⟨latt4 n, ?_⟩
  rw [wrap_uncurry]
  rcases lt_or_ge ‖sp (reduce4 x)‖ (1 / 2) with h | h
  · rw [hn] at h
    exact (reduce4_eventuallyEq h).mono fun _ hy => congrArg f hy
  · have c : Continuous (fun y => ‖sp (reduce4 y)‖) := by
      simp_rw [sp_reduce4]
      exact continuous_norm_reduce.comp (txCLE 3).symm.continuous.snd
    have c' : Continuous (fun y => ‖sp (y + latt4 n)‖) :=
      ((txCLE 3).symm.continuous.snd.comp (continuous_id.add continuous_const)).norm
    have h₁ := lt_of_lt_of_le (show (1:ℝ)/4 < 1/2 by norm_num) h
    have h₂ := h₁
    rw [hn] at h₂
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds h₁),
      c'.continuousAt.eventually (lt_mem_nhds h₂)] with y hy hy'
    exact (hs _ (hy.trans_le (norm_le_rad _))).trans (hs _ (hy'.trans_le (norm_le_rad _))).symm

lemma Tame.wrap_force {β} {f : Hy (V 4 → G)} (hf : Tame β f)
    (hs : Ev (∀ x, 1 / 4 < rad (sp x) → f x = 0)) :
    Ev (Ha.Profile ⊤ (wrap f)) ∧ Tame β (wrap f).uncurry := by
  have hp : Ev (Ha.Profile ⊤ (wrap f)) :=
    (hf.cd.and hs).mono fun h => wrap_profile h.1 h.2
  refine ⟨hp, hp.mono (fun h => h.cd), fun x => ?_⟩
  have hg : Ev (∃ v, (wrap f).uncurry =ᶠ[𝓝 x] fun y => f (y + v)) :=
    hs.mono fun h => wrap_germ h _
  obtain ⟨v, hv⟩ := ev_exists.mp hg
  apply ((hf.jets (v + x)).comp_add_left _).congr
  exact hv.mono fun he => he.trans (.of_forall fun y => congrArg _ (add_comm y _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
