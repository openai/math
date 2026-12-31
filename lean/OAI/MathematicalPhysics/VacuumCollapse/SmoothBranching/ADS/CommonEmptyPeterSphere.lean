module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar

/-!
# Harmonic analysis on S²

The Hopf pullback intertwines probability and projectors; the
matrix analysis on S³ thus also gives the full Laplace theory of
S². We derive the Funk–Hecke formula by projecting the zonal
factor (rather than the input).

## Legendre polynomial as spin matrix coefficient

The classical polynomial is defined by recurrence. The Legendre
ODE gives a Laplace eigenfunction on S², lifting via Hopf to one on
S³; axial invariance on both sides singles out the middle entry in
synthesis. We also derive derivative estimates on the polynomial,
and angularly on the spherical kernel (better than using ordinary
derivatives).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Matrix hiding mul_inv_rev
open MeasureTheory Filter Set
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise Topology

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace S2

/-! ## Elementary properties of the Legendre polynomial -/

theorem legendre_zero (x : ℝ) : legendre 0 x = 1 := by
  rw [legendre, show legendrePoly 0 = 1 by rfl', Polynomial.eval_one]

theorem legendre_one_apply (x : ℝ) : legendre 1 x = x := by
  rw [legendre, show legendrePoly 1 = Polynomial.X by rfl', Polynomial.eval_X]

private theorem poly_rec (n : ℕ) : legendrePoly (n+2) =
    (n+2 : ℝ)⁻¹ • ((2*n+3 : ℝ) • (Polynomial.X * legendrePoly (n+1)) -
      (n+1 : ℝ) • legendrePoly n) := by rfl'

theorem legendre_rec (n : ℕ) (x : ℝ) :
    (n+1:ℝ) * legendre (n+1) x = (2*n+1)*x*legendre n x - n*legendre (n-1) x := by
  cases n with
  | zero => simp [legendre_zero, legendre_one_apply]
  | succ n =>
    unfold legendre
    rw [poly_rec, Nat.add_sub_cancel]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem cd_legendre (n : ℕ) : ContDiff ℝ ∞ (legendre n) := by
  unfold legendre
  induction legendrePoly n using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

theorem legendre_one (n : ℕ) : legendre n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact legendre_zero _
  | one => exact legendre_one_apply _
  | more n ih jh =>
    apply mul_left_cancel₀ (show ((n:ℝ)+1)+1 ≠ 0 by positivity)
    have h := legendre_rec (n+1) 1
    push_cast at h
    rw [h, jh, ih]
    ring

theorem legendre_neg (n : ℕ) (x : ℝ) : legendre n (-x) = (-1)^n * legendre n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [legendre_zero]
  | one => simp [legendre_one_apply]
  | more n ih jh =>
    apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ)+1 ≠ 0 by positivity)
    rw [legendre_rec (n+1), jh, Nat.add_sub_cancel, ih, mul_left_comm _ ((-1:ℝ)^(n+2)),
      legendre_rec (n+1), Nat.add_sub_cancel]
    ring

theorem legendre_lower (k : ℕ) : 1/(2*k+1:ℝ) ≤ |legendre (2*k) 0| := by
  rw [div_le_iff₀' (by positivity)]
  induction k with
  | zero => simp [legendre_zero]
  | succ k ih =>
    have h := legendre_rec (2*k+1) 0
    rw [Nat.add_sub_cancel, mul_zero, zero_mul, zero_sub] at h
    push_cast at h ⊢
    apply ih.trans
    rw [Nat.mul_add, Nat.mul_one]
    rw [← abs_of_pos (show 0 < 2*(k:ℝ)+1 by positivity), ← abs_mul, ← abs_neg, ← h, abs_mul,
      abs_of_pos (by positivity)]
    gcongr
    linarith

theorem hd_legendre (n : ℕ) (x : ℝ) :
    HasDerivAt (legendre n) (deriv (legendre n) x) x :=
  ((cd_legendre n).differentiable (by simp) x).hasDerivAt

private theorem ladder (n : ℕ) (x : ℝ) :
    deriv (legendre (n+1)) x = (n+1:ℝ) * legendre n x + x * deriv (legendre n) x ∧
    x * deriv (legendre (n+1)) x = (n+1:ℝ) * legendre (n+1) x + deriv (legendre n) x := by
  induction n with
  | zero =>
    rw [show legendre 0 = fun _ => 1 from funext legendre_zero,
      show legendre 1 = fun x => x from funext legendre_one_apply]
    simp
  | succ n ih =>
    have hrec := legendre_rec (n+1)
    push_cast at hrec ⊢
    have hl := (hd_legendre (n+1+1) x).const_mul ((n:ℝ)+1+1)
    rw [funext hrec] at hl
    have hdr := hl.unique ((((hasDerivAt_id' x).const_mul (2*((n:ℝ)+1)+1)).mul
      (hd_legendre (n+1) x)).sub ((hd_legendre n x).const_mul ((n:ℝ)+1)))
    have h : deriv (legendre (n+1+1)) x =
        ((n:ℝ)+1+1) * legendre (n+1) x + x * deriv (legendre (n+1)) x := by
      apply mul_left_cancel₀ (show (n:ℝ)+1+1 ≠ 0 by positivity)
      linear_combination hdr + ((n:ℝ)+1) * ih.2
    refine ⟨h, ?_⟩
    rw [h, hrec]
    linear_combination x * ih.2 - ih.1

theorem deriv_legendre (n : ℕ) (x : ℝ) :
    (1-x^2) * deriv (legendre n) x = n * (legendre (n-1) x - x * legendre n x) := by
  cases n with
  | zero => rw [show legendre 0 = fun _ => 1 from funext legendre_zero]; simp
  | succ n =>
    push_cast
    linear_combination (ladder n x).1 - x * (ladder n x).2

theorem legendre_ode (n : ℕ) (x : ℝ) :
    (1-x^2) * deriv (deriv (legendre n)) x - 2*x * deriv (legendre n) x =
      -(n:ℝ)*(n+1)*legendre n x := by
  have hc := (contDiff_infty_iff_deriv.mp (cd_legendre n)).2
  have hh := (((hasDerivAt_id' x).fun_pow 2).const_sub 1).fun_mul
    ((hc.differentiable (by simp) x).hasDerivAt)
  rw [funext (deriv_legendre n)] at hh
  have h := hh.unique (((hd_legendre (n-1) x).sub
    ((hasDerivAt_id' x).mul (hd_legendre n x))).const_mul _)
  cases n with
  | zero => push_cast at h ⊢; linear_combination h
  | succ n =>
    push_cast at h ⊢
    linear_combination h - ((n:ℝ)+1) * (ladder n x).2

theorem ladder_tel (n : ℕ) (x : ℝ) :
    deriv (legendre (n+1)) x = (2*n+1:ℝ) * legendre n x + deriv (legendre (n-1)) x := by
  cases n with
  | zero =>
    rw [(ladder 0 x).1, Nat.zero_sub, show legendre 0 = fun _ => 1 from funext legendre_zero]
    simp
  | succ n =>
    rw [(ladder _ x).1, (ladder n x).2]
    push_cast
    ring

theorem cd_legendre_deriv (n k : ℕ) : ContDiff ℝ ∞ ((deriv^[k]) (legendre n)) := by
  induction k with
  | zero => exact cd_legendre n
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem ladder_tel_iter (n k : ℕ) (x : ℝ) :
    (deriv^[k+1]) (legendre (n+1)) x =
      (2*n+1:ℝ) * (deriv^[k]) (legendre n) x + (deriv^[k+1]) (legendre (n-1)) x := by
  induction k generalizing x with
  | zero => exact ladder_tel n x
  | succ k ih =>
    have hd m i := ((cd_legendre_deriv m i).differentiable (by simp) x).hasDerivAt
    rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply' _ (k+1),
      Function.iterate_succ_apply' _ k (legendre n)]
    exact (((hd n k).const_mul _).add (hd (n-1) (k+1))).deriv

private theorem bound_iter (n k : ℕ) (x M : ℝ) (h : ∀ i ≤ n, |legendre i x| ≤ M) :
    |(deriv^[k]) (legendre n) x| ≤ M * (n+1:ℝ)^(2*k) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (h n le_rfl)
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases k with
    | zero => simpa using h n le_rfl
    | succ k =>
      cases n with
      | zero =>
        have hz : (deriv^[k+1]) (legendre 0) = fun _ => 0 := by
          induction k with
          | zero =>
            rw [show legendre 0 = fun _ => 1 from funext legendre_zero]
            simp
          | succ _ jh => rw [Function.iterate_succ_apply', jh]; simp
        rw [hz, abs_zero]
        positivity
      | succ n =>
        rw [ladder_tel_iter]
        apply (abs_add_le _ _).trans
        have hi (m : ℕ) (hm' : m ≤ n) (k : ℕ) :
            |(deriv^[k]) (legendre m) x| ≤ M * (n+1:ℝ)^(2*k) := by
          apply (ih m (by omega) k fun i hi => h i (by omega)).trans
          gcongr
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2*(n:ℝ)+1)]
        apply (add_le_add (mul_le_mul_of_nonneg_left (hi n le_rfl k) (by positivity))
          (hi (n-1) (by omega) (k+1))).trans
        push_cast
        rw [Nat.mul_add, Nat.mul_one, pow_add, pow_add]
        calc
          _ = (M*(n+1:ℝ)^(2*k)) * ((2*n+1) + (n+1)^2) := by ring
          _ ≤ (M*((n+1:ℝ)+1)^(2*k)) * ((n+1)+1)^2 := by
            gcongr <;> linarith
          _ = _ := by ring

/-! ## Hopf and the Laplacian -/

theorem cd_hopf {k} : Cd S3 S2 k S3.hopf := cd_spin _

theorem continuous_hopf : Continuous S3.hopf := (cd_hopf (k := ∞)).continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S2 → E}

theorem Qderiv_hopf (hf : Cm S2 1 f) (i : Fin 3) :
    Qderiv i (f ∘ S3.hopf) = (2 : ℝ) • (Rderiv i f ∘ S3.hopf) :=
  funext fun _ => Qderiv_spin hf.cmAt i

private theorem dp (hf : Cm S2 1 f) (c : ℝ) (i : Fin 3) :
    Qderiv i (c • (f ∘ S3.hopf)) = (2*c) • (Rderiv i f ∘ S3.hopf) := by
  rw [mul_comm 2, mul_smul, ← Qderiv_hopf hf]
  exact funext fun _ => frD_const_smul S3.frame (hf.comp cd_hopf).cmAt c i

theorem Qderivs_hopf (hf : Cm S2 ∞ f) (w : List (Fin 3)) :
    Qderivs w (f ∘ S3.hopf) = (2:ℝ)^w.length • (Rderivs w f ∘ S3.hopf) := by
  induction w with
  | nil => simp [Qderivs_nil, Rderivs_nil]
  | cons i w ih =>
    rw [Qderivs_cons, Rderivs_cons, ih, List.length_cons, pow_succ', dp (hf.Rderivs w).one]

theorem lap_hopf (hf : Cm S2 2 f) :
    S3.lap (f ∘ S3.hopf) = (4:ℝ) • (lap f ∘ S3.hopf) := by
  ext q
  simp only [S3.lap, lap, Pi.smul_apply, Function.comp_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Qderiv_hopf (hf.of_le (by decide)), dp (hf.frD isDFrame i le_rfl)]
  norm_num

private def dotL (v : V 3) : V 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => v ⬝ᵥ y
    map_add' := dotProduct_add v
    map_smul' := fun _ _ => dotProduct_smul _ _ _ }

def lat (v : V 3) (y : S2) : ℝ := v ⬝ᵥ y.1

theorem cm_lat {k} (v : V 3) : Cm S2 k (lat v) :=
  sph.cm_incl.postcomp (dotL v).contDiff

theorem Rderiv_lat (v : V 3) (i : Fin 3) :
    Rderiv i (lat v) = lat (cross3 v (Pi.single i 1)) := by
  funext y
  change _ = cross3 v _ ⬝ᵥ y.1
  rw [cross3_dot, ← Rderiv_incl]
  exact frD_clm frame sph.cm_incl.cmAt (dotL v) i

theorem lap_lat (v : V 3) (y : S2) : lap (lat v) y = -2 * lat v y := by
  simp only [lap, Finset.sum_apply, Rderiv_lat]
  have h i : lat (cross3 (cross3 v (Pi.single i 1)) (Pi.single i 1)) y =
      v i * y.1 i - lat v y := by
    rw [cross3_swap, cross3_cross3]
    simp [lat, sub_dotProduct, smul_dotProduct]
  simp only [h, Finset.sum_sub_distrib]
  change lat v y - _ = _
  simp
  ring

theorem gradSq_lat (x y : S2) :
    ∑ i, (Rderiv i (lat x.1) y)^2 = 1 - (lat x.1 y)^2 := by
  have h i : Rderiv i (lat x.1) y = cross3 y.1 x.1 i := by
    rw [Rderiv_lat, lat, dotProduct_comm, ← cross3_dot]
    simp
  simp only [h, sq]
  change cross3 y.1 x.1 ⬝ᵥ cross3 y.1 x.1 = _
  rw [cross3_dot, cross3_cross3, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp [lat, dotProduct_comm, x.2, y.2]

theorem Rderiv_comp {g : S2 → ℝ} (hg : Cm S2 ∞ g) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (i : Fin 3) :
    Rderiv i (F ∘ g) = fun y => deriv F (g y) * Rderiv i g y := by
  funext y
  refine (hasDerivAt_Rflow_zero ((hg.postcomp hF).one y) i).unique ?_
  have h := ((hF.differentiable (by simp) _).hasDerivAt).comp 0
    (hasDerivAt_Rflow_zero (hg.one y) i)
  rw [zero_div, zero_smul, S3.exp_zero, rotate_one] at h
  exact h

theorem lap_comp {g : S2 → ℝ} (hg : Cm S2 ∞ g) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (y : S2) :
    lap (F ∘ g) y = deriv (deriv F) (g y) * (∑ i, (Rderiv i g y)^2) +
      deriv F (g y) * lap g y := by
  simp only [lap, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := (contDiff_infty_iff_deriv.mp hF).2
  rw [Rderiv_comp hg hF]
  have h := frD_mul frame ((hg.postcomp hd).one y) ((hg.Rderiv i).one y) i
  rw [sq, ← mul_assoc, ← congrFun (Rderiv_comp hg hd i) y]
  exact h

theorem lap_zonal (x : S2) (n : ℕ) :
    lap (legendre n ∘ lat x.1) = (-(n:ℝ)*(n+1)) • (legendre n ∘ lat x.1) := by
  funext y
  rw [lap_comp (cm_lat _) (cd_legendre n), gradSq_lat, lap_lat,
    Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  linear_combination legendre_ode n (lat x.1 y)

theorem s3deg_of_lap (n : ℕ) [CompleteSpace E] (hf : Cm S2 2 f)
    (hl : lap f = (-(n:ℝ)*(n+1)) • f) :
    S3.HasDegree (2*n) (f ∘ S3.hopf) := by
  rw [S3.deg_iff]
  refine ⟨hf.comp cd_hopf, ?_⟩
  funext q
  rw [lap_hopf hf, hl]
  simp only [Pi.smul_apply, Function.comp_apply, ← mul_smul, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring

end S2

/-! ## Axial invariance -/

namespace S3
open Spin

variable {f : S3 → ℂ}

private theorem axkill {w : ℝ} (hw : w ≠ 0) {z : ℂ}
    (h : ∀ t, z = conj (axPhase w t) * z) : z = 0 := by
  by_contra hne
  apply hw
  apply axPhase_separates
  intro t
  rw [axPhase_zero_left]
  apply (conj : ℂ →+* ℂ).injective
  rw [map_one]
  exact mul_right_cancel₀ hne ((h t).symm.trans (one_mul z).symm)

theorem hat_axial_right (hf : ∀ q t, f (q * axial t) = f q) {n} {i j : Ix n}
    (hj : weight j ≠ 0) : hat n f i j = 0 := by
  apply axkill hj
  intro t
  rw [hat, of_apply, ← integral_const_mul, ← int_right (axial t)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [spin_mul, spin_axial, mul_diagonal, hf, map_mul]
  ring

theorem hat_axial_left (hf : ∀ q t, f (axial t * q) = f q) {n} {i j : Ix n}
    (hi : weight i ≠ 0) : hat n f i j = 0 := by
  apply axkill hi
  intro t
  rw [hat, of_apply, ← integral_const_mul, ← int_left (axial t)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [spin_mul, spin_axial, diagonal_mul, hf, map_mul, mul_assoc]

theorem weight_mid (n : ℕ) : weight (S2.midWeight n) = 0 := by
  simp [weight, S2.midWeight]

theorem weight_nmid {n} {i : Ix (2*n)} (hi : i ≠ S2.midWeight n) : weight i ≠ 0 := by
  rw [← weight_mid n]
  exact weight_injective.ne hi

theorem project_axial_one (hc : Integrable f prob3) (hr : ∀ q t, f (q * axial t) = f q)
    (n : ℕ) :
    project (2*n) f 1 = (2*n+1:ℂ) * hat (2*n) f (S2.midWeight n) (S2.midWeight n) := by
  rw [project_eq_synth hc, synth, spin_one]
  simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
  rw [Finset.sum_eq_single_of_mem (S2.midWeight n) (Finset.mem_univ _)
    (fun i _ hi => hat_axial_right hr (weight_nmid hi))]

theorem project_axial (hc : Integrable f prob3)
    (hl : ∀ q t, f (axial t * q) = f q) (hr : ∀ q t, f (q * axial t) = f q)
    (n : ℕ) (p : S3) :
    project (2*n) f p =
      project (2*n) f 1 * spin (2*n) p (S2.midWeight n) (S2.midWeight n) := by
  rw [project_axial_one hc hr, project_eq_synth hc, synth,
    Finset.sum_eq_single_of_mem (S2.midWeight n) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (S2.midWeight n) (Finset.mem_univ _)]
    · push_cast
      rw [mul_assoc]
    · intro j _ hj
      rw [hat_axial_right hr (weight_nmid hj), zero_mul]
  · exact fun i _ hi => Finset.sum_eq_zero fun _ _ => by
      rw [hat_axial_left hl (weight_nmid hi), zero_mul]

end S3
namespace S2

theorem lat_axial (y : S2) (t : ℝ) :
    lat pole.1 (rotate (S3.axial t) y) = lat pole.1 y := by
  calc
    _ = lat (S3.hopf (S3.axial t)).1 (rotate (S3.axial t) y) := by rw [S3.hopf_axial]
    _ = _ := S3.rotate_dot ..

theorem legendre_hopf_pole (n : ℕ) (q : S3) :
    (legendre n (lat pole.1 (S3.hopf q)) : ℂ) =
      S3.spin (2*n) q (midWeight n) (midWeight n) := by
  let f (p : S3) : ℂ := legendre n (lat pole.1 (S3.hopf p))
  have hd : S3.HasDegree (2*n) f :=
    (s3deg_of_lap n (((cm_lat _).postcomp (cd_legendre n)).order 2)
      (lap_zonal pole n)).clm Complex.ofRealCLM
  have hl p t : f (S3.axial t * p) = f p := by
    unfold f
    rw [S3.hopf_mul, lat_axial]
  have hr p t : f (p * S3.axial t) = f p := by
    unfold f
    rw [S3.hopf_mul_axial]
  have hone : f 1 = 1 := by
    unfold f
    rw [S3.hopf_one, lat, pole.2, legendre_one, Complex.ofReal_one]
  have h := S3.project_axial (S3.ci hd.1) hl hr n q
  rw [hd.2, hone, one_mul] at h
  exact h

theorem legendre_hopf (n : ℕ) (p q : S3) :
    (legendre n ((S3.hopf p).1 ⬝ᵥ (S3.hopf q).1) : ℂ) =
      S3.spin (2*n) (p⁻¹*q) (midWeight n) (midWeight n) := by
  rw [S3.hopf_dot, ← legendre_hopf_pole, lat, pole, single_one_dotProduct]

/-! ## Bounds -/

theorem abs_lat (x y : S2) : |x.1 ⬝ᵥ y.1| ≤ 1 := by
  change |sph.incl x ⬝ᵥ sph.incl y| ≤ 1
  simpa only [sph.rad_incl, one_mul] using abs_dotProduct_le (sph.incl x) (sph.incl y)

theorem legendre_bound (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) : |legendre n x| ≤ 1 := by
  let y : S2 := ⟨![x, Real.sqrt (1-x^2), 0], by
    have hn : 0 ≤ 1 - x^2 := by nlinarith [sq_abs x, abs_nonneg x]
    simp [dotProduct, Fin.sum_univ_three, Real.mul_self_sqrt hn]; ring⟩
  obtain ⟨q, hq⟩ := S3.hopf_surjective y
  have hxq : lat pole.1 (S3.hopf q) = x := by
    rw [hq, lat, pole, single_one_dotProduct]
    rfl
  rw [← hxq, ← Real.norm_eq_abs, ← Complex.norm_real, legendre_hopf_pole]
  exact S3.norm_spin_le ..

theorem legendre_deriv_bound (n k : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |(deriv^[k]) (legendre n) x| ≤ (n+1:ℝ)^(2*k) := by
  simpa only [one_mul] using bound_iter n k x 1 (fun _ _ => legendre_bound _ x hx)

/-- Uniform estimate through the classical interval; useful when
lifting via representatives near it. -/
theorem legendre_deriv_near (n k : ℕ) (x y : ℝ) (hx : |x| ≤ 1)
    (hy : (n+1:ℝ)^2 * |y-x| ≤ 1/2) :
    |(deriv^[k]) (legendre n) y| ≤ 2 * (n+1:ℝ)^(2*k) := by
  let S := Metric.closedBall x |y-x|
  have hS : IsCompact S := isCompact_closedBall ..
  have hxs : x ∈ S := Metric.mem_closedBall_self (by positivity)
  have hys : y ∈ S := by rw [Metric.mem_closedBall, Real.dist_eq]
  choose a ha hb using fun i => hS.exists_isMaxOn ⟨_,hxs⟩
    (cd_legendre i).continuous.abs.continuousOn
  obtain ⟨i,hi,hmax⟩ := (Finset.range (n+1)).exists_max_image (fun i => |legendre i (a i)|)
    (Finset.nonempty_range_iff.mpr (by omega))
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hi hmax
  let M := |legendre i (a i)|
  have hm : 0 ≤ M := abs_nonneg _
  have h j (hj : j ≤ n) z (hz : z ∈ S) : |legendre j z| ≤ M :=
    (hb j hz).trans (hmax j hj)
  apply bound_iter
  intro j hj
  apply (h j hj y hys).trans
  have hd z (hz : z ∈ S) : ‖deriv (legendre i) z‖ ≤ M * (n+1:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    apply (bound_iter i 1 z M (fun l hl => h l (hl.trans hi) z hz)).trans
    rw [mul_one]
    gcongr
  have hM : M ≤ M * (1/2) + 1 := by
    change |legendre i (a i)| ≤ _
    rw [← Real.norm_eq_abs]
    apply (norm_le_norm_sub_add _ (legendre i x)).trans
    apply add_le_add _ (legendre_bound i x hx)
    apply ((convex_closedBall x _).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd_legendre i z).differentiableAt) hd hxs (ha i)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hm
    apply le_trans _ hy
    gcongr
    rw [← dist_eq_norm]
    exact ha i
  linarith

theorem kernel_symm (n : ℕ) (x y : S2) : kernel n x y = kernel n y x := by
  rw [kernel, kernel, dotProduct_comm]

theorem kernel_bound (n : ℕ) (x y : S2) : |kernel n x y| ≤ 2*n+1 := by
  rw [kernel, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (legendre_bound _ _ (abs_lat ..))

theorem cm_kernel (n : ℕ) (x : S2) : Cm S2 ∞ (kernel n x) :=
  cm_const.mul ((cm_lat x.1).postcomp (cd_legendre n))

open Spin

private theorem norm_q (n : ℕ) (w : List (Fin 3)) (p q : S3) (i j : Ix n) :
    ‖(S3.spin n p * Qderivs w (S3.spin n) q) i j‖ ≤ (n:ℝ)^w.length := by
  rw [S3.Qderivs_spin]
  have h := l2Sq_gen_prod_le w.reverse (S3.spin n q *ᵥ Pi.single j 1)
  rw [← l2Sq_spin n p] at h
  rw [mulVec_mulVec (Pi.single j 1), mulVec_mulVec, mulVec_single_one,
    l2Sq_spin, l2Sq_single, norm_one, one_pow, mul_one, List.length_reverse] at h
  exact le_of_sq_le_sq ((sq_le_l2Sq _ i).trans h) (by positivity)

theorem kernel_Rderivs_bound (n : ℕ) (w : List (Fin 3)) (x y : S2) :
    |Rderivs w (kernel n x) y| ≤ (2*n+1:ℝ)*n^w.length := by
  obtain ⟨p,rfl⟩ := S3.hopf_surjective x
  obtain ⟨q,rfl⟩ := S3.hopf_surjective y
  let L : CM (2*n+1) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun A => (2*n+1:ℝ) * ((S3.spin (2*n) p⁻¹ * A) (midWeight n) (midWeight n)).re
    map_add' := by intros; rw [Matrix.mul_add, Matrix.add_apply, Complex.add_re, mul_add]
    map_smul' := by
      intro c A
      rw [Matrix.mul_smul, Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul]
      exact mul_left_comm _ c _ }
  have hk : kernel n (S3.hopf p) ∘ S3.hopf = fun q => L (S3.spin (2*n) q) := by
    funext q
    change (2*n+1:ℝ) * legendre n _ =
      _ * ((S3.spin (2*n) p⁻¹ * S3.spin (2*n) q) _ _).re
    rw [← S3.spin_mul, ← legendre_hopf, Complex.ofReal_re]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^w.length)
  have h := congrFun (Qderivs_hopf (cm_kernel n (S3.hopf p)) w) q
  rw [hk, S3.Qderivs_clm (S3.cm_spin _), Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h
  rw [← abs_of_pos (show (0:ℝ) < 2^w.length by positivity), ← abs_mul, ← h,
    abs_of_pos (show (0:ℝ) < 2^w.length by positivity)]
  change |(2*n+1:ℝ) * Complex.re _| ≤ _
  rw [abs_mul, abs_of_pos (by positivity), mul_left_comm (2^w.length), ← mul_pow]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using norm_q (2*n) w p⁻¹ q (midWeight n)
      (midWeight n))) (by positivity)

theorem kernel_Rderivs (w : List (Fin 3)) : ∃ C, ∀ (n : ℕ) x y,
    |Rderivs w (kernel n x) y| ≤ C * (n+1:ℝ)^(w.length+1) := by
  refine ⟨2, fun n x y => (kernel_Rderivs_bound n w x y).trans ?_⟩
  rw [pow_succ', ← mul_assoc]
  gcongr <;> linarith

end S2
end

/-! ## Pullbacks and projectors -/

namespace S2

open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate Topology

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open S3 (ci hopf)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : S2 → E} {n : ℕ}

theorem integral_hopf (hf : Continuous f) :
    ∫ q, f (hopf q) ∂prob3 = ∫ x, f x ∂prob2 := by
  rw [← show Measure.map hopf prob3 = prob2 from (prob_mp_spin pole).map_eq]
  exact (integral_map continuous_hopf.aemeasurable hf.aestronglyMeasurable).symm

omit [NormedSpace ℝ E] in
theorem continuous_iff : Continuous f ↔ Continuous (f ∘ hopf) :=
  (continuous_hopf.isClosedMap.isQuotientMap continuous_hopf S3.hopf_surjective).continuous_iff

private theorem ext_hopf {F : Type*} {f g : S2 → F} (h : f ∘ hopf = g ∘ hopf) : f = g := by
  funext x
  obtain ⟨p,rfl⟩ := S3.hopf_surjective x
  exact congrFun h p

theorem continuous_rotate (q) : Continuous (rotate q) :=
  (cd_rotate (k := ∞) q).continuous

theorem integral_rotate (f : S2 → E) (q) :
    ∫ x, f (rotate q x) ∂prob2 = ∫ x, f x ∂prob2 := by
  have hinv : Function.LeftInverse (rotate q⁻¹) (rotate q) :=
    fun _ => by rw [← rotate_mul, inv_mul_cancel, rotate_one]
  exact (prob_mp_rotate q).integral_comp
    ((continuous_rotate q).measurableEmbedding hinv.injective) f

theorem dot_rotate (q) (x y : S2) :
    (rotate q x).1 ⬝ᵥ (rotate q y).1 = x.1 ⬝ᵥ y.1 := S3.rotate_dot ..

theorem kernel_rotate (q) (x y) :
    kernel n (rotate q x) (rotate q y) = kernel n x y := by
  rw [kernel, kernel, dot_rotate]

theorem project_rotate (f : S2 → E) (n : ℕ) (q) :
    project n (f ∘ rotate q) = project n f ∘ rotate q := by
  funext x
  symm
  rw [Function.comp_apply, project, ← integral_rotate _ q]
  simp only [kernel_rotate]
  rfl

theorem dot_cont : Continuous (fun p : S2 × S2 => p.1.1 ⬝ᵥ p.2.1) := by
  unfold dotProduct
  have hc i : Continuous (fun x : S2 => x.1 i) :=
    ((sph.cm_incl (k := ∞)).apply i).continuous
  exact continuous_finsetSum _ fun i _ =>
    ((hc i).comp continuous_fst).mul ((hc i).comp continuous_snd)

theorem kernel_cont (n) : Continuous (Function.uncurry (kernel n)) :=
  continuous_const.mul ((cd_legendre n).continuous.comp dot_cont)

private theorem kc (hf : Continuous f) (n x) :
    Continuous (fun y => kernel n x y • f y) := (cm_kernel n x).continuous.smul hf

variable [CompleteSpace E]

theorem project_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hf : Continuous f) (L : E →L[ℝ] F) :
    project n (fun y => L (f y)) = fun x => L (project n f x) := by
  funext x
  unfold project
  rw [← L.integral_comp_comm (ci (kc hf n x))]
  simp only [map_smul]

private theorem project_one {f : S2 → ℂ} (hf : Continuous f) (n : ℕ) :
    S3.project (2*n) (f ∘ hopf) 1 = project n f pole := by
  rw [S3.project_axial_one (ci (hf.comp continuous_hopf))
    (fun q t => congrArg f (S3.hopf_mul_axial q t)), S3.hat, Matrix.of_apply,
    ← integral_const_mul, project, ← integral_hopf (kc hf n pole)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only [Function.comp_apply]
  rw [← legendre_hopf_pole, Complex.conj_ofReal, Complex.real_smul, kernel, lat]
  push_cast
  rw [mul_assoc]

private theorem one_aux (hf : Continuous f) (n : ℕ) :
    S3.project (2*n) (f ∘ hopf) 1 = project n f pole := by
  rw [← sub_eq_zero]
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro l
  let L := Complex.ofRealCLM.comp l
  rw [map_sub, sub_eq_zero]
  apply Complex.ofReal_injective
  change L _ = L _
  exact (congrFun (S3.project_clm (ci (hf.comp continuous_hopf)) L _).symm _).trans
    ((project_one (L.continuous.comp hf) n).trans (congrFun (project_clm hf L) _))

theorem project_hopf (hf : Continuous f) (n : ℕ) :
    S3.project (2*n) (f ∘ hopf) = project n f ∘ hopf := by
  funext p
  have h := congrFun (S3.project_left (2*n) p (f ∘ hopf)) 1
  have e : (fun q => (f ∘ hopf) (p*q)) = (f ∘ rotate p) ∘ hopf :=
    funext fun q => congrArg f (S3.hopf_mul p q)
  rw [e, one_aux (hf.comp (continuous_rotate p)), project_rotate] at h
  simp only [mul_one] at h
  exact h.symm

theorem deg_hopf : HasDegree n f ↔ S3.HasDegree (2*n) (f ∘ hopf) := by
  constructor
  · intro h
    exact ⟨continuous_iff.mp h.1, by rw [project_hopf h.1, h.2]⟩
  · intro h
    have hc := continuous_iff.mpr h.1
    exact ⟨hc, ext_hopf ((project_hopf hc n).symm.trans h.2)⟩

theorem hopf_neg (q : S3) : hopf (-q) = hopf q := by
  apply Subtype.ext
  funext i
  have h := (S3.rotate_deg pole i).parity q
  norm_num at h
  exact h

theorem project_odd (hf : Continuous f) (hn : n ∉ range (2 * ·)) :
    S3.project n (f ∘ hopf) = 0 := by
  have ho : Odd n := Nat.not_even_iff_odd.mp (by
    rintro ⟨k,hk⟩
    exact hn ⟨k, by dsimp; omega⟩)
  funext q
  have h := congrFun (S3.project_right n (-1) (f ∘ hopf)) q
  have e : ∀ p : S3, p * -1 = -p := fun p => by rw [S3.mul_antipode, mul_one]
  rw [show (fun p => (f ∘ hopf) (p * -1)) = f ∘ hopf from funext fun p => by
    rw [e, Function.comp_apply, hopf_neg]; rfl] at h
  dsimp only at h
  rw [e, (S3.project_deg (ci (continuous_iff.mp hf)) n).parity, ho.neg_one_pow,
    neg_one_smul] at h
  apply smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [two_smul ℝ, Pi.zero_apply, smul_zero, ← eq_neg_iff_add_eq_zero]
  exact h

theorem project_deg (hf : Continuous f) (n) : HasDegree n (project n f) := by
  rw [deg_hopf, ← project_hopf hf]
  exact S3.project_deg (ci (continuous_iff.mp hf)) _

theorem HasDegree.project (hf : HasDegree n f) (m : ℕ) :
    project m f = if m = n then f else 0 := by
  apply ext_hopf
  rw [← project_hopf hf.1, (deg_hopf.mp hf).project_of_deg]
  simp only [mul_right_inj' (by decide : 2 ≠ 0)]
  split <;> rfl

theorem complete (hf : Continuous f) (h : ∀ n, project n f = 0) : f = 0 := by
  refine ext_hopf (S3.complete (continuous_iff.mp hf) fun n => ?_)
  by_cases hn : n ∈ range (2 * ·)
  · obtain ⟨m,rfl⟩ := hn
    rw [project_hopf hf, h]
    rfl
  · exact project_odd hf hn

theorem hasSum (hf : Cm S2 ∞ f) (x : S2) : HasSum (fun n => project n f x) (f x) := by
  obtain ⟨q,rfl⟩ := S3.hopf_surjective x
  have hi : Function.Injective (fun n : ℕ => 2*n) := fun _ _ h => by dsimp at h; omega
  rw [show (fun n => project n f (hopf q)) =
    (fun n => S3.project n (f ∘ hopf) q) ∘ (2 * ·) from
      funext fun n => congrFun (project_hopf hf.continuous n).symm q, hi.hasSum_iff]
  · exact S3.hasSum (hf.comp cd_hopf) q
  · exact fun n hn => congrFun (project_odd hf.continuous hn) q

theorem through_hopf (hf : Continuous f) (n) :
    S3.Through (2*n) (f ∘ hopf) ↔ ∀ m > n, project m f = 0 := by
  rw [S3.through_iff, and_iff_right (continuous_iff.mp hf)]
  constructor
  · intro h m hm
    exact ext_hopf ((project_hopf hf m).symm.trans (h _ (by omega)))
  · intro h k hk
    by_cases h' : k ∈ range (2 * ·)
    · obtain ⟨m,rfl⟩ := h'
      dsimp at hk
      rw [project_hopf hf, h _ (by omega)]
      rfl
    · exact project_odd hf h'

theorem cm_coord {k} (i) : Cm S2 k (fun x => x.1 i) := sph.cm_incl.apply i

theorem band_mul_coord (hf : Continuous f) (h : ∀ m > n, project m f = 0) (i) :
    ∀ m > n+1, project m (fun x => x.1 i • f x) = 0 := by
  apply (through_hopf ((cm_coord (k := ∞) i).continuous.smul hf) _).mp
  rw [show 2*(n+1) = 2 + 2*n by omega]
  exact (S3.rotate_deg pole i).through.smul ((through_hopf hf _).mpr h)

omit [CompleteSpace E] in
theorem parity (hf : HasDegree n f) (x : S2) : f (-x) = (-1:ℝ)^n • f x := by
  conv => lhs; rw [← hf.2]
  conv => rhs; rw [← hf.2]
  unfold project
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change kernel n (-x) y • f y = _ • (kernel n x y • _)
  rw [smul_smul, kernel, kernel, show (-x).1 = -x.1 from rfl, neg_dotProduct,
    legendre_neg, mul_left_comm]

/-! ## Smoothness -/

omit [CompleteSpace E] in
private theorem poly_i (p : Polynomial ℝ) (x : S2) (hf : Continuous f) :
    Integrable (fun y => p.eval (x.1 ⬝ᵥ y.1) • f y) prob2 :=
  by
    have cp : Continuous (fun x => p.eval x) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
      | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop
    exact ci ((cp.comp (cm_lat (k := ∞) x.1).continuous).smul hf)

omit [CompleteSpace E] in
theorem cm_poly {k} (p : Polynomial ℝ) (hf : Continuous f) :
    Cm S2 k (fun x => ∫ y, p.eval (x.1 ⬝ᵥ y.1) • f y ∂prob2) := by
  induction p using Polynomial.induction_on generalizing f with
  | C a => simp only [Polynomial.eval_C]; exact cm_const
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add, add_smul, integral_add (poly_i p _ hf) (poly_i q _ hf)]
    exact (hp hf).add (hq hf)
  | monomial n a hp =>
    let p := Polynomial.C a * Polynomial.X^n
    let g i (y : S2) := y.1 i • f y
    have cg i : Continuous (g i) := (cm_coord (k := ∞) i).continuous.smul hf
    have eq (x : S2) :
        ∫ y, (Polynomial.C a * Polynomial.X^(n+1)).eval (x.1 ⬝ᵥ y.1) • f y ∂prob2 =
          ∑ i, x.1 i • ∫ y, p.eval (x.1 ⬝ᵥ y.1) • g i y ∂prob2 := by
      simp_rw [← integral_smul]
      rw [← integral_finsetSum]
      rotate_left
      · exact fun i _ => (poly_i p x (cg i)).smul (x.1 i)
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only [g]
      rw [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X]
      change (p.eval _ * ∑ i, x.1 i * y.1 i) • _ = _
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, mul_smul, mul_smul]
    rw [funext eq]
    exact Cm.sum fun i _ => (cm_coord i).smul (hp (cg i))

omit [CompleteSpace E] in
theorem cm_project {k} (hf : Continuous f) (n : ℕ) : Cm S2 k (project n f) := by
  have h := cm_poly (k := k) (Polynomial.C (2*n+1:ℝ) * legendrePoly n) hf
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h
  exact h

omit [CompleteSpace E] in
theorem HasDegree.cm {k} (hf : HasDegree n f) : Cm S2 k f :=
  hf.2 ▸ cm_project hf.1 n

theorem deg_iff :
    HasDegree n f ↔ Cm S2 2 f ∧ lap f = (-(n:ℝ)*(n+1)) • f := by
  constructor
  · intro h
    refine ⟨h.cm, ext_hopf ?_⟩
    apply smul_right_injective (S3 → E) (by norm_num : (4:ℝ) ≠ 0)
    change (4:ℝ) • _ = (4:ℝ) • ((-(n:ℝ)*(n+1)) • (f ∘ hopf))
    rw [← lap_hopf h.cm, (deg_hopf.mp h).lap, smul_smul]
    push_cast
    congr 1
    ring
  · rintro ⟨hc,hl⟩
    exact deg_hopf.mpr (s3deg_of_lap n hc hl)

theorem project_eigen (hf : Cm S2 2 f) (n : ℕ) :
    project n (lap f) = (-(n:ℝ)*(n+1)) • project n f := by
  have hl : Continuous (lap f) := by
    change Continuous (fun x => lap f x)
    simp only [lap, Finset.sum_apply]
    apply continuous_finsetSum
    intro i _
    exact ((hf.frD isDFrame i (r := 1) le_rfl).frD isDFrame i (r := 0) le_rfl).continuous
  apply ext_hopf
  apply smul_right_injective (S3 → E) (by norm_num : (4:ℝ) ≠ 0)
  change (4:ℝ) • _ = (4:ℝ) • ((-(n:ℝ)*(n+1)) • (project n f ∘ hopf))
  rw [← project_hopf hl, ← S3.project_smul, ← lap_hopf hf,
    S3.project_eigen (hf.comp cd_hopf), project_hopf hf.continuous, smul_smul]
  push_cast
  congr 1
  ring

theorem Rderiv_project (hf : Cm S2 1 f) (i n) :
    Rderiv i (project n f) = project n (Rderiv i f) := by
  have hc := (hf.frD isDFrame i (r := 0) le_rfl).continuous
  apply ext_hopf
  apply smul_right_injective (S3 → E) (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [← Qderiv_hopf (cm_project hf.continuous _), ← project_hopf hc, ← S3.project_smul,
    ← Qderiv_hopf hf, ← project_hopf hf.continuous]
  exact S3.Qderiv_project (hf.comp cd_hopf) ..

theorem rapid (hf : Cm S2 ∞ f) (k : ℕ) (w) : ∃ C, ∀ (n : ℕ) x,
    (n+1:ℝ)^k * ‖Rderivs w (project n f) x‖ ≤ C := by
  obtain ⟨C,h⟩ := S3.rapid (hf.comp cd_hopf) k w
  refine ⟨C, fun n x => ?_⟩
  obtain ⟨q,rfl⟩ := S3.hopf_surjective x
  apply le_trans _ (h (2*n) q)
  rw [project_hopf hf.continuous, Qderivs_hopf (cm_project hf.continuous _),
    Pi.smul_apply, Function.comp_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  push_cast
  gcongr
  · linarith
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-! ## Funk–Hecke -/

theorem zonal_deg (n : ℕ) (x : S2) : HasDegree n (legendre n ∘ lat x.1) :=
  deg_iff.mpr ⟨((cm_lat _).postcomp (cd_legendre n)).order 2, lap_zonal x n⟩

theorem kernel_deg (n : ℕ) (x : S2) : HasDegree n (kernel n x) :=
  deg_hopf.mpr ((deg_hopf.mp (zonal_deg n x)).smul (2*n+1))

theorem integral_zonal (x : S2) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ y, g (x.1 ⬝ᵥ y.1) ∂prob2 = (∫ t in (-1:ℝ)..1, g t)/2 := by
  let u : S2 := ⟨Pi.single 2 1, by simp⟩
  obtain ⟨q,rfl⟩ := rotate_transitive u x
  rw [← integral_rotate _ q]
  simp_rw [dot_rotate, show u.1 = Pi.single 2 1 from rfl, single_one_dotProduct]
  rw [← integral_map prob_mp_height.measurable.aemeasurable]
  · rw [prob_mp_height.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, smul_eq_mul]
    ring
  · rw [prob_mp_height.map_eq]
    exact ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).smul_measure _

theorem continuous_zonal (x : S2) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    Continuous (fun y : S2 => g (x.1 ⬝ᵥ y.1)) :=
  hg.comp_continuous (cm_lat (k := ∞) x.1).continuous fun y => abs_le.mp (abs_lat x y)

private theorem zonal_pole (n : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) (y : S2) :
    project n (g ∘ lat pole.1) y =
      project n (g ∘ lat pole.1) pole * legendre n (lat pole.1 y) := by
  let f (x : S2) : ℂ := g (lat pole.1 x)
  have hc : Continuous f := Complex.continuous_ofReal.comp (continuous_zonal pole hg)
  obtain ⟨q,rfl⟩ := S3.hopf_surjective y
  have h : S3.project (2*n) (f ∘ hopf) q = _ :=
    S3.project_axial (ci (continuous_iff.mp hc))
      (fun p t => by unfold Function.comp f; rw [S3.hopf_mul, lat_axial])
      (fun p t => congrArg f (S3.hopf_mul_axial p t)) n q
  have e : project n f = fun y => Complex.ofReal (project n (g ∘ lat pole.1) y) :=
    project_clm (continuous_zonal pole hg) Complex.ofRealCLM
  rw [project_hopf hc, e, Function.comp_apply, Function.comp_apply, S3.hopf_one,
    ← legendre_hopf_pole, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

theorem zonal_center (n : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) (x : S2) :
    project n (g ∘ lat x.1) x = ((∫ t in (-1:ℝ)..1, g t * legendre n t)/2) * (2*n+1) := by
  rw [project, ← integral_zonal x (g := fun t => g t * legendre n t)
    (hg.mul (cd_legendre n).continuous.continuousOn),
    ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [kernel, Function.comp_apply, lat, smul_eq_mul]
  ring

theorem project_zonal (n : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) (x y : S2) :
    project n (g ∘ lat x.1) y =
      ((∫ t in (-1:ℝ)..1, g t * legendre n t)/2) * kernel n x y := by
  obtain ⟨q,rfl⟩ := rotate_transitive pole x
  obtain ⟨z,rfl⟩ : ∃ z, rotate q z = y := ⟨rotate q⁻¹ y, by
    rw [← rotate_mul, mul_inv_cancel, rotate_one]⟩
  have h : (g ∘ lat (rotate q pole).1) ∘ rotate q = g ∘ lat pole.1 :=
    funext fun y => congrArg g (dot_rotate q pole y)
  change (project n _ ∘ rotate q) z = _
  rw [kernel_rotate, ← project_rotate, h,
    zonal_pole n hg, zonal_center n hg, mul_assoc]
  rfl

theorem int_project {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : S2 → F} (hf : Continuous f) (hg : Continuous g) (B : E →L[ℝ] F →L[ℝ] G) (n) :
    ∫ x, B (f x) (project n g x) ∂prob2 =
      ∫ x, B (project n f x) (g x) ∂prob2 := by
  have h := S3.int_project (continuous_iff.mp hf) (continuous_iff.mp hg) B (2*n)
  rw [project_hopf hf, project_hopf hg] at h
  rw [← integral_hopf, ← integral_hopf]
  · exact h
  · exact (B.continuous.comp (project_deg hf n).1).clm_apply hg
  · exact (B.continuous.comp hf).clm_apply (project_deg hg n).1

theorem funk (hf : HasDegree n f) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1))
    (x : S2) :
    ∫ y, g (x.1 ⬝ᵥ y.1) • f y ∂prob2 =
      ((∫ t in (-1:ℝ)..1, g t * legendre n t)/2) • f x := by
  rw [← hf.2]
  refine (int_project (continuous_zonal x hg) hf.1 (ContinuousLinearMap.lsmul ℝ ℝ) n).trans ?_
  rw [project, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change project n (g ∘ lat x.1) y • f y = _ • (kernel n x y • f y)
  rw [project_zonal n hg, mul_smul]

theorem legendre_int (m n : ℕ) :
    ∫ t in (-1:ℝ)..1, legendre m t * legendre n t =
      if m = n then 2/(2*n+1:ℝ) else 0 := by
  have h := (zonal_center n (cd_legendre m).continuous.continuousOn pole).symm
  rw [(zonal_deg m pole).project n] at h
  split
  next he =>
    rw [ite_eq_left he.symm, Function.comp_apply, lat, pole.2, legendre_one] at h
    rw [eq_div_iff (by positivity)]
    linear_combination 2*h
  next he =>
    rw [ite_eq_right (Ne.symm he), Pi.zero_apply, mul_eq_zero,
      or_iff_left (by positivity), div_eq_zero_iff] at h
    exact h.resolve_right (by norm_num)

/-! ## Assembly -/

theorem providesPeterOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : PeterOn E where
  integral_hopf := integral_hopf
  project_hopf := project_hopf
  deg_hopf := deg_hopf
  project_rotate _ := project_rotate _
  project_deg := project_deg
  project_of_deg := HasDegree.project
  project_eigen := project_eigen
  complete := complete
  deg_iff := deg_iff
  smooth := HasDegree.cm
  parity := parity
  Rderiv_project := Rderiv_project
  rapid := rapid
  hasSum := hasSum
  band_mul_coord := band_mul_coord
  funk := funk

theorem providesPeter : Peter where
  forTarget := providesPeterOn
  legendre_hopf := legendre_hopf
  kernel_symm := kernel_symm
  kernel_deg := kernel_deg
  kernel_cont := kernel_cont
  kernel_bound := kernel_bound
  kernel_Rderivs := kernel_Rderivs
  legendre_one := legendre_one
  legendre_lower := legendre_lower
  legendre_rec := legendre_rec
  legendre_neg := legendre_neg
  legendre_bound := legendre_bound
  legendre_ode := legendre_ode
  legendre_deriv_bound := legendre_deriv_bound
  deriv_legendre := deriv_legendre
  legendre_int := legendre_int

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.S2.providesPeter

end S2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
