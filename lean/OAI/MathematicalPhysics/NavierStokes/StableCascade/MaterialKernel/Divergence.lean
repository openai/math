module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Reader
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.VariationWithRelabeling
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.VectorIdentities

/-!
# Reading the signal via divergence (IV §CO.f)

Reinterpret the recovered conormal equation by changing labels. We have
an exact formula for the metric signal as the reported kernel minus two
traceless endpoint actions, up to correcting the code's Jacobian
entry (`Controls.decompose`).

Apply angular divergence to this decomposition, leaving a one-sided
operator on the principal kernel. Angular blur differentiates with
small loss. One-sided separation detects the endpoint actions.

Thus with the final input from conormal descent (`Finish`), we can
recover the metric signal up to blur to the required accuracy (`decode`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set Filter
open Real (exp)
open scoped FastCol Fast Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Changing labels

Write `J = jacobianWithin v`; we know `mat ≈ strip J`. For changing labels,
want to put a traceless matrix (`flat J`) inside `dK₀`, and put the
leftover scalar into a *fee* defining the scalar field in the signal.

It helps to make this transformation **exact** despite only approximate
agreement. And for regularity estimates we don't want any derivatives
in our definition of the fee. So we correct `mat` so as to retain its
scalar part (mean = normalized trace), with traceless part exactly
`flat J`. This correction is small and the original code predicts
the exact fee needed after correction. See `decompose`.
-/

section

/-- Normalized trace. -/
def mean : AsymptoticMatrix3 →ₗ[𝓡] 𝓡 where
  toFun C := C.trace / 3
  map_add' := by simp [add_div]
  map_smul' := by simp [mul_div_assoc]

def flat (C : AsymptoticMatrix3) : AsymptoticMatrix3 := C - mean C • 1

theorem mean_scale (c : 𝓡) : mean (c • 1) = c := by
  simp [mean]

theorem mean_flat (C) : mean (flat C) = 0 := by
  rw [flat, map_sub, mean_scale, sub_self]

theorem flat_strip (C) : flat (strip C) = flat C := by
  rw [flat, flat, strip, map_sub, mean_scale, sub_smul]
  abel

theorem mean_norm (C) : ‖mean C‖ ≤ ‖C‖ := by
  change ‖C.trace / 3‖ ≤ _
  rw [norm_div, show ‖(3 : 𝓡)‖ = 1 by trop [], div_one]
  exact norm_trace_ultra C

theorem flat_norm (C) : ‖flat C‖ ≤ ‖C‖ := by
  unfold flat
  trop [mean_norm C]

theorem flat_close (C D) : ‖flat C - flat D‖ ≤ ‖C - D‖ := by
  convert flat_norm (C - D) using 2
  rw [flat, flat, flat, map_sub, sub_smul]
  abel

theorem le_strip {C} (h : mean C = 0) : ‖C‖ ≤ ‖strip C‖ := by
  have := flat_norm (strip C)
  rwa [flat_strip, flat, h, zero_smul, sub_zero] at this

namespace Code

def fee : Code →ₗ[𝓡] 𝓡 :=
  mean.coprod (mean.comp (LinearMap.fst ..)) -
    (3 : 𝓡) • ((mean.comp (LinearMap.snd ..)).comp (LinearMap.snd ..)).comp (LinearMap.snd ..)

theorem fee_apply (z : Code) : fee z = mean z.left + mean z.right - 3 * mean z.mat := rfl

theorem fee_norm (z : Code) : ‖fee z‖ ≤ ‖z‖ := by
  rw [fee_apply]
  trop [mean_norm z.left, mean_norm z.right, mean_norm z.mat, z.split]

/-- Correct derivative, preserving scalar part. -/
def adjust (z : Code) (J : AsymptoticMatrix3) : Code :=
  (z.left, z.right, z.v, flat J + mean z.mat • 1)

theorem adjust_close (z : Code) (J) :
    ‖z.adjust J - z‖ ≤ ‖strip J - z.mat‖ := by
  have h := flat_close (strip J) z.mat
  rw [flat_strip, flat.eq_def z.mat, sub_sub_eq_add_sub] at h
  change ‖(z.left - z.left, z.right - z.right, z.v - z.v, flat J + mean z.mat • 1 - z.mat)‖ ≤ _
  simpa [Prod.norm_def] using h

end Code

variable {A : Aperture} {m : Motion} {x X : AsymptoticVector3}
  {v : AsymptoticVector3 → AsymptoticVector3} {t : 𝓡}

namespace Motion

def instant (m : Motion) (v : AsymptoticVector3 → AsymptoticVector3) (h : AsymptoticVector3 → 𝓡)
    (x : AsymptoticVector3) (t : 𝓡) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  dK₀ (m.A t x) (m.D v t x) X + (h x + m.clock t) • K₀ (m.A t x) X

end Motion

namespace Controls

variable (H : Controls A m)
include H

theorem D_regular (hv : RegularAt v x) : Regular (fun t => m.D v t x) := by
  simp only [H.D_formula hv]
  exact .add
    (.add (H.dA_regular.after (.prod .id (.const x)))
      ((H.A_regular.sliceCds_right_open isOpen_univ [v x]).after (.prod .id (.const x))))
    (.matMul (H.A_regular.after (.prod .id (.const x))) (.const _))

open Aperture

theorem signal_bundles (hx : x ∈ A.domain) (hv : RegularAt v x) (h) :
    Bundles m A.angles (m.instant v h x) (m.signal v h x) where
  time := H.time
  len := H.length
  domain := A.isOpen_angles
  eq _ _ := rfl
  joint := by
    let S := A.angles ×ˢ m.I
    have ha : RegularOn (fun p => m.A p.2 x) S :=
      H.A_regular.after (.prod RegularOn.id.snd (.const x))
    have hb : RegularOn (fun p => m.D v p.2 x) S := (H.D_regular hv).after RegularOn.id.snd
    have hd := Frozen.reg_dK₀.comp (.prod ha (.prod hb RegularOn.id.fst))
      (fun _ hp => ⟨H.det_ne hp.2 hx, angle_ne_zero hp.1⟩)
    have hk := Frozen.reg_K₀.comp (.prod ha RegularOn.id.fst)
      (fun _ hp => ⟨H.det_ne hp.2 hx, angle_ne_zero hp.1⟩)
    exact hd.add (.smul (.add (.const (h x)) (H.regular_clock.after RegularOn.id.snd)) hk)

omit H in
theorem dK₀_split (M B U V : AsymptoticMatrix3) (r : 𝓡) (X) :
    dK₀ M (B + U + V - r • M) X =
      dK₀ M B X + dK₀ M U X + dK₀ M V X - r • dK₀ M M X := by
  simp only [dK₀, dirDerivWithin_univ, map_add, map_sub, map_smul]

theorem instant_eq (hx : x ∈ A.domain) (hv : RegularAt v x)
    (ht : t ∈ m.I) (hX : X ∈ A.angles) (h)
    {C r} (hc : C = flat (jacobianWithin univ v x) + r • 1) :
    m.instant v h x t X =
      (dK₀ (m.A t x) (m.dA t x) X + m.clock t • K₀ (m.A t x) X) +
      dirDerivWithin univ (v x) (fun y => K₀ (m.A t y) X) x +
      dirDerivWithin univ (C *ᵥ X) (K₀ (m.A t x)) X -
      C * K₀ (m.A t x) X - K₀ (m.A t x) X * Cᵀ +
      (h x + r * 5) • K₀ (m.A t x) X := by
  have hD : m.D v t x =
      m.dA t x + dirDerivWithin univ (v x) (m.A t) x + m.A t x * C - r • m.A t x := by
    rw [H.D_formula hv, hc, mul_add, mul_smul_comm, mul_one, ← add_assoc, add_sub_cancel_right]
    rfl
  have hn := H.det_ne ht hx
  have hX' := angle_ne_zero hX
  rw [Motion.instant, hD, dK₀_split, H.dK₀_base hx ht hX,
    Frozen.transform hn C hX', Frozen.scale hn hX',
    smul_smul, mul_neg, neg_smul, add_smul, add_smul]
  abel

theorem signal_eq (hx : x ∈ A.domain) (hv : RegularAt v x) (hX : X ∈ A.angles) (h)
    {C r} (hc : C = flat (jacobianWithin univ v x) + r • 1) :
    m.signal v h x X =
      m.echo x X + m.baseTerm x (v x) X + m.pushTerm x C X -
      C * m.principal x X - m.principal x X * Cᵀ + (h x + r * 5) • m.principal x X := by
  have hp : (x, X) ∈ A.domain ×ˢ A.angles := ⟨hx, hX⟩
  have h0 := H.principal.ci hp
  have h1 := ((H.principal.left X).deriv (v x)).ci (x := x) hp
  have h2 := ((H.principal.right x).deriv (C *ᵥ X)).ci (x := X) hp
  rw [Motion.baseTerm, Motion.pushTerm, ← dirDerivWithin_eq_sum_asymptoticUnitVec,
    ← dirDerivWithin_eq_sum_asymptoticUnitVec]
  exact ((H.signal_bundles hx hv h).ci hX).equal
    ((((((H.echo.ci hp).add h1).add h2).sub (integrate_left h0 C)).sub
      (integrate_right h0 Cᵀ)).add (h0.smul _))
    fun _ ht => H.instant_eq hx hv (H.itv ht) hX h hc

omit H in
theorem settle (a b d L E B P : AsymptoticMatrix3) (hL : Lᵀ = L) {C r}
    (hc : C = d + r • 1) :
    E + (a * L + (b * L)ᵀ + P + B) =
      (E + B + P - C * L - L * Cᵀ + (mean a + mean b - 3 * r + r * 5) • L) +
      (flat a + d) * L + L * (flat b + d)ᵀ := by
  rw [Matrix.transpose_mul, hL, hc,
    show mean a + mean b - 3 * r + r * 5 = mean a + mean b + r + r by ring]
  simp only [flat, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, add_mul, mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, add_smul]
  abel

/-- Decomposition of the corrected report: the signal with fee, plus
traceless left and right actions. Here `z` is the uncorrected code. -/
theorem decompose (hx : x ∈ A.domain) (hv : RegularAt v x) (hX : X ∈ A.angles)
    {z : Code} (hz : v x = z.v) {h : AsymptoticVector3 → 𝓡} (hf : h x = Code.fee z) :
    m.report x (z.adjust (jacobianWithin univ v x)) X =
      m.signal v h x X +
      (flat z.left + flat (jacobianWithin univ v x)) * m.principal x X +
      m.principal x X * (flat z.right + flat (jacobianWithin univ v x))ᵀ := by
  rw [H.signal_eq hx hv hX h (r := mean z.mat) rfl, hz, hf]
  exact settle _ _ _ _ _ _ _ (H.principal_symm hx hX) rfl

theorem signal_symm (hx : x ∈ A.domain) (hv : RegularAt v x) (hX : X ∈ A.angles) (h) :
    (m.signal v h x X)ᵀ = m.signal v h x X := by
  have hi := (H.signal_bundles hx hv h).ci hX
  refine (integrate_trans hi).equal hi fun t ht => ?_
  simp only [Motion.instant, Matrix.transpose_add, Matrix.transpose_smul, Frozen.symm_K₀,
    Frozen.symm_dK₀ (H.det_ne (H.itv ht) hx) _ (angle_ne_zero hX)]

end Controls
end

/-! ## Angular divergence -/

def selector (i : Fin 3) : AsymptoticMatrix3 := Matrix.of fun _ j => if i = j then 1 else 0

/-- Matrix whose three rows are copies of the angular divergence. -/
def divMat (f : AsymptoticVector3 → AsymptoticMatrix3) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  ∑ i, selector i * dirDerivWithin univ (asymptoticUnitVec i) f X

theorem sel_mul (i) (C : AsymptoticMatrix3) (j k) : (selector i * C) j k = C i k := by
  simp [Matrix.mul_apply, selector]

theorem sel_small (i) (C : AsymptoticMatrix3) : ‖selector i * C‖ ≤ ‖C‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun j k => ?_
  rw [sel_mul]
  exact Matrix.norm_entry_le_entrywise_sup_norm _

variable {A : Aperture} {m : Motion} {x X : AsymptoticVector3}
variable {f g : AsymptoticVector3 → AsymptoticMatrix3}

theorem divMat_zero (hf : RegularAt f X)
    (h : ∀ k, cdiv univ (fun Y => (f Y).col k) X = 0) : divMat f X = 0 := by
  ext j k
  rw [divMat, Matrix.sum_apply, Matrix.zero_apply, ← h k]
  simp only [sel_mul, cdiv, hf.cdr.dirDerivWithin_col, Matrix.col_apply]

theorem divMat_congr (h : f =ᶠ[𝓝 X] g) : divMat f X = divMat g X := by
  simp only [divMat, ← cds_singleton, cds_congr_nhds h]

theorem divMat_add (hf : RegularAt f X) (hg : RegularAt g X) :
    divMat (fun Y => f Y + g Y) X = divMat f X + divMat g X := by
  simp only [divMat, hf.cdr.dirDerivWithin_add hg.cdr, mul_add, Finset.sum_add_distrib]

theorem divMat_right (hf : RegularAt f X) (C : AsymptoticMatrix3) :
    divMat (fun Y => f Y * C) X = divMat f X * C := by
  simp only [divMat, hf.cdr.dirDerivWithin_matMul
    (RegularAt.const C).cdr, dirDerivWithin_const, mul_zero, add_zero,
    Finset.sum_mul, mul_assoc]

theorem divMat_smul (hf : RegularAt f X) (c : 𝓡) :
    divMat (fun Y => c • f Y) X = c • divMat f X := by
  simpa only [mul_smul_comm, mul_one] using divMat_right hf (c • 1)

namespace Controls
variable (H : Controls A m) {v : AsymptoticVector3 → AsymptoticVector3}
include H

theorem div_signal (hx : x ∈ A.domain) (hv : RegularAt v x) (hX : X ∈ A.angles) (h) :
    divMat (m.signal v h x) X = 0 := by
  have b := H.signal_bundles hx hv h
  refine divMat_zero (b.atPoint hX) fun k => b.div_zero hX ?_
  intro t ht
  have hk : RegularAt (K₀ (m.A t x)) X := (H.principal.right x).at_instant ht ⟨hx, hX⟩
  have hd := H.det_ne ht hx
  have hn := Aperture.angle_ne_zero hX
  have hu : RegularAt (dK₀ (m.A t x) (m.D v t x)) X :=
    (Frozen.reg_dK₀.comp (.prod (.const _) (.prod (.const _) .id))
      (fun _ (hy : _ ∈ A.angles) => ⟨hd, Aperture.angle_ne_zero hy⟩)).regAt
        (A.isOpen_angles.mem_nhds hX)
  refine ((hu.col k).cdiv_add ((RegularAt.const (h x + m.clock t)).smul (hk.col k))).trans ?_
  rw [cdiv_smul_post, Frozen.div_K₀ hd hn, Frozen.div_dK₀ hd _ hn, smul_zero, add_zero]

end Controls

/-- Divergence after left action on a solenoidal matrix. Strip off a
scalar to get a canonical operator. -/
def checkOp (a : AsymptoticMatrix3) : COp 1 :=
  fun s => selector (Sym.oneEquiv.symm s) * strip a

theorem checkOp_single (a : AsymptoticMatrix3) (i) :
    checkOp a (i ::ₛ Sym.nil) = selector i * strip a := by
  unfold checkOp
  rw [show i ::ₛ Sym.nil = Sym.oneEquiv i by rfl, Equiv.symm_apply_apply]

theorem checkOp_canon (a : AsymptoticMatrix3) : (checkOp a).Canon := by
  intro s hs i
  obtain ⟨j, rfl⟩ := Sym.oneEquiv.surjective s
  change 2 ∈ j ::ₛ Sym.nil at hs
  have hj : 2 = j := by simpa using hs
  subst j
  rw [show Sym.oneEquiv (2 : Fin 3) = 2 ::ₛ Sym.nil by rfl, checkOp_single, sel_mul]
  simp [strip]

theorem checkOp_norm (a : AsymptoticMatrix3) : ‖strip a‖ ≤ ‖checkOp a‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  rw [← sel_mul i (strip a) i j, ← checkOp_single]
  exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (norm_le_pi_norm _ _)

theorem div_check (hf : RegularAt f X) (hd : divMat f X = 0) (a : AsymptoticMatrix3) :
    divMat (fun Y => a * f Y) X = (checkOp a).actMat f X := by
  have eq : (fun Y => a * f Y) = (fun Y => strip a * f Y + a 2 2 • f Y) := by
    funext Y
    simp [strip, sub_mul]
  rw [eq, divMat_add ((RegularAt.const (strip a)).matMul hf) ((RegularAt.const _).smul hf),
    divMat_smul hf, hd, smul_zero, add_zero, Op.actMat, sum_multi_one]
  simp only [divMat, (RegularAt.const (strip a)).cdr.dirDerivWithin_matMul hf.cdr,
    dirDerivWithin_const, zero_mul, zero_add, checkOp_single, md_single, mul_assoc]

variable {n : ℕ} {ε : ℝ}

theorem Blur.transpose (hf : Blur A n f ε) :
    Blur A n (fun Y => (f Y)ᵀ) ε := by
  intro X hX τ
  rw [← Matrix.norm_transpose]
  simpa only [Moment.apply, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.transpose_transpose] using hf X hX τ

theorem blur_div (he : 0 ≤ ε) (h : ∀ i, Blur A n (dirDerivWithin univ (asymptoticUnitVec i) f) ε) :
    Blur A n (divMat f) ε := by
  intro X hX τ
  simp only [Moment.apply, divMat, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he fun i _ => ?_
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  exact (sel_small ..).trans (h i X hX τ)

theorem Sight.turn (hx : x ∈ A.domain) (hX : X ∈ A.cone) {v}
    (hv : ‖v‖ ≤ exp (-A.β)) :
    Sight A (fun _ => x) (fun t => X + t • v) where
  paths := by
    have h : ‖v‖ ≤ exp (-100 * A.α) := by trop [hv, A.budget]
    exact ⟨_, A.base_zero, v, ⟨h, (norm_le_pi_norm _ _).trans h⟩, .const x, .line X v⟩
  maps t ht := ⟨hx, A.cone_angles (A.cone_add hX (by trop [hv, ht, A.budget]))⟩

namespace Controls
variable (H : Controls A m) {z : Code}
include H

theorem blur_div_report (hx : x ∈ A.domain)
    (hf : Blur A n (m.report x z) ε) (he : 0 ≤ ε) :
    Blur A n (divMat (m.report x z)) (exp A.β * ε) := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  have hr : RegularOn (m.report x z) A.angles :=
    (H.reg_report z).comp (f := fun Y => (x, Y)) (.prod (.const x) .id) fun _ hY => ⟨hx, hY⟩
  refine blur_div (mul_nonneg (Real.exp_nonneg _) he) fun i => ?_
  have hv : ‖(cpowN A.β)⁻¹ • asymptoticUnitVec i‖ ≤ exp (-A.β) := by trop [norm_asymptoticUnitVec i]
  have hd : Blur A n (fun X => fderiv 𝓡 (m.report x z) X ((cpowN A.β)⁻¹ • asymptoticUnitVec i)) ε :=
    hf.direction (hv.trans (by trop [A.budget]))
      (fun _ hX => H.disc_report (.turn hx hX hv) (.const z))
      fun _ hX => (hr.regAt (A.isOpen_angles.mem_nhds
        (A.cone_angles hX))).diff.hasFDerivAt.hasLineDerivAt _
  rw [← norm_cpowN]
  exact (hd.const_smul (cpowN A.β)).congr fun _ _ => by
    rw [dirDerivWithin_univ, map_smul, smul_inv_smul₀ (cpowN_pos _).ne']

variable (hs : Separates A m) (hx : x ∈ A.domain) {v : AsymptoticVector3 → AsymptoticVector3}
  (hv : RegularAt v x) (hz : v x = z.v) {h : AsymptoticVector3 → 𝓡} (hf : h x = Code.fee z)

include hx hv hz hf

/-- Take divergence in the decomposition of the corrected report.
The signal and the right action are solenoidal. -/
theorem div_readout (hX : X ∈ A.angles) :
    divMat (m.report x (z.adjust (jacobianWithin univ v x))) X =
      (checkOp (flat z.left + flat (jacobianWithin univ v x))).actMat (m.principal x) X := by
  have hp := (H.principal.right x).atPoint (x := X) ⟨hx, hX⟩
  have hd := divMat_zero hp (H.principal_div hx hX)
  have sg := (H.signal_bundles hx hv h).atPoint hX
  refine (divMat_congr (Filter.eventually_of_mem
    (A.isOpen_angles.mem_nhds hX) (fun _ hY => H.decompose hx hv hY hz hf))).trans ?_
  rw [divMat_add (sg.add ((RegularAt.const _).matMul hp)) (hp.matMul (.const _)),
    divMat_add sg ((RegularAt.const _).matMul hp), H.div_signal hx hv hX h,
    divMat_right hp, hd, div_check hp hd, zero_add, zero_mul, add_zero]

include hs

theorem left_small (he : 0 ≤ ε)
    (hb : Blur A n (m.report x (z.adjust (jacobianWithin univ v x))) ε) :
    ‖flat z.left + flat (jacobianWithin univ v x)‖ ≤ exp A.β * ε := by
  refine (le_strip (by rw [map_add, mean_flat, mean_flat, add_zero])).trans
    ((checkOp_norm _).trans (hs.left (n := n) (by decide) hx (checkOp_canon _) ?_))
  exact (H.blur_div_report hx hb he).congr fun _ hX =>
    (H.div_readout hx hv hz hf (A.cone_angles hX)).symm

theorem right_small (he : 0 ≤ ε)
    (hb : Blur A n (m.report x (z.adjust (jacobianWithin univ v x))) ε) :
    ‖flat z.right + flat (jacobianWithin univ v x)‖ ≤ exp A.β * ε := by
  let z' : Code := (z.right, z.left, z.v, z.mat)
  have hz' : v x = z'.v := hz
  have hf' : h x = Code.fee z' := hf.trans (by rw [Code.fee_apply, Code.fee_apply, add_comm])
  apply H.left_small (n := n) hs hx hv hz' hf' he
  refine hb.transpose.congr fun X hX => ?_
  have ha := A.cone_angles hX
  rw [H.decompose hx hv ha hz hf, H.decompose hx hv ha hz' hf']
  simp only [Matrix.transpose_add, H.signal_symm hx hv ha,
    Matrix.transpose_mul, H.principal_symm hx ha, Matrix.transpose_transpose]
  exact add_right_comm ..

/-- Remove both traceless actions. -/
theorem blur_signal (he : 0 ≤ ε)
    (hb : Blur A n (m.report x (z.adjust (jacobianWithin univ v x))) ε) :
    Blur A n (m.signal v h x) (exp (2 * A.β) * ε) := by
  refine (hb.mono (by trop [A.budget, he])).of_close fun X hX => ?_
  rw [norm_sub_rev, H.decompose hx hv (A.cone_angles hX) hz hf,
    add_assoc, add_sub_cancel_left]
  have hl := H.left_small hs hx hv hz hf he hb
  have hr := H.right_small hs hx hv hz hf he hb
  have hp : ‖m.principal x X‖ ≤ exp (100 * A.α) :=
    (H.jet_principal hx (A.cone_angles hX)).bound [] (by simp)
  refine um_add ((norm_matMul_le ..).trans (by trop [A.budget, he, hp, hl]))
    ((norm_matMul_le ..).trans ?_)
  rw [Matrix.norm_transpose]
  trop [A.budget, he, hp, hr]

end Controls

/-- Given the fine descent output in sufficiently many windows,
recover the angular signal throughout the core. -/
public theorem decode (H : Controls A m) (hs : Separates A m)
    {R : Grid} (hg : R.Valid A 1) (hc : A.Cover (Finish m R n)) :
    ∃ v h, NullSignal A m v h := by
  obtain ⟨r, hr⟩ := hs.reader H n
  let v := field r
  let h := fun x => Code.fee (r x)
  have nv : NearlyInternalOn v A.domain := hr.ni.snd.snd.fst
  have nh : NearlyInternalOn h A.domain := hr.ni.linear Code.fee
  have wv : A.Wide v (exp A.d) := hr.wide_v.weaken (by trop [A.budget])
  have wh : A.Wide h (exp A.d) := fun _ hx _ hd =>
    ((hr.wide hx hd).contract Code.fee Code.fee_norm).weaken (by trop [A.budget])
  have hdir : {u | ‖u‖ ≤ exp (-1000 * A.q)} ⊆ A.wide := fun _ hu => A.core_wide (A.step_core hu)
  have hd := A.core_subset_domain
  have rv := wv.regOn A.region nv
  refine ⟨v, h, rv.mono hd, (wh.regOn A.region nh).mono hd,
    fun _ hx => (wv.cjet A.region nv (hd hx)).mono_set hdir,
    fun _ hx => (wh.cjet A.region nh (hd hx)).mono_set hdir,
    fun _ hx => hr.low (hd hx) (hr.correct H hg hc hx), n, ?_⟩
  intro x hx b hb
  -- The reader is correct, so the needed correction is tiny and
  -- we still have a good blur estimate for the corrected report.
  obtain ⟨hp, hj⟩ := hr.correct H hg hc hx
  have ha := H.report_close (hd hx) hp (((r x).adjust_close _).trans hj)
  have ht := H.blur_signal hs (hd hx) (rv.regAt (A.isOpen_domain.mem_nhds (hd hx)))
    (h := h) (z := r x) rfl rfl (by positivity) ha
  exact (ht.mono (by trop [A.budget])).approx hb

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
