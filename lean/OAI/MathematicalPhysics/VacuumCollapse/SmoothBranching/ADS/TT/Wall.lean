module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Series
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Disk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP

/-!
# Wall uniqueness, reflection and half-solutions

The chiral field gives three Maxwell columns in the right frame.
Their summed stress yields a useful multiplier identity on
the half-cylinder: for periodic solutions, a bulk integral of the
squared norm (weighted by height z) equals a boundary flux integral.
Flux is pointwise non-positive if the angular tracefree part vanishes.
Thus such a field is zero. This avoids unique continuation or
quantitative eigenmode bounds.

We first do the stress algebra over arbitrary fields of
characteristic zero for reuse in zoom calculus.

We also derive the frame reflection formulae (including on first jets) and give
the quilt extension of a mirror-matched pair; `HalfFree.weight` gives
an explicit rapidity bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Stress

open Matrix WCart

variable {E : Type} [Field E]

/-- Spatial stress as a linear operation on the matrix of row
products. -/
def spatial (P : M3 E) : M3 E :=
  P.trace • 1 - (P + Pᵀ)

def cross (P : M3 E) (j : Fin 3) : E :=
  P (fstC j) (sndC j) - P (sndC j) (fstC j)

def tensor (χ : E) : M3 E →ₗ[E] Matrix (Fin 4) (Fin 3) E where
  toFun P := of <| Fin.cases (fun j => χ * cross P j) (fun i j => spatial P i j)
  map_add' P Q := by
    ext a j
    cases a using Fin.cases <;>
      simp [cross, spatial] <;> ring
  map_smul' z P := by
    ext a j
    cases a using Fin.cases <;>
      simp [cross, spatial] <;> ring

lemma tensor_time (χ : E) (P : M3 E) (j) : tensor χ P 0 j = χ * cross P j := rfl

lemma tensor_space (χ : E) (P : M3 E) (i j) : tensor χ P i.succ j = spatial P i j := rfl

lemma cross_transpose (P : M3 E) (j) : cross Pᵀ j = -cross P j := by simp [cross]

lemma tensor_dual (χ : E) (P : M3 E) : tensor χ Pᵀ = tensor (-χ) P := by
  ext a j
  cases a using Fin.cases
  · simp only [tensor_time, cross_transpose, neg_mul, mul_neg]
  · simp only [tensor_space, spatial, trace_transpose, transpose_transpose, add_comm P]

/-- The raw first order system used for the stress identity.
No symmetry assumed here. -/
structure Columns (χ : E) (P : M3 E) (dP : Fin 4 → M3 E) : Prop where
  div j : ∑ i : Fin 3, dP i.succ i j = 0
  ev i j : χ * dP 0 i j =
    dP (fstC i).succ (sndC i) j - dP (sndC i).succ (fstC i) j + 3 * P i j

variable {χ : E} {A B : M3 E} {dA dB : Fin 4 → M3 E}

lemma Columns.right (h : Columns χ A dA) (R : M3 E) :
    Columns χ (A * R) (fun a => dA a * R) where
  div j := by simp only [mul_apply]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, h.div]; simp
  ev i j := by
    simp only [mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, h.ev]
    ring

lemma Columns.tensor_div (h : Columns χ A dA) (j) :
    ∑ a, tensor χ (dA a) a j = 3 * cross A j := by
  rw [Fin.sum_univ_succ, tensor_time, cross, mul_sub, h.ev, h.ev]
  simp only [tensor_space, spatial, Matrix.sub_apply, Matrix.add_apply, transpose_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, h.div, zero_add, cross]
  simp [Echo.D2.sum_rotate j, Matrix.trace, Matrix.one_apply, Echo.D2.cycle j]
  ring

lemma conservation (ha : Columns χ A dA) (hb : Columns (-χ) B dB) (j) :
    ∑ a, tensor χ (dA a * Bᵀ + A * (dB a)ᵀ) a j = 0 := by
  simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib]
  have ht (X Y : M3 E) : X * Yᵀ = (Y * Xᵀ)ᵀ := by rw [transpose_mul, transpose_transpose]
  simp_rw [fun a => ht A (dB a), tensor_dual]
  rw [(ha.right _).tensor_div, (hb.right _).tensor_div, ht A B, cross_transpose, mul_neg,
    neg_add_cancel]

private def raw (d : Fin 4 → M3 E) (i j : Fin 3) :=
  d (fstC i).succ (sndC i) j - d (sndC i).succ (fstC i) j

open Echo.D2 (cycle eliminate sum_rotate) in
private lemma raw_symm (hs : ∀ a, Stf (dA a)) (hd : ∀ j, ∑ i, dA i.succ i j = 0)
    (i j : Fin 3) : raw dA i j = raw dA j i := by
  have h (k) : raw dA (fstC k) (sndC k) = raw dA (sndC k) (fstC k) := by
    have e := hd k
    simp only [sum_rotate k, raw, cycle k, fun a => eliminate k (hs a)] at e ⊢
    linear_combination e
  rcases show j = i ∨ j = fstC i ∨ j = sndC i from by fin_cases i <;> fin_cases j <;> decide with
    rfl|rfl|rfl
  · rfl
  · simpa only [cycle i] using h (sndC i)
  · simpa only [cycle i] using (h (fstC i)).symm

lemma of_dirac [CharZero E] (hχ : χ * χ = -1) (hs : ∀ a, Stf (dA a))
    (h : dirac χ A dA = 0) : Columns χ A dA := by
  have hd j : ∑ i, dA i.succ i j = 0 := congrFun (congrArg Prod.snd h) j
  refine ⟨hd, fun i j => ?_⟩
  have he : dA 0 = -(χ • symcurl A (dA ∘ Fin.succ)) :=
    eq_neg_of_add_eq_zero_left (congrArg Prod.fst h)
  rw [he, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, mul_neg, ← mul_assoc, hχ,
    neg_mul, one_mul, neg_neg]
  change (raw dA i j + raw dA j i) / 2 + 3 * A i j = raw dA i j + 3 * A i j
  rw [raw_symm hs hd j i, add_self_div_two]

def bar [Star E] (A : M3 E) : M3 E := A.map star

lemma Columns.bar [StarRing E] (h : Columns χ A dA) :
    Columns (star χ) (bar A) (bar ∘ dA) where
  div j := by
    simpa only [star_sum, star_zero] using! congrArg star (h.div j)
  ev i j := by
    simpa only [star_mul', star_add, star_sub, star_ofNat] using! congrArg star (h.ev i j)

structure Multiplier (z : E) (dn : Fin 4 → V3 E) : Prop where
  time : dn 0 = 0
  diag i : dn i.succ i = z
  off i j : i ≠ j → dn i.succ j + dn j.succ i = 0

lemma trace_spatial (P : M3 E) : (spatial P).trace = P.trace := by
  simp [spatial]
  ring

lemma spatial_symm (P : M3 E) (i j) : spatial P i j = spatial P j i := by
  have h : (spatial P)ᵀ = spatial P := by simp [spatial, add_comm Pᵀ]
  exact congrArg (fun M : M3 E => M j i) h

lemma tensor_contract {z : E} {dn} (hd : Multiplier z dn) (P : M3 E) (χ) :
    ∑ a, (tensor χ P *ᵥ dn a) a = z * P.trace := by
  rw [Fin.sum_univ_succ, hd.time, mulVec_zero, Pi.zero_apply, zero_add, ← trace_spatial P]
  simp only [mulVec, dotProduct, Matrix.trace, diag_apply, tensor_space, Fin.sum_univ_three,
    hd.diag, spatial_symm P 1 0, spatial_symm P 2 0, spatial_symm P 2 1]
  linear_combination spatial P 0 1 * hd.off 0 1 (by decide) +
    spatial P 0 2 * hd.off 0 2 (by decide) + spatial P 1 2 * hd.off 1 2 (by decide)

lemma multiplier_identity (ha : Columns χ A dA) (hb : Columns (-χ) B dB)
    {z : E} {dn} (hd : Multiplier z dn) (n : V3 E) :
    ∑ a, (tensor χ (dA a * Bᵀ + A * (dB a)ᵀ) *ᵥ n + tensor χ (A * Bᵀ) *ᵥ dn a) a =
      z * (A * Bᵀ).trace := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [tensor_contract hd]
  unfold mulVec dotProduct
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, conservation ha hb]
  simp

open ATF

def quad (n : V3 E) (P : M3 E) := n ⬝ᵥ P *ᵥ n

lemma quad_transpose (n : V3 E) (P : M3 E) : quad n Pᵀ = quad n P := by
  rw [quad, quad, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

lemma trace_tang_mul (n : V3 E) (P : M3 E) :
    (tang n * P).trace = P.trace - quad n P := by
  rw [tang, sub_mul, Matrix.one_mul, trace_sub, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm, ← dotProduct_mulVec, quad]

lemma quad_tang (n : V3 E) (A B : M3 E) :
    quad n (A * tang n * B) = quad n (A * B) - quad n A * quad n B := by
  simp only [quad, ← mulVec_mulVec, tang]
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_sub,
    mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]

variable {n : V3 E}

lemma wall (hn : n ⬝ᵥ n = 1) (χ : E) (P : M3 E) :
    ∑ i, n i * (tensor χ P *ᵥ n) i.succ = P.trace - (quad n P + quad n Pᵀ) := by
  change n ⬝ᵥ spatial P *ᵥ n = _
  rw [spatial, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul, hn, mul_one]
  rfl

lemma wall_zero [CharZero E] (hn : n ⬝ᵥ n = 1) (χ : E) (ha : Stf A) (hb : Stf B)
    (h : tang n * A * tang n = ((tang n * A * tang n).trace/2) • tang n) :
    ∑ i, n i * (tensor χ (A * Bᵀ) *ᵥ n) i.succ = -(quad n A * quad n B / 2) := by
  rw [hb.1, wall hn, transpose_mul, hb.1, ha.1]
  rw [trace_mul_cycle, tang_mul_tang hn, trace_tang_mul, ha.2] at h
  have e : (tang n * A * tang n * B).trace = quad n A * quad n B / 2 := by
    rw [h, Matrix.smul_mul, trace_smul, trace_tang_mul, hb.2, smul_eq_mul]
    ring
  rw [Matrix.mul_assoc (tang n) A, Matrix.mul_assoc, trace_tang_mul, quad_tang,
    trace_mul_cycle A, trace_mul_cycle B, Matrix.mul_assoc, trace_tang_mul,
    trace_mul_comm B] at e
  linear_combination e

lemma quad_bar [StarRing E] (hn : ∀ i, star (n i) = n i) :
    quad n (bar A) = star (quad n A) := by
  simp only [quad, bar, mulVec, dotProduct, star_sum, star_mul', hn, map_apply]

lemma flux_zero [CharZero E] [StarRing E] {F : Type} [Field F] [Algebra F E]
    {v : Fin 3 → F} (hv : v ⬝ᵥ v = 1) (hn : n = algebraMap F E ∘ v) (hs : ∀ i, star (n i) = n i)
    (χ : E) (ha : IsSTF A) (h : atf v A = 0) :
    ∑ i, n i * (tensor χ (A * Aᴴ) *ᵥ n) i.succ =
      -(quad n A * star (quad n A) / 2) := by
  have hb : Stf (bar A) := ha.map (starRingEnd _)
  have un : n ⬝ᵥ n = 1 := by rw [hn, ← RingHom.map_dotProduct, hv, map_one]
  rw [atf_eq_of_symm v ha.1, ← hn] at h
  rw [← quad_bar hs]
  exact wall_zero un χ ha hb (sub_eq_zero.mp h)

end Stress
end

open scoped Extensions.Matrix

open Matrix MeasureTheory Set
open scoped ContDiff Real Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure HasJet (x : ESU) (f : ESU → E) (df : Fin 4 → E) : Prop where
  smooth : CmAt ESU ∞ f x
  eq : jet f x = df

lemma hasJet {x : ESU} {f : ESU → E} (hf : CmAt ESU ∞ f x) : HasJet x f (jet f x) :=
  ⟨hf, rfl⟩

namespace HasJet

variable {x : ESU} {f : ESU → E} {df : Fin 4 → E} {g : ESU → F} {dg : Fin 4 → F}

lemma clm (hf : HasJet x f df) (A : E →L[ℝ] F) :
    HasJet x (fun y => A (f y)) (fun i => A (df i)) where
  smooth := cmAt_const.clm_apply hf.smooth
  eq := by rw [← hf.eq]; exact funext (frD_clm _ hf.smooth.one A)

lemma bilin (hf : HasJet x f df) (hg : HasJet x g dg) (B : E →L[ℝ] F →L[ℝ] G) :
    HasJet x (fun y => B (f y) (g y))
      (fun i => B (df i) (g x) + B (f x) (dg i)) where
  smooth := hf.smooth.bilin hg.smooth B
  eq := by rw [← hf.eq, ← hg.eq]; exact funext (frD_bilin hf.smooth.one hg.smooth.one B)

lemma prod (hf : HasJet x f df) (hg : HasJet x g dg) :
    HasJet x (fun y => (f y, g y)) (fun i => (df i, dg i)) where
  smooth := hf.smooth.prodMk hg.smooth
  eq := by rw [← hf.eq, ← hg.eq]; exact funext (frD_prodMk _ hf.smooth.one hg.smooth.one)

variable {m n : ℕ}

lemma mv {a : ESU → Matrix (Fin m) (Fin n) ℂ} {da} {v : ESU → CV n} {dv}
    (ha : HasJet x a da) (hv : HasJet x v dv) :
    HasJet x (fun y => a y *ᵥ v y) (fun i => da i *ᵥ v x + a x *ᵥ dv i) :=
  ha.bilin hv (blin (mulVecBilin ..))

variable {a b : ESU → CM 3} {da db : Fin 4 → CM 3}

lemma mat (ha : HasJet x a da) (hb : HasJet x b db) :
    HasJet x (fun y => a y * b y) (fun i => da i * b x + a x * db i) :=
  ha.bilin hb matB

lemma transpose (ha : HasJet x a da) :
    HasJet x (fun y => (a y)ᵀ) (fun i => (da i)ᵀ) :=
  ha.clm transposeL

lemma adj (ha : HasJet x a da) :
    HasJet x (fun y => (a y)ᴴ) (fun i => (da i)ᴴ) :=
  (ha.clm barL).transpose

end HasJet

namespace Stress

def vecCast : V 3 →L[ℝ] CV 3 :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

def normal (x : ESU) : CV 3 := vecCast (S3.xyz x.2)

lemma jet_normal (x : ESU) : CmAt ESU ∞ normal x ∧
    Multiplier (ESU.z x : ℂ) (jet normal x) := by
  have hm : CmAt ESU ∞ (fun y => S3.xyz y.2) x := S3.cm_xyz.comp (cd_snd S3.reg) x
  have h := (hasJet hm).clm vecCast
  refine ⟨h.smooth, ?_⟩
  unfold normal
  rw [h.eq]
  have hs (i : Fin 3) k :
      vecCast (jet (fun y => S3.xyz y.2) x i.succ) k =
        ↑((S3.z x.2 • (Pi.single i 1 : V 3) + cross3 (Pi.single i 1) (S3.xyz x.2)) k) := by
    rw [jet, Ederiv_space hm.one, Qderiv_xyz]
    rfl
  have sk (i j : Fin 3) (u : V 3) :
      cross3 (Pi.single i 1) u j = -cross3 (Pi.single j 1) u i := by
    have e := cross3_dot (Pi.single i 1) u (Pi.single j 1)
    rw [cross3_swap u] at e
    simpa using e
  constructor
  · rw [jet, Ederiv_time hm.one]
    simp
  · intro i
    have e : cross3 (Pi.single i 1) (S3.xyz x.2) i = 0 := by linarith only [sk i i (S3.xyz x.2)]
    simp [hs, e, ESU.z]
  · intro i j h
    simp [hs, sk i j, h, Ne.symm h]

def currentC (f : ESU → CM 3) (x : ESU) : CV 4 :=
  tensor Complex.I (f x * (f x)ᴴ) *ᵥ normal x

variable {f : ESU → CM 3}

lemma columns (hf : Free f) (x) : Columns Complex.I (f x) (jet f x) := by
  refine of_dirac Complex.I_mul_I (fun i => ?_) (congrFun hf.dirac x)
  apply (stf_iff _).mpr
  have e : (fun y => flaw (f y)) = 0 := funext fun y => (stf_iff _).mp (hf.stf y)
  refine (frD_clm ESU.frame (hf.smooth x).one flaw i).symm.trans ?_
  rw [e, frD_zero]
  rfl

lemma current_div (hf : Free f) (x) :
    CmAt ESU ∞ (currentC f) x ∧
    ∑ a, jet (currentC f) x a a = (ESU.z x : ℂ) * (f x * (f x)ᴴ).trace := by
  have j := hasJet (hf.smooth x)
  have u := ((j.mat j.adj).clm ((tensor Complex.I).restrictScalars ℝ).toContinuousLinearMap).mv
    (hasJet (jet_normal x).1)
  refine ⟨u.smooth, ?_⟩
  have hc := columns hf x
  have hb := hc.bar
  rw [show star Complex.I = -Complex.I from Complex.conj_I] at hb
  have e := u.eq
  change jet (currentC f) x = _ at e
  rw [e]
  exact multiplier_identity hc hb (jet_normal x).2 _

private lemma deriv_zero {p F : ℝ → ℝ} {w : ℝ} (hw : 0 < w) (hp : Function.Periodic p w)
    (hd : ∀ t, HasDerivAt p (F t) t) (hF : ∀ t, 0 ≤ F t) (t) : F t = 0 := by
  have hm : Monotone p :=
    monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => (hd s).deriv.symm ▸ hF s
  have h (a b) : p a ≤ p b := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/w)
    exact (hm (show a ≤ b + n*w by linarith only [(div_lt_iff₀ hw).mp hn])).trans_eq (hp.nat_mul n b)
  have e : p = fun _ => p t := funext fun _ => le_antisymm (h ..) (h ..)
  rw [← (hd t).deriv, e, deriv_const]

local notation "μ" => area3.restrict Quilt.hemi

lemma current_vanish {J : Fin 4 → ESU → ℝ}
    (hj : ∀ a, Cm ESU ∞ (J a))
    (hd : ∀ t q, 0 < S3.z q → 0 ≤ ∑ a, Ederiv a (J a) (t,q))
    (hw : ∀ t (u : S2), ∑ i, u.val i • J i.succ (t, S3.equator u) ≤ 0)
    (hp : ∀ t q, J 0 (t + 2*π,q) = J 0 (t,q))
    (t) : ∀ᵐ q ∂μ, ∑ a, Ederiv a (J a) (t,q) = 0 := by
  let p (s : ℝ) := ∫ q, J 0 (s,q) ∂μ
  let F (s : ℝ) := ∫ q, Ederiv 0 (J 0) (s,q) ∂μ
  have per : Function.Periodic p (2*π) := by intro s; simp [p, hp]
  have diff (s) : HasDerivAt p (F s) s :=
    S3.deriv_int (g' := fun t q => Ederiv 0 (J 0) (t,q))
      (fun _ => (hj 0).continuous.comp (continuous_const.prodMk continuous_id))
      ((hj 0).Ederiv 0).continuous (fun _ _ => hasDerivAt_Ederiv (hj 0 _).one) _
  have hi (s : ℝ) (a) : Integrable (fun q => Ederiv a (J a) (s,q)) μ :=
    (((hj a).Ederiv a).continuous.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ..)
  have hn (s) : 0 ≤ᵐ[μ] (fun q => ∑ a, Ederiv a (J a) (s,q)) :=
    S3.ae_half_pos.mono fun q => hd s q
  have hl (s : ℝ) : ∫ q, ∑ a, Ederiv a (J a) (s,q) ∂μ ≤ F s := by
    simp_rw [Fin.sum_univ_succ (n := 3)]
    rw [integral_add (hi s 0)]
    swap
    · exact integrable_finsetSum _ fun i _ => hi s i.succ
    apply add_le_of_nonpos_right
    simp_rw [fun (i : Fin 3) q => Ederiv_space (hj i.succ (s,q)).one i]
    refine le_of_eq_of_le (integral_Qdiv_half (f := fun i q => J i.succ (s,q))
      (fun i q _ => ((hj i.succ (s,q)).slice_right S3.reg).one)) ?_
    exact integral_nonpos (hw s)
  have e := deriv_zero (by positivity) per diff
    (fun s => (integral_nonneg_of_ae (hn s)).trans (hl s)) t
  exact (integral_eq_zero_iff_of_nonneg_ae (hn t)
    (integrable_finsetSum _ fun a _ => hi t a)).mp <|
      le_antisymm ((hl t).trans_eq e) (integral_nonneg_of_ae (hn t))

def current (f : ESU → CM 3) (a : Fin 4) (x : ESU) : ℝ := (currentC f x a).re

lemma current_pos (hf : Free f) (x) (hx : 0 ≤ ESU.z x) :
    ESU.z x * ‖f x‖^2 ≤ ∑ a, Ederiv a (current f a) x := by
  have e (a) : Ederiv a (current f a) x = (jet (currentC f) x a a).re :=
    frD_clm ESU.frame (current_div hf x).1.one
      (Complex.reCLM.comp (ContinuousLinearMap.proj a)) a
  simp_rw [e]
  rw [← Complex.re_sum, (current_div hf x).2, Complex.re_ofReal_mul, trace_mul_comm]
  exact mul_le_mul_of_nonneg_left (sq_norm_le _) hx

lemma current_flux (hf : Free f) (h : trace f = 0) (t) (u : S2) :
    ∑ i, u.val i • current f i.succ (t, S3.equator u) ≤ 0 := by
  let x : ESU := (t, S3.equator u)
  have h' : (2/3 : ℂ) • atf u.val (f x) = 0 := congrFun h (t,u)
  have hn : normal x = algebraMap ℝ ℂ ∘ u.val := by
    rw [normal, show S3.xyz x.2 = _ from S3.xyz_equator u]
    rfl
  simp only [current, smul_eq_mul, ← Complex.re_ofReal_mul, ← Complex.re_sum]
  have e (i) : (u.val i : ℂ) = normal x i := by rw [hn]; rfl
  simp_rw [e, currentC]
  change (∑ i, normal x i * (tensor Complex.I (f x * (f x)ᴴ) *ᵥ normal x) i.succ).re ≤ 0
  rw [flux_zero u.property hn (fun i => by rw [← e]; simp) _ (hf.stf x)
      ((smul_eq_zero.mp h').resolve_left (by norm_num)),
    Complex.star_def, Complex.mul_conj]
  simp
  exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)

lemma ae_zero (hf : Free f) (h : trace f = 0) (t) : ∀ᵐ q ∂μ, f (t,q) = 0 := by
  have per (s q) : f (s+2*π,q) = f (s,q) := by
    have e (a b) : f (a + π,-b) = -f (a,b) := hf.projective (a,b)
    have m := e (s+π) (-q)
    rw [e s q, Quilt.opp, neg_neg] at m
    rwa [two_mul, ← add_assoc]
  have hv := current_vanish (J := current f)
    (fun a x => ((hasJet (current_div hf x).1).clm
      (Complex.reCLM.comp (ContinuousLinearMap.proj a))).smooth)
    (fun s q hq => (mul_nonneg hq.le (sq_nonneg _)).trans (current_pos hf (s,q) hq.le))
    (current_flux hf h)
    (fun s q => by simp [current, currentC, per, normal])
    t
  filter_upwards [hv, S3.ae_half_pos] with q hv hq
  by_contra e
  exact (current_pos hf (t,q) hq.le).trans_eq hv |>.not_gt
    (mul_pos hq (pow_pos (norm_pos_iff.mpr e) _))

end Stress

local notation "WaveF" => ESU → CM 3

variable {f g : WaveF}

lemma Free.zero_of_trace (hf : Free f) (h : trace f = 0) : f = 0 := by
  funext ⟨t,q⟩
  suffices (fun p => f (t,p)) = 0 from congrFun this q
  apply ((hf.smooth.continuous.comp (continuous_const.prodMk continuous_id)).ae_eq_iff_eq
    area3 continuous_const).mp
  change ∀ᵐ p ∂area3, f (t,p) = 0
  rw [S3.area_split, ae_add_measure_iff]
  refine ⟨Stress.ae_zero hf h t, ?_⟩
  rw [← S3.half_mp_neg.map_eq, S3.embedding_neg.ae_map_iff]
  filter_upwards [Stress.ae_zero hf h (t-π)] with p hp
  have e : f (t-π+π,-p) = -f (t-π,p) := hf.projective (t-π,p)
  rwa [sub_add_cancel, hp, neg_zero] at e

def traceL : (ESU → CM 3) →ₗ[ℂ] (cyl → CM 3) where
  toFun := trace
  map_add' f g := by funext x; simp [trace, atf_add, smul_add]
  map_smul' z f := by funext x; simp [trace, atf_smul, smul_comm _ z]

lemma free_iff : Free f ↔ ∃ c, Fast c ∧ synth c = f :=
  ⟨fun h => ⟨_, fast_amp (h.tt 0).smooth, h.reconstruct⟩,
    by rintro ⟨_, hc, rfl⟩; exact hc.free⟩

lemma Free.sub (hf : Free f) (hg : Free g) : Free (f-g) := by
  obtain ⟨c, hc, rfl⟩ := free_iff.mp hf
  obtain ⟨d, hd, rfl⟩ := free_iff.mp hg
  have hn : Fast ((-1 : ℂ) • d) := hd.mono fun i => by simp
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (synth d), ← hd.synth_smul, ← hc.synth_add hn]
  exact (hc.add hn).free

lemma trace_inj (hf : Free f) (hg : Free g) (he : trace f = trace g) : f = g := by
  apply sub_eq_zero.mp
  apply (hf.sub hg).zero_of_trace
  exact (traceL.map_sub f g).trans (sub_eq_zero.mpr he)

/-! ## Reflection, including the wall -/

open Spin WCart

lemma flipO_eq (q : S3) : flipO q = -(rot3 q)ᵀ := by
  rw [flipO, rot_eq, S3.rotate_inv]
  ext i j : 1; simp [rot3]

lemma flipO_equator (u : S2) :
    flipO (S3.equator u) = refM (Complex.ofReal ∘ u.val) := by
  let x : ESU := (0, S3.equator u)
  have hx : ESU.z x = 0 := S3.z_equator _
  have hw : ESU.mirrorO x = refM u.val := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [ESU.mirrorO_wall hx, show S3.xyz x.2 = u.val from S3.xyz_equator _, refM, sub_mulVec,
      one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  refine (flipO_mirrorO x).trans ?_
  rw [hw]
  ext i j : 1
  by_cases h : i = j <;> simp [refM, vecMulVec, h]

lemma hasJet_flipO (x) :
    HasJet x (fun y => flipO y.2) (Fin.cases 0 (pullO (flipO x.2))) := by
  have hc : Cm S3 ∞ (fun q => (rot3 q)ᵀ) :=
    fun q => (cmAt_const (y := transposeL)).clm_apply (cm_rot3 q)
  have hm : CmAt ESU ∞ (fun y => flipO y.2) x := by
    simp_rw [flipO_eq]; exact hc.neg.comp (cd_snd S3.reg) x
  refine ⟨hm, ?_⟩
  funext a; cases a using Fin.cases with
  | zero => rw [jet, Ederiv_time hm.one]; simp
  | succ i =>
    rw [jet, Ederiv_space hm.one, Fin.cases_succ, pullO, flipO_det]
    simp only [flipO_eq]
    refine (frD_neg _ (hc.one _) _).trans ?_
    rw [← Qderiv, Q_rotT, neg_mul, smul_neg]
    norm_num

lemma HasJet.mirror [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {x : ESU} {u : ESU → E} {du}
    (h : HasJet (ESU.mirror x) u du) :
    HasJet x (fun y => u (ESU.mirror y))
      (Fin.cases (du 0) fun i => ∑ j, flipO x.2 j i • du j.succ) := by
  refine ⟨h.smooth.comp x (ESU.cd_mirror x), ?_⟩
  rw [← h.eq, flipO_mirrorO x]
  funext a
  rw [jet, Ederiv_mirror, ESU.mirrorRot_eq, Fin.sum_univ_succ]
  cases a using Fin.cases <;>
    simp only [ESU.spatialBlock_zero_zero, ESU.spatialBlock_zero_succ,
      ESU.spatialBlock_succ_zero, ESU.spatialBlock_succ_succ, jet,
      zero_smul, one_smul, Finset.sum_const_zero, add_zero, zero_add,
      Fin.cases_zero, Fin.cases_succ, Matrix.map_apply]
  simp_rw [algebraMap_smul]

lemma HasJet.replace {x : ESU} {u : ESU → E} {du d'}
    (h : HasJet x u du) (e : ∀ i, du i = d' i) : HasJet x u d' :=
  ⟨h.smooth, h.eq.trans (funext e)⟩

variable {x : ESU}

lemma HasJet.flip {df} (h : HasJet (ESU.mirror x) f df) :
    HasJet x (flip f) (pullDC (flipO x.2) (f (ESU.mirror x)) df) := by
  have j := hasJet_flipO x
  refine ((j.transpose.mat h.mirror).mat j).replace fun i => ?_
  cases i using Fin.cases <;> simp [pullDC, pullC, add_mul]

def flipV (u : ESU → CV 3) (x : ESU) := (flipO x.2)ᵀ *ᵥ u (ESU.mirror x)

lemma HasJet.flipV {u : ESU → CV 3} {du} (h : HasJet (ESU.mirror x) u du) :
    HasJet x (flipV u) (pullDV (flipO x.2) (u (ESU.mirror x)) du) := by
  refine ((hasJet_flipO x).transpose.mv h.mirror).replace fun i => ?_
  cases i using Fin.cases <;> simp [pullDV]

lemma HasJet.flipB {b : ESU → RHS ℂ} {db} (h : HasJet (ESU.mirror x) b db) :
    HasJet x (flipB b) (pullDB (flipO x.2) (b (ESU.mirror x)) db) :=
  (h.clm (.fst ..)).flip.prod (h.clm (.snd ..)).flipV

section
variable [DiracTheory]

lemma stf_flip (hs : IsSTF (f (ESU.mirror x))) : IsSTF (flip f x) :=
  pullC_stf (flipO_orth _) hs

lemma d_flip (h : CmAt ESU ∞ f (ESU.mirror x)) (hs : IsSTF (f (ESU.mirror x))) (χ) :
    d χ (flip f) x = flipB (d (-χ) f) x := by
  rw [d, (hasJet h).flip.eq, flip_pullC, dirac_pull (flipO_orth _) hs, flipO_det, mul_neg_one]
  rfl

lemma q_flip {b : ESU → RHS ℂ} (h : CmAt ESU ∞ b (ESU.mirror x))
    (hs : IsSTF (b (ESU.mirror x)).1) (χ) :
    q χ (flipB b) x = (flipO x.2)ᵀ *ᵥ q (-χ) b (ESU.mirror x) := by
  rw [q, (hasJet h).flipB.eq, flipB, compat_pull (flipO_orth _) hs, flipO_det, mul_neg_one]
  rfl

lemma d_flip_zero (h : CmAt ESU ∞ f (ESU.mirror x)) (hs : IsSTF (f (ESU.mirror x)))
    {χ} (hd : d (-χ) f (ESU.mirror x) = 0) : d χ (flip f) x = 0 := by
  rw [d_flip h hs, flipB, hd]
  simp [pullB, pullC]

end

section
open ATF
variable {R K' : Type} [Field R] [Field K'] [Algebra R K'] {n : V3 R}

lemma tang_ref (v : V3 K') (hv : v ⬝ᵥ v = 1) :
    tang v * (refM v)ᵀ = tang v := by
  rw [refM, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec,
    mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, tang_mulVec hv,
    zero_vecMulVec, smul_zero, sub_zero]

lemma atf_pull (hn : n ⬝ᵥ n = 1) (A : M3 K') :
    atf n (pullC (refM (algebraMap R K' ∘ n)) A) = atf n A := by
  let v : V3 K' := algebraMap R K' ∘ n
  have h := tang_ref v (by unfold v; rw [← RingHom.map_dotProduct, hn, map_one])
  have h' : refM v * tang v = tang v := by
    simpa only [transpose_mul, transpose_transpose, transpose_tang] using congrArg transpose h
  have e (B : M3 K') :
      tang v * pullC (refM v) B * tang v = tang v * B * tang v := by
    rw [pullC, ← mul_assoc, ← mul_assoc, h, mul_assoc, h']
  simp only [atf, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
  have ht : (pullC (refM v) A)ᵀ = pullC (refM v) Aᵀ := by
    simp [pullC, Matrix.mul_assoc]
  rw [ht, e, e]

lemma map_scaled_atf (φ : K' →+* K')
    (hφ : ∀ y, φ (algebraMap R K' y) = algebraMap R K' y) (A : M3 K') :
    ((2/3 : K') • atf n A).map φ = (2/3 : K') • atf n (A.map φ) := by
  have hs (z) (B : M3 K') : (z • B).map φ = φ z • B.map φ :=
    Matrix.map_smulₛₗ φ φ z (fun _ => map_mul φ _ _) B
  have ht (B : M3 K') : φ B.trace = (B.map φ).trace := by simp [Matrix.trace]
  have hp : (tang (algebraMap R K' ∘ n)).map φ = tang (algebraMap R K' ∘ n) := by
    ext i j
    by_cases h : i = j <;> simp [tang, vecMulVec, h, hφ]
  simp only [atf, hs, map_div₀, map_ofNat, Matrix.map_sub _ (map_sub φ),
    Matrix.map_add _ (map_add φ), Matrix.map_mul, map_inv₀, ht, hp]
  rfl

end

lemma trace_flip (f) : trace (flip f) = trace f := by
  funext x
  have hx : ESU.z (x.1, S3.equator x.2) = 0 := BCyl.z_embed x
  rw [trace, trace, flip_pullC, flipO_equator, ESU.mirror_eq_self_iff.mpr hx]
  congr 1
  exact atf_pull x.2.property _

lemma trace_bar (f) : trace (bar f) = bar (trace f) :=
  funext fun _ => (map_scaled_atf (starRingEnd ℂ) (by intro y; simp) _).symm

open ATF

def wallTang (w : cyl) : CM 3 := tang (algebraMap ℝ ℂ ∘ w.2.val)

lemma cm_equator {G : S3 → CM 3} (h : Cm ESU ∞ (fun y => G y.2)) :
    Cm cyl ∞ (fun w => G (S3.equator w.2)) :=
  h.comp BCyl.cd_embed

lemma cm_wallTang : Cm cyl ∞ wallTang := by
  have e (w : cyl) : wallTang w = (2 : ℂ)⁻¹ • (1 + flipO (S3.equator w.2)) := by
    rw [flipO_equator, refM, wallTang, tang, ← add_sub_assoc,
      ← two_smul ℂ, ← smul_sub, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    rfl
  rw [funext e]
  intro w
  have hh := cm_equator (G := flipO) (fun _ => (hasJet_flipO _).smooth) w
  exact cmAt_const.smul (cmAt_const.add hh)

private lemma cmAt_doTang {x : cyl} {P A : cyl → CM 3}
    (hp : CmAt cyl ∞ P x) (ha : CmAt cyl ∞ A x) :
    CmAt cyl ∞ (fun w =>
      let B := P w * ((2 : ℂ)⁻¹ • (A w + (A w)ᵀ)) * P w
      B - (B.trace/2) • P w) x := by
  have ht : CmAt cyl ∞ (fun w => (A w)ᵀ) x :=
    (cmAt_const (y := transposeL)).clm_apply ha
  let B w := P w * ((2 : ℂ)⁻¹ • (A w + (A w)ᵀ)) * P w
  have hb : CmAt cyl ∞ B x :=
    (hp.bilin ((cmAt_const (y := (2 : ℂ)⁻¹)).smul (ha.add ht)) matB).bilin hp matB
  have hs : CmAt cyl ∞ (fun w => (B w).trace) x :=
    (cmAt_const (y := (Matrix.traceLinearMap _ ℝ ℂ).toContinuousLinearMap)).clm_apply hb
  simp only [div_eq_mul_inv]
  exact hb.sub ((hs.mul cmAt_const).smul hp)

lemma cmAt_trace {w : cyl} (h : CmAt ESU ∞ f (BCyl.embed w)) :
    CmAt cyl ∞ (trace f) w :=
  (cmAt_const (y := (2/3 : ℂ))).smul
    (cmAt_doTang (cm_wallTang w) (h.comp w (BCyl.cd_embed w)))

/-! ## Piecewise regular solutions as quilts -/

open Quilt

def double (f g : WaveF) (b : Bool) : WaveF :=
  if b then f else flip g ∘ ESU.opposite

lemma mirror_opp_mem (hx : x ∈ ESU.half) : ESU.mirror (ESU.opposite x) ∈ ESU.half := by
  change 0 ≤ ESU.z _
  rwa [ESU.z_mirror, ESU.z_opposite, neg_neg]

variable [DiracTheory]

lemma Free.half (hf : Free f) : HalfFree f (flip f) where
  smooth_plus x _ := hf.smooth x
  smooth_minus _ _ := cmAt_flip hf.smooth.cmAt
  stf_plus x _ := hf.stf x
  stf_minus _ _ := stf_flip (hf.stf _)
  plus x _ := congrFun hf.dirac x
  minus _ _ := d_flip_zero hf.smooth.cmAt (hf.stf _) (by rw [neg_neg, hf.dirac]; rfl)
  matching _ _ := by rw [flip_flip]

lemma HalfFree.song (h : HalfFree f g) : Song (double f g) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (_|_) x hx
    · exact (cmAt_flip (h.smooth_minus _ (mirror_opp_mem hx))).comp x (ESU.cd_opposite x)
    · exact h.smooth_plus x hx
  · intro t q hq
    change f (t,q) = flip g (t,- -q)
    rw [opp]; exact h.matching _ hq
  · rintro (_|_) x hx
    · exact stf_flip (h.stf_minus _ (mirror_opp_mem hx))
    · exact h.stf_plus x hx
  · rintro (_|_) x hx
    · refine (d_opposite _ (flip g) _).trans ?_
      have hz := mirror_opp_mem hx
      exact d_flip_zero (h.smooth_minus _ hz) (h.stf_minus _ hz) (h.minus _ hz)
    · exact h.plus x hx

lemma HalfFree.extend (h : HalfFree f g) :
    EqOn (synth (stream (double f g))) f ESU.half ∧
    EqOn (flip (synth (stream (double f g)))) g ESU.half := by
  rw [h.song.reconstruct]
  refine ⟨fun x hx => h.song.toSeam.sew_pos hx, fun x hx => ?_⟩
  suffices sew (double f g) (ESU.mirror x) = flip g (ESU.mirror x) by
    rw [flip_pullC, this, ← flip_pullC, flip_flip]
  have e : ESU.opposite (ESU.mirror x) ∈ ESU.half := by
    change 0 ≤ ESU.z _
    rwa [ESU.z_opposite, ESU.z_mirror, neg_neg]
  have a := h.song.toSeam.sew_neg e
  change _ = flip g (ESU.opposite _) at a
  rwa [ESU.opposite_opposite] at a

section
omit [DiracTheory]

def timesD (n : ℕ) (u : ESU → E) : ESU → E := Ederivs (List.replicate n 0) u

lemma times_clm (n : ℕ) {u : ESU → E} {v : ESU → F} (t : ℝ) (a b : S3)
    (hu : CmAt ESU ∞ u (t,a)) (hv : CmAt ESU ∞ v (t,b))
    (L : E →L[ℝ] F) (e : ∀ s, v (s,b) = L (u (s,a))) :
    timesD n v (t,b) = L (timesD n u (t,a)) := by
  refine Eq.trans ?_ (ESU.isDFrame.frDs_clm (List.replicate n 0) (hu.order _) L)
  rw [timesD, Ederivs_time n (hv.order _), funext e]
  exact (Ederivs_time n (((cmAt_const (y := L)).clm_apply hu).order n)).symm

lemma times_flip (n : ℕ) (h : CmAt ESU ∞ f (ESU.mirror x)) :
    timesD n (flip f) x = turn x.2 (timesD n f (ESU.mirror x)) :=
  times_clm n x.1 (S3.mirror x.2) x.2 h (cmAt_flip h) ((turnL _).restrictScalars ℝ)
    (fun _ => flip_turn _ _)

def radius := 1 + Real.sqrt ‖hsB‖
lemma radius_one : 1 ≤ radius := le_add_of_nonneg_right (Real.sqrt_nonneg _)

lemma turn_bound (a A) : ‖turn a A‖ ≤ radius * ‖A‖ := by
  rw [radius, add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine (sq_norm_le _).trans ?_
  rw [hs_turn, mul_pow, Real.sq_sqrt (show 0 ≤ ‖hsB‖ from hsB.opNorm_nonneg), sq, ← mul_assoc]
  exact (Complex.re_le_norm _).trans (hsB.le_opNorm₂ ..)

end

def initialSet : Set ESU := ESU.half ∩ {x | x.1 = 0}

lemma HalfFree.weight (h : HalfFree f g) (n : ℕ) {B : ℝ}
    (hf : ∀ x ∈ initialSet, ‖timesD n f x‖ ≤ B)
    (hg : ∀ x ∈ initialSet, ‖timesD n g x‖ ≤ B) :
    Weight n (stream (double f g)) (gain * (radius * B)) := by
  have hr := le_trans zero_le_one radius_one
  apply h.song.weight
  rintro (_|_) q hq
  · have hx := mirror_opp_mem (x := (0,q)) hq
    change ‖Ederivs _ (fun x => flip g (ESU.opposite x)) _‖ ≤ _
    rw [Ederivs_opposite, ← timesD, times_flip _ (h.smooth_minus _ hx)]
    exact (turn_bound ..).trans (mul_le_mul_of_nonneg_left (hg _ ⟨hx, rfl⟩) hr)
  · exact le_trans (le_mul_of_one_le_left (norm_nonneg _) radius_one)
      (mul_le_mul_of_nonneg_left (hf (0,q) ⟨hq, rfl⟩) hr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
