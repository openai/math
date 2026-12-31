module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Interaction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polarization
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First overlapped symbol and its tags

Small calculus of limits of first jets (`Tip`). We want a `Spark`
to retain the tags differentiated off the individual interacting waves,
after applying the local action formula including stationary phase.

The real symbol at a resonance pairs two screen TT polarizations
(up to a factor). With two probe polarizations on each side, this
pairing has the form `F₁ᵀ * F₂`. We record the simple mechanism by
which tracefree variation in its symmetric part vanishes:
it suffices to know normalization (including its variation) on
each beam separately, *without differentiating any choices of screens*.

`glow` constructs `Spark.Glow` under such control of the real symbol
and limits for first jets of the complex signal. `duet_beta` factorizes
the relevant complex symbol. `echo_clean` is the actual variation result:
the real symbol (after factoring out the geometric weight) is clean
even when the inputs are only to first order on shell. Here we use the
Cd4 pairing law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Limits of first jets -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `a` has limit first jet that of `f`. In particular with ordinary
inputs, expresses agreement to first order. -/
structure Tip (x : E) (a : Hy (E → F)) (f : E → F) : Prop where
  ev : Ev (DifferentiableAt ℝ a x)
  diff : DifferentiableAt ℝ f x
  val : Limit (a x) (f x)
  deriv : Limit (fderiv ℝ a x) (fderiv ℝ f x)

namespace Tip

variable {x : E} {a b : Hy (E → F)} {f g : E → F}

lemma fixed (d : DifferentiableAt ℝ f x) : Tip x f f :=
  ⟨.of_forall d, d, .const _, .const _⟩

lemma id' (x : E) : Tip x id id := fixed differentiableAt_id

lemma const (c : F) : Tip x (fun _ => c) (fun _ => c) :=
  fixed (differentiableAt_const c)

lemma of_const {c : Hy F} {z : F} (h : Limit c z) :
    Tip x (fun _ => c) (fun _ => z) :=
  ⟨.of_forall (differentiableAt_const _), differentiableAt_const _, h,
    by simp; exact Limit.const _⟩

lemma retarget (h : Tip x a f) (dg : DifferentiableAt ℝ g x)
    (e : f x = g x) (d : fderiv ℝ f x = fderiv ℝ g x) : Tip x a g :=
  ⟨h.ev, dg, e ▸ h.val, d ▸ h.deriv⟩

lemma exact (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (e : f x = g x) (d : fderiv ℝ f x = fderiv ℝ g x) : Tip x f g :=
  (fixed df).retarget dg e d

lemma left (h : Tip x f g) : DifferentiableAt ℝ f x := h.ev.exists.choose_spec

lemma eq (h : Tip x f g) : f x = g x := (Limit.const _).unique h.val

lemma deq (h : Tip x f g) : fderiv ℝ f x = fderiv ℝ g x :=
  (Limit.const _).unique h.deriv

lemma trans (h : Tip x a f) (e : Tip x f g) : Tip x a g :=
  h.retarget e.diff e.eq e.deq

lemma symm (h : Tip x f g) : Tip x g f :=
  Tip.exact h.diff h.left h.eq.symm h.deq.symm

lemma change (h : Tip x a f) (e : f =ᶠ[𝓝 x] g) : Tip x a g :=
  h.retarget (h.diff.congr_of_eventuallyEq e.symm) e.eq_of_nhds e.fderiv_eq

lemma congr (h : Tip x a f) (e : Ev (b =ᶠ[𝓝 x] a)) : Tip x b f :=
  ⟨(h.ev.and e).mono fun he => he.1.congr_of_eventuallyEq he.2, h.diff,
    h.val.congr (e.mono fun h => h.eq_of_nhds.symm),
    h.deriv.congr (e.mono fun h => h.fderiv_eq.symm)⟩

lemma app (h : Tip x a f) (v) : Limit (fderiv ℝ a x v) (fderiv ℝ f x v) :=
  h.deriv.map (continuous_id.clm_apply continuous_const).continuousAt

lemma prodMk {b : Hy (E → G)} {g : E → G} (h : Tip x a f) (k : Tip x b g) :
    Tip x (fun y => (a y, b y)) (fun y => (f y, g y)) := by
  refine ⟨(h.ev.and k.ev).mono fun d => d.1.prodMk d.2, h.diff.prodMk k.diff, h.val.prodMk k.val, ?_⟩
  rw [(h.diff.hasFDerivAt.prodMk k.diff.hasFDerivAt).fderiv]
  exact ((h.deriv.prodMk k.deriv).map
    (ContinuousLinearMap.prodL ℝ).continuous.continuousAt).congr <|
    (h.ev.and k.ev).mono fun d => (d.1.hasFDerivAt.prodMk d.2.hasFDerivAt).fderiv.symm

lemma then_comp {b : Hy (F → G)} {g : F → G} (h : Tip x a f)
    (eb : Ev (DifferentiableAt ℝ b (a x))) (dg : DifferentiableAt ℝ g (f x))
    (v : Limit (b (a x)) (g (f x)))
    (d : Limit (fderiv ℝ b (a x)) (fderiv ℝ g (f x))) :
    Tip x (fun y => b (a y)) (fun y => g (f y)) := by
  refine ⟨(eb.and h.ev).mono fun p => p.1.comp x p.2, dg.comp x h.diff, v, ?_⟩
  rw [fderiv_fun_comp x dg h.diff]
  exact ((d.prodMk h.deriv).map (continuous_fst.clm_comp continuous_snd).continuousAt).congr
    ((eb.and h.ev).mono fun p => (fderiv_fun_comp x p.1 p.2).symm)

lemma post (h : Tip x a f) {g : F → G} (hg : ContDiffAt ℝ 1 g (f x)) :
    Tip x (fun y => g (a y)) (fun y => g (f y)) :=
  h.then_comp
    ((h.val.near.ev (hg.eventually (by decide))).mono fun d => d.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero) (h.val.map hg.continuousAt)
    (h.val.map (hg.continuousAt_fderiv one_ne_zero))

lemma comp {b : Hy (F → G)} {g : F → G} {y : F} (k : Tip y b g)
    (h : Tip x a f) (e : Ev (a x = y)) :
    Tip x (fun z => b (a z)) (fun z => g (f z)) := by
  obtain rfl := (h.val.congr e).unique (Limit.const y)
  refine h.then_comp ?_ k.diff (k.val.congr ?_) (k.deriv.congr ?_)
  · filter_upwards [e, k.ev] with _ he hv
    rw [he]; exact hv
  · filter_upwards [e] with _ he; rw [he]
  · filter_upwards [e] with _ he; rw [he]

lemma map (h : Tip x a f) (L : F →L[ℝ] G) : Tip x (fun y => L (a y)) (fun y => L (f y)) :=
  h.post L.contDiff.contDiffAt

lemma fst {a : Hy (E → F × G)} {f : E → F × G} (h : Tip x a f) :
    Tip x (fun y => (a y).1) (fun y => (f y).1) :=
  h.map (.fst ℝ F G)

lemma snd {a : Hy (E → F × G)} {f : E → F × G} (h : Tip x a f) :
    Tip x (fun y => (a y).2) (fun y => (f y).2) :=
  h.map (.snd ℝ F G)

lemma neg (h : Tip x a f) : Tip x (fun y => -a y) (fun y => -f y) :=
  h.post contDiffAt_id.neg

lemma add (h : Tip x a f) (k : Tip x b g) :
    Tip x (fun y => a y + b y) (fun y => f y + g y) :=
  (h.prodMk k).post (contDiffAt_fst.add contDiffAt_snd)

lemma sub (h : Tip x a f) (k : Tip x b g) :
    Tip x (fun y => a y - b y) (fun y => f y - g y) :=
  (h.prodMk k).post (contDiffAt_fst.sub contDiffAt_snd)

lemma smul {s : Hy (E → ℝ)} {t : E → ℝ} (k : Tip x s t) (h : Tip x a f) :
    Tip x (fun y => s y • a y) (fun y => t y • f y) :=
  (k.prodMk h).post (contDiffAt_fst.smul contDiffAt_snd)

lemma clm_apply {b : Hy (E → F →L[ℝ] G)} {g : E → F →L[ℝ] G}
    (k : Tip x b g) (h : Tip x a f) :
    Tip x (fun y => b y (a y)) (fun y => g y (f y)) :=
  (k.prodMk h).post (contDiffAt_fst.clm_apply contDiffAt_snd)

lemma mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {a b : Hy (E → R)} {f g : E → R} (h : Tip x a f) (k : Tip x b g) :
    Tip x (fun y => a y * b y) (fun y => f y * g y) :=
  (h.prodMk k).post (contDiffAt_fst.mul contDiffAt_snd)

lemma tiny (ha : Ev (DifferentiableAt ℝ a x))
    (h : jnorm 1 a x ≺ 1) : Tip x a (fun _ => 0) := by
  simp only [jnorm_succ (k := 0), jnorm_zero, Nat.reduceAdd, norm_iteratedFDeriv_one] at h
  refine ⟨ha, differentiableAt_const _, Limit.of_zero (Bound.trans_strict ?_ h), ?_⟩
  · exact Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left ..))
  · rw [fderiv_fun_const]
    exact Limit.of_zero (Bound.trans_strict
      (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..))) h)

lemma of_sub (k : Tip x b f) (da : Ev (DifferentiableAt ℝ a x))
    (h : jnorm 1 (a - b) x ≺ 1) : Tip x a f := by
  simpa using (tiny ((da.and k.ev).mono fun d => d.1.sub d.2) h).add k

lemma tiny_smul {c : Hy ℝ} (hc : Limit c 0) (ha : AllJetAt .base 1 a x) :
    Tip x (fun y => c • a y) (fun _ => 0) := by
  have h := (ha 1).const_smul (c := c) .rfl
  simp only [mul_one] at h
  exact tiny (h.cd.mono fun d => d.differentiableAt (by simp))
    ((Budget.bound_base.mp h.bound).trans_strict ((abs_same _).2.trans_strict hc.tiny))

lemma zero (df : DifferentiableAt ℝ f x)
    (h : f x = 0 ∧ fderiv ℝ f x = 0) :
    Tip x f (fun _ => 0) :=
  Tip.exact df (differentiableAt_const _) h.1 (by simp [h.2])

end Tip

/-! ## Scaling slow time -/

lemma k_large : Limit K⁻¹ 0 :=
  tendsto_inv_atTop_zero.comp <| tendsto_atTop.2 fun b =>
    (huge_K b (.const b)).mono fun h => h.le

lemma k_scale (r : ℕ) : Limit (K ^ r)⁻¹ ((0:ℝ)^r) := by
  simpa only [inv_pow] using k_large.pow r

section
variable {X : Type*}

lemma base_resize [UIdx] (r : ℕ) (x : X) : resize r (0,x) = (0,x) := by
  simp [resize]

def ice (r : ℕ) (y : ℝ × X) : ℝ × X :=
  if r = 0 then y else (0, y.2)

@[simp] lemma base_ice (r : ℕ) (x : X) : ice r (0,x) = (0,x) := by simp [ice]

lemma ice_eq (r : ℕ) (y : ℝ × X) : ice r y = (y.1 * 0^r, y.2) := by
  unfold ice
  split
  · subst r; simp
  · simp [zero_pow ‹_›]

end

lemma tip_resize (r : ℕ) (x : ℝ × E) : Tip x (resize r) (ice r) := by
  unfold resize
  rw [funext (ice_eq (X := E) r)]
  simp only [div_eq_mul_inv]
  exact ((Tip.id' x).fst.mul (.of_const (k_scale r))).prodMk (Tip.id' x).snd

variable {x : ℝ × E} {y : Hy (ℝ × E)}

omit [NormedSpace ℝ E] in
lemma lim_resize (r : ℕ) (h : Limit y x) : Limit (resize r y) (ice r x) := by
  rw [ice_eq]
  unfold resize
  simp only [div_eq_mul_inv]
  exact ((h.map continuous_fst.continuousAt).mul (k_scale r)).prodMk
    (h.map continuous_snd.continuousAt)

lemma amp_resize (r : ℕ) (h : Limit y x) : AllJetAt .base 1 (resize r) y := by
  have i : AllJetAt .base 1 id y := AllJetAt.of_near contDiffAt_id h.near
  unfold resize
  simp only [div_eq_mul_inv]
  refine AllJetAt.prodMk ?_ i.snd
  simpa only [one_mul, id_eq] using
    i.fst.mul (AllJetAt.const (Budget.bound_base.mpr (k_scale r).bound))

lemma cd_resize [UIdx] (r : ℕ) : ContDiff ℝ ∞ (resize (E := E) r) :=
  (contDiff_fst.div_const _).prodMk contDiff_snd

lemma cd_ice {n : ℕ∞ω} (r : ℕ) : ContDiff ℝ n (ice (X := E) r) := by
  rw [funext (ice_eq r)]
  exact (contDiff_fst.mul contDiff_const).prodMk contDiff_snd

/-! ## TT variations without differentiating screens -/

def entry (i j : Fin 2) : M2 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma gram_nonneg (i j : Fin 2) (F : M2) :
    let A := Fᵀ * F
    0 ≤ A i i + A j j + A i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun k _ => by nlinarith [sq_nonneg (F k i + F k j)]

lemma slope_of_gram {x : E} {A : E → M2} {D : E →L[ℝ] M2}
    (h : HasFDerivAt A D x) (z : A x = 0)
    (g : ∀ᶠ y in 𝓝 x, ∃ F : M2, A y = Fᵀ * F)
    (v) : D v = 0 := by
  have test (i j : Fin 2) : D v i i + D v j j + D v i j = 0 := by
    let L := entry i i + entry j j + entry i j
    have hm : IsLocalMin (L ∘ A) x := by
      refine g.mono ?_
      rintro y ⟨F,hF⟩
      change L (A x) ≤ L (A y)
      rw [z, map_zero, hF]
      exact gram_nonneg ..
    have dh := hm.hasFDerivAt_eq_zero (L.hasFDerivAt.comp x h)
    exact DFunLike.congr_fun dh v
  ext i j
  rw [Matrix.zero_apply]
  linarith only [test i i, test j j, test i j]

structure Clean (x : E) (M : E → M2) : Prop where
  diff : DifferentiableAt ℝ M x
  value : M x = 1
  clean (v : E) : stf ℝ (fderiv ℝ M x v) = 0

lemma clean_of_tip {x : E} {M : E → M2} (d : DifferentiableAt ℝ M x) (e : M x = 1)
    (t : Tip x (fun y => stf ℝ (M y)) (fun _ => 0)) :
    Clean x M := by
  let L := (stf ℝ).toContinuousLinearMap
  refine ⟨d,e, fun v => ?_⟩
  have h : fderiv ℝ (L ∘ M) x = 0 := t.deq.trans (by simp)
  rw [(L.hasFDerivAt.comp x d.hasFDerivAt).fderiv] at h
  exact DFunLike.congr_fun h v

lemma clean_of_cross {x : E} {M A B : E → M2}
    (d : DifferentiableAt ℝ M x) (e : M x = 1) (a : Clean x A) (b : Clean x B)
    (g : ∀ᶠ y in 𝓝 x, ∃ F G : M2,
      M y = Fᵀ * G ∧ A y = Fᵀ * F ∧ B y = Gᵀ * G) :
    Clean x M := by
  refine ⟨d,e, fun v => ?_⟩
  let T := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have dh := (a.diff.hasFDerivAt.add b.diff.hasFDerivAt).sub
    (d.hasFDerivAt.add (T.hasFDerivAt.comp x d.hasFDerivAt))
  change HasFDerivAt (fun y => A y + B y - (M y + (M y)ᵀ)) _ x at dh
  have hz : fderiv ℝ A x v + fderiv ℝ B x v -
      (fderiv ℝ M x v + (fderiv ℝ M x v)ᵀ) = 0 := by
    refine slope_of_gram dh (by simp [a.value, b.value, e]) ?_ v
    filter_upwards [g]
    rintro y ⟨F,G,hM,hA,hB⟩
    refine ⟨F-G, ?_⟩
    rw [hM, hA, hB, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, sub_mul, mul_sub, mul_sub]
    abel
  have hh := congrArg (stf ℝ) (sub_eq_zero.mp hz).symm
  rw [map_add, stf_transpose, map_add, a.clean, b.clean, zero_add,
    ← two_smul ℝ] at hh
  exact (smul_eq_zero.mp hh).resolve_left two_ne_zero

/-! ## Adding tags, differentiating the complex answer -/

open Spark

/-- Entry of the tagged cross symbol
`(1 + w B)ᵀ * M * (1 + conj w C)`, where `w = s i^r`. -/
def coat (r : ℕ) (B C : M2) (s : ℝ) (M : M2) (i j : Fin 2) : ℂ :=
  let w := s * Complex.I ^ r
  let T := (-1 : ℝ)^r • C
  M i j + w * (((Bᵀ*M + M*T) i j : ℝ) + w * ((Bᵀ*M*T) i j : ℝ))

@[simp] lemma coat_zero (r : ℕ) (B C M : M2) (i j) :
    coat r B C 0 M i j = M i j := by simp [coat]

def matC (M : M2) : Spark.M2C := M.map Complex.ofReal

@[simp] lemma matC_zero : matC 0 = 0 := by ext; simp [matC]

lemma matC_stf (M : M2) : stf ℂ (matC M) = matC (stf ℝ M) := by
  ext
  simp [stf_apply, matC, Matrix.trace, Matrix.one_apply, apply_ite Complex.ofReal]

lemma coat_deriv (r : ℕ) (B C : M2) {s : ℝ → ℝ} {s' : ℝ}
    {M : ℝ → M2} {M' : M2} (ds : HasDerivAt s s' 0) (es : s 0 = 0)
    (dm : HasDerivAt M M' 0) (em : M 0 = 1) (i j : Fin 2) :
    HasDerivAt (fun t => coat r B C (s t) (M t) i j)
      (M' i j + s' * Complex.I^r * ((Bᵀ + (-1:ℝ)^r • C) i j : ℝ)) 0 := by
  let T := (-1:ℝ)^r • C
  let L := LinearMap.mulLeft ℝ Bᵀ
  let R := LinearMap.mulRight ℝ T
  have k (A : M2 →ₗ[ℝ] M2) : HasDerivAt (fun t => ((A (M t) i j : ℝ) : ℂ)) (A M' i j) 0 :=
    ((entry i j).hasFDerivAt.comp_hasDerivAt _
      (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ dm)).ofReal_comp
  have w := ds.ofReal_comp.mul_const (Complex.I^r)
  have h := (k LinearMap.id).add (w.mul ((k (L+R)).add (w.mul (k (R.comp L)))))
  have e : (L+R) (M 0) = Bᵀ + T := by
    change Bᵀ * M 0 + M 0 * T = _
    rw [em, mul_one, one_mul]
  simp only [Pi.add_apply, Pi.mul_apply, es, Complex.ofReal_zero, zero_mul,
    add_zero, e] at h
  exact h

variable {l : Spark E} {z : E} {r : ℕ} {B C : M2}
  {c : ℝ × E → ℂ} {M : ℝ × E → M2}

lemma coat_slope (hc : DifferentiableAt ℝ c (0,z)) (ec : c (0,z) = l.c)
    (hm : Clean (0,z) M)
    (h : ∀ i j, Tip (0,z) (l.amp i j)
      (fun y => c y * coat r B C y.1 (M y) i j))
    (v : ℝ × E) :
    Limit (l.slope z v)
      ((fderiv ℝ c (0,z) v) • (1 : M2C) +
       l.c • matC (fderiv ℝ M (0,z) v) +
       (v.1 : ℂ) • l.tag r (Bᵀ + (-1:ℝ)^r • C)) := by
  let p (t : ℝ) := (0,z) + t • v
  have ep : (0,z) = p 0 := by simp [p]
  have dp : HasDerivAt p v 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (0,z)
  have ds : HasDerivAt (fun t => (p t).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ dp
  have dm := hm.diff.hasFDerivAt.comp_hasDerivAt_of_eq _ dp ep
  have dc := hc.hasFDerivAt.comp_hasDerivAt_of_eq _ dp ep
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have e := ((h i j).diff.hasFDerivAt.comp_hasDerivAt_of_eq _ dp ep).unique
    (dc.mul (coat_deriv r B C ds (by rw [← ep]) dm
      (by rw [Function.comp_apply, ← ep, hm.value]) i j))
  have d := (h i j).app v
  rw [e] at d
  rw [Function.comp_apply, ← ep, hm.value, ec, coat_zero,
    mul_add, ← add_assoc] at d
  have ei : ((1 : M2) i j : ℂ) = (1 : M2C) i j := by
    simp [Matrix.one_apply, apply_ite]
  rw [ei, show ∀ w : ℂ, l.c * (v.1 * Complex.I^r * w)
    = (v.1 : ℂ) * (l.c * Complex.I^r * w) from fun _ => by ring] at d
  exact d

lemma slow_zero {f : ℝ × E → F} (h : DifferentiableAt ℝ f (0,z))
    (e : ∀ s, f (s,z) = f (0,z)) : fderiv ℝ f (0,z) (1,0) = 0 := by
  have i : HasDerivAt (fun s => (s,z)) (1,0) (0 : ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_const _ _)).hasDerivAt
  have d := h.hasFDerivAt.comp_hasDerivAt_of_eq _ i rfl
  exact d.unique ((hasDerivAt_const _ (f (0,z))).congr_of_eventuallyEq (.of_forall e))

lemma glow (hc : DifferentiableAt ℝ c (0,z)) (ec : c (0,z) = l.c)
    (hr : l.c.re ≠ 0) (hi : l.c.im ≠ 0)
    (hm : Clean (0,z) M)
    (hfrozen : 0 < r → ∀ s, c (s,z) = c (0,z) ∧ M (s,z) = M (0,z))
    (h : ∀ i j, Tip (0,z) (l.amp i j)
      (fun y => c y * coat r B C y.1 (M y) i j))
    (ha : ∀ i j, AllJetAt .base 1 (l.amp i j) (0,z))
    (hp : ContDiffAt ℝ ∞ l.phase (0,z)) (hz : l.phase (0,z) = 0)
    (m : ℕ) :
    l.Glow m r z (Bᵀ + (-1:ℝ)^r • C) := by
  have slope := coat_slope hc ec hm h
  have clean (v : ℝ × E) := (slope v).map (stf ℂ).continuous_of_finiteDimensional.continuousAt
  simp only [map_add, map_smul, stf_one, matC_stf, hm.clean, matC_zero,
    smul_zero, zero_add] at clean
  refine ⟨hr, hi, hp.of_le (WithTop.coe_le_coe.mpr le_top), hz, fun i j => ha i j m, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [ec, hm.value, Matrix.one_apply, apply_ite Complex.ofReal] using (h i j).val
  · intro v
    simpa using clean (0,v)
  · simpa using clean (1,0)
  · intro hr
    simpa [slow_zero hc (fun s => (hfrozen hr s).1),
      slow_zero hm.diff (fun s => (hfrozen hr s).2)] using slope (1,0)

end

/-! ## Complex amplitudes

Pairs are sufficient for linear or bilinear maps to a scalar. The action
uses real parts of carriers times amplitudes (`play`). Bilinear products
are split onto sum and difference phases. Finally we verify the algebra
of `coat`: see `duet_hue`.
-/

section

open scoped Matrix ComplexConjugate

variable {E F : Type*}

def play [AddCommGroup E] [Module ℝ E] (z : ℂ) (a : E × E) : E :=
  z.re • a.1 - z.im • a.2

def flick [Neg E] (a : E × E) : E × E := (a.1,-a.2)

def solo (f : E → ℝ) (a : E × E) : ℂ := ⟨f a.1, f a.2⟩

def duet (f : E → F → ℝ) (a : E × E) (b : F × F) : ℂ :=
  ⟨f a.1 b.1 - f a.2 b.2, f a.1 b.2 + f a.2 b.1⟩

variable [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

lemma solo_play (f : E →ₗ[ℝ] ℝ) (z : ℂ) (a : E × E) :
    (z * solo f a).re = f (play z a) := by simp [solo, play]

lemma duet_play (f : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (z w : ℂ) (a : E × E) (b : F × F) :
    f (play z a) (play w b) =
      2⁻¹ * ((z * conj w * duet (fun x y => f x y) a (flick b)).re +
             (z * w * duet (fun x y => f x y) a b).re) := by
  simp [play, duet, flick]
  ring

def hue (w : ℂ) (B : M2) (u : Fin 2 → E) (i : Fin 2) : E × E :=
  let q := ∑ j, B j i • u j
  (u i + w.re • q, w.im • q)

lemma flick_hue (r : ℕ) (s : ℝ) (B : M2) (u : Fin 2 → E) (i : Fin 2) :
    flick (hue (s * Complex.I^r) B u i) =
      hue (s * Complex.I^r) ((-1:ℝ)^r • B) u i := by
  let w := s * Complex.I^r
  change flick (hue w B u i) = hue w _ _ _
  have e : (((-1:ℝ)^r : ℝ) : ℂ) * w = conj w := by
    simp only [w, map_mul, Complex.conj_ofReal, map_pow, Complex.conj_I, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    rw [mul_left_comm, ← mul_pow, neg_one_mul]
  have er : w.re * (-1:ℝ)^r = w.re := by rw [mul_comm, ← Complex.re_ofReal_mul, e, Complex.conj_re]
  have ei : w.im * (-1:ℝ)^r = -w.im := by rw [mul_comm, ← Complex.im_ofReal_mul, e, Complex.conj_im]
  simp only [hue, flick, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_smul, er, smul_smul, ei, neg_smul]

lemma duet_twist (f : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (a p : E) (b q : F) (w : ℂ) :
    duet (fun x y => f x y)
      (a + w.re • p, w.im • p) (b + w.re • q, w.im • q) =
    f a b + w * (f p b + f a q + w * f p q) := by
  apply Complex.ext <;> simp [duet] <;> ring

lemma duet_hue (f : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (r : ℕ) (s : ℝ) (B C : M2)
    (u : Fin 2 → E) (v : Fin 2 → F)
    (M : M2) (w : ℝ) (e : ∀ i j, f (u i) (v j) = w * M i j) (i j : Fin 2) :
    duet (fun x y => f x y)
      (hue (s * Complex.I^r) B u i)
      (flick (hue (s * Complex.I^r) C v j)) =
    w * coat r B C s M i j := by
  let T := (-1:ℝ)^r • C
  let p := ∑ k, B k i • u k
  let q := ∑ k, T k j • v k
  have el (k) : f p (v k) = w * (Bᵀ * M) i k := by
    simp only [p, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, e,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  have er (x : E) (A : M2) (h : ∀ k, f x (v k) = w * A i k) :
      f x q = w * (A*T) i j := by
    simp only [q, map_sum, map_smul, h, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [flick_hue]
  refine (duet_twist f (u i) p (v j) q _).trans ?_
  rw [e, el, er _ _ (e i), er _ _ el]
  simp only [coat, T, Matrix.add_apply, Complex.ofReal_mul, Complex.ofReal_add]
  ring

end

open Filter Matrix EAlg EAlg.Reduced EAlg.Reduced.Interaction
open scoped Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Overlapping on the double cone

To first order, we need not be *exactly* on the double cone.
Project incident momenta and amplitudes onto their characteristic and
Lorenz constraints using the test covector itself (which preserves
stationarity).
-/

abbrev State := Ten ℝ × V 3
abbrev Cols := Mat 10 2
abbrev FramePair := Fin 2 → V 4

def mark (s : State) (ξ : V 4) : ℝ := quadChar (body s.1) ξ

def pin (s : State) (ξ : V 4) : V 4 :=
  ξ - mark s ξ • ((2 * testQ s * freq s ξ)⁻¹ • testCov s)

section
variable {s : State} {ξ η : V 4}

lemma freq_ne (h : freq s ξ ≠ 0) : ξ ≠ 0 :=
  fun e => h (by simp [e, freq])

lemma freq_neg (s : State) (ξ) : freq s (-ξ) = -freq s ξ :=
  neg_dotProduct ..

lemma slide_neg (s : State) (ξ) (e) : slide s (-ξ) e = slide s ξ e := by
  funext i
  simp [slide, freq_neg]

lemma freq_pin (h : Test s) (ξ) : freq s (pin s ξ) = freq s ξ := by
  unfold freq pin
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, h.dot, h.null_T]
  simp

lemma mark_neg (s : State) (ξ) : mark s (-ξ) = mark s ξ := by
  simp [mark, quadChar, mulVec_neg]

lemma mixed_mark (h : Test s) (ξ) :
    bil (mat (body s.1))⁻¹ ξ (testCov s) = testQ s * freq s ξ := by
  rw [bil, h.vec, dotProduct_smul, smul_eq_mul, freq]

lemma mark_sub (s : State) (ξ η) (c : ℝ) :
    mark s (ξ - c • η) = mark s ξ -
      2 * c * bil (mat (body s.1))⁻¹ ξ η + c^2 * mark s η := by
  have bm (x) : mark s x = bil (mat (body s.1))⁻¹ x x := rfl
  simp only [bm, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right,
    bil_comm (isSymm_mat _).inv η ξ]
  ring

lemma mark_pin (h : Test s) (hf : freq s ξ ≠ 0) : mark s (pin s ξ) = 0 := by
  rw [pin, smul_smul, mark_sub, mixed_mark h,
    show mark s (testCov s) = 0 from h.null, mul_zero, add_zero]
  have := h.neg.ne
  field_simp
  simp

end

abbrev Leg := V 4 × Cols

def clamp (s : State) (a : Leg) : Mat 4 2 := sC s.1 a.1 * a.2

def fixLeg (s : State) (a : Leg) : Leg :=
  let b := (pin s a.1, a.2)
  (b.1, a.2 - backC s.1 b.1 * clamp s b)

def gram (s : State) (a : Leg) : M2 := a.2ᵀ * tt s.1 * a.2

def frame (s : State) (e : FramePair) (a : Leg) : M2 :=
  face s.1 (slide s a.1 e) * a.2

def weight (s : State) (a b : Leg) : ℝ := factor s a.1 b.1

def echo (s : State) (a b : Leg) : M2 :=
  of fun i j => beta s a.1 b.1 (a.2.col i) (b.2.col j) / weight s a b

section
variable {s : State} {a b : Leg} {e : FramePair}

lemma clamp_fix (hs : Test s) (hf : freq s a.1 ≠ 0) : clamp s (fixLeg s a) = 0 := by
  simp only [clamp, fixLeg]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, sC_backC hs.good, Matrix.one_mul, sub_self]
  exact freq_ne (by rw [freq_pin hs]; exact hf)

lemma clamp_col (ha : clamp s a = 0) (i) : sC s.1 a.1 *ᵥ a.2.col i = 0 := by
  change (clamp s a).col i = _
  rw [ha]
  rfl

lemma gram_eq (hs : Test s) (hf : freq s a.1 ≠ 0)
    (hm : mark s a.1 = 0) (ha : clamp s a = 0)
    (he : IsScreen (body s.1) (testCov s) e) :
    gram s a = (frame s e a)ᵀ * frame s e a := by
  ext i j
  rw [gram, Matrix.mul_assoc]
  have t := Stab.Laser.tt_screen hs.good (hs.screen he hf) (freq_ne hf) hm
    (clamp_col ha i) (clamp_col ha j)
  rw [mulVec_mulVec, mulVec_mulVec] at t
  exact t

lemma echo_eq [Cd4API] (hr : Resonance s a.1 b.1)
    (ha : clamp s a = 0) (hb : clamp s b = 0)
    (he : IsScreen (body s.1) (testCov s) e) :
    echo s a b = (frame s e a)ᵀ * frame s e b := by
  ext i j
  rw [echo, of_apply, beta_eq hr (clamp_col ha i) (clamp_col hb j) he,
    weight, mul_div_cancel_left₀ _ (factor_ne hr)]
  rfl

end

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {s : E → State} {ξ : E → V 4} {a b : E → Leg} {e : FramePair}

lemma mark_cd (ds : ContDiffAt ℝ 1 s x) (dk : ContDiffAt ℝ 1 ξ x)
    (h : Test (s x)) : ContDiffAt ℝ 1 (fun y => mark (s y) (ξ y)) x :=
  quadChar_cd (body_cd ds.fst) dk h.good.det_ne

lemma clamp_cd (ds : ContDiffAt ℝ 1 s x) (da : ContDiffAt ℝ 1 a x)
    (h : Test (s x)) : ContDiffAt ℝ 1 (fun y => clamp (s y) (a y)) x :=
  (sC_cd ds.fst da.fst h.good).matrix_mul da.snd

lemma gram_cd (ds : ContDiffAt ℝ 1 s x) (da : ContDiffAt ℝ 1 a x)
    (h : Test (s x)) : ContDiffAt ℝ 1 (fun y => gram (s y) (a y)) x :=
  (da.snd.matrix_transpose.matrix_mul (tt_cd ds.fst h.good)).matrix_mul da.snd

lemma weight_cd (ds : ContDiffAt ℝ 1 s x) (da : ContDiffAt ℝ 1 a x)
    (db : ContDiffAt ℝ 1 b x)
    (h : Resonance (s x) (a x).1 (b x).1) :
    ContDiffAt ℝ 1 (fun y => weight (s y) (a y) (b y)) x :=
  factor_cd ds da.fst db.fst h.toTest h.off

lemma echo_cd (ds : ContDiffAt ℝ 1 s x) (da : ContDiffAt ℝ 1 a x)
    (db : ContDiffAt ℝ 1 b x)
    (h : Resonance (s x) (a x).1 (b x).1) :
    ContDiffAt ℝ 1 (fun y => echo (s y) (a y) (b y)) x :=
  contDiffAt_matrix.mpr fun i j =>
    (beta_cd ds da.fst db.fst (da.snd.matrix_col i) (db.snd.matrix_col j)
      h.toTest h.off h.trans₁ h.trans₂).div (weight_cd ds da db h) (factor_ne h)

/-- One of the two incident waves (untagged data).
Here `a` consists of a covector and a pair of polarization columns.
`mark`: the covector is null through first order.
`clamp`: Lorenz through first order.
`gram`: conformal through first order.
`frame`: normalized at the point. -/
structure Shine (x : E) (s : E → State) (e : FramePair) (a : E → Leg) : Prop where
  cd : ContDiffAt ℝ 1 a x
  mark : Tip x (fun y => mark (s y) (a y).1) (fun _ => 0)
  clamp : Tip x (fun y => clamp (s y) (a y)) (fun _ => 0)
  gram : Tip x (fun y => stf ℝ (gram (s y) (a y))) (fun _ => 0)
  frame : frame (s x) e (a x) = 1

lemma Shine.neg (h : Shine x s e a) : Shine x s e (fun y => (-(a y).1, (a y).2)) where
  cd := h.cd.fst.neg.prodMk h.cd.snd
  mark := by simpa only [mark_neg] using h.mark
  clamp := by
    have hn (u ξ) : sC u (-ξ) = -sC u ξ := by simpa using sC_smul u (-1) ξ
    simpa only [Act.clamp, hn, Matrix.neg_mul, neg_zero] using h.clamp.neg
  gram := h.gram
  frame := by simpa only [Act.frame, slide_neg] using h.frame

lemma Shine.fix (ha : Shine x s e a) (ds : ContDiffAt ℝ 1 s x)
    (hs : Test (s x)) (hf : freq (s x) (a x).1 ≠ 0) :
    Tip x (fun y => fixLeg (s y) (a y)) a := by
  let u y := pin (s y) (a y).1
  have A := Tip.fixed (ha.cd.differentiableAt one_ne_zero)
  have S := Tip.fixed (ds.differentiableAt one_ne_zero)
  have U : Tip x u (fun y => (a y).1) := by
    have z := (((contDiffAt_const (c := (2 : ℝ))).mul ((testQ_cd hs).comp x ds)).mul
      (freq_cd ds ha.cd.fst hs)).inv (mul_ne_zero (mul_ne_zero two_ne_zero hs.neg.ne) hf)
    have t := Tip.fixed ((z.smul ((testCov_cd hs).comp x ds)).differentiableAt one_ne_zero)
    exact (A.fst.sub (ha.mark.smul t)).change (.of_forall fun y => by simp only [zero_smul, sub_zero])
  have C := ((S.prodMk (U.prodMk A.snd)).post (clamp_cd contDiffAt_fst contDiffAt_snd hs)).trans ha.clamp
  have B := (S.prodMk U).post (backC_cd contDiffAt_fst.fst contDiffAt_snd hs.good (freq_ne hf))
  have p := (B.prodMk C).post (contDiffAt_fst.matrix_mul contDiffAt_snd)
  simp only [Matrix.mul_zero] at p
  exact U.prodMk ((A.snd.sub p).change (.of_forall fun y => sub_zero _))

lemma gram_fixed {b : E → Leg} (t : Tip x b a) (ha : Shine x s e a) (ds : ContDiffAt ℝ 1 s x)
    (hs : Test (s x)) (hf : freq (s x) (a x).1 ≠ 0)
    (he : IsScreen (body (s x).1) (testCov (s x)) e) :
    Clean x (fun y => gram (s y) (b y)) := by
  have S := Tip.fixed (ds.differentiableAt one_ne_zero)
  have z := (S.prodMk t).post (gram_cd contDiffAt_fst contDiffAt_snd hs)
  refine clean_of_tip z.left ?_ ((z.map (stf ℝ).toContinuousLinearMap).trans ha.gram)
  rw [t.eq, gram_eq hs hf ha.mark.eq ha.clamp.eq he, ha.frame, transpose_one, one_mul]

lemma echo_clean [Cd4API]
    (ds : ContDiffAt ℝ 1 s x)
    (he : IsScreen (body (s x).1) (testCov (s x)) e)
    (ha : Shine x s e a) (hb : Shine x s e b)
    (h : Resonance (s x) (a x).1 (b x).1)
    (station : ∀ᶠ y in 𝓝 x, freq (s y) (a y).1 + freq (s y) (b y).1 = 0) :
    Clean x (fun y => echo (s y) (a y) (b y)) := by
  let A y := fixLeg (s y) (a y)
  let B y := fixLeg (s y) (b y)
  have ta : Tip x A a := ha.fix ds h.toTest h.trans₁
  have tb : Tip x B b := hb.fix ds h.toTest h.trans₂
  have S := Tip.fixed (ds.differentiableAt one_ne_zero)
  have t : Tip x (fun y => echo (s y) (A y) (B y)) (fun y => echo (s y) (a y) (b y)) :=
    (S.prodMk (ta.prodMk tb)).post (echo_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd h)
  have z : echo (s x) (a x) (b x) = 1 := by
    rw [echo_eq h ha.clamp.eq hb.clamp.eq he, ha.frame, hb.frame, transpose_one, one_mul]
  suffices c : Clean x (fun y => echo (s y) (A y) (B y)) from
    ⟨t.diff, z, fun v => by rw [← t.deq]; exact c.clean v⟩
  refine clean_of_cross t.left (t.eq.trans z)
    (gram_fixed ta ha ds h.toTest h.trans₁ he)
    (gram_fixed tb hb ds h.toTest h.trans₂ he) ?_
  have off : ∀ᶠ y in 𝓝 x, mark (s y) ((A y).1 + (B y).1) ≠ 0 := by
    have q := (S.prodMk (ta.fst.add tb.fst)).post (mark_cd contDiffAt_fst contDiffAt_snd h.toTest)
    exact q.left.continuousAt.eventually_ne (q.eq.symm ▸ h.off)
  filter_upwards [ds.continuousAt.eventually h.toTest.eventually, off, station,
    (freq_cd ds ha.cd.fst h.toTest).continuousAt.eventually_ne h.trans₁,
    (freq_cd ds hb.cd.fst h.toTest).continuousAt.eventually_ne h.trans₂] with y hs off st fa fb
  obtain ⟨d,hd⟩ := exists_screen hs.good.sliced.toLorentz (testCov (s y))
  have k : Resonance (s y) (A y).1 (B y).1 :=
    ⟨hs, mark_pin hs fa, mark_pin hs fb, off,
      (freq_pin hs _).trans_ne fa, (congrArg₂ _ (freq_pin hs _) (freq_pin hs _)).trans st⟩
  exact ⟨_, _, echo_eq k (clamp_fix hs fa) (clamp_fix hs fb) hd,
    gram_eq hs k.trans₁ k.null₁ (clamp_fix hs fa) hd,
    gram_eq hs k.trans₂ k.null₂ (clamp_fix hs fb) hd⟩

end

def fieldD (s : State) : Ten ℝ →ₗ[ℝ] ℝ :=
  (droot s).toLinearMap.comp (.inl ..)

def ratioL (s : State) (ξ : V 4) : Ten ℝ →ₗ[ℝ] ℝ where
  toFun k := fieldD s k / freq s ξ
  map_add' _ _ := by rw [map_add, add_div]
  map_smul' _ _ := by rw [map_smul, smul_eq_mul, mul_div_assoc]; rfl

def correctedL (s : State) (ξ : V 4) : Ten ℝ →ₗ[ℝ] State :=
  LinearMap.id.prod ((-ratioL s ξ).smulRight (sp ξ))

def betaL (s : State) (ξ η : V 4) : Ten ℝ →ₗ[ℝ] Ten ℝ →ₗ[ℝ] ℝ :=
  (crossL s.1 ξ η).compr₂ (fieldD s) +
  (ddroot s).toLinearMap₁₂.compl₁₂ (correctedL s ξ) (correctedL s η)

lemma betaL_apply (s ξ η k j) : betaL s ξ η k j = beta s ξ η k j := rfl

lemma duet_beta (r : ℕ) (B C : M2) (v : ℝ)
    (s : State) (a b : Leg) (h : weight s a b ≠ 0) (i j) :
    duet (beta s a.1 b.1) (hue (v * Complex.I^r) B a.2.col i)
      (flick (hue (v * Complex.I^r) C b.2.col j)) =
    weight s a b * coat r B C v (echo s a b) i j := by
  refine duet_hue (betaL s a.1 b.1) r v B C a.2.col b.2.col _ _ ?_ i j
  intro i j
  rw [echo, of_apply, mul_div_cancel₀ _ h, betaL_apply]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act
