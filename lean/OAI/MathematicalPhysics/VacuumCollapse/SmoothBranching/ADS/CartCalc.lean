module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry

/-!
# Parallel frames and exterior derivatives on the empty cylinder

Proofs for `CartanAPI` (`GeoCart` and `GeoExterior`), for the local/action
argument. See ADS `xlocal`.

## Parallel trivialization on the cylinder

Implementation of `GeoCart`; the ambient projective model gives
a global, periodic trivialization respecting reflection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CartCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily VRing

open Filter Matrix CEFE ESU Action Reflection
open scoped Topology ContDiff Real Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section Parallel

/-! ### Tractor/adjoint algebra -/

def high : Tcr := (1, 0, 0)
def side (i : Fin 4) : Tcr := (0, leg i, 0)

/-- Read off a skew operator from its action on the six basis vectors. -/
def read (H L : Tcr) (M : Frm Tcr) : TAlg :=
  (H.Ω, L.n, H.n, tail (M 0).n, row3 ((M 2).n 3) ((M 3).n 1) ((M 1).n 2))

lemma read_act (a : TAlg) :
    read (a.act high) (a.act canonical) (fun i => a.act (side i)) = a := by vring

lemma act_injective : Function.Injective TAlg.act :=
  (show Function.LeftInverse (fun f : Tcr → Tcr =>
    read (f high) (f canonical) (f ∘ side)) TAlg.act from read_act).injective

lemma act_skew (a : TAlg) (I J) : (a.act I).dot J + I.dot (a.act J) = 0 := by vring

lemma exists_skew {f : Tcr → Tcr} (h : ∀ I J, (f I).dot J + I.dot (f J) = 0) :
    ∃ a : TAlg, a.act = f := by
  use read (f high) (f canonical) (f ∘ side)
  funext I
  -- Skew on basis vectors and against I.
  vring_mod [I, h high high, h canonical high, h canonical canonical, h (side 0) high,
    h (side 0) canonical, h (side 0) (side 0), h (side 1) high, h (side 1) canonical,
    h (side 1) (side 0), h (side 1) (side 1), h (side 2) high, h (side 2) canonical,
    h (side 2) (side 0), h (side 2) (side 1), h (side 2) (side 2), h (side 3) high,
    h (side 3) canonical, h (side 3) (side 0), h (side 3) (side 1), h (side 3) (side 2),
    h (side 3) (side 3), h I high, h I canonical, h I (side 0), h I (side 1), h I (side 2),
    h I (side 3)]

lemma act_bilin : IsBilinearMap ℝ TAlg.act := by
  constructor <;> intros <;> vring

lemma act_br (a b : TAlg) (I) :
    (a.br b).act I = a.act (b.act I) - b.act (a.act I) := by vring

lemma act_ext (f : Tcr → Tcr) (hf : Function.Surjective f) {a b : TAlg}
    (h : ∀ I, a.act (f I) = b.act (f I)) : a = b := by
  apply act_injective; funext J
  obtain ⟨I, rfl⟩ := hf J
  exact h I

/-- Induced map on skew operators. -/
lemma exists_adj (t : Tcr ≃ₗ[ℝ] Tcr) (ht : ∀ I J, (t I).dot (t J) = I.dot J) :
    ∃ T : TAlg ≃ₗ[ℝ] TAlg, ∀ a I, (T a).act (t I) = t (a.act I) := by
  have ex (a : TAlg) : ∃ b : TAlg, ∀ I, b.act (t I) = t (a.act I) := by
    refine (exists_skew (f := fun I => t (a.act (t.symm I))) ?_).imp fun b h I => by
      simp only [h, t.symm_apply_apply]
    intro I J
    obtain ⟨I, rfl⟩ := t.surjective I
    obtain ⟨J, rfl⟩ := t.surjective J
    rw [t.symm_apply_apply, t.symm_apply_apply, ht, ht, act_skew]
  choose T h using ex
  have lin : IsLinearMap ℝ T := by
    constructor
    · exact fun a b => act_ext t t.surjective fun I => by
        rw [h, act_bilin.add_left, map_add, act_bilin.add_left, h, h]
    · exact fun r a => act_ext t t.surjective fun I => by
        rw [h, act_bilin.smul_left, map_smul, act_bilin.smul_left, h]
  have inj : Function.Injective T := by
    intro a b he
    apply act_injective; funext I
    exact t.injective (by rw [← h, ← h, he])
  exact ⟨.ofInjectiveEndo (lin.mk' T) inj, h⟩

lemma dot_ext {I J : Tcr} (h : ∀ K, I.dot K = J.dot K) : I = J := by
  vring_mod [h high, h canonical, h (side 0), h (side 1), h (side 2), h (side 3)]

/-! ### Ambient space

The embedding is bilinear in the position and the tractor. This organization
also streamlines the differential identities.
-/

def tang (q : V 4) (v : V 3) : V 4 :=
  packQ (reQ q • v + cross3 v (imQ q)) (-CEFE.dot v (imQ q))

lemma basis_tang (q : S3) (v : V 3) : S3.basisAt q v = tang q.1 v := by
  unfold S3.basisAt mulQ
  rw [reQ_packQ, imQ_packQ, dotProduct, Fin.sum_univ_three]
  vring

def model (v : Ambient) (I : Tcr) : Ambient :=
  ((I.s - I.Ω / 2) • v.1 + I.n 0 • arr2 (-v.1 1) (v.1 0),
   (I.s + I.Ω / 2) • v.2 + tang v.2 (tail I.n))

lemma model_bilin : IsBilinearMap ℝ model := by
  constructor <;> intros <;> vring

lemma embed_eq (p : ESU) : embed p = model (position p) := by
  funext I; rw [embed, basis_tang]; rfl

lemma embed_linear (p : ESU) : IsLinearMap ℝ (embed p) := by
  rw [embed_eq]
  exact (model_bilin.toLinearMap _).isLinear

lemma unit (p : ESU) : (sum4 fun i => p.2.1 i * p.2.1 i) = 1 := by
  have h := p.2.2
  rw [dotProduct, Fin.sum_univ_four] at h
  exact h

lemma embed_canonical (p : ESU) : embed p canonical = position p := by
  rw [embed_eq]
  vring

lemma embed_I₀ (p : ESU) : embed p (I₀ p) = (0, oneQ) := by
  rw [embed_eq]
  vring_mod [unit p]

lemma embed_dot (p : ESU) (I J) : ambientDot (embed p I) (embed p J) = I.dot J := by
  rw [ambientDot, embed_eq, dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_four]
  vring_mod [I, J, unit p, Real.sin_sq_add_cos_sq p.1]

lemma embed_bijective (p : ESU) : Function.Bijective (embed p) := by
  have hi : Function.Injective (embed p) := fun _ _ h => dot_ext fun K => by
    rw [← embed_dot p, ← embed_dot p, h]
  have hf : Module.finrank ℝ Tcr = Module.finrank ℝ Ambient := by
    change Module.finrank ℝ (ℝ × V 4 × ℝ) = _
    simp [Ambient, Module.finrank_prod, V]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (embed_linear p).mk' _) hf).mp hi⟩

/-! ### Parallel frames and exterior derivatives on the empty cylinder

Proofs for `CartanAPI` (`GeoCart` and `GeoExterior`), for the local/action
argument. See ADS `xlocal`.

## Parallel maps -/

def emb (p : ESU) : Tcr ≃ₗ[ℝ] Ambient :=
  .ofBijective ((embed_linear p).mk' _) (embed_bijective p)

def T (p : ESU) : Tcr ≃ₗ[ℝ] Tcr :=
  (emb p).trans (emb basePt).symm

lemma embed_T (p : ESU) (I) : embed basePt (T p I) = embed p I :=
  (emb basePt).apply_symm_apply _

lemma T_dot (p : ESU) (I J) : (T p I).dot (T p J) = I.dot J := by
  rw [← embed_dot basePt, embed_T, embed_T, embed_dot]

lemma T_I₀ (p : ESU) : T p (I₀ p) = I₀ basePt :=
  (embed_bijective basePt).injective (by rw [embed_T, embed_I₀, embed_I₀])

def Ad (p : ESU) : TAlg ≃ₗ[ℝ] TAlg := (exists_adj (T p) (T_dot p)).choose

lemma Ad_act (p : ESU) (a I) : (Ad p a).act (T p I) = T p (a.act I) :=
  (exists_adj (T p) (T_dot p)).choose_spec a I

lemma Ad_br (p : ESU) (a b) : (Ad p a).br (Ad p b) = Ad p (a.br b) :=
  act_ext _ (T p).surjective fun I => by
    simp only [act_br, Ad_act, map_sub]

lemma T_base (I) : T basePt I = I := (emb basePt).symm_apply_apply _

lemma Ad_base (a) : Ad basePt a = a :=
  act_ext _ (T basePt).surjective fun I => by rw [Ad_act, T_base, T_base]

lemma T_per (p : ESU) : T (shift (2 * π) p) = T p :=
  LinearEquiv.ext fun I => (embed_bijective basePt).injective (by
    rw [embed_T, embed_T]
    simp [embed, shift, dial, dial'])

lemma Ad_per (p : ESU) : Ad (shift (2 * π) p) = Ad p :=
  LinearEquiv.ext fun a => act_ext _ (T (shift (2 * π) p)).surjective fun I => by
    rw [Ad_act, T_per, Ad_act]

def clock (t : ℝ) (v : Ambient) : Ambient :=
  (Real.cos t • v.1 + Real.sin t • arr2 (-v.1 1) (v.1 0), v.2)

lemma embed_shift (t : ℝ) (p : ESU) (I) :
    embed (shift t p) I = clock t (embed p I) := by
  unfold embed clock shift dial dial'
  refine Prod.ext ?_ rfl
  simp only [Real.cos_add, Real.sin_add]
  vring

lemma T_shift (t : ℝ) (p : ESU) (I) : T (shift t p) I = T (t, 1) (T p I) := by
  have h : shift t basePt = (t, 1) := by simp [shift, basePt]
  exact (embed_bijective basePt).injective (by
    rw [embed_T, embed_T, ← h, embed_shift, embed_shift, embed_T])

lemma Ad_shift (t : ℝ) (p : ESU) (a) :
    Ad (shift t p) a = Ad (t, 1) (Ad p a) :=
  act_ext _ (T (shift t p)).surjective fun I => by
    rw [Ad_act, T_shift, T_shift, Ad_act, Ad_act]

/-! ### Reflection in parallel frames -/

def reflectSpace : Reflection → V 4 →L[ℝ] V 4
 | .wall => -conjQL.toContinuousLinearMap
 | .inversion => conjQL.toContinuousLinearMap

lemma reflect_val (r : Reflection) (q : S3) :
    reflectSpace r q.1 = (r.space q).1 := by cases r <;> rfl

lemma reflect_basis (r : Reflection) (q : S3) (v : V 3) :
    reflectSpace r (S3.basisAt q v) = S3.basisAt (r.space q) (rot q *ᵥ v) := by
  have hj : jac S3 S3 r.space q * S3.frame q = S3.frame (r.space q) * rot q := by
    cases r
    · exact S3.jac_mirror q
    · exact S3.jac_inv q
  rw [← S3.sph_frame_mulVec, ← sph.frame_jac_clm (P := r.space)
    _ (fun x => (reflect_val r x).symm), mulVec_mulVec v,
    hj, ← mulVec_mulVec, S3.sph_frame_mulVec]

def reflect (r : Reflection) : Ambient ≃ₗ[ℝ] Ambient where
  toFun v := (v.1, reflectSpace r v.2)
  invFun v := (v.1, reflectSpace r v.2)
  left_inv v := by cases r <;> vring
  right_inv v := by cases r <;> vring
  map_add' _ _ := Prod.ext rfl (map_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (map_smul _ _ _)

def RT (r : Reflection) : Tcr ≃ₗ[ℝ] Tcr :=
  ((emb basePt).trans (reflect r)).trans (emb basePt).symm

lemma embed_RT (r : Reflection) (I : Tcr) :
    embed basePt (RT r I) = reflect r (embed basePt I) :=
  (emb basePt).apply_symm_apply _

lemma RT_dot (r : Reflection) (I J : Tcr) : (RT r I).dot (RT r J) = I.dot J := by
  rw [← embed_dot basePt, embed_RT, embed_RT, ← embed_dot basePt]
  generalize embed basePt I = x; generalize embed basePt J = y
  simp only [ambientDot, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  cases r <;> vring

def RA (r : Reflection) : TAlg ≃ₗ[ℝ] TAlg :=
  (exists_adj (RT r) (RT_dot r)).choose

lemma RA_act (r : Reflection) (a I) : (RA r a).act (RT r I) = RT r (a.act I) :=
  (exists_adj (RT r) (RT_dot r)).choose_spec a I

lemma RT_wall (I : Tcr) :
    RT .wall I = I - (2 * I.dot (I₀ basePt)) • I₀ basePt := by
  apply (embed_bijective basePt).injective
  rw [embed_RT, embed_eq]
  vring

lemma RA_wall {a : TAlg} (ha : a.act (I₀ basePt) = 0) : RA .wall a = a :=
  act_ext _ (RT .wall).surjective fun I => by
    rw [RA_act, RT_wall, RT_wall]
    vring_mod [I, ha]

lemma T_turn [ReflectionAPI] (r : Reflection) (p : ESU) (I) :
    T p (turnTcr p.2 I) = RT r (T (r.map p) I) := by
  apply (embed_bijective basePt).injective
  rw [embed_T, embed_RT, embed_T]
  unfold embed turnTcr
  simp only [Reflection.map, Tcr.s, Tcr.n, Tcr.Ω]
  rw [← ReflectionAPI.rot4_space r, rot4, spatialBlock_mulVec, vecT_zero, space_vecT]
  symm
  refine Prod.ext rfl ?_
  change reflectSpace r _ = _
  rw [map_add, map_smul, reflect_val, reflect_basis, ReflectionAPI.space_inv]

lemma Ad_turn [ReflectionAPI] [CovarianceAPI] (r : Reflection) (p : ESU) (a) :
    Ad p (turnAlg p.2 a) = RA r (Ad (r.map p) a) :=
  act_ext _ ((RT r).surjective.comp (T (r.map p)).surjective) fun I => by
    rw [Function.comp_apply, RA_act, Ad_act, ← T_turn, Ad_act, CovarianceAPI.act_turn, T_turn]

/-! ### Regularity -/

variable {p : ESU} {k : ℕ∞ω}

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : ESU → E} {g : ESU → F}

lemma cmAt_linear [FiniteDimensional ℝ E] {b : E → F} (hb : IsLinearMap ℝ b)
    (hf : CmAt ESU k f p) : CmAt ESU k (fun x => b (f x)) p :=
  cmAt_const.clm_apply (L := fun _ => (hb.mk' _).toContinuousLinearMap) hf

lemma Ed_linear [FiniteDimensional ℝ E] {b : E → F} (hb : IsLinearMap ℝ b)
    (hf : CmAt ESU 1 f p) : Ed (fun x => b (f x)) p = fun i => b (Ed f p i) :=
  funext (frD_clm _ hf (hb.mk' _).toContinuousLinearMap)

variable {b : E → F → G}

lemma cmAt_probe [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hb : IsBilinearMap ℝ b) (hi : Function.Injective b)
    (h : ∀ y, CmAt ESU k (fun x => b (f x) y) p) : CmAt ESU k f p := by
  let B := Module.finBasis ℝ F
  let L := LinearMap.pi fun i => hb.toLinearMap.flip (B i)
  have li : Function.Injective L := by
    intro u v he
    have hu : hb.toLinearMap u = hb.toLinearMap v :=
      B.ext fun i => congrFun he i
    exact hi (funext (DFunLike.congr_fun hu))
  obtain ⟨A, hA⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr li)
  have hf : f = fun x => A (L (f x)) := funext fun x => (DFunLike.congr_fun hA _).symm
  rw [hf]
  exact cmAt_linear A.isLinear (cmAt_pi.mpr fun _ => h _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def bilinearCL (hb : IsBilinearMap ℝ b) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp hb.toLinearMap).toContinuousLinearMap

lemma cmAt_bilin (hb : IsBilinearMap ℝ b) (hf : CmAt ESU k f p) (hg : CmAt ESU k g p) :
    CmAt ESU k (fun x => b (f x) (g x)) p :=
  hf.bilin hg (bilinearCL hb)

lemma Ed_bilinear (hb : IsBilinearMap ℝ b) (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed (fun x => b (f x) (g x)) p =
      fun i => b (Ed f p i) (g p) + b (f p) (Ed g p i) :=
  funext (frD_bilin hf hg (bilinearCL hb))

end

lemma contDiff_dial : ContDiff ℝ k dial := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

lemma cm_position : Cm ESU k position :=
  (cm_fst.postcomp contDiff_dial).prodMk cm_incl.snd

lemma dot_bilin : IsBilinearMap ℝ Tcr.dot := by
  constructor <;> intros <;> vring

lemma cmAt_T {I : ESU → Tcr} (h : CmAt ESU k I p) :
    CmAt ESU k (fun q => T q (I q)) p := by
  change CmAt ESU k (fun q => (emb _).symm (embed q (I q))) p
  simp only [embed_eq]
  exact cmAt_linear (emb _).symm.toLinearMap.isLinear
    (cmAt_bilin model_bilin cm_position.cmAt h)

lemma cmAt_T_symm {I : ESU → Tcr} (h : CmAt ESU k I p) :
    CmAt ESU k (fun q => (T q).symm (I q)) p := by
  refine cmAt_probe dot_bilin (fun _ _ e => dot_ext (congrFun e)) (fun J => ?_)
  have he (q) : ((T q).symm (I q)).dot J = (I q).dot (T q J) := by
    rw [← T_dot q, LinearEquiv.apply_symm_apply]
  simp only [he]
  exact cmAt_bilin dot_bilin h (cmAt_T cmAt_const)

lemma cmAt_Ad {a : ESU → TAlg} (h : CmAt ESU k a p) :
    CmAt ESU k (fun q => Ad q (a q)) p := by
  refine cmAt_probe act_bilin act_injective (fun J => ?_)
  have he (q) : (Ad q (a q)).act J = T q ((a q).act ((T q).symm J)) := by
    rw [← Ad_act, LinearEquiv.apply_symm_apply]
  simp only [he]
  exact cmAt_T (cmAt_bilin act_bilin h (cmAt_T_symm cmAt_const))

lemma cmAt_Ad_symm {a : ESU → TAlg} (h : CmAt ESU k a p) :
    CmAt ESU k (fun q => (Ad q).symm (a q)) p := by
  refine cmAt_probe act_bilin act_injective (fun J => ?_)
  have he (q) : ((Ad q).symm (a q)).act J = (T q).symm ((a q).act (T q J)) := by
    apply (T q).injective
    rw [← Ad_act, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [he]
  exact cmAt_T_symm (cmAt_bilin act_bilin h (cmAt_T cmAt_const))

/-! ### Derivative -/

lemma Ed_position (p : ESU) (i) :
    Ed position p i = ((leg i 0) • dial' p.1, tang p.2.1 (tail (leg i))) := by
  have hd : HasFDerivAt dial (ContinuousLinearMap.toSpanSingleton ℝ (dial' p.1)) p.1 := by
    apply (hasFDerivAt_pi
      (φ := fun j t => dial t j)
      (φ' := fun j => ContinuousLinearMap.toSpanSingleton ℝ (dial' p.1 j))).mpr
    intro j
    fin_cases j
    · exact (Real.hasDerivAt_cos _).hasFDerivAt
    · exact (Real.hasDerivAt_sin _).hasFDerivAt
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := incl p)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := incl p)
  have h := (hd.comp (incl p) (f := Prod.fst) h1).prodMk h2
  refine (frD_postcomp frame cm_incl.cmAt h.differentiableAt i).trans ?_
  rw [h.fderiv, ← Ederiv, Ederiv_incl p, basis_tang]
  rfl

lemma model_connection (p : ESU) (i) (I : Tcr) :
    model (Ed position p i) I = model (position p) ((A₀ i).act I) := by
  rw [Ed_position]
  vring

lemma Ed_T {I : ESU → Tcr} (h : CmAt ESU 1 I p) (i) :
    Ed (fun q => T q (I q)) p i = T p (Ed I p i + (A₀ i).act (I p)) := by
  apply (embed_bijective basePt).injective
  rw [← congrFun (Ed_linear (embed_linear basePt) (cmAt_T h)) i]
  simp only [embed_T, embed_eq]
  rw [Ed_bilinear model_bilin cm_position.cmAt h,
    model_bilin.add_right]
  beta_reduce
  rw [model_connection, add_comm]

lemma Ed_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (p : ESU) (i) :
    Ed (fun _ => c) p i = 0 := frD_const _ _ _ _

lemma Ed_Ad {a : ESU → TAlg} (h : CmAt ESU 1 a p) (i) :
    Ed (fun q => Ad q (a q)) p i = Ad p (connDiff₀ a p i) := by
  apply act_ext _ (T p).surjective
  intro I
  -- Differentiate the conjugacy identity.
  have hd := congrFun (Ed_bilinear act_bilin (cmAt_Ad h)
    (cmAt_T (cmAt_const (y := I)))) i
  simp only [Ad_act] at hd
  have li := (act_bilin.toLinearMap.flip I).isLinear
  change IsLinearMap ℝ (fun b : TAlg => b.act I) at li
  rw [Ed_T (cmAt_linear li h), Ed_linear li h, Ed_T cmAt_const,
      Ed_const, zero_add, Ad_act] at hd
  rw [Ad_act, connDiff₀, Pi.add_apply, act_bilin.add_left, act_br]
  simp only [map_add, map_sub] at hd ⊢
  rw [← add_sub_assoc, eq_sub_iff_add_eq, hd]

/-! ### Exterior derivatives on forms

The frame correction terms after alternation are particularly sparse:
twice the spatial part, in the magnetic slots; twice the electric part,
in the spatial current slots. We include naturality lemmas used later.
-/

open CEFE.FormCalc

abbrev map₁ {E F : Type} (b : E → F) (a : Frm E) : Frm F := fun i => b (a i)

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : E → F}

lemma linear₁ (hb : IsLinearMap ℝ b) : IsLinearMap ℝ (map₁ b) :=
  ⟨fun _ _ => funext fun _ => hb.map_add .., fun _ _ => funext fun _ => hb.map_smul ..⟩

lemma linear₂ (hb : IsLinearMap ℝ b) : IsLinearMap ℝ (map₂ b) := by
  constructor
  · exact fun _ _ => Prod.ext (funext fun _ => hb.map_add ..) (funext fun _ => hb.map_add ..)
  · exact fun _ _ => Prod.ext (funext fun _ => hb.map_smul ..) (funext fun _ => hb.map_smul ..)

lemma map_d₁ (hb : IsLinearMap ℝ b) (a) :
    map₂ b (alt₁ a) = alt₁ (map₁ (map₁ b) a) := by
  apply Two.ext
  intros
  rw [get_map hb, alt₁_eq, alt₁_eq, get_d₁, get_d₁, hb.map_sub]

lemma map_d₂ (hb : IsLinearMap ℝ b) (a) :
    map₁ b (alt₂ a) = alt₂ (map₁ (map₂ b) a) := by
  simp only [map₁, alt₂_eq, d₂, get_map hb]
  exact tri_lin hb _

def spin₁ : Frm E →ₗ[ℝ] Two E :=
  IsLinearMap.mk' (fun a => (0, tail a)) (by poly_fam)

def spin₂ : Two E →ₗ[ℝ] Tri E :=
  IsLinearMap.mk' (fun a => CEFE.join 0 a.1) (by poly_fam)

lemma spin₁_eq (a : Frm E) : spin₁ a = (0, tail a) := rfl

lemma spin₂_eq (a : Two E) : spin₂ a = CEFE.join 0 a.1 := rfl

lemma map_spin₁ (hb : IsLinearMap ℝ b) (a) :
    map₂ b (spin₁ a) = spin₁ (map₁ b a) :=
  Prod.ext (funext fun _ => hb.map_zero) rfl

lemma map_spin₂ (hb : IsLinearMap ℝ b) (a) :
    map₁ b (spin₂ a) = spin₂ (map₂ b a) := by
  funext i; fin_cases i
  · exact hb.map_zero
  all_goals rfl

lemma dual_ext {x y : E} (h : ∀ b : Module.Dual ℝ E, b x = b y) : x = y :=
  sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    (fun b => by rw [map_sub, h, sub_self]))

lemma dual₁ {x y : Frm E} (h : ∀ b : Module.Dual ℝ E, map₁ b x = map₁ b y) : x = y :=
  funext fun i => dual_ext fun b => congrFun (h b) i

lemma dual₂ {x y : Two E} (h : ∀ b : Module.Dual ℝ E, map₂ b x = map₂ b y) : x = y :=
  Two.ext fun i j => dual_ext fun b => by rw [← get_map b.isLinear, ← get_map b.isLinear, h]

def gamma₂ (a : Two E) : Frm (Two E) :=
  fun i => two fun j k => sum4 fun l =>
    gamma i j l • a.get l k + gamma i k l • a.get j l

lemma map_gamma (hb : IsLinearMap ℝ b) (a) :
    map₁ (map₁ b) (gammaTerm a) = gammaTerm (map₁ b a) := by
  funext i j
  simp only [gammaTerm, sum4, map₁, hb.map_add, hb.map_smul]

lemma map_gamma₂ (hb : IsLinearMap ℝ b) (a) :
    map₁ (map₂ b) (gamma₂ a) = gamma₂ (map₂ b a) := by
  have h (f) : map₂ b (two f) = two (fun i j => b (f i j)) :=
    Prod.ext rfl (funext (by intro i; fin_cases i <;> rfl))
  funext i
  simp only [gamma₂, sum4, map₁, h, hb.map_add, hb.map_smul, get_map hb]

lemma sparse₁ (a : Frm E) :
    -alt₁ (gammaTerm a) = spin₁ a + spin₁ a := by
  refine dual₂ fun b => ?_
  rw [(linear₂ b.isLinear).map_neg, (linear₂ b.isLinear).map_add,
    map_d₁ b.isLinear, map_gamma b.isLinear, map_spin₁ b.isLinear]
  generalize map₁ b a = x
  vring

lemma sparse₂ (a : Two E) :
    -alt₂ (gamma₂ a) = spin₂ a + spin₂ a := by
  refine dual₁ fun b => ?_
  rw [(linear₁ b.isLinear).map_neg, (linear₁ b.isLinear).map_add,
    map_d₂ b.isLinear, map_gamma₂ b.isLinear, map_spin₂ b.isLinear]
  generalize map₂ b a = x
  vring

lemma Ed₁_eq (f : ESU → Frm E) (p) :
    Ed₁ f p = alt₁ (Ed f p) + (spin₁ (f p) + spin₁ (f p)) := by
  change alt₁ (Ed f p - gammaTerm (f p)) = _
  rw [map_sub, ← sparse₁, sub_eq_add_neg]

lemma Ed₂_eq (f : ESU → Two E) (p) :
    Ed₂ f p = alt₂ (Ed f p) + (spin₂ (f p) + spin₂ (f p)) := by
  change alt₂ (Ed f p - gamma₂ (f p)) = _
  rw [map_sub, ← sparse₂, sub_eq_add_neg]

lemma Ed₃_eq (f : ESU → Tri E) (p) : Ed₃ f p = alt₃ (Ed f p) := rfl

end

/-! ### On forms -/

lemma cmAt_Ad₁ {a : ESU → Frm TAlg} (h : CmAt ESU k a p) :
    CmAt ESU k (fun q => map₁ (Ad q) (a q)) p :=
  cmAt_pi.mpr fun i => cmAt_Ad (h.apply i)

lemma cmAt_Ad₂ {a : ESU → Two TAlg} (h : CmAt ESU k a p) :
    CmAt ESU k (fun q => map₂ (Ad q) (a q)) p :=
  (cmAt_pi.mpr fun i => cmAt_Ad (h.fst.apply i)).prodMk
    (cmAt_pi.mpr fun i => cmAt_Ad (h.snd.apply i))

lemma Ed_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ESU → Frm E} (h : CmAt ESU 1 a p) (i j) :
    Ed (fun q => a q j) p i = Ed a p i j :=
  frD_apply _ h j i

lemma Ed₁_Ad {a : ESU → Frm TAlg} (h : CmAt ESU 1 a p) :
    Ed₁ (fun q => map₁ (Ad q) (a q)) p = map₂ (Ad p) (connDiff a p) := by
  let b (i) := map₁ ((A₀ i).br) (a p)
  have hd : Ed (fun q => map₁ (Ad q) (a q)) p =
      map₁ (map₁ (Ad p)) (Ed a p + b) := by
    funext i j
    rw [← Ed_apply (cmAt_Ad₁ h)]
    refine (Ed_Ad (h.apply j) i).trans ?_
    rw [connDiff₀, Pi.add_apply, Ed_apply h]
    rfl
  have lin : IsLinearMap ℝ (Ad p) := (Ad p).toLinearMap.isLinear
  simp only [connDiff, Ed₁_eq, hd]
  rw [← map_d₁ lin, ← map_spin₁ lin, ← (linear₂ lin).map_add, ← (linear₂ lin).map_add,
      map_add, add_right_comm]
  rfl

lemma get_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j k) :
    IsLinearMap ℝ (fun x : Two E => x.get j k) := by poly_fam

lemma Ed_get {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ESU → Two E} (h : CmAt ESU 1 a p) (i j k) :
    Ed (fun q => (a q).get j k) p i = (Ed a p i).get j k :=
  congrFun (Ed_linear (get_linear j k) h) i

lemma br_bilin : IsBilinearMap ℝ TAlg.br := by poly_fam

lemma alt_w12 {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {b : E → F → G} (hb : IsBilinearMap ℝ b) (x : Frm E) (y : Two F) :
    alt₂ (fun i => map₂ (b (x i)) y) = w12 b x y := by
  simp only [alt₂_eq, d₂, get_map (rgt hb _), w12]

lemma Ad_linear (p) : IsLinearMap ℝ (Ad p) := (Ad p).toLinearMap.isLinear

lemma get_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : Two E) (i j) :
    (x+y).get i j = x.get i j + y.get i j :=
  (get_linear i j).map_add x y

lemma Ed₂_Ad {a : ESU → Two TAlg} (h : CmAt ESU 1 a p) :
    Ed₂ (fun q => map₂ (Ad q) (a q)) p = map₁ (Ad p) (connDiff₂ a p) := by
  let b (i) := map₂ ((A₀ i).br) (a p)
  have hd : Ed (fun q => map₂ (Ad q) (a q)) p =
      map₁ (map₂ (Ad p)) (Ed a p + b) := by
    refine funext fun i => Two.ext fun j l => ?_
    rw [← Ed_get (cmAt_Ad₂ h)]
    simp only [map₁, get_map (Ad_linear _), Pi.add_apply, b,
      get_add, get_map (rgt br_bilin _)]
    refine (Ed_Ad (cmAt_linear (get_linear j l) h) i).trans ?_
    rw [connDiff₀, Pi.add_apply, Ed_get h]
  have lin := Ad_linear p
  simp only [connDiff₂, Ed₂_eq, hd]
  have he : alt₂ b = w12 TAlg.br A₀ (a p) := alt_w12 br_bilin _ _
  rw [← map_d₂ lin, ← map_spin₂ lin, ← (linear₁ lin).map_add, ← (linear₁ lin).map_add,
      map_add, add_right_comm, he]

/-! ### Assembly -/

@[instance_reducible]
def makeGeoCart [ReflectionAPI] [CovarianceAPI] : GeoCart where
  parT := T
  par := Ad
  parRef := RA
  embed_linear := embed_linear
  embed_bijective := embed_bijective
  embed_dot := embed_dot
  embed_canonical := embed_canonical
  embed_I₀ := embed_I₀
  embed_parT := embed_T
  par_act := Ad_act
  parT_dot := T_dot
  par_br := Ad_br
  parT_I₀ := T_I₀
  par_act_I₀ p a := by rw [← T_I₀ p, Ad_act]
  parT_basePt := T_base
  par_basePt := Ad_base
  parT_per := T_per
  par_per := Ad_per
  parT_shift := T_shift
  par_shift := Ad_shift
  cm_parT _ _ := cmAt_T cmAt_const
  cm_parT_symm _ _ := cmAt_T_symm cmAt_const
  cm_par _ _ := cmAt_Ad cmAt_const
  cm_par_symm _ _ := cmAt_Ad_symm cmAt_const
  Ed_parT := Ed_T
  Ed_par := Ed_Ad
  Ed₁_par := Ed₁_Ad
  Ed₂_par h := congrFun (Ed₂_Ad h)
  par_turnAlg := Ad_turn
  parRef_wall := RA_wall
  act_injective := act_injective
  act_skew := act_skew
  exists_act _ := exists_skew

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.CartCalc.makeGeoCart

end Parallel

/-!
## Exterior algebra on the cylinder

Exterior derivatives in the right-invariant frame.
Proof components of `GeoExterior`. For Leibniz we separate
horizontal derivative from the sparse Maurer–Cartan terms.
For pullback, we then use generation by functions and
their differentials.
-/

section Forms

open CEFE.FormCalc

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {p : ESU} {k : ℕ∞ω}

-- Throughout these internal lemmas, use finite-dimensional spaces only.

set_option linter.unusedSectionVars false

/-! ### Congruence and regularity -/

lemma Ed_congr {f g : ESU → E} (h : f =ᶠ[𝓝 p] g) : Ed f p = Ed g p :=
  funext fun i => frD_congr _ i h

lemma cmAt_Ed {f : ESU → E} (h : CmAt ESU (k+1) f p) : CmAt ESU k (Ed f) p :=
  cmAt_pi.mpr fun i => h.frD isDFrame i le_rfl

lemma Ed_add {f g : ESU → E} (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed (f + g) p = Ed f p + Ed g p :=
  funext (frD_add _ hf hg)

lemma Ed₁_congr {f g : ESU → Frm E} (h : f =ᶠ[𝓝 p] g) : Ed₁ f p = Ed₁ g p := by
  rw [Ed₁_eq, Ed₁_eq, Ed_congr h, h.eq_of_nhds]

lemma cmAt_Ed₁ {f : ESU → Frm E} (h : CmAt ESU (k+1) f p) : CmAt ESU k (Ed₁ f) p := by
  rw [funext (Ed₁_eq f)]
  have hs := cmAt_linear spin₁.isLinear (h.of_le (show k ≤ _ by simp))
  exact (cmAt_linear alt₁.isLinear (cmAt_Ed h)).add (hs.add hs)

lemma Ed₂_congr {f g : ESU → Two E} (h : f =ᶠ[𝓝 p] g) : Ed₂ f p = Ed₂ g p := by
  rw [Ed₂_eq, Ed₂_eq, Ed_congr h, h.eq_of_nhds]

lemma cmAt_Ed₂ {f : ESU → Two E} (h : CmAt ESU (k+1) f p) : CmAt ESU k (Ed₂ f) p := by
  rw [funext (Ed₂_eq f)]
  have hs := cmAt_linear spin₂.isLinear (h.of_le (show k ≤ _ by simp))
  exact (cmAt_linear alt₂.isLinear (cmAt_Ed h)).add (hs.add hs)

lemma Ed₃_congr {f g : ESU → Tri E} (h : f =ᶠ[𝓝 p] g) : Ed₃ f p = Ed₃ g p := by
  rw [Ed₃_eq, Ed₃_eq, Ed_congr h]

lemma cmAt_Ed₃ {f : ESU → Tri E} (h : CmAt ESU (k+1) f p) : CmAt ESU k (Ed₃ f) p := by
  rw [funext (Ed₃_eq f)]
  exact cmAt_linear alt₃.isLinear (cmAt_Ed h)

lemma Ed₁_add {f g : ESU → Frm E} (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₁ (f + g) p = Ed₁ f p + Ed₁ g p := by
  simp only [Ed₁_eq, Ed_add hf hg, Pi.add_apply, map_add]
  ac_rfl

lemma Ed₂_add {f g : ESU → Two E} (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₂ (f + g) p = Ed₂ f p + Ed₂ g p := by
  simp only [Ed₂_eq, Ed_add hf hg, Pi.add_apply, map_add]
  ac_rfl

lemma Ed₃_add {f g : ESU → Tri E} (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₃ (f + g) p = Ed₃ f p + Ed₃ g p := by
  simp only [Ed₃_eq, Ed_add hf hg, map_add]

section
variable {b : E → F}

lemma Ed₁_linear (hb : IsLinearMap ℝ b) {f : ESU → Frm E} (hf : CmAt ESU 1 f p) :
    Ed₁ (fun x => map₁ b (f x)) p = map₂ b (Ed₁ f p) := by
  rw [Ed₁_eq, Ed₁_eq, Ed_linear (linear₁ hb) hf]
  simp only [(linear₂ hb).map_add, map_d₁ hb, map_spin₁ hb]

lemma Ed₂_linear (hb : IsLinearMap ℝ b) {f : ESU → Two E} (hf : CmAt ESU 1 f p) :
    Ed₂ (fun x => map₂ b (f x)) p = map₁ b (Ed₂ f p) := by
  rw [Ed₂_eq, Ed₂_eq, Ed_linear (linear₂ hb) hf]
  simp only [(linear₁ hb).map_add, map_d₂ hb, map_spin₂ hb]

lemma map_d₃ (hb : IsLinearMap ℝ b) (a) :
    b (alt₃ a) = alt₃ (map₁ (map₁ b) a) := by
  simp only [alt₃_eq, d₃, sum4, map₁, hb.map_add]

lemma Ed₃_linear (hb : IsLinearMap ℝ b) {f : ESU → Tri E} (hf : CmAt ESU 1 f p) :
    Ed₃ (fun x => map₁ b (f x)) p = b (Ed₃ f p) := by
  rw [Ed₃_eq, Ed₃_eq, Ed_linear (linear₁ hb) hf, map_d₃ hb]

end

/-! ### Tests on four flat coordinates -/

variable {σ : V 4 → ESU} {x : V 4}

lemma contDiffAt_frameJac (h : CdAt (flat 4) ESU (k+1) σ x) :
    ContDiffAt ℝ k (frameJac σ) x :=
  cmAt_flat_iff.mp (h.co_mat isDFrame le_rfl)

lemma contDiffAt_comp {f : ESU → E} (hf : CmAt ESU k f (σ x))
    (hs : CdAt (flat 4) ESU k σ x) : ContDiffAt ℝ k (f ∘ σ) x :=
  cmAt_flat_iff.mp (hf.comp (M := flat 4) x hs)

lemma parts_comp {f : ESU → E} (hf : CmAt ESU 1 f (σ x)) (hs : CdAt (flat 4) ESU 1 σ x) :
    parts (f ∘ σ) x = pull₁ (frameJac σ x) (Ed f (σ x)) := by
  funext i
  rw [parts, pd, ← mderiv_flat, mderiv_comp (M := flat 4) x hf hs, isDFrame.expand,
      mulVec_mulVec, mulVec_single_one, pull₁, push, sum4_eq]
  rfl

lemma test_matrix {m} {M : Mfd m} (h : Reg M ∞) (p : M) (A : Mat m 4) :
    ∃ σ : V 4 → M, σ 0 = p ∧ CdAt (flat 4) M ∞ σ 0 ∧ jac (flat 4) M σ 0 = A := by
  let g := fun x => M.chart p p + matCL _ _ A x
  have he : g 0 = M.chart p p := by simp [g]
  have hg : CdAt (flat 4) (flat m) ∞ g 0 :=
    cdAt_flat_iff.mpr (contDiffAt_const.add (matCL _ _ A).contDiff.contDiffAt)
  have hj : fderiv ℝ g 0 = matCL _ _ A := ((matCL _ _ A).hasFDerivAt.const_add _).fderiv
  have ht : CdAt (flat m) M ∞ (M.chart p).symm (g 0) :=
    (h.isChart p).symm_cdAt (he.symm ▸ (M.chart p).map_source (M.mem p))
  refine ⟨_ , ?_, ht.comp _ hg, ?_⟩
  · rw [Function.comp_apply, he, (M.chart p).left_inv (M.mem p)]
  · rw [jac_comp _ (ht.of_le (by simp)) (hg.of_le (by simp)), he, jac_chart_symm,
        jac_flat, hj, ContinuousLinearEquiv.symm_apply_apply, Matrix.one_mul]

structure Centered (σ : V 4 → ESU) : Prop where
  smooth : CdAt (flat 4) ESU ∞ σ 0
  jac : frameJac σ 0 = 1

lemma centered (p : ESU) : ∃ σ, Centered σ ∧ p = σ 0 := by
  obtain ⟨σ, he, hs, hj⟩ := test_matrix isDFrame.reg p (frame p)
  exact ⟨σ, ⟨hs, by rw [frameJac, he, hj, coframe_mul_frame]⟩, he.symm⟩

lemma Centered.horiz (h : Centered σ) {f : ESU → E} (hf : CmAt ESU 1 f (σ 0))
    (alt : Frm E →ₗ[ℝ] F) :
    HasD alt (f ∘ σ) 0 (alt (Ed f (σ 0))) :=
  let hs := h.smooth.of_le (show 1 ≤ ∞ by simp)
  ⟨(contDiffAt_comp hf hs).differentiableAt one_ne_zero,
    by rw [parts_comp hf hs, h.jac, pull₁_one]⟩

lemma HasD_unique {alt : Frm E →ₗ[ℝ] F} {f : V 4 → E} {a b}
    (h : HasD alt f x a) (j : HasD alt f x b) : a = b :=
  h.val.symm.trans j.val

/-! ### Leibniz rules -/

section
variable {b : E → F → G} (hb : IsBilinearMap ℝ b)
include hb

lemma Ed₁_bilinear {f : ESU → E} {g : ESU → Frm F}
    (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₁ (fun q => map₁ (b (f q)) (g q)) p =
      w11 b (Ed f p) (g p) + map₂ (b (f p)) (Ed₁ g p) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have h₁ := HasD_unique (h.horiz (cmAt_bilin (bil01 hb) hf hg) alt₁)
    ((h.horiz hf alt₀).wedge01 (h.horiz hg alt₁) hb)
  have hl := rgt hb (f (σ 0))
  simp only [Ed₁_eq, (linear₂ hl).map_add, map_spin₁ hl]
  rw [← add_assoc (w11 ..)]
  exact congrArg (· + _) h₁

lemma Ed₂_bilinear {f : ESU → E} {g : ESU → Two F}
    (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₂ (fun q => map₂ (b (f q)) (g q)) p =
      w12 b (Ed f p) (g p) + map₁ (b (f p)) (Ed₂ g p) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have h₂ := HasD_unique (h.horiz (cmAt_bilin (bil02 hb) hf hg) alt₂)
    ((h.horiz hf alt₀).wedge02 (h.horiz hg alt₂) hb)
  have hl := rgt hb (f (σ 0))
  simp only [Ed₂_eq, (linear₁ hl).map_add, map_spin₂ hl]
  rw [← add_assoc (w12 _ _ _)]
  exact congrArg (· + _) h₂

lemma Ed₃_bilinear {f : ESU → E} {g : ESU → Tri F}
    (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₃ (fun q => map₁ (b (f q)) (g q)) p =
      w13 b (Ed f p) (g p) + b (f p) (Ed₃ g p) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  exact HasD_unique (h.horiz (cmAt_bilin (bil01 hb) hf hg) alt₃)
    ((h.horiz hf alt₀).wedge03 (h.horiz hg alt₃) hb)

omit hb in
lemma w21_flip (x : Two E) (y : Frm F) :
    w21 b x y = w12 (Function.swap b) y x := by
  unfold w21 w12 cyc
  refine tri_congr (fun _ _ _ => ?_)
  dsimp only [Function.swap]
  ac_rfl

lemma swap_bilin : IsBilinearMap ℝ (Function.swap b) :=
  ⟨fun _ _ _ => hb.add_right .., fun _ _ _ => hb.smul_right ..,
   fun _ _ _ => hb.add_left .., fun _ _ _ => hb.smul_left ..⟩

lemma w12_spin (x : Frm E) (y : Frm F) :
    w12 b x (spin₁ y) = CEFE.join
      (sum3 fun i => b (tail x i) (tail y i)) (fun i => -b (x 0) (tail y i)) := by
  have h (u : F) (j k) :
      b (x 0) (-u) + b (x j) (-0) + b (x k) 0 = -b (x 0) u := by
    rw [(rgt hb _).map_neg, neg_zero, (rgt hb _).map_zero, (rgt hb _).map_zero,
        add_zero, add_zero]
  funext i
  fin_cases i
  · rfl
  · exact h (y 1) 3 2
  · exact h (y 2) 1 3
  · exact h (y 3) 2 1

lemma w11_spin (x : Frm E) (y : Frm F) :
    spin₂ (w11 b x y) = w21 b (spin₁ x) y - w12 b x (spin₁ y) := by
  rw [w21_flip, w12_spin hb, w12_spin (swap_bilin hb)]
  funext i
  rw [Pi.sub_apply]
  fin_cases i
  · symm; exact sub_self _
  · exact (neg_sub_neg (b (x 1) (y 0)) (b (x 0) (y 1))).symm
  · exact (neg_sub_neg (b (x 2) (y 0)) (b (x 0) (y 2))).symm
  · exact (neg_sub_neg (b (x 3) (y 0)) (b (x 0) (y 3))).symm

lemma w22_spin (x : Frm E) (y : Two F) :
    w22 b (spin₁ x) y = w13 b x (spin₂ y) := by
  simp only [w22, spin₁_eq, Pi.zero_apply, (lft hb _).map_zero, zero_add]
  symm
  change b (x 0) 0 + _ + _ + _ = _
  rw [(rgt hb _).map_zero, zero_add]
  rfl

lemma w21_add (x z : Two E) (y : Frm F) :
    w21 b (x+z) y = w21 b x y + w21 b z y := by
  rw [w21_flip, w21_flip, w21_flip]
  exact (bil12 (swap_bilin hb)).add_right ..

lemma Ed₂_w11 {f : ESU → Frm E} {g : ESU → Frm F}
    (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₂ (fun q => w11 b (f q) (g q)) p =
      w21 b (Ed₁ f p) (g p) - w12 b (f p) (Ed₁ g p) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have he := HasD_unique (h.horiz (cmAt_bilin (bil11 hb) hf hg) alt₂)
    ((h.horiz hf alt₁).wedge11 (h.horiz hg alt₁) hb)
  simp only [Function.comp_apply] at he
  simp only [Ed₁_eq, Ed₂_eq, he, w21_add hb, (bil12 hb).add_right, w11_spin hb]
  rw [sub_add_sub_comm, sub_add_sub_comm]

lemma Ed₃_w12 {f : ESU → Frm E} {g : ESU → Two F}
    (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) :
    Ed₃ (fun q => w12 b (f q) (g q)) p =
      w22 b (Ed₁ f p) (g p) - w13 b (f p) (Ed₂ g p) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have he := HasD_unique (h.horiz (cmAt_bilin (bil12 hb) hf hg) alt₃)
    ((h.horiz hf alt₁).wedge12 (h.horiz hg alt₂) hb)
  simp only [Function.comp_apply] at he
  simp only [Ed₁_eq, Ed₂_eq, Ed₃_eq, he, (bil13 hb).add_right,
    (bil22 hb).add_left, w22_spin hb, add_sub_add_right_eq_sub]

end

lemma bracket_gamma (i j l) : bracketE i j l = gamma i j l - gamma j i l := by
  have h : bracketE = fun i j l => gamma i j l - gamma j i l := by vring
  rw [h]

lemma Ed₁_Ed {f : ESU → E} (hf : CmAt ESU 2 f p) : Ed₁ (Ed f) p = 0 := by
  have h : CmAt ESU 1 (Ed f) p := cmAt_Ed hf
  have he (i j) : Ederiv i (Ed f) p j = Ederiv i (Ederiv j f) p :=
    (Ed_apply h i j).symm
  refine Two.ext fun i j => ?_
  rw [Ed₁, get_d₁, ED₁, ED₁, he, he, sub_sub_sub_comm,
      Ederiv_bracket hf]
  simp only [bracket_gamma, sub_smul, Finset.sum_sub_distrib, sum4_eq, Ed, sub_self]
  exact (get_linear i j).map_zero.symm

/-! ### Pullback to four flat coordinates -/

lemma map_push {b : E → F} (hb : IsLinearMap ℝ b) (A) (x) :
    map₁ b (CEFE.push A x) = CEFE.push A (map₁ b x) := by
  funext i
  simp only [map₁, CEFE.push, sum4, hb.map_add, hb.map_smul]

lemma map_pull₁ {b : E → F} (hb : IsLinearMap ℝ b) (A) (x) :
    map₁ b (pull₁ A x) = pull₁ A (map₁ b x) :=
  map_push hb _ _

lemma map_pull₃ {b : E → F} (hb : IsLinearMap ℝ b) (A) (x) :
    map₁ b (pull₃ A x) = pull₃ A (map₁ b x) :=
  map_push hb _ _

lemma map_pull₂ {b : E → F} (hb : IsLinearMap ℝ b) (A) (x) :
    map₂ b (pull₂ A x) = pull₂ A (map₂ b x) := by
  have h (f : Frm E) : b (sum4 f) = sum4 (fun i => b (f i)) := by
    simp only [sum4, hb.map_add]
  refine Two.ext fun i j => ?_
  simp only [get_map hb, pull₂_get, h, hb.map_smul]

lemma lin_pull₁ (A) : IsLinearMap ℝ (pull₁ (E := E) A) := by poly_fam

lemma lin_pull₂ (A) : IsLinearMap ℝ (pull₂ (E := E) A) := by poly_fam

lemma lin_pull₃ (A) : IsLinearMap ℝ (pull₃ (E := E) A) := by poly_fam

def flatOne (σ : V 4 → ESU) (f : ESU → Frm E) (x : V 4) :=
  pull₁ (frameJac σ x) (f (σ x))

def flatTwo (σ : V 4 → ESU) (f : ESU → Two E) (x : V 4) :=
  pull₂ (frameJac σ x) (f (σ x))

def flatTri (σ : V 4 → ESU) (f : ESU → Tri E) (x : V 4) :=
  pull₃ (frameJac σ x) (f (σ x))

lemma hasD_comp {f : ESU → E} (hf : CmAt ESU 1 f (σ x)) (hs : CdAt (flat 4) ESU 1 σ x) :
    HasD alt₀ (f ∘ σ) x (pull₁ (frameJac σ x) (Ed f (σ x))) :=
  ⟨(contDiffAt_comp hf hs).differentiableAt one_ne_zero, parts_comp hf hs⟩

lemma le12 : (1 : ℕ∞ω) ≤ 2 := by decide

lemma eventually_cd (hs : CdAt (flat 4) ESU 2 σ x) :
    ∀ᶠ y in 𝓝 x, CdAt (flat 4) ESU 2 σ y :=
  hs.eventually (isDFrame_flat _).reg isDFrame.reg (by decide)

/-- Pullback formula for one-forms `f dg`. -/
lemma pull_exact_pair {b : E → F → G} (hb : IsBilinearMap ℝ b)
    (hs : CdAt (flat 4) ESU 2 σ x) {f : ESU → E} {g : ESU → F}
    (hf : CmAt ESU 1 f (σ x)) (hg : Cm ESU 2 g) :
    let u := fun q => map₁ (b (f q)) (Ed g q)
    HasD alt₁ (flatOne σ u) x (pull₂ (frameJac σ x) (Ed₁ u (σ x))) := by
  dsimp only
  have h := (hasD_comp hf (hs.of_le le12)).wedge01
    (HasD.dd0 (contDiffAt_comp hg.cmAt hs)) hb
  rw [parts_comp (hg.cmAt.of_le le12) (hs.of_le le12), w11_pull _ hb] at h
  rw [Ed₁_bilinear hb hf (cmAt_Ed hg.cmAt), Ed₁_Ed hg.cmAt,
    (linear₂ (rgt hb _)).map_zero, add_zero]
  rw [(linear₂ (rgt hb _)).map_zero, add_zero] at h
  refine h.congr ?_
  filter_upwards [eventually_cd hs] with y hy
  dsimp only [flatOne]
  rw [parts_comp (hg.cmAt.of_le le12) (hy.of_le le12)]
  exact map_pull₁ (rgt hb _) _ _

lemma eval_bilin : IsBilinearMap ℝ (fun (L : F →L[ℝ] E) u => L u) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun L => map_add L,
   fun r L u => map_smul L r u⟩

lemma realize_operator {b : ESU → F → E}
    (hl : ∀ q, IsLinearMap ℝ (b q))
    (hc : ∀ u, CmAt ESU k (fun q => b q u) p) :
    ∃ L : ESU → F →L[ℝ] E, CmAt ESU k L p ∧ ∀ q u, L q u = b q u :=
  ⟨fun q => ((hl q).mk' _).toContinuousLinearMap,
    cmAt_probe eval_bilin DFunLike.coe_injective hc, fun _ _ => rfl⟩

/-- Contraction. -/
def eval4 (v : V 4) (a : Frm E) := sum4 fun i => v i • a i

lemma eval4_bilin : IsBilinearMap ℝ (eval4 (E := E)) := by poly_fam

lemma eval4_leg (a : Frm E) (i) : eval4 (leg i) a = a i := by
  simp [eval4, sum4_eq, leg, Pi.single_apply]

lemma n_linear : IsLinearMap ℝ Tcr.n := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma pull_one (hs : CdAt (flat 4) ESU 2 σ x) {f : ESU → Frm E}
    (hf : CmAt ESU 1 f (σ x)) :
    HasD alt₁ (flatOne σ f) x (pull₂ (frameJac σ x) (Ed₁ f (σ x))) := by
  -- Write f as coefficient times d(position).
  let g := fun q => T q canonical
  have hg : Cm ESU 2 g := fun _ => cmAt_T cmAt_const
  have hd (q i) : Ed g q i = T q (side i) := by
    have he : (A₀ i).act canonical = side i := by vring
    unfold g
    rw [Ed_T cmAt_const, Ed_const, zero_add, he]
  let b := fun q I => eval4 ((T q).symm I).n (f q)
  have hl (q) : IsLinearMap ℝ (b q) :=
    lft_comp eval4_bilin (f q)
      ((n_linear.mk' _).comp (T q).symm.toLinearMap).isLinear
  have hc (I) : CmAt ESU 1 (fun q => b q I) (σ x) :=
    cmAt_bilin (b := eval4) eval4_bilin (cmAt_linear n_linear (cmAt_T_symm cmAt_const)) hf
  obtain ⟨L, hL, hb⟩ := realize_operator hl hc
  have he : f = fun q i => L q (Ed g q i) := by
    funext q i
    rw [hb, hd]
    unfold b
    rw [LinearEquiv.symm_apply_apply]
    exact (eval4_leg _ _).symm
  rw [he]
  exact pull_exact_pair eval_bilin hs hL hg

lemma w21_pull {b : E → F → G} (hb : IsBilinearMap ℝ b) (A) (x y) :
    w21 b (pull₂ A x) (pull₁ A y) = pull₃ A (w21 b x y) := by
  rw [w21_flip, w21_flip, w12_pull _ (swap_bilin hb)]

lemma pull_pair11 {b : E → F → G} (hb : IsBilinearMap ℝ b)
    (hs : CdAt (flat 4) ESU 2 σ x) {f : ESU → Frm E} {g : ESU → Frm F}
    (hf : CmAt ESU 1 f (σ x)) (hg : CmAt ESU 1 g (σ x)) :
    let u := fun q => w11 b (f q) (g q)
    HasD alt₂ (flatTwo σ u) x (pull₃ (frameJac σ x) (Ed₂ u (σ x))) := by
  have h := (pull_one hs hf).wedge11 (pull_one hs hg) hb
  unfold flatOne at h
  simp only [w11_pull _ hb, w21_pull hb, w12_pull _ hb] at h
  dsimp only
  rw [Ed₂_w11 hb hf hg, (lin_pull₃ _).map_sub]
  exact h

lemma pull_two (hs : CdAt (flat 4) ESU 2 σ x) {f : ESU → Two E}
    (hf : CmAt ESU 1 f (σ x)) :
    HasD alt₂ (flatTwo σ f) x (pull₃ (frameJac σ x) (Ed₂ f (σ x))) := by
  let L (a : Two E) : Frm (Frm E) := fun j i => (2:ℝ)⁻¹ • a.get i j
  have hl : IsLinearMap ℝ L := by unfold L; poly_fam
  have he : f = fun q => w11 eval4 leg (L (f q)) := by
    funext q
    refine Two.ext fun i j => ?_
    rw [get_w11, eval4_leg, eval4_leg]
    unfold L
    rw [Two.get_flip _ j, smul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero]
  rw [he]
  exact pull_pair11 eval4_bilin hs cmAt_const (cmAt_linear hl hf)

lemma pull_pair12 {b : E → F → G} (hb : IsBilinearMap ℝ b)
    (hs : CdAt (flat 4) ESU 2 σ x) {f : ESU → Frm E} {g : ESU → Two F}
    (hf : CmAt ESU 1 f (σ x)) (hg : CmAt ESU 1 g (σ x)) :
    let u := fun q => w12 b (f q) (g q)
    HasD alt₃ (flatTri σ u) x ((frameJac σ x).det • Ed₃ u (σ x)) := by
  have h := (pull_one hs hf).wedge12 (pull_two hs hg) hb
  unfold flatOne flatTwo at h
  simp only [w12_pull _ hb, w22_pull _ hb, w13_pull _ hb] at h
  dsimp only
  rw [Ed₃_w12 hb hf hg, smul_sub]
  exact h

lemma pull_tri (hs : CdAt (flat 4) ESU 2 σ x) {f : ESU → Tri E}
    (hf : CmAt ESU 1 f (σ x)) :
    HasD alt₃ (flatTri σ f) x ((frameJac σ x).det • Ed₃ f (σ x)) := by
  let L (a : Tri E) : Two (Frm E) :=
    (0, row3 (row4 (-a 1) (a 0) 0 0) (row4 (-a 2) 0 0 0) (row4 (-a 3) 0 0 0))
  have hl : IsLinearMap ℝ L := by unfold L; poly_fam
  have he : f = fun q => w12 eval4 leg (L (f q)) := by
    simp only [w12, eval4_leg]
    have h (v : E) : v = - -v + -0 + 0 := by simp
    funext q i; fin_cases i
    · change f q 0 = f q 0 + 0 + 0; simp
    · exact h _
    · exact h _
    · exact h _
  rw [he]
  exact pull_pair12 eval4_bilin hs cmAt_const (cmAt_linear hl hf)

/-! ### Square zero -/

lemma cd_pull₁ : ContDiff ℝ k (fun x : Mat 4 4 × Frm E => pull₁ x.1 x.2) := by
  poly_fam

lemma cd_pull₂ : ContDiff ℝ k (fun x : Mat 4 4 × Two E => pull₂ x.1 x.2) := by
  poly_fam

lemma cd_pull₃ : ContDiff ℝ k (fun x : Mat 4 4 × Tri E => pull₃ x.1 x.2) := by
  poly_fam

lemma Centered.two (h : Centered σ) : CdAt (flat 4) ESU 2 σ 0 := h.smooth.of_le (by decide)

lemma Centered.cd (h : Centered σ) : ContDiffAt ℝ 2 (frameJac σ) 0 :=
  contDiffAt_frameJac (h.smooth.of_le (by decide))

lemma Centered.one_form (h : Centered σ) {f : ESU → Frm E}
    (hf : CmAt ESU 1 f (σ 0)) :
    HasD alt₁ (flatOne σ f) 0 (Ed₁ f (σ 0)) := by
  have hd := pull_one h.two hf
  rw [h.jac, pull₂_one] at hd
  exact hd

lemma Centered.two_form (h : Centered σ) {f : ESU → Two E}
    (hf : CmAt ESU 1 f (σ 0)) :
    HasD alt₂ (flatTwo σ f) 0 (Ed₂ f (σ 0)) := by
  have hd := pull_two h.two hf
  rw [h.jac, pull₃_one] at hd
  exact hd

lemma Centered.tri_form (h : Centered σ) {f : ESU → Tri E}
    (hf : CmAt ESU 1 f (σ 0)) :
    HasD alt₃ (flatTri σ f) 0 (Ed₃ f (σ 0)) := by
  have hd := pull_tri h.two hf
  rw [h.jac, det_one, one_smul] at hd
  exact hd

lemma cm_ev {f : ESU → E} (hf : CmAt ESU 1 f p) : ∀ᶠ q in 𝓝 p, CmAt ESU 1 f q :=
  hf.eventually isDFrame.reg (by decide)

lemma contDiffAt_pair {b : E → F → G} (hb : ContDiff ℝ k (fun x : E × F => b x.1 x.2))
    {f : V 4 → E} {g : V 4 → F} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => b (f y) (g y)) x :=
  hb.contDiffAt.comp x (hf.prodMk hg)

lemma Ed₂_Ed₁ {f : ESU → Frm E} (hf : CmAt ESU 2 f p) : Ed₂ (Ed₁ f) p = 0 := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have hc : ContDiffAt ℝ 2 (flatOne σ f) 0 :=
    contDiffAt_pair (b := pull₁) cd_pull₁ h.cd (contDiffAt_comp hf h.two)
  refine HasD_unique (h.two_form (cmAt_Ed₁ hf)) ((HasD.dd1 hc).congr ?_)
  filter_upwards [eventually_cd h.two,
    h.smooth.continuousAt.eventually (cm_ev (hf.of_le le12))] with y hy he
  exact (pull_one hy he).val

lemma Ed₃_Ed₂ {f : ESU → Two E} (hf : CmAt ESU 2 f p) : Ed₃ (Ed₂ f) p = 0 := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have hc : ContDiffAt ℝ 2 (flatTwo σ f) 0 :=
    contDiffAt_pair (b := pull₂) cd_pull₂ h.cd (contDiffAt_comp hf h.two)
  refine HasD_unique (h.tri_form (cmAt_Ed₂ hf)) ((HasD.dd2 hc).congr ?_)
  filter_upwards [eventually_cd h.two,
    h.smooth.continuousAt.eventually (cm_ev (hf.of_le le12))] with y hy he
  exact (pull_two hy he).val

/-! ### Reflection -/

lemma cd_reflect (r : Reflection) : Cd ESU ESU k r.map := by
  cases r
  · exact cd_mirror
  · exact cd_inversion

lemma Ed_reflect (r : Reflection) (f : ESU → E) (p : ESU) :
    Ed (fun q => f (r.map q)) p = pull₁ (rot4 p.2) (Ed f (r.map p)) := by
  funext i
  rw [pull₁, push, sum4_eq]
  cases r
  · exact Ederiv_mirror ..
  · exact Ederiv_inversion ..

lemma jac_reflect (r : Reflection) (p : ESU) :
    jac ESU ESU r.map p * frame p = frame (r.map p) * rot4 p.2 := by
  cases r
  · exact jac_mirror ..
  · exact jac_inversion ..

lemma frameJac_reflect (r : Reflection) (hs : CdAt (flat 4) ESU 2 σ x) :
    frameJac (r.map ∘ σ) x = rot4 (σ x).2 * frameJac σ x := by
  have h : jac (flat 4) ESU σ x = frame (σ x) * frameJac σ x := by
    rw [frameJac, ← Matrix.mul_assoc, frame_mul_coframe, Matrix.one_mul]
  rw [frameJac, jac_comp (M := flat 4) x (cd_reflect r _) (hs.of_le le12), h,
      ← Matrix.mul_assoc (jac _ _ _ _), jac_reflect, Matrix.mul_assoc (frame _),
      Function.comp_apply, ← Matrix.mul_assoc, coframe_mul_frame, Matrix.one_mul]

lemma cmAt_pair {b : E → F → G} (hb : ContDiff ℝ k (fun x : E × F => b x.1 x.2))
    {f : ESU → E} {g : ESU → F} (hf : CmAt ESU k f p) (hg : CmAt ESU k g p) :
    CmAt ESU k (fun y => b (f y) (g y)) p :=
  (hf.prodMk hg).postcomp hb.contDiffAt

lemma cm_rot4 : Cm ESU k (fun p => rot4 p.2) := cm_mirrorRot

lemma cmAt_reflect₁ (r : Reflection) {f : ESU → Frm E} (hf : CmAt ESU k f (r.map p)) :
    CmAt ESU k (fun q => pull₁ (rot4 q.2) (f (r.map q))) p :=
  cmAt_pair (b := pull₁) cd_pull₁ cm_rot4.cmAt (hf.comp p (cd_reflect r p))

lemma Ed₁_reflect (r : Reflection) {f : ESU → Frm E} (hf : CmAt ESU 1 f (r.map p)) :
    Ed₁ (fun q => pull₁ (rot4 q.2) (f (r.map q))) p =
      pull₂ (rot4 p.2) (Ed₁ f (r.map p)) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have hd := pull_one ((cd_reflect r _).comp 0 h.two) hf
  rw [frameJac_reflect r h.two, h.jac, Matrix.mul_one] at hd
  refine HasD_unique (h.one_form (cmAt_reflect₁ r hf)) (hd.congr ?_)
  filter_upwards [eventually_cd h.two] with y hy
  rw [flatOne, flatOne, frameJac_reflect r hy, pull₁_mul]
  rfl

lemma cmAt_reflect₂ (r : Reflection) {f : ESU → Two E} (hf : CmAt ESU k f (r.map p)) :
    CmAt ESU k (fun q => pull₂ (rot4 q.2) (f (r.map q))) p :=
  cmAt_pair (b := pull₂) cd_pull₂ cm_rot4.cmAt (hf.comp p (cd_reflect r p))

lemma Ed₂_reflect (r : Reflection) {f : ESU → Two E} (hf : CmAt ESU 1 f (r.map p)) :
    Ed₂ (fun q => pull₂ (rot4 q.2) (f (r.map q))) p =
      pull₃ (rot4 p.2) (Ed₂ f (r.map p)) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have hd := pull_two ((cd_reflect r _).comp 0 h.two) hf
  rw [frameJac_reflect r h.two, h.jac, Matrix.mul_one] at hd
  refine HasD_unique (h.two_form (cmAt_reflect₂ r hf)) (hd.congr ?_)
  filter_upwards [eventually_cd h.two] with y hy
  rw [flatTwo, flatTwo, frameJac_reflect r hy, pull₂_mul]
  rfl

lemma cmAt_reflect₃ (r : Reflection) {f : ESU → Tri E} (hf : CmAt ESU k f (r.map p)) :
    CmAt ESU k (fun q => pull₃ (rot4 q.2) (f (r.map q))) p :=
  cmAt_pair (b := pull₃) cd_pull₃ cm_rot4.cmAt (hf.comp p (cd_reflect r p))

lemma Ed₃_reflect (r : Reflection) {f : ESU → Tri E} (hf : CmAt ESU 1 f (r.map p)) :
    Ed₃ (fun q => pull₃ (rot4 q.2) (f (r.map q))) p =
      -(Ed₃ f (r.map p)) := by
  obtain ⟨σ, h, rfl⟩ := centered p
  have hd := pull_tri ((cd_reflect r _).comp 0 h.two) hf
  rw [frameJac_reflect r h.two, h.jac, Matrix.mul_one,
      show (rot4 _).det = -1 from mirrorRot_det (σ 0), neg_one_smul] at hd
  refine HasD_unique (h.tri_form (cmAt_reflect₃ r hf)) (hd.congr ?_)
  filter_upwards [eventually_cd h.two] with y hy
  rw [flatTri, flatTri, frameJac_reflect r hy, pull₃_mul]
  rfl

/-! ### Tangential tests at the wall -/

lemma tanProj_mulVec (hz : z p = 0) (v : V 4) :
    tanProj p *ᵥ v = vecT (v 0)
      (ADS.space v - (S3.xyz p.2 ⬝ᵥ ADS.space v) • S3.xyz p.2) := by
  rw [tanProj, smul_mulVec, add_mulVec, one_mulVec,
      show rot4 p.2 = _ from mirrorRot_eq p, spatialBlock_mulVec, mirrorO_wall hz]
  generalize S3.xyz p.2 ⬝ᵥ ADS.space v = a
  vring

lemma tanProj_eq (hz : z p = 0) : tanProj p = 1 - vecMulVec (Ed z p) (Ed z p) := by
  apply ext_of_mulVec_single
  intro i
  rw [tanProj_mulVec hz, sub_mulVec, one_mulVec,
      show Ed z p = _ from funext (Ederiv_z p), vecMulVec_mulVec]
  generalize (Pi.single i 1 : V 4) = v
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]
  vring

lemma tanProj_embed (b : BCyl) :
    tanProj (BCyl.embed b) = BCyl.coframe b * BCyl.frame b := by
  apply ext_of_mulVec_single
  intro i
  rw [tanProj_mulVec (BCyl.z_embed b), BCyl.coframe_mul_frame,
      spatialBlock_mulVec, ← mulVec_mulVec, S2.coframe_frame,
      show S3.xyz (BCyl.embed b).2 = _ from S3.xyz_equator b.2]

lemma tangent_test (hz : z p = 0) :
    ∃ σ : V 4 → ESU, p = σ 0 ∧ (∀ y, z (σ y) = 0) ∧ CdAt (flat 4) ESU 2 σ 0 ∧
      frameJac σ 0 = tanProj p := by
  obtain ⟨b, rfl⟩ : ∃ b, p = BCyl.embed b := by
    obtain ⟨u, hu⟩ := S3.exists_equator hz
    exact ⟨(p.1, u), Prod.ext rfl hu⟩
  obtain ⟨g, he, hg, hj⟩ := test_matrix BCyl.isDFrame.reg b (BCyl.frame b)
  refine ⟨BCyl.embed ∘ g, (congrArg BCyl.embed he).symm, fun _ => BCyl.z_embed _,
    (BCyl.cd_embed _).comp 0 (hg.of_le (by decide)), ?_⟩
  rw [frameJac, jac_comp (M := flat 4) 0 (BCyl.cd_embed _) (hg.of_le (by simp)),
      Function.comp_apply, he, hj, BCyl.jac_embed, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      coframe_mul_frame, Matrix.one_mul, tanProj_embed]

lemma tangent_jac (hz : ∀ y, z (σ y) = 0) (hs : CdAt (flat 4) ESU 2 σ x) :
    tanProj (σ x) * frameJac σ x = frameJac σ x := by
  have h : wall.map ∘ σ = σ := funext fun y => mirror_eq_self_iff.mpr (hz y)
  rw [tanProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      ← frameJac_reflect .wall hs, h, one_div, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

lemma HasD_zero {alt : Frm E →ₗ[ℝ] F} {f : V 4 → E} {a}
    (h : HasD alt f x a) (hf : f =ᶠ[𝓝 x] fun _ => 0) : a = 0 := by
  have he : parts (fun _ => (0:E)) x = 0 := by funext i; simp [parts, pd]
  rw [← (h.congr hf).val, he, map_zero]

lemma tangent_Ed {f : ESU → E} (hf : CmAt ESU 1 f p) (hz : z p = 0)
    (h : ∀ᶠ q in 𝓝 p, z q = 0 → f q = 0) :
    pull₁ (tanProj p) (Ed f p) = 0 := by
  obtain ⟨σ, rfl, hz, hs, hj⟩ := tangent_test hz
  rw [← hj]
  refine HasD_zero (hasD_comp hf (hs.of_le le12)) ?_
  exact (hs.continuousAt.eventually h).mono fun y hy => hy (hz y)

lemma tangent_Ed₁ {f : ESU → Frm E} (hf : CmAt ESU 1 f p) (hz : z p = 0)
    (h : ∀ᶠ q in 𝓝 p, z q = 0 → pull₁ (tanProj q) (f q) = 0) :
    pull₂ (tanProj p) (Ed₁ f p) = 0 := by
  obtain ⟨σ, rfl, hz, hs, hj⟩ := tangent_test hz
  rw [← hj]
  refine HasD_zero (pull_one hs hf) ?_
  filter_upwards [eventually_cd hs, hs.continuousAt.eventually h] with y hy he
  rw [flatOne, ← tangent_jac hz hy, pull₁_mul, he (hz y), (lin_pull₁ _).map_zero]

end Forms

/-!
## Covariant derivatives on the cylinder

Reflection formulas for Cartan-valued differential forms,
including Lorentz-slot restrictions. Concludes `GeoExterior`.
-/

section Covariance

open CEFE.FormCalc

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {p : ESU} {k : ℕ∞ω}

-- Throughout these internal lemmas, keep the reflection hypotheses available.

set_option linter.unusedSectionVars false

lemma map₁_inj {b : E → F} (hb : Function.Injective b) : Function.Injective (map₁ b) :=
  fun _ _ h => funext fun i => hb (congrFun h i)

lemma map₂_inj {b : E → F} (hb : Function.Injective b) : Function.Injective (map₂ b) :=
  fun _ _ h => Prod.ext
    (funext fun i => hb (congrFun (congrArg Prod.fst h) i))
    (funext fun i => hb (congrFun (congrArg Prod.snd h) i))

lemma RA_linear (r : Reflection) : IsLinearMap ℝ (RA r) := (RA r).toLinearMap.isLinear

/-! ### Square zero via the parallel frame -/

lemma cmAt_connDiff₀ {a : ESU → TAlg} (h : CmAt ESU (k+1) a p) :
    CmAt ESU k (connDiff₀ a) p :=
  (cmAt_Ed h).add (cmAt_pi.mpr fun _ => cmAt_linear (rgt br_bilin _) (h.of_le (by simp)))

lemma cmAt_connDiff {a : ESU → Frm TAlg} (h : CmAt ESU (k+1) a p) :
    CmAt ESU k (connDiff a) p :=
  (cmAt_Ed₁ h).add (cmAt_linear (rgt (bil11 br_bilin) _) (h.of_le (by simp)))

lemma Ed_Ad_eq {a : ESU → TAlg} (h : CmAt ESU 1 a p) :
    Ed (fun q => Ad q (a q)) p = map₁ (Ad p) (connDiff₀ a p) :=
  funext (Ed_Ad h)

lemma connDiff_connDiff₀ {a : ESU → TAlg} (h : CmAt ESU 2 a p) :
    connDiff (connDiff₀ a) p = 0 := by
  refine map₂_inj (Ad p).injective ?_
  rw [← Ed₁_Ad (cmAt_connDiff₀ h), (linear₂ (Ad_linear _)).map_zero]
  refine (Ed₁_congr ?_).trans (Ed₁_Ed (cmAt_Ad h))
  exact (cm_ev (h.of_le le12)).mono fun _ e => (Ed_Ad_eq e).symm

lemma connDiff₂_connDiff {a : ESU → Frm TAlg} (h : CmAt ESU 2 a p) :
    connDiff₂ (connDiff a) p = 0 := by
  refine map₁_inj (Ad p).injective ?_
  rw [← Ed₂_Ad (cmAt_connDiff h), (linear₁ (Ad_linear _)).map_zero]
  refine (Ed₂_congr ?_).trans (Ed₂_Ed₁ (cmAt_Ad₁ h))
  exact (cm_ev (h.of_le le12)).mono fun _ e => (Ed₁_Ad e).symm

/-! ### Covariance via the parallel frame -/

section

variable [ReflectionAPI] [CovarianceAPI] (r : Reflection)
variable (p)
open Action.ReflectionAPI

lemma Ad_pull (a) :
    Ad p (r.pull turnAlg a p) = RA r (Ad (r.map p) (a (r.map p))) :=
  Ad_turn ..

lemma Ad_pull₁ (a) :
    map₁ (Ad p) (r.pull (turnOne turnAlg) a p) =
      map₁ (RA r) (pull₁ (rot4 p.2) (map₁ (Ad (r.map p)) (a (r.map p)))) := by
  rw [pull, turnOne, map_pull₁ (Ad_linear _), map_pull₁ (RA_linear _)]
  exact congrArg _ (funext fun _ => Ad_turn ..)

lemma Ad_pull₂ (a) :
    map₂ (Ad p) (r.pull (turnTwo turnAlg) a p) =
      map₂ (RA r) (pull₂ (rot4 p.2) (map₂ (Ad (r.map p)) (a (r.map p)))) := by
  rw [pull, turnTwo, map_pull₂ (Ad_linear _), map_pull₂ (RA_linear _)]
  exact congrArg _ (Prod.ext (funext fun _ => Ad_turn ..) (funext fun _ => Ad_turn ..))

lemma Ad_pull₃ (a) :
    map₁ (Ad p) (r.pull (turnTri turnAlg) a p) =
      map₁ (RA r) (pull₃ (rot4 p.2) (map₁ (Ad (r.map p)) (a (r.map p)))) := by
  rw [pull, turnTri, map_pull₃ (Ad_linear _), map_pull₃ (RA_linear _)]
  exact congrArg _ (funext fun _ => Ad_turn ..)

variable {p}

lemma connDiff₀_reflect {a : ESU → TAlg} (h : CmAt ESU 1 a (r.map p)) :
    connDiff₀ (r.pull turnAlg a) p = r.pull (turnOne turnAlg) (connDiff₀ a) p := by
  have hu := pull_smooth (by simp) turnAlg_unit.toTurns r h
  have hv := cmAt_Ad h
  refine map₁_inj (Ad p).injective ?_
  rw [← Ed_Ad_eq hu, Ad_pull₁]
  simp only [Ad_pull]
  rw [← Ed_Ad_eq h, ← Ed_reflect]
  exact Ed_linear (RA_linear r) (hv.comp p (cd_reflect r p))

lemma connDiff_reflect {a : ESU → Frm TAlg} (h : CmAt ESU 1 a (r.map p)) :
    connDiff (r.pull (turnOne turnAlg) a) p =
      r.pull (turnTwo turnAlg) (connDiff a) p := by
  have hu := pull_smooth (by simp) (turnOne_turns turnAlg_unit.toTurns) r h
  have hv := cmAt_Ad₁ h
  refine map₂_inj (Ad p).injective ?_
  rw [← Ed₁_Ad hu, Ad_pull₂]
  simp only [Ad_pull₁]
  rw [← Ed₁_Ad h, ← Ed₁_reflect r hv]
  exact Ed₁_linear (RA_linear r) (cmAt_reflect₁ r hv :)

lemma connDiff₂_reflect {a : ESU → Two TAlg} (h : CmAt ESU 1 a (r.map p)) :
    connDiff₂ (r.pull (turnTwo turnAlg) a) p =
      r.pull (turnTri turnAlg) (connDiff₂ a) p := by
  have hu := pull_smooth (by simp) (turnTwo_turns turnAlg_unit.toTurns) r h
  have hv := cmAt_Ad₂ h
  refine map₁_inj (Ad p).injective ?_
  rw [← Ed₂_Ad hu, Ad_pull₃]
  simp only [Ad_pull₂]
  rw [← Ed₂_Ad h, ← Ed₂_reflect r hv]
  exact Ed₂_linear (RA_linear r) (cmAt_reflect₂ r hv :)

end

/-! ### Lorentz slot -/

def putLor (c : LorAlg) : TAlg := (0, 0, 0, c)

lemma put_linear : IsLinearMap ℝ putLor := by poly_fam
lemma pr_linear : IsLinearMap ℝ TAlg.γ := by poly_fam

lemma pr_br (i) (c) : ((A₀ i).br (putLor c)).γ = (A₀ i).op c := by vring

lemma pr_w11 (x) :
    map₂ TAlg.γ (w11 TAlg.br A₀ (map₁ putLor x)) = w11 TAlg.op A₀ x := by
  refine Two.ext fun i j => ?_
  simp only [get_map pr_linear, get_w11, pr_linear.map_sub, map₁, pr_br]

lemma pr_w12 (x) :
    map₁ TAlg.γ (w12 TAlg.br A₀ (map₂ putLor x)) = w12 TAlg.op A₀ x := by
  unfold map₁ w12
  rw [tri_lin pr_linear]
  simp only [get_map put_linear, pr_br]

lemma highDiff₀_eq {a : ESU → LorAlg} (h : CmAt ESU 1 a p) :
    map₁ TAlg.γ (connDiff₀ (fun q => putLor (a q)) p) = highDiff₀ a p := by
  rw [connDiff₀, Ed_linear put_linear h]
  funext i
  simp only [map₁, Pi.add_apply, pr_linear.map_add, pr_br]
  rfl

lemma highDiff_eq {a : ESU → Frm LorAlg} (h : CmAt ESU 1 a p) :
    map₂ TAlg.γ (connDiff (fun q => map₁ putLor (a q)) p) = highDiff a p := by
  rw [connDiff, Ed₁_linear put_linear h, (linear₂ pr_linear).map_add, pr_w11]
  rfl

lemma highDiff₂_eq {a : ESU → Two LorAlg} (h : CmAt ESU 1 a p) :
    map₁ TAlg.γ (connDiff₂ (fun q => map₂ putLor (a q)) p) = highDiff₂ a p := by
  rw [connDiff₂, Ed₂_linear put_linear h, (linear₁ pr_linear).map_add, pr_w12]
  rfl

lemma put_turn (q : S3) (c) : putLor (turnLor q c) = turnAlg q (putLor c) := by
  simp only [putLor, turnAlg, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ, mulVec_zero]
  rfl

lemma put_pull₁ (r : Reflection) (a : ESU → Frm LorAlg) :
    (fun q => map₁ putLor (r.pull (turnOne turnLor) a q)) =
      r.pull (turnOne turnAlg) (fun q => map₁ putLor (a q)) := by
  funext q
  simp only [pull, turnOne, map_pull₁ put_linear]
  exact congrArg _ (funext fun _ => put_turn ..)

lemma put_pull₂ (r : Reflection) (a : ESU → Two LorAlg) :
    (fun q => map₂ putLor (r.pull (turnTwo turnLor) a q)) =
      r.pull (turnTwo turnAlg) (fun q => map₂ putLor (a q)) := by
  funext q
  simp only [pull, turnTwo, map_pull₂ put_linear]
  exact congrArg _ (Prod.ext (funext fun _ => put_turn ..) (funext fun _ => put_turn ..))

lemma pr_turn₁ (q : S3) (a) :
    map₁ TAlg.γ (turnOne turnAlg q a) = turnOne turnLor q (map₁ TAlg.γ a) :=
  map_pull₁ pr_linear _ _

lemma pr_turn₂ (q : S3) (a) :
    map₂ TAlg.γ (turnTwo turnAlg q a) = turnTwo turnLor q (map₂ TAlg.γ a) :=
  map_pull₂ pr_linear _ _

lemma pr_turn₃ (q : S3) (a) :
    map₁ TAlg.γ (turnTri turnAlg q a) = turnTri turnLor q (map₁ TAlg.γ a) :=
  map_pull₃ pr_linear _ _

section
variable [ReflectionAPI] [CovarianceAPI] (r : Reflection)
open Action.ReflectionAPI

lemma highDiff₀_reflect {a : ESU → LorAlg} (h : CmAt ESU 1 a (r.map p)) :
    highDiff₀ (r.pull turnLor a) p =
      r.pull (turnOne turnLor) (highDiff₀ a) p := by
  have he : (fun q => putLor (r.pull turnLor a q)) =
      r.pull turnAlg (fun q => putLor (a q)) :=
    funext fun _ => put_turn ..
  rw [← highDiff₀_eq (pull_smooth (by simp) turnLor_unit.toTurns r h),
    he, connDiff₀_reflect r (cmAt_linear put_linear h)]
  rw [pull, pr_turn₁, highDiff₀_eq h]
  rfl

lemma highDiff_reflect {a : ESU → Frm LorAlg} (h : CmAt ESU 1 a (r.map p)) :
    highDiff (r.pull (turnOne turnLor) a) p =
      r.pull (turnTwo turnLor) (highDiff a) p := by
  have hu := pull_smooth (by simp) (turnOne_turns turnLor_unit.toTurns) r h
  rw [← highDiff_eq hu, put_pull₁, connDiff_reflect r (cmAt_linear (linear₁ put_linear) h)]
  rw [pull, pr_turn₂, highDiff_eq h]
  rfl

lemma highDiff₂_reflect {a : ESU → Two LorAlg} (h : CmAt ESU 1 a (r.map p)) :
    highDiff₂ (r.pull (turnTwo turnLor) a) p =
      r.pull (turnTri turnLor) (highDiff₂ a) p := by
  have hu := pull_smooth (by simp) (turnTwo_turns turnLor_unit.toTurns) r h
  rw [← highDiff₂_eq hu, put_pull₂, connDiff₂_reflect r (cmAt_linear (linear₂ put_linear) h)]
  rw [pull, pr_turn₃, highDiff₂_eq h]
  rfl

end

/-! ### Frame-index covariant derivative

Here both slots of the unalternated derivative transform covariantly.
The frame correction itself transforms with a minus sign: this also
follows from pseudovector parity of the cross product. We derive that sign
directly using the already established exterior identity and
the formula for the derivative of the mirror rotation.
-/

def twice (i : Fin 4) : Mat 4 4 := of fun k j => gamma i j k + gamma i j k

lemma Ed_rot (p : ESU) (i) :
    Ed (fun q => rot4 q.2) p i = rot4 p.2 * twice i := by
  change Ederiv i mirrorRot p = mirrorRot p * _
  rw [Ederiv_mirrorRot, mirrorRot_eq, spatialBlock_eq]
  induction i using Fin.cases with
  | zero =>
    have h : twice 0 = prodMat (0 : Mat 1 1) (0 : Mat 3 3) := by vring
    rw [h, prodMat_mul, Matrix.mul_zero, Matrix.mul_zero, Ederiv_mirrorO_zero]
  | succ i =>
    have h : twice i.succ = prodMat (0 : Mat 1 1)
        ((-2:ℝ) • cross3Mat (Pi.single i 1)) := by
      fin_cases i <;> vring
    rw [h, prodMat_mul, Matrix.mul_zero, Matrix.mul_smul, Ederiv_mirrorO]

lemma pull_twice (i) (a : Frm E) :
    pull₁ (twice i) a = gammaTerm a i + gammaTerm a i := by
  funext j
  simp only [pull₁, CEFE.push, transpose_apply, twice, of_apply, add_smul,
    Pi.add_apply, gammaTerm, sum4_eq, Finset.sum_add_distrib]

lemma ED₁_eq (a : ESU → Frm E) (p) :
    ED₁ a p = Ed a p - gammaTerm (a p) := rfl

lemma ED₁_const (a : Frm E) (p) : ED₁ (fun _ => a) p = -gammaTerm a := by
  rw [ED₁_eq, show Ed (fun _ => a) p = 0 from funext (Ed_const a p), zero_sub]

lemma ED₁_rot {a : ESU → Frm E} (ha : CmAt ESU 1 a p) (i) :
    ED₁ (fun q => pull₁ (rot4 q.2) (a q)) p i =
      gammaTerm (pull₁ (rot4 p.2) (a p)) i + pull₁ (rot4 p.2) (Ed a p i) := by
  have hb : IsBilinearMap ℝ (pull₁ (E := E)) := by poly_fam
  rw [ED₁_eq, Ed_bilinear hb cm_rot4.cmAt ha, Pi.sub_apply]
  rw [Ed_rot, pull₁_mul, pull_twice]
  abel

def slots (P : Mat 4 4) (x : Frm (Frm E)) :=
  pull₁ P (fun i => pull₁ P (x i))

lemma slots_linear (P) : IsLinearMap ℝ (slots (E := E) P) := by poly_fam

lemma slots_apply (P) (x : Frm (Frm E)) (i j) :
    slots P x i j = sum4 fun a => sum4 fun b => P a i • P b j • x a b := by
  simp only [slots, pull₁, CEFE.push, transpose_apply, sum4_eq, Finset.sum_apply,
    Pi.smul_apply, Finset.smul_sum]

lemma d_gamma (a : Frm E) (i j) :
    (alt₁ (gammaTerm a)).get i j = (2:ℝ) • gammaTerm a i j := by
  have h : (fun i j => gamma j i) = (fun i j => -gamma i j) := by vring
  have hji : gamma j i = -gamma i j := congrFun (congrFun h i) j
  rw [alt₁_eq, get_d₁, gammaTerm, gammaTerm, hji]
  simp only [Pi.neg_apply, neg_smul, sum4_eq, Finset.sum_neg_distrib, sub_neg_eq_add, two_smul]

lemma pull_d_gamma (P) (a : Frm E) (i j) :
    (pull₂ P (alt₁ (gammaTerm a))).get i j =
      (2:ℝ) • slots P (gammaTerm a) i j := by
  simp only [pull₂_get, d_gamma, slots_apply, sum4_eq, Finset.smul_sum, smul_comm (2:ℝ)]

lemma gamma_slots (q : S3) (a : Frm E) :
    gammaTerm (pull₁ (rot4 q) a) = - slots (rot4 q) (gammaTerm a) := by
  let p : ESU := (0, q)
  have h : ED₁ (fun y => pull₁ (rot4 y.2) a) p = gammaTerm (pull₁ (rot4 q) a) := by
    funext i
    refine (ED₁_rot (a := fun _ => a) cmAt_const i).trans ?_
    rw [Ed_const, (lin_pull₁ _).map_zero, add_zero]
  have he := Ed₁_reflect (p := p) (f := fun _ => a) .wall cmAt_const
  change alt₁ (ED₁ _ p) = pull₂ (rot4 q) (alt₁ (ED₁ _ _)) at he
  rw [h, ED₁_const, map_neg, (lin_pull₂ _).map_neg] at he
  funext i j
  apply smul_right_injective E (show (2:ℝ) ≠ 0 by simp)
  beta_reduce
  rw [Pi.neg_apply, Pi.neg_apply, smul_neg, ← pull_d_gamma, ← d_gamma, he]
  exact (get_linear _ _).map_neg _

lemma gammaTerm_turnAlg [ReflectionAPI] (q : S3) (a : Frm TAlg) :
    gammaTerm (turnOne turnAlg q a) = -(turnOne (turnOne turnAlg) q (gammaTerm a)) := by
  rw [turnOne, gamma_slots,
    ← map_gamma (ReflectionAPI.turnAlg_unit.lin q)]
  rfl

lemma slots_eq (P) (x : Frm (Frm E)) (i) :
    slots P x i = pull₁ P (pull₁ P x i) :=
  congrFun (map_pull₁ (lin_pull₁ P) P x).symm i

lemma ED₁_reflect (r : Reflection) {a : ESU → Frm E} (h : CmAt ESU 1 a (r.map p)) :
    ED₁ (fun q => pull₁ (rot4 q.2) (a (r.map q))) p =
      slots (rot4 p.2) (ED₁ a (r.map p)) := by
  have ha : CmAt ESU 1 (fun q => a (r.map q)) p := h.comp p (cd_reflect r p)
  funext i
  rw [ED₁_rot ha, Ed_reflect, gamma_slots, ED₁_eq, (slots_linear _).map_sub,
    Pi.neg_apply, Pi.sub_apply, slots_eq _ (Ed a _), sub_eq_neg_add]

lemma ED₁_linear {b : E → F} (hb : IsLinearMap ℝ b)
    {a : ESU → Frm E} (h : CmAt ESU 1 a p) :
    ED₁ (fun q => map₁ b (a q)) p = map₁ (map₁ b) (ED₁ a p) := by
  rw [ED₁_eq, ED₁_eq, (linear₁ (linear₁ hb)).map_sub, Ed_linear (linear₁ hb) h,
    map_gamma hb]

lemma ED₁_Ad {a : ESU → Frm TAlg} (h : CmAt ESU 1 a p) :
    ED₁ (fun q => map₁ (Ad q) (a q)) p = map₁ (map₁ (Ad p)) (connGrad a p) := by
  rw [ED₁_eq, ← map_gamma (Ad_linear _)]
  funext i j
  rw [Pi.sub_apply, Pi.sub_apply, ← Ed_apply (cmAt_Ad₁ h)]
  simp only [map₁, Ed_Ad (h.apply j), connDiff₀, Ed_apply h, connGrad,
    ED₁_eq, Pi.add_apply, Pi.sub_apply]
  rw [← map_sub, add_sub_right_comm]

lemma map_slots {b : E → F} (hb : IsLinearMap ℝ b) (P) (x) :
    map₁ (map₁ b) (slots P x) = slots P (map₁ (map₁ b) x) := by
  rw [slots, map_pull₁ (linear₁ hb), slots]
  exact congrArg _ (funext fun i => map_pull₁ hb P (x i))

section
variable [ReflectionAPI] [CovarianceAPI] (r : Reflection)
open Action.ReflectionAPI

lemma Ad_pull₁₁ (a) :
    map₁ (map₁ (Ad p)) (r.pull (turnOne (turnOne turnAlg)) a p) =
      map₁ (map₁ (RA r)) (slots (rot4 p.2) (map₁ (map₁ (Ad (r.map p))) (a (r.map p)))) := by
  change map₁ (map₁ (Ad p)) (slots _ (map₁ (map₁ (turnAlg p.2)) _)) = _
  rw [map_slots (Ad_linear _), map_slots (RA_linear _)]
  exact congrArg _ (funext fun _ => funext fun _ => Ad_turn ..)

lemma connGrad_reflect {a : ESU → Frm TAlg} (h : CmAt ESU 1 a (r.map p)) :
    connGrad (r.pull (turnOne turnAlg) a) p =
      r.pull (turnOne (turnOne turnAlg)) (connGrad a) p := by
  have hu := pull_smooth (by simp) (turnOne_turns turnAlg_unit.toTurns) r h
  have hv := cmAt_Ad₁ h
  refine map₁_inj (map₁_inj (Ad p).injective) ?_
  rw [← ED₁_Ad hu, Ad_pull₁₁]
  simp only [Ad_pull₁]
  rw [← ED₁_Ad h, ← ED₁_reflect r hv]
  exact ED₁_linear (RA_linear r) (cmAt_reflect₁ r hv :)

end

/-! ### Background identities -/

lemma flat_A₀ (p) : Ed₁ (fun _ => A₀) p + tSquare A₀ = 0 := by
  rw [Ed₁_eq, show Ed (fun _ => A₀) p = 0 from funext (Ed_const A₀ p), map_zero, zero_add]
  vring

lemma cm_I₀ : Cm ESU ∞ I₀ := by
  have he : I₀ = fun p => (T p).symm (I₀ basePt) :=
    funext fun p => ((T p).symm_apply_eq.mpr (T_I₀ p).symm).symm
  rw [he]
  exact fun _ => cmAt_T_symm cmAt_const

lemma cm_I₀_snd : Cm S3 ∞ (fun q => I₀ (0, q)) :=
  cm_I₀.comp (cd_const.prodMk S3.reg.id)

lemma par_I₀ (p) : CEFE.par (I₀ p) A₀ (Ed I₀ p) = 0 := by
  funext i
  apply (T p).injective
  change T p (Ed I₀ p i + (A₀ i).act (I₀ p)) = T p 0
  rw [← Ed_T cm_I₀.one.cmAt, funext T_I₀, Ed_const, map_zero]

lemma dot_I₀ (p) : (I₀ p).dot (I₀ p) = 1 := by
  rw [← T_dot p, T_I₀]
  vring

/-! ### Assembly -/

theorem makeGeoExterior [ReflectionAPI] [CovarianceAPI] : GeoExterior where
  Ed_congr := Ed_congr
  Ed₁_congr := Ed₁_congr
  Ed₂_congr := Ed₂_congr
  Ed₃_congr := Ed₃_congr
  cmAt_Ed _ := cmAt_Ed
  cmAt_Ed₁ _ := cmAt_Ed₁
  cmAt_Ed₂ _ := cmAt_Ed₂
  cmAt_Ed₃ _ := cmAt_Ed₃
  Ed_add := Ed_add
  Ed₁_add := Ed₁_add
  Ed₂_add := Ed₂_add
  Ed₃_add := Ed₃_add
  Ed_linear hb hf := Ed_linear hb hf
  Ed₁_linear hb hf := Ed₁_linear hb hf
  Ed₂_linear hb hf := Ed₂_linear hb hf
  Ed₃_linear hb hf := Ed₃_linear hb hf
  Ed_bilinear hb hf hg := Ed_bilinear hb hf hg
  Ed₁_bilinear hb hf hg := Ed₁_bilinear hb hf hg
  Ed₂_bilinear hb hf hg := Ed₂_bilinear hb hf hg
  Ed₃_bilinear hb hf hg := Ed₃_bilinear hb hf hg
  Ed₂_w11 hb hf hg := Ed₂_w11 hb hf hg
  Ed₃_w12 hb hf hg := Ed₃_w12 hb hf hg
  Ed₁_Ed := Ed₁_Ed
  Ed₂_Ed₁ := Ed₂_Ed₁
  Ed₃_Ed₂ := Ed₃_Ed₂
  contDiffAt_frameJac _ := contDiffAt_frameJac
  parts_comp_frameJac hf hg := parts_comp hf hg
  parts_pull₁_frameJac hf hg := (pull_one hg hf).val
  parts_pull₂_frameJac hf hg := (pull_two hg hf).val
  tanProj_eq := tanProj_eq
  tangent_Ed := tangent_Ed
  tangent_Ed₁ := tangent_Ed₁
  Ed_reflect r _ _ _ := Ed_reflect r _ _
  Ed₁_reflect r _ _ h := Ed₁_reflect r h
  Ed₂_reflect r _ _ h := Ed₂_reflect r h
  Ed₃_reflect r _ _ h := Ed₃_reflect r h
  connDiff₀_reflect r _ _ h := connDiff₀_reflect r h
  connDiff_reflect r _ _ h := connDiff_reflect r h
  connDiff₂_reflect r _ _ h := connDiff₂_reflect r h
  highDiff₀_reflect r _ _ h := highDiff₀_reflect r h
  highDiff_reflect r _ _ h := highDiff_reflect r h
  highDiff₂_reflect r _ _ h := highDiff₂_reflect r h
  connGrad_reflect r _ _ h := connGrad_reflect r h
  gammaTerm_turnAlg := gammaTerm_turnAlg
  connDiff_connDiff₀ := connDiff_connDiff₀
  connDiff₂_connDiff := connDiff₂_connDiff
  flat_A₀ := flat_A₀
  par_I₀ := par_I₀
  dot_I₀ := dot_I₀
  cm_I₀ := cm_I₀
  cm_I₀_snd := cm_I₀_snd

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.CartCalc.makeGeoExterior

end Covariance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CartCalc
