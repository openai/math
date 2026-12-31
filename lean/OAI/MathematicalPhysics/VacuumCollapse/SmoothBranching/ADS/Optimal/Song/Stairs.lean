module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAPI

/-!
# Bounded operators for spherical wave propagation

Use full-sphere harmonics as a total family in `H`. The basic operators:

* `J`, the inverse of Λ=√(1−Δ);
* `R`, the frame Riesz transforms;
* `U`, the free half-wave group.

This file collects exact algebraic identities for these operators,
including how to commute them with the linear coordinates. Also
identifies the stitched spatial derivatives with their spectral
counterparts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ComplexConjugate Topology ContDiff Real
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open S3 Set MeasureTheory Filter

public section

lemma op_add (A B : Op) (x : H) : (A+B) x = A x + B x := rfl
lemma op_sub (A B : Op) (x : H) : (A-B) x = A x - B x := rfl
lemma op_neg (A : Op) (x : H) : (-A) x = -A x := rfl
lemma op_zero (x : H) : (0 : Op) x = 0 := rfl
lemma op_one (x : H) : (1 : Op) x = x := rfl
lemma op_mul (A B : Op) (x : H) : (A*B) x = A (B x) := rfl
lemma op_smul (c : ℂ) (A : Op) (x : H) : (c • A) x = c • A x := rfl

lemma op_sum {ι : Type} [Fintype ι] (A : ι → Op) (x : H) : (∑ i, A i) x = ∑ i, A i x :=
  sum_apply ..

lemma op_left (A : Op) (x y : H) : ⟪A x,y⟫_ℂ = ⟪x, star A y⟫_ℂ :=
  (A.adjoint_inner_right ..).symm

lemma op_right (A : Op) (x y : H) : ⟪x,A y⟫_ℂ = ⟪star A x,y⟫_ℂ :=
  (A.adjoint_inner_left ..).symm

end

structure Tone where
  n : ℕ
  f : S3 → Fiber
  deg : HasDegree n f

namespace Tone

def val (a : Tone) : H := pack (dbl a.f)
def l (a : Tone) : ℂ := (a.n : ℂ) + 1

lemma nz (a : Tone) : a.l ≠ 0 := by
  unfold l; exact_mod_cast (show a.n + 1 ≠ 0 from Nat.succ_ne_zero _)

lemma real (a : Tone) : conj a.l = a.l := by simp [l]

lemma rep (a : Tone) : Rep a.val (dbl a.f) :=
  rep_pack fun s => a.deg.1.comp (swap_cont s)

variable [Peter]
local notation "PW" => Peter.forTarget Fiber

lemma smooth (a : Tone) : Cm S3 ∞ a.f := (PW).smooth a.deg

lemma split_low {n : ℕ} {f : S3 → Fiber} {x : H} (hf : S3.Through n f) (hx : Rep x (dbl f)) :
    x = ∑ k ∈ Finset.range (n+1),
      val ⟨k, project k f, (PW).project_deg hf.1 k⟩ := by
  refine hx.eq (rep_sum' _ (fun k => (Tone.mk k _ ((PW).project_deg hf.1 k)).rep))
    (fun s q _ => ?_)
  exact ((congrFun hf.2 (swap s q)).symm.trans (Finset.sum_apply ..))

lemma total : Total val := by
  intro x
  refine closure_minimal ?_ isClosed_closure (sing_dense x)
  rintro _ ⟨f,rfl⟩
  let : ContinuousMul S3 := ⟨(cd_mul (k := 0)).continuous⟩
  let : ContinuousInv S3 := ⟨(cd_inv (k := 0)).continuous⟩
  let g : C(S3,C(S3,Fiber)) :=
    ContinuousMap.curry ⟨fun (q,p) => f (p*q⁻¹),
      f.continuous.comp (continuous_snd.mul continuous_fst.inv)⟩
  have unit : g 1 = f := by
    ext1 p; change f (p*1⁻¹) = _; rw [inv_one, mul_one]
  let h n := ∫ q, approx n q • g q ∂prob3
  have tend : Tendsto h atTop (𝓝 f) :=
    unit ▸ (Peter.forTarget _).approx_tendsto g.continuous
  refine isClosed_closure.mem_of_tendsto ((sing.continuous.tendsto _).comp tend)
    (Eventually.of_forall fun n => subset_closure ?_)
  have low : S3.Through n (h n) := by
    suffices (h n : S3 → Fiber) = _ by rw [this]; exact (PW).smooth_approx f.continuous n
    have ac : Continuous (approx n) :=
      ((continuous_const.add continuous_z).pow n).div_const _
    funext p
    have mp : MeasurePreserving (fun q : S3 => p * q⁻¹) prob3 prob3 :=
      (prob_mp_mul_left p).comp prob_mp_inv
    refine (ContinuousMap.integral_apply
      ((ac.smul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) p).trans
      (Eq.trans ?_ (mp.integral_comp (mp.measurable.measurableEmbedding
        (fun _ _ e => inv_injective (mul_left_cancel e))) _))
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]; rfl
  change sing (h n) ∈ Submodule.span ℂ (range val)
  rw [split_low low (sing_rep _)]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.subset_span ⟨_,rfl⟩)

omit [Peter] in
lemma Qmat {φ : S3 → Fiber} (h : Cm S3 ∞ φ) (M : Endo) (i) :
    Qderiv i (fun q => M (φ q)) = fun q => M (Qderiv i φ q) :=
  funext fun q => frD_clm _ ((h q).of_le (by simp)) (M.restrictScalars ℝ) i

lemma matdeg (a : Tone) (M : Endo) : HasDegree a.n (fun q => M (a.f q)) := by
  rw [(PW).deg_iff]
  have c := a.smooth
  refine ⟨(cm_const (y := M.restrictScalars ℝ)).clm_apply (c.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  have e := ((PW).deg_iff.mp a.deg).2
  funext q
  have eq (i) : Qderiv i (Qderiv i (fun q => M (a.f q))) q =
      M (Qderiv i (Qderiv i a.f) q) := by rw [Qmat c, Qmat (c.Qderiv _)]
  unfold lap at *
  simp only [Finset.sum_apply, eq]
  rw [← map_sum, ← Finset.sum_apply, e]
  exact M.map_smul_of_tower (- (a.n:ℝ) * (a.n+2)) (a.f q)

def step (a : Tone) (i : Fin 3) : Tone :=
  have c := a.smooth
  have qdeg : HasDegree a.n (Qderiv i a.f) :=
    ⟨(c.Qderiv _).continuous, by rw [← (PW).Qderiv_project (c.of_le (by simp)), a.deg.2]⟩
  ⟨a.n, D i a.f, (Tone.mk _ _ qdeg).matdeg ((-Complex.I) • 1)⟩

lemma step_rep (a : Tone) (i) : Rep (a.step i).val (d i (dbl a.f)) := by
  rw [d_dbl a.smooth]
  exact (a.step i).rep

lemma flip (a b : Tone) (i) :
    ⟪(a.step i).val,b.val⟫_ℂ = ⟪a.val,(b.step i).val⟫_ℂ :=
  flux (soft_dbl a.smooth) (soft_dbl b.smooth) a.rep b.rep (a.step_rep i) (b.step_rep i)

omit [Peter] in
lemma DD {φ : S3 → Fiber} (h : Cm S3 ∞ φ) (i j q) :
    D i (D j φ) q = - Qderiv i (Qderiv j φ) q := by
  have eq : Qderiv i (D j φ) = fun q => (-Complex.I) • Qderiv i (Qderiv j φ) q :=
    Qmat (h.Qderiv _) ((-Complex.I) • 1) i
  rw [D, eq, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]

lemma square (a : Tone) :
    a.val + ∑ i, ((a.step i).step i).val = a.l ^ 2 • a.val := by
  refine (a.rep.add (rep_sum fun i => ((a.step i).step i).rep)).eq (a.rep.smul _) ?_
  suffices ∀ q, a.f q + ∑ i, D i (D i a.f) q = a.l ^ 2 • a.f q from fun s q _ => this _
  intro q
  simp only [DD a.smooth, Finset.sum_neg_distrib]
  rw [← Finset.sum_apply]
  change _ + -lap a.f q = _
  rw [((PW).deg_iff.mp a.deg).2]
  rw [Pi.smul_apply, ← Complex.coe_smul, ← sub_eq_add_neg]
  rw [show a.l ^ 2 = 1 - ((-(a.n:ℝ) * (a.n+2) : ℝ) : ℂ) by unfold l; push_cast; ring,
    sub_smul,one_smul]

lemma energy (a b : Tone) :
    ⟪a.val,b.val⟫_ℂ + ∑ i, ⟪(a.step i).val,(b.step i).val⟫_ℂ =
      b.l^2 * ⟪a.val,b.val⟫_ℂ := by
  simp only [flip]
  rw [← inner_sum, ← inner_add_right, square, inner_smul_right]

lemma orth (a b : Tone) (hne : a.n ≠ b.n) : ⟪a.val,b.val⟫_ℂ = 0 := by
  have ne : a.l^2 ≠ b.l^2 := by
    unfold l
    exact_mod_cast (show (a.n+1)^2 ≠ (b.n+1)^2 from
      fun e => hne (Nat.succ.inj ((Nat.pow_left_inj (by decide)).mp e)))
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ne)
  have g := congrArg (starRingEnd ℂ) (energy b a)
  simp only [map_add,map_sum,map_mul,map_pow,real,inner_conj_symm] at g
  rw [sub_mul, ← energy a b, g, sub_self]

def target : Option (Fin 3) → Tone → H
  | none, a => a.l⁻¹ • a.val
  | some i, a => a.l⁻¹ • (a.step i).val

lemma gram (a b : Tone) :
    ⟪a.val,b.val⟫_ℂ = ∑ k, ⟪target k a,target k b⟫_ℂ := by
  rw [Fintype.sum_option]
  simp only [target, inner_smul_left, inner_smul_right, map_inv₀, real, ← Finset.mul_sum,
    ← mul_add, energy]
  by_cases same : a.n = b.n
  · rw [show a.l = b.l by rw [l,l,same]]
    field_simp [b.nz]
  · simp [orth a b same]

lemma operator (k) : ∃ T : Op, ‖T‖ ≤ 1 ∧ ∀ a, T a.val = target k a :=
  total.gram target gram k

end Tone

variable [Peter]

public def J : Op := (Tone.operator none).choose
public def R (i : Fin 3) : Op := (Tone.operator (some i)).choose

public lemma J_bound : ‖J‖ ≤ 1 := (Tone.operator _).choose_spec.1
public lemma R_bound (i) : ‖R i‖ ≤ 1 := (Tone.operator _).choose_spec.1

lemma Jval (a : Tone) : J a.val = a.l⁻¹ • a.val := (Tone.operator none).choose_spec.2 _
lemma Rval (i) (a : Tone) : R i a.val = a.l⁻¹ • (a.step i).val := (Tone.operator (some i)).choose_spec.2 _

public lemma J_star : star J = J := by
  refine Tone.total.matrix_ext (fun a b => ?_)
  rw [← op_left, Jval,Jval,inner_smul_left,map_inv₀,a.real,inner_smul_right]
  by_cases same : a.n = b.n
  · rw [show a.l = b.l by rw [Tone.l,Tone.l,same]]
  · simp [a.orth b same]

public lemma R_star (i) : star (R i) = R i := by
  refine Tone.total.matrix_ext (fun a b => ?_)
  rw [← op_left, Rval,Rval,inner_smul_left,map_inv₀,a.real,inner_smul_right,Tone.flip]
  by_cases same : a.n = b.n
  · rw [show a.l = b.l by rw [Tone.l,Tone.l,same]]
  · simp [a.orth (b.step i) same]

public lemma J_inj : Function.Injective J := by
  intro x y e
  refine Tone.total.inner_ext (fun a => mul_left_cancel₀ (inv_ne_zero a.nz) ?_)
  have h := congrArg (inner ℂ a.val) e
  rwa [op_right J, op_right J, J_star,Jval,inner_smul_left,inner_smul_left,map_inv₀,a.real] at h

public lemma J_dense : DenseRange J := by
  intro x
  refine closure_mono ?_ (Tone.total x)
  change Submodule.span ℂ (range Tone.val) ≤ J.toLinearMap.range
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  refine ⟨a.l • a.val, show J _ = _ by rw [map_smul,Jval,smul_inv_smul₀ a.nz]⟩

public lemma J_left {A B : Op} (e : J*A = J*B) : A = B := by
  ext x; exact J_inj (DFunLike.congr_fun e x)

public lemma J_right {A B : Op} (e : A*J = B*J) : A = B :=
  star_injective (J_left (by simpa only [star_mul,J_star] using congrArg star e))

public lemma RJ (i) : R i * J = J * R i := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_mul,op_mul,Rval,Jval,map_smul,map_smul,Rval,Jval]; rfl

lemma RRval (i j) (a : Tone) :
    (R i * R j) a.val = (a.l^2)⁻¹ • ((a.step j).step i).val := by
  rw [op_mul,Rval,map_smul,Rval,smul_smul,sq,mul_inv]; rfl

public lemma partition : J * J + ∑ i, R i * R i = 1 := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_add,op_sum,op_one,op_mul,Jval,map_smul,Jval,smul_smul,← mul_inv,← sq]
  simp only [RRval]
  rw [← Finset.smul_sum,← smul_add,Tone.square,inv_smul_smul₀ (pow_ne_zero _ a.nz)]

lemma tone_bracket (a : Tone) (i j) :
    ((a.step j).step i).val - ((a.step i).step j).val =
      ∑ k, (Complex.I * (2 * (eps3 i j k : ℂ))) • (a.step k).val := by
  refine (((a.step j).step i).rep.sub ((a.step i).step j).rep).eq
    (rep_sum fun k => (a.step k).rep.smul _) ?_
  suffices ∀ q, D i (D j a.f) q - D j (D i a.f) q =
      ∑ k, (Complex.I * (2 * (eps3 i j k : ℂ))) • D k a.f q from fun s q _ => this _
  intro q
  rw [Tone.DD a.smooth,Tone.DD a.smooth, ← neg_sub',
    Qderiv_bracket ((a.smooth q).of_le (WithTop.coe_le_coe.mpr le_top)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [D,smul_smul, ← neg_smul,neg_mul,neg_neg, ← Complex.coe_smul]
  congr 1; push_cast; linear_combination 2 * (eps3 i j k : ℂ) * Complex.I_mul_I

public lemma RR (i j) :
    ⁅R i, R j⁆ = (∑ k, (Complex.I * (2 * (eps3 i j k : ℂ))) • R k) * J := by
  refine Tone.total.op_ext fun a => ?_
  rw [Ring.lie_def,op_sub,RRval,RRval,← smul_sub,tone_bracket,Finset.smul_sum,op_mul,Jval,op_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [op_smul,map_smul,Rval,smul_comm ((a.l^2)⁻¹),sq,mul_inv,← smul_smul (a.l⁻¹)]

lemma weak {x y : H} {f : Duo Fiber} (hf : Soft f) (hx : Rep x f) (i)
    (hy : Rep y (d i f)) : J y = R i x := by
  refine Tone.total.inner_ext fun a => ?_
  rw [op_right, op_right (R i), J_star,R_star,Jval,Rval,inner_smul_left,inner_smul_left,
    flux (soft_dbl a.smooth) hf a.rep hx (a.step_rep i) hy]

lemma inverse {x : H} {y : Fin 3 → H} (hy : ∀ i, J (y i) = R i x) :
    J (J x + ∑ i, R i (y i)) = x ∧ ∀ k, R k (J x + ∑ i, R i (y i)) = y k := by
  have eq : J (J x + ∑ i, R i (y i)) = x := by
    simp only [map_add,map_sum]
    have r i : J (R i (y i)) = (R i * R i) x := by rw [← op_mul,← RJ,op_mul,hy]; rfl
    simp only [r]
    rw [← op_mul,← op_sum,← op_add,partition,op_one]
  exact ⟨eq, fun k => J_inj (by rw [← op_mul,← RJ,op_mul,eq,hy])⟩

public def high (u : Side Fiber) (t : ℝ) : H :=
  J (voice u t) + ∑ i, R i (voice (freq i u) t)

public lemma high_eq {I : Set ℝ} {u : Side Fiber} (hu : Stitched 0 I u) {t} (ht : t ∈ I) :
    J (high u t) = voice u t ∧ ∀ i, R i (high u t) = voice (freq i u) t :=
  inverse fun i => weak (soft_now hu ht) (voice_rep hu.smooth t) i (freq_voice_rep hu.smooth t i)

section
omit [Peter]

def rot (t : ℝ) (n : ℕ) := Complex.exp (-Complex.I * (t : ℂ) * (n+1))

lemma rot_add (t s n) : rot (t+s) n = rot t n * rot s n := by
  rw [rot, Complex.ofReal_add, mul_add (-Complex.I), add_mul, Complex.exp_add]; rfl

lemma rot_conj (t n) : conj (rot t n) = rot (-t) n := by
  rw [rot,rot, ← Complex.exp_conj]
  congr 1; simp

lemma rot_norm (t n) : conj (rot t n) * rot t n = 1 := by
  rw [rot_conj,← rot_add,neg_add_cancel]; simp [rot]

lemma rot_deriv (t n) :
    HasDerivAt (fun s => rot s n) (rot t n * (-Complex.I * (n+1 : ℂ))) t := by
  simpa only [Complex.ofReal_one,mul_one,rot] using
    (((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I)).mul_const (n+1 : ℂ)).cexp

end

lemma group_exists (t : ℝ) : ∃ T : Op, ‖T‖ ≤ 1 ∧ ∀ a : Tone, T a.val = rot t a.n • a.val := by
  refine Tone.total.gram (fun (_ : Unit) a => rot t a.n • a.val) ?_ ()
  intro a b
  rw [Fintype.sum_unique, inner_smul_left, inner_smul_right]
  by_cases same : a.n = b.n
  · rw [same,← mul_assoc,rot_norm,one_mul]
  · simp [Tone.orth a b same]

public def U (t : ℝ) : Op := (group_exists t).choose

public lemma U_bound (t) : ‖U t‖ ≤ 1 := (group_exists t).choose_spec.1

lemma Uval (t) (a : Tone) : U t a.val = rot t a.n • a.val :=
  (group_exists t).choose_spec.2 _

public lemma U_star (t) : star (U t) = U (-t) := by
  refine Tone.total.matrix_ext (fun a b => ?_)
  rw [← op_left,Uval,Uval,inner_smul_left,inner_smul_right,rot_conj]
  by_cases same : a.n = b.n
  · rw [same]
  · simp [a.orth b same]

public lemma U_zero : U 0 = 1 := by
  refine Tone.total.op_ext fun a => ?_
  rw [Uval,op_one]; simp [rot]

public lemma U_mul (t s) : U t * U s = U (t+s) := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_mul,Uval,map_smul,Uval,Uval,rot_add,smul_smul,mul_comm]

public lemma UJ (t) : U t * J = J * U t := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_mul,op_mul,Uval,Jval,map_smul,map_smul,Uval,Jval,smul_comm]

public lemma UR (t i) : U t * R i = R i * U t := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_mul,op_mul,Uval,Rval,map_smul,map_smul,Uval,Rval,smul_comm]; rfl

public lemma U_pi : U π = -W := by
  refine Tone.total.op_ext fun a => ?_
  rw [Uval,op_neg]
  refine (a.rep.smul _).eq (a.rep.flip.neg) (fun s q _ => ?_)
  have e : swap (!s) q = -(swap s q) := by cases s; rfl; exact (twice_neg _).symm
  dsimp only [dbl]
  rw [e, (Peter.forTarget _).parity a.deg, ← neg_smul, ← Complex.coe_smul]
  rw [rot, ← Nat.cast_succ, neg_mul, mul_comm Complex.I, mul_comm _ ((a.n+1:ℕ):ℂ),
    Complex.exp_nat_mul, Complex.exp_neg_pi_mul_I, pow_succ]
  push_cast; rw [mul_neg_one]

lemma reg (x : H) :
    (∀ t, HasDerivAt (fun s => (U s * J) x) ((-Complex.I • U t) x) t) ∧
    Continuous (fun s => (-Complex.I • U s) x) := by
  refine Tone.total.smooth (fun s => U s * J) (fun s => -Complex.I • U s) ?_ ?_ x
  · intro t; rw [norm_smul,norm_neg,Complex.norm_I,one_mul]; exact U_bound _
  intro a
  simp only [op_smul,op_mul,Jval,map_smul,Uval]
  constructor
  · intro t
    have h := ((rot_deriv t a.n).smul_const a.val).const_smul a.l⁻¹
    have e : a.l⁻¹ * (rot t a.n * (-Complex.I * a.l)) = -Complex.I * rot t a.n := by
      field_simp [a.nz]
    rw [smul_smul, ← e, ← smul_smul]
    exact h
  · have ct : Continuous (fun t => rot t a.n) :=
      continuous_iff_continuousAt.mpr fun t => (rot_deriv t _).continuousAt
    exact (ct.smul continuous_const).const_smul _

public lemma U_cont (x : H) : Continuous (fun s => U s x) :=
  ((reg x).2.const_smul Complex.I).congr fun s => by
    change Complex.I • ((-Complex.I • U s) x) = _
    rw [op_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

public lemma U_deriv (x : H) (t : ℝ) :
    HasDerivAt (fun s => U s (J x)) ((-Complex.I) • U t x) t :=
  (reg x).1 t

def mapTone (M : Endo) (a : Tone) : Tone := ⟨a.n,_,a.matdeg M⟩

lemma matrix_val (M : Endo) (a : Tone) :
    matrix M a.val = (mapTone M a).val :=
  ((matrix_rep M).act a.rep).unique (mapTone M a).rep

public lemma matrix_J (M) : matrix M * J = J * matrix M := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_mul,op_mul,Jval,map_smul,matrix_val,Jval]; rfl

public lemma matrix_U (M t) : matrix M * U t = U t * matrix M := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_mul,op_mul,Uval,map_smul,matrix_val,Uval]; rfl

public lemma matrix_R (M i) : matrix M * R i = R i * matrix M := by
  refine Tone.total.op_ext fun a => ?_
  rw [op_mul,op_mul,Rval,map_smul,matrix_val,matrix_val,Rval]
  refine congrArg (a.l⁻¹ • ·) ((mapTone M (a.step i)).rep.eq ((mapTone M a).step i).rep ?_)
  suffices ∀ q, M (D i a.f q) = D i (fun q => M (a.f q)) q from fun _ _ _ => this _
  intro q; rw [D,D,map_smul,Tone.Qmat a.smooth]

/-! ## The two-rung rule for coordinates -/

section

omit [Peter]

lemma coord_cm (j) : Cm S3 ∞ (coord j) :=
  (cm_const (y := ContinuousLinearMap.proj j)).clm_apply sph.cm_incl

def grad (j : Fin 4) (i : Fin 3) : C(S3,ℝ) := ⟨Qderiv i (coord j), ((coord_cm j).Qderiv i).continuous⟩

lemma grad_eq (j i q) :
    grad j i q = mulQ (packQ (Pi.single i 1) 0) q.1 j :=
  (frD_apply frame sph.cm_incl.cmAt j i).trans (congrFun (Qderiv_incl i q) j)

lemma pure_square (i : Fin 3) :
    mulQ (packQ (Pi.single i 1) 0) (packQ (Pi.single i 1) 0) = -oneQ := by
  unfold mulQ

  rw [imQ_packQ,reQ_packQ,zero_smul,cross3_self,single_dotProduct,
    Pi.single_eq_same,one_mul,zero_mul,zero_add,zero_add,zero_sub]
  have h := packQ_neg 0 1; rw [neg_zero] at h; exact h

lemma grad_grad (j i q) : Qderiv i (grad j i) q = -coord j q := by
  let e : V 4 := packQ (Pi.single i 1) 0
  let L := (ContinuousLinearMap.proj j).comp (mulQL e)
  have eq : (grad j i : S3 → ℝ) = fun q => L (sph.incl q) := funext (grad_eq j i)
  rw [eq]
  refine (frD_clm frame sph.cm_incl.cmAt L i).trans ?_
  rw [show frD S3 frame i sph.incl q = _ from Qderiv_incl i q]
  change mulQ e (mulQ e q.1) j = _
  rw [← mulQ_assoc,pure_square,neg_mulQ,one_mulQ]; rfl

@[expose] public def X (j : Fin 4) := ρ (coord j)
public def Y (j : Fin 4) (i : Fin 3) := -Complex.I • ρ (grad j i)

public lemma Y_span (j i) : ∃ c : Fin 4 → ℂ, Y j i = ∑ k, c k • X k := by
  let L := (ContinuousLinearMap.proj j).comp (mulQL (packQ (Pi.single i 1) 0))
  let r k := L (Pi.single k 1)
  have eg : grad j i = ∑ k, r k • coord k := by
    ext q
    rw [grad_eq, ContinuousMap.sum_apply]
    change L q.1 = _
    have e : q.1 = ∑ k, q.1 k • Pi.single k (1 : ℝ) := by
      funext k; simp [Finset.sum_apply,Pi.single_apply]
    rw [e,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]; rfl
  refine ⟨fun k => -Complex.I * (r k), ?_⟩
  rw [Y,eg,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,mul_smul,← algebraMap_smul ℂ (r k)]; rfl

end

lemma coord_degree (j) : HasDegree 1 (coord j) := by
  rw [(Peter.forTarget _).deg_iff]
  refine ⟨(coord_cm j).of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  funext q
  rw [lap,Finset.sum_apply]
  change (∑ i, Qderiv i (grad j i) q) = _ * coord j q
  rw [Finset.sum_congr rfl (fun i _ => grad_grad j i q),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

omit [Peter] in
lemma ρval (a : Tone) (f) :
    Rep (ρ f a.val) (dbl fun q => f q • a.f q) :=
  (ρ_rep _).act a.rep

lemma green (a b : Tone) {f g : C(S3,ℝ)} (cf : Cm S3 ∞ f) (i)
    (e : Qderiv i f = g) :
    ⟪(a.step i).val,ρ f b.val⟫_ℂ = ⟪a.val,ρ f (b.step i).val + (-Complex.I) • ρ g b.val⟫_ℂ := by
  have c := cf.smul b.smooth
  refine flux (soft_dbl a.smooth) (soft_dbl c) a.rep (ρval b _) (a.step_rep i) ?_
  rw [d_dbl c]
  refine ((ρval (b.step i) _).add ((ρval b _).smul _)).congr ?_
  suffices ∀ q, f q • D i b.f q + (-Complex.I) • (g q • b.f q) =
      D i (fun q => f q • b.f q) q from fun s q _ => this _
  intro q
  have eq : Qderiv i (fun q => f q • b.f q) q =
      g q • b.f q + f q • Qderiv i b.f q := by
    rw [← e]
    exact frD_smul _ ((cf q).of_le (by simp)) ((b.smooth q).of_le (by simp)) i
  rw [D,D,eq,smul_add,smul_comm (f q),add_comm]

lemma greenX (a b : Tone) (j i) :
    ⟪(a.step i).val,X j b.val⟫_ℂ =
    ⟪a.val,X j (b.step i).val⟫_ℂ + ⟪a.val,Y j i b.val⟫_ℂ := by
  rw [← inner_add_right]
  exact green a b (coord_cm j) i (g := grad j i) rfl

lemma greenY (a b : Tone) (j i) :
    ⟪(a.step i).val,Y j i b.val⟫_ℂ =
    ⟪a.val,Y j i (b.step i).val⟫_ℂ + ⟪a.val,X j b.val⟫_ℂ := by
  have c : Cm S3 ∞ (grad j i) := (coord_cm j).Qderiv i
  have e : Qderiv i (grad j i) = (-coord j : C(S3,ℝ)) := funext (grad_grad j i)
  rw [Y,op_smul,op_smul,inner_smul_right,green a b c i e, ← inner_smul_right,map_neg,op_neg,
    smul_add,smul_smul, neg_mul_neg, Complex.I_mul_I,neg_one_smul,neg_neg,inner_add_right]; rfl

lemma casimir (a b : Tone) (j) :
    a.l^2 * ⟪a.val,X j b.val⟫_ℂ =
      b.l^2 * ⟪a.val,X j b.val⟫_ℂ +
      (∑ i, ⟪a.val,Y j i (b.step i).val⟫_ℂ) * 2 + 3 * ⟪a.val,X j b.val⟫_ℂ := by
  have left : conj (a.l^2) = a.l^2 := by rw [map_pow,a.real]
  rw [← left,← inner_smul_left,← inner_smul_right, ← map_smul, ← a.square, ← b.square]
  simp only [map_add,map_sum,inner_add_left,inner_add_right,sum_inner,inner_sum,greenX,greenY,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma through {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : S3 → E} {n} (h : HasDegree n f) : S3.Through n f := by
  let P := Peter.forTarget E
  exact P.through_iff.mpr ⟨h.1, fun m hm => (P.project_of_deg h m).trans (ite_eq_right hm.ne')⟩

lemma vanish {a b : Tone} (j) (h : b.n + 1 < a.n) : ⟪a.val,X j b.val⟫_ℂ = 0 := by
  have lo := (Peter.forTarget Fiber).smul (through (coord_degree j)) (through b.deg)
  rw [X,Tone.split_low lo (ρval b _),inner_sum]
  refine Finset.sum_eq_zero (fun k hk => a.orth _ ?_)
  have := Finset.mem_range.mp hk
  change a.n ≠ k; omega

omit [Peter] in
lemma WX (j) (y : H) : W (X j y) = -X j (W y) := by
  obtain ⟨f,h⟩ := rep_all y
  refine ((ρ_rep (coord j)).act h).flip.eq (((ρ_rep _).act h.flip).neg) ?_
  intro s q _
  change coord j (swap (!s) q) • f (!s) q = -(coord j (swap s q) • f (!s) q)
  have e : swap (!s) q = -(swap s q) := by cases s; rfl; exact (twice_neg _).symm
  rw [e, ← neg_smul]; rfl

lemma band (a b : Tone) (j) (h : ⟪a.val,X j b.val⟫_ℂ ≠ 0) :
    a.l = b.l + 1 ∨ b.l = a.l + 1 := by
  have le : a.n ≤ b.n+1 := le_of_not_gt (fun gt => h (vanish j gt))
  have le' : b.n ≤ a.n+1 := by
    refine le_of_not_gt fun gt => h ?_
    have st : star (X j) = X j := ρ_star _
    rw [op_right,st,← inner_conj_symm,vanish j gt,map_zero]
  have ne : a.n ≠ b.n := by
    intro e
    have w (c : Tone) : W c.val = -(rot π c.n • c.val) := by
      rw [← Uval,U_pi,op_neg,neg_neg]
    have iq := W_inner a.val (X j b.val)
    rw [WX,w,w,e,map_neg,neg_neg,map_smul,inner_neg_left,inner_smul_left,
      inner_smul_right,← mul_assoc,rot_norm,one_mul] at iq
    exact h (neg_eq_self.mp iq)
  unfold Tone.l
  exact_mod_cast (show a.n+1=b.n+1+1 ∨ b.n+1=a.n+1+1 by omega)

@[expose] public def K (j : Fin 4) := X j * J + ∑ i, Y j i * R i

lemma K_elem (a b : Tone) (j) :
    ⟪a.val,K j b.val⟫_ℂ = (a.l - b.l) * ⟪a.val,X j b.val⟫_ℂ := by
  have e : (a.l - b.l)^2 * ⟪a.val,X j b.val⟫_ℂ = ⟪a.val,X j b.val⟫_ℂ := by
    by_cases h : ⟪a.val,X j b.val⟫_ℂ = 0
    · rw [h,mul_zero]
    · rcases band a b j h with e | e <;> rw [e] <;> ring
  simp only [K,op_add,op_sum,op_mul,Jval,Rval,map_smul,inner_add_right,inner_sum,
    inner_smul_right,← Finset.mul_sum,← mul_add]
  rw [inv_mul_eq_iff_eq_mul₀ b.nz]
  linear_combination (-casimir a b j + e)/2

public lemma XJ (j) : ⁅X j,J⁆ = J * K j * J := by
  refine Tone.total.matrix_ext fun a b => ?_
  rw [Ring.lie_def,op_sub,op_mul,op_mul,op_mul,op_mul,Jval,map_smul,map_smul,
    inner_sub_right,inner_smul_right,op_right J,op_right J,J_star,Jval,
    inner_smul_right, inner_smul_left,inner_smul_left,map_inv₀,a.real,K_elem]
  field_simp [a.nz,b.nz]

public lemma RX (i j) : ⁅R i,X j⁆ = (Y j i - R i * K j) * J := by
  refine Tone.total.matrix_ext fun a b => ?_
  rw [Ring.lie_def,op_sub,op_mul,op_mul,inner_sub_right,
    op_right (R i), R_star,Rval,Rval,map_smul,inner_smul_left,map_inv₀,a.real,inner_smul_right]
  rw [op_mul,Jval,map_smul,inner_smul_right,op_sub,inner_sub_right,
    op_mul,op_right (R i),R_star,Rval,inner_smul_left,map_inv₀,a.real,
    K_elem,show (a.step i).l = a.l from rfl,greenX]
  field_simp [a.nz,b.nz]
  ring

public lemma UX (t j) : U t * X j * U (-t) =
    (Real.cos t : ℂ) • X j + (-Complex.I * Real.sin t) • K j := by
  refine Tone.total.matrix_ext fun a b => ?_
  rw [op_mul,op_mul,Uval,map_smul,op_right (U t),U_star,Uval,
    inner_smul_left,rot_conj,neg_neg,inner_smul_right,op_add,inner_add_right,
    op_smul,op_smul,inner_smul_right,inner_smul_right,K_elem,
    ← mul_assoc, ← mul_assoc, ← add_mul]
  by_cases h : ⟪a.val,X j b.val⟫_ℂ = 0
  · rw [h,mul_zero,mul_zero]
  congr 1
  rw [rot,rot,← Complex.exp_add,Complex.ofReal_neg]
  change Complex.exp (-Complex.I * (t:ℂ) * a.l + -Complex.I * (-(t:ℂ)) * b.l) = _
  push_cast
  rcases band a b j h with e | e
  · rw [show _ + _ = -(t:ℂ) * Complex.I by rw [e]; ring]
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,e]; ring
  · rw [show _ + _ = (t:ℂ) * Complex.I by rw [e]; ring]
    rw [Complex.exp_mul_I,e]; ring

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song
