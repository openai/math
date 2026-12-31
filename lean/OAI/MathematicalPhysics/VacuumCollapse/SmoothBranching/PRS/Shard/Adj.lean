module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.AdjDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Local wave action calculus (PRS III.D)

In particular `ibp` for pairing against compactly supported tests, using
the coordinate (Lebesgue) volume and bilinear dot product.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open WJ Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I K : Type} [Fintype I] [RCLike K] {p q : V 4 → LC I K}
  {u v : V 4 → I → K} {x : V 4} {n m : ℕ∞ω}

public section

theorem act_congr (hp : p x = q x) (hu : u =ᶠ[𝓝 x] v) :
    act p u x = act q v x := by rw [act, act, hp, j2_congr hu]

theorem adj_congr (hp : p =ᶠ[𝓝 x] q) :
    adj p x = adj q x := by rw [adj, adj, j2_congr hp]

theorem act_cd (hp : ContDiffAt ℝ m p x) (hu : ContDiffAt ℝ n u x) (h : m + 2 ≤ n) :
    ContDiffAt ℝ m (act p u) x := by
  have e := (LC.resid_cd (I := I) (K := K) (n := m)).contDiffAt.fun_comp x (hp.prodMk (j2_cd hu h))
  exact e

section Jet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : V 4 → E}

theorem j2_translate (f : V 4 → E) (y x : V 4) :
    j2 (fun z => f (z + y)) x = j2 f (x + y) := by
  have h (f : V 4 → E) (i) : pd i (fun z => f (z + y)) = fun z => pd i f (z + y) := by
    funext z; rw [pd, fderiv_comp_add_right]; rfl
  exact Prod.ext (Prod.ext rfl (funext fun i => congrFun (h f i) x))
    (funext fun i => funext fun j => by
      change pd i (pd j (fun z => f (z + y))) x = _
      rw [h, h]
      rfl)

theorem j2_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f + g) x = j2 f x + j2 g x :=
  Prod.ext (Prod.ext rfl (funext fun i => pd_add (i := i)
    (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))))
    (funext fun i => funext fun j => pds_add (l := [i,j]) hf hg)

theorem j2_smul [Module K E] [SMulCommClass ℝ K E] [ContinuousConstSMul K E]
    (a : K) (f : V 4 → E) (x : V 4) :
    j2 (a • f) x = a • j2 f x := by
  have h (f : V 4 → E) (i) : pd i (a • f) = a • pd i f := by
    funext y; rw [pd, fderiv_const_smul_field]; rfl
  exact Prod.ext (Prod.ext rfl (funext fun i => congrFun (h f i) x))
    (funext fun i => funext fun j => by
      change pd i (pd j (a • f)) x = _
      rw [h, h]
      rfl)

end Jet

theorem act_translate (p : V 4 → LC I K) (u : V 4 → I → K) (y x : V 4) :
    act (fun z => p (z+y)) (fun z => u (z+y)) x = act p u (x+y) := by
  rw [act, act, j2_translate]

theorem act_add (p : V 4 → LC I K) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    act p (u + v) x = act p u x + act p v x := by
  rw [act, act, act, j2_add hu hv, LC.resid_add]

theorem act_smul (p : V 4 → LC I K) (a : K) (u : V 4 → I → K) :
    act p (a • u) = a • act p u := by
  funext x
  rw [Pi.smul_apply, act, act, j2_smul, LC.resid_smul]

theorem act_real_smul (p : V 4 → LC I K) (a : ℝ) (u : V 4 → I → K) :
    act p (a • u) = a • act p u := by
  funext x
  rw [Pi.smul_apply, act, act, j2_smul, LC.resid_smul]

theorem act_zero (p : V 4 → LC I K) :
    act p 0 = 0 := by simpa only [zero_smul] using act_smul p 0 0

theorem tsupport_act (p : V 4 → LC I K) (u : V 4 → I → K) :
    tsupport (act p u) ⊆ tsupport u := by
  intro x
  contrapose
  rw [notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  intro h
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [act_congr rfl hy, act_zero]

/-! ## Adjoint coefficients -/

section

variable (I K)
open scoped FastInstances.Normed

@[expose] def adjCoeffsL : Jet2 (LC I K) →L[ℝ] LC I K :=
  LinearMap.toContinuousLinearMap {
    toFun := adjCoeffs
    map_add' := by
      intro x y
      simp only [adjCoeffs, LC.a, LC.b, LC.c, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Matrix.add_apply, Matrix.transpose_add, Prod.mk_add_mk]
      congr 2
      · funext i
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      · simp only [add_smul, Finset.sum_add_distrib]
        abel
    map_smul' := by
      intro r x
      simp [adjCoeffs, LC.a, LC.b, LC.c, add_smul, smul_add,
        mul_smul, smul_sub, Finset.smul_sum]
      funext i
      simp only [Pi.smul_apply, smul_sub, smul_add, Finset.smul_sum]
  }

end

theorem adj_cd (hp : ContDiffAt ℝ n p x) (h : m + 2 ≤ n) :
    ContDiffAt ℝ m (adj p) x := by
  have e := (adjCoeffsL I K).contDiff.contDiffAt.fun_comp x (j2_cd hp h)
  exact e

/-! ## Complexification -/

open scoped FastInstances.Normed

@[expose] def toComplexL (I : Type) [Fintype I] : LC I ℝ →L[ℝ] LC I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' := by
      intro x y
      exact Prod.ext rfl (Prod.ext
        (funext fun i => Matrix.ext fun _ _ => Complex.ofReal_add _ _)
        (Matrix.ext fun _ _ => Complex.ofReal_add _ _))
    map_smul' := by
      intro r x
      have e (a : ℝ) : ((r • a : ℝ) : ℂ) = r • (a : ℂ) := by simp
      exact Prod.ext rfl (Prod.ext
        (funext fun i => Matrix.ext fun _ _ => e _)
        (Matrix.ext fun _ _ => e _))
  }

theorem j2_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : V 4 → E}
    (hf : ContDiffAt ℝ 2 f x) :
    j2 (fun z => L (f z)) x = ((L (f x), fun i => L (pd i f x)),
      fun i j => L (pd i (pd j f) x)) :=
  Prod.ext (Prod.ext rfl (funext fun i => pds_clm_comp (l := [i]) L (hf.of_le (by norm_num))))
    (funext fun i => funext fun j => pds_clm_comp (l := [i,j]) L hf)

theorem toComplexL_apply (x : LC I ℝ) : toComplexL I x = x.toComplex := rfl

theorem adj_toComplex {p : V 4 → LC I ℝ} (hp : ContDiffAt ℝ 2 p x) :
    adj (fun z => (p z).toComplex) x = (adj p x).toComplex := by
  classical
  change adj (fun z => toComplexL I (p z)) x = _
  rw [adj, adj, j2_clm _ hp]
  simp only [adjCoeffs, j2, j1, hess, grad, toComplexL_apply,
    LC.toComplex, LC.a, LC.b, LC.c]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  all_goals
    apply Matrix.ext
    intro r s
    simp [Matrix.sum_apply, Matrix.one_apply]
    split <;> simp

theorem act_toComplex {p : V 4 → LC I ℝ} {u : V 4 → I → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    act (fun z => (p z).toComplex) (fun z i => (u z i : ℂ)) x =
      fun i => ((act p u x i : ℝ) : ℂ) := by
  let L : (I → ℝ) →L[ℝ] (I → ℂ) :=
    ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
  have hL (v) : L v = fun i => (v i : ℂ) := rfl
  change act _ (fun z => L (u z)) x = _
  rw [act, j2_clm _ hu]
  funext i
  simp [act, LC.resid, LC.lower, boxJet, LC.toComplex, LC.a, LC.b, LC.c, hL,
    j2, j1, grad, hess, Matrix.mulVec, dotProduct]

end

/-! ## Integration by parts

We work on a compact `D` containing the test support. Functions have regularity
at points of `D`; those supported there automatically gain global regularity.
A general term pairs derivatives of the field with `M p v` for `v` a test
and `M` bilinear. Moving derivatives to that product works without boundary
terms; the expanded product rule agrees off `D` too, by support.
-/

namespace Green
open SmoothBranching.Extensions

open scoped FastInstances.Normed

/-- Two scalar expressions that are equal under the integral sign. -/
def EqInt (f g : V 4 → K) : Prop :=
  Integrable f ∧ Integrable g ∧ (∫ x, f x) = ∫ x, g x

namespace EqInt

variable {f g f' g' : V 4 → K}

theorem trans (h : EqInt f g) (k : EqInt g f') : EqInt f f' :=
  ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩

theorem add (h : EqInt f g) (k : EqInt f' g') :
    EqInt (fun x => f x + f' x) (fun x => g x + g' x) :=
  ⟨h.1.add k.1, h.2.1.add k.2.1, by
    rw [integral_add h.1 k.1, integral_add h.2.1 k.2.1, h.2.2, k.2.2]⟩

theorem neg (h : EqInt f g) : EqInt (fun x => -f x) (fun x => -g x) :=
  ⟨h.1.neg, h.2.1.neg, by rw [integral_neg, integral_neg, h.2.2]⟩

theorem sum {f g : Fin 4 → V 4 → K} (h : ∀ i, EqInt (f i) (g i)) :
    EqInt (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    integrable_finsetSum _ (fun i _ => (h i).2.1), by
      rw [integral_finsetSum, integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => (h i).2.2
      · exact fun i _ => (h i).2.1
      · exact fun i _ => (h i).1⟩

theorem congr (h : EqInt f g) (hf : ∀ x, f x = f' x) (hg : ∀ x, g x = g' x) :
    EqInt f' g' := by rwa [← funext hf, ← funext hg]

end EqInt

variable {D : Set (V 4)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Reg (D : Set (V 4)) (n : ℕ∞ω) (f : V 4 → E) : Prop :=
  ∀ x ∈ D, ContDiffAt ℝ n f x

theorem Reg.le {f : V 4 → E} (h : Reg D n f) (l : m ≤ n) : Reg D m f :=
  fun _ d => (h _ d).of_le l

protected theorem Reg.pd {f : V 4 → E} (h : Reg D (m+1) f) (i : Fin 4) :
    Reg D m (pd i f) := fun _ d => (h _ d).pd i le_rfl

theorem supp_pd {f : V 4 → E} (h : tsupport f ⊆ D) (i : Fin 4) :
    tsupport (pd i f) ⊆ D := by
  intro x
  contrapose
  intro hx
  have e := (notMem_tsupport_iff_eventuallyEq.mp (mt (@h x) hx)).pd i
  exact notMem_tsupport_iff_eventuallyEq.mpr (e.trans (Eventually.of_forall fun _ => pd_zero))

variable (I K) in
def dotL : (I → K) →L[ℝ] (I → K) →L[ℝ] K :=
  bundle₂ dotProduct add_dotProduct (fun _ _ _ => smul_dotProduct ..)
    dotProduct_add (fun _ _ _ => dotProduct_smul ..)

omit [NormedSpace ℝ E] in
theorem off {f : V 4 → E} (h : tsupport f ⊆ D) (hx : x ∉ D) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (mt (@h x) hx)

theorem Reg.global {f : V 4 → E} (h : Reg D n f) (s : tsupport f ⊆ D) (x) :
    ContDiffAt ℝ n f x := by
  by_cases hx : x ∈ D
  · exact h x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (off s hx)

section

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : V 4 → E} {g : V 4 → F}
  (M : E →L[ℝ] F →L[ℝ] G)

theorem Reg.bil (hf : Reg D n f) (hg : Reg D n g) :
    Reg D n (fun x => M (f x) (g x)) :=
  fun x d => (M.contDiff.contDiffAt.fun_comp x (hf x d)).clm_apply (hg x d)

theorem supp_bil (f : V 4 → E) (s : tsupport g ⊆ D) :
    tsupport (fun x => M (f x) (g x)) ⊆ D := by
  intro x
  contrapose
  intro d
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [off s d] with y hy
  rw [hy, Pi.zero_apply, Pi.zero_apply, map_zero]

theorem pd_bil (hf : Reg D 1 f) (hg : Reg D 1 g) (s : tsupport g ⊆ D)
    (i : Fin 4) (x) :
    pd i (fun y => M (f y) (g y)) x =
      M (pd i f x) (g x) + M (f x) (pd i g x) := by
  by_cases d : x ∈ D
  · exact pd_bilinear _ ((hf _ d).differentiableAt one_ne_zero) ((hg _ d).differentiableAt one_ne_zero)
  · rw [(off (supp_bil M f s) d).pd_eq, pd_zero,
      (off s d).pd_eq, pd_zero, (off s d).eq_of_nhds]
    simp

end

theorem int (hD : IsCompact D) (hu : Reg D n u) (hv : Reg D m v)
    (s : tsupport v ⊆ D) :
    Integrable (fun x => u x ⬝ᵥ v x) := by
  have a := (hu.le zero_le).bil (dotL I K) (hv.le zero_le)
  have b := supp_bil (dotL I K) u s
  have c := continuous_iff_continuousAt.mpr fun x => (a.global b x).continuousAt
  exact c.integrable_of_hasCompactSupport (hD.of_isClosed_subset (isClosed_tsupport _) b)

theorem ibp₀ (hD : IsCompact D) (hu : Reg D 1 u) (hv : Reg D 1 v)
    (s : tsupport v ⊆ D) (i : Fin 4) :
    EqInt (fun x => pd i u x ⬝ᵥ v x) (fun x => -(u x ⬝ᵥ pd i v x)) := by
  have a := int hD (hu.pd (m := 0) i) hv s
  have b := int hD hu (hv.pd (m := 0) i) (supp_pd s i)
  have e := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := dotL I K) (f := u) (g := v) (v := Pi.single i 1) a b (int hD hu hv s)
    (fun x hx => (hu x (s hx)).differentiableAt one_ne_zero)
    (fun x _ => (hv.global s x).differentiableAt one_ne_zero)
  refine ⟨a, b.neg, ?_⟩
  rw [integral_neg]
  exact ((congrArg Neg.neg e).trans (neg_neg _)).symm

section

variable (M : E →L[ℝ] (I → K) →L[ℝ] (I → K)) {f : V 4 → E}

theorem ibp₁ (hD : IsCompact D)
    (hu : Reg D 1 u) (hf : Reg D 1 f) (hv : Reg D 1 v)
    (s : tsupport v ⊆ D) (i : Fin 4) :
    EqInt (fun x => pd i u x ⬝ᵥ M (f x) (v x))
      (fun x => -(u x ⬝ᵥ (M (pd i f x) (v x) + M (f x) (pd i v x)))) := by
  refine (ibp₀ hD hu (hf.bil M hv) (supp_bil _ _ s) i).congr (fun _ => rfl) ?_
  intro x
  rw [pd_bil M hf hv s]

theorem ibp₂ (hD : IsCompact D)
    (hu : Reg D 2 u) (hf : Reg D 2 f) (hv : Reg D 2 v)
    (s : tsupport v ⊆ D) (i j : Fin 4) :
    EqInt (fun x => pd i (pd j u) x ⬝ᵥ M (f x) (v x))
      (fun x => u x ⬝ᵥ (
        M (pd j (pd i f) x) (v x) + M (pd i f x) (pd j v x) +
        (M (pd j f x) (pd i v x) + M (f x) (pd i (pd j v) x)))) := by
  have h : (1 : ℕ∞ω) ≤ 2 := by decide
  apply (ibp₁ M hD (hu.pd j) (hf.le h) (hv.le h) s i).trans
  have a := ibp₁ M hD (hu.le h) (hf.pd i) (hv.le h) s j
  have b := ibp₁ M hD (hu.le h) (hf.le h) (hv.pd i) (supp_pd s i) j
  refine (a.add b).neg.congr (fun x => ?_) (fun x => ?_)
  · rw [dotProduct_add]
  · rw [pd_comm (hv.global s x) j i, ← neg_add, neg_neg, ← dotProduct_add]

end

/-! ### Specialization to wave coefficients -/

section
variable (I K)

local notation "Op" => LC I K →L[ℝ] (I → K) →L[ℝ] (I → K)

def A (i j : Fin 4) : Op :=
  bundle₂ (fun f v => f.a i j • v)
    (fun _ _ _ => add_smul ..) (fun _ _ _ => mul_smul ..)
    (fun _ _ _ => smul_add ..) (fun _ _ _ => smul_comm ..)

def B (i : Fin 4) : Op :=
  bundle₂ (fun f v => (f.b i)ᵀ *ᵥ v)
    (fun f g _ => Matrix.add_mulVec (f.b i)ᵀ (g.b i)ᵀ _)
    (fun f r _ => Matrix.smul_mulVec r (f.b i)ᵀ _)
    (fun _ _ _ => Matrix.mulVec_add ..) (fun _ _ _ => Matrix.mulVec_smul ..)

def C : Op :=
  bundle₂ (fun f v => f.cᵀ *ᵥ v)
    (fun f g _ => Matrix.add_mulVec f.cᵀ g.cᵀ _)
    (fun f r _ => Matrix.smul_mulVec r f.cᵀ _)
    (fun _ _ _ => Matrix.mulVec_add ..) (fun _ _ _ => Matrix.mulVec_smul ..)

end

theorem A_app (i j : Fin 4) (f : LC I K) (v) : A I K i j f v = f.a i j • v := rfl
theorem B_app (i : Fin 4) (f : LC I K) (v) : B I K i f v = (f.b i)ᵀ *ᵥ v := rfl
theorem C_app (f : LC I K) (v) : C I K f v = f.cᵀ *ᵥ v := rfl

theorem adj_expand (p : V 4 → LC I K) (v : V 4 → I → K) (x : V 4) :
    act (adj p) v x = -(
      (∑ i, ∑ j, (
        A I K i j (pd j (pd i p) x) (v x) + A I K i j (pd i p x) (pd j v x) +
        (A I K i j (pd j p x) (pd i v x) + A I K i j (p x) (pd i (pd j v) x)))) +
      ((∑ i, -(B I K i (pd i p x) (v x) + B I K i (p x) (pd i v x))) +
        C I K (p x) (v x))) := by
  classical
  simp only [A_app, B_app, C_app, act, adj, adjCoeffs, LC.resid, LC.lower, boxJet,
    LC.a, LC.b, LC.c, j2, j1, grad, hess, Matrix.sub_mulVec, Matrix.sum_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => (pd j p x).1 j i • pd i v x)]
  exact alg _ _ _ _ _ _ _
where
  alg (a b c d e f g : I → K) :
      -(a + (b + c - d + (e - f + g))) =
      -(e + c + (b + a) + (-(f + d) + g)) := by abel

theorem EqInt.refl {f : V 4 → K} (h : Integrable f) : EqInt f f :=
  ⟨h, h, rfl⟩

theorem main (hD : IsCompact D) (hu : Reg D 2 u) (hp : Reg D 2 p) (hv : Reg D 2 v)
    (s : tsupport v ⊆ D) :
    EqInt (fun x => act p u x ⬝ᵥ v x) (fun x => u x ⬝ᵥ act (adj p) v x) := by
  have h : (1 : ℕ∞ω) ≤ 2 := by decide
  have a := EqInt.sum fun i => EqInt.sum fun j => ibp₂ (A I K i j) hD hu hp hv s i j
  have b := EqInt.sum fun i => ibp₁ (B I K i) hD (hu.le h) (hp.le h) (hv.le h) s i
  have c := EqInt.refl (int hD hu (hp.bil (C I K) hv) (supp_bil _ _ s))
  refine (a.add (b.add c)).neg.congr (fun x => ?_) (fun x => ?_)
  · simp only [A_app, B_app, C_app, act, LC.resid, LC.lower, boxJet, j2, j1, grad,
      hess, neg_dotProduct, add_dotProduct, sum_dotProduct, dotProduct_smul,
      smul_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  · simp only [adj_expand, dotProduct_neg, dotProduct_add, dotProduct_sum]

end Green

/-- Local bilinear Green identity over coordinate Lebesgue volume. -/
public theorem ibp
    (hp : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 p x)
    (hu : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 u x)
    (hv : ContDiff ℝ 2 v)
    (hc : HasCompactSupport v) :
    (∫ x, act p u x ⬝ᵥ v x) = ∫ x, u x ⬝ᵥ act (adj p) v x :=
  (Green.main hc hu hp (fun _ _ => hv.contDiffAt) Set.Subset.rfl).2.2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
