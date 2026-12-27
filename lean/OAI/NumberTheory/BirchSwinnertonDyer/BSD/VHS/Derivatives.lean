module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
Directional differentiation of real analytic maps on the plane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate



variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def dd (v : ℂ) (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z v

structure Jet (z v : ℂ) (f : ℂ → E) (d : E) : Prop where
  an : AnalyticAt ℝ f z
  der : dd v f z = d

variable {z v : ℂ} {f g : ℂ → E} {h : ℂ → F} {a b : E} {c : F}

lemma jet (v : ℂ) (ha : AnalyticAt ℝ f z) : Jet z v f (dd v f z) := ⟨ha,rfl⟩

lemma jet_of_hasFDerivAt {d : ℂ →L[ℝ] E} (ha : AnalyticAt ℝ f z)
    (hd : HasFDerivAt f d z) : Jet z v f (d v) :=
  ⟨ha, DFunLike.congr_fun hd.fderiv v⟩

lemma jet_const (a : E) : Jet z v (fun _ => a) 0 :=
  jet_of_hasFDerivAt analyticAt_const (hasFDerivAt_const _ _)

lemma jet_id : Jet z v (fun t => t) v :=
  jet_of_hasFDerivAt analyticAt_id (hasFDerivAt_id _)

namespace Jet

lemma congr (ha : Jet z v f a) (he : f =ᶠ[𝓝 z] g) : Jet z v g a :=
  ⟨ha.an.congr he,(DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)).symm v).trans ha.der⟩

lemma compare (ha : Jet z v f a) (hb : Jet z v g b)
    (he : f =ᶠ[𝓝 z] g) : a = b :=
  (ha.congr he).der.symm.trans hb.der

lemma zero (ha : Jet z v f a) (he : ∀ᶠ t in 𝓝 z, f t = 0) : a = 0 :=
  ha.compare (jet_const 0) he

lemma adjust (ha : Jet z v f a) (he : a = b) : Jet z v f b := he ▸ ha

lemma clm (ha : Jet z v f a) (L : E →L[ℝ] F) :
    Jet z v (fun t => L (f t)) (L a) := by
  rw [← ha.der]
  exact jet_of_hasFDerivAt ((L.analyticAt _).comp ha.an)
    (L.hasFDerivAt.comp _ ha.an.differentiableAt.hasFDerivAt)

lemma linear [FiniteDimensional ℝ E] (ha : Jet z v f a) (L : E →ₗ[ℝ] F) :
    Jet z v (fun t => L (f t)) (L a) :=
  ha.clm L.toContinuousLinearMap

lemma bilinear' (ha : Jet z v f a) (hc : Jet z v h c) (L : E →L[ℝ] F →L[ℝ] G) :
    Jet z v (fun t => L (f t) (h t)) (L a (h z) + L (f z) c) := by
  rw [← ha.der,← hc.der,add_comm]
  exact jet_of_hasFDerivAt ((L.analyticAt_bilinear _).comp (ha.an.prod hc.an))
    (L.hasFDerivAt_of_bilinear ha.an.differentiableAt.hasFDerivAt hc.an.differentiableAt.hasFDerivAt)

lemma bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (ha : Jet z v f a) (hc : Jet z v h c) (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Jet z v (fun t => L (f t) (h t)) (L a (h z) + L (f z) c) :=
  ha.bilinear' hc
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

lemma add (ha : Jet z v f a) (hb : Jet z v g b) :
    Jet z v (fun t => f t + g t) (a + b) := by
  rw [← ha.der,← hb.der]
  exact jet_of_hasFDerivAt (ha.an.add hb.an)
    (ha.an.differentiableAt.hasFDerivAt.add hb.an.differentiableAt.hasFDerivAt)

lemma sub (ha : Jet z v f a) (hb : Jet z v g b) :
    Jet z v (fun t => f t - g t) (a - b) := by
  rw [← ha.der,← hb.der]
  exact jet_of_hasFDerivAt (ha.an.sub hb.an)
    (ha.an.differentiableAt.hasFDerivAt.sub hb.an.differentiableAt.hasFDerivAt)

lemma neg (ha : Jet z v f a) : Jet z v (fun t => -f t) (-a) :=
  ha.clm (-ContinuousLinearMap.id ℝ _)

lemma csmul [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (ha : Jet z v f a) (c : ℂ) :
    Jet z v (fun t => c • f t) (c • a) :=
  ha.clm (ContinuousLinearMap.lsmul ℝ ℂ c)

lemma mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {f g : ℂ → R} {a b : R} (ha : Jet z v f a) (hb : Jet z v g b) :
    Jet z v (fun t => f t * g t) (a * g z + f z * b) :=
  ha.bilinear' hb (ContinuousLinearMap.mul ℝ R)

lemma re {f : ℂ → ℂ} {a : ℂ} (ha : Jet z v f a) :
    Jet z v (fun t => (f t).re) a.re :=
  ha.clm Complex.reCLM

lemma im {f : ℂ → ℂ} {a : ℂ} (ha : Jet z v f a) :
    Jet z v (fun t => (f t).im) a.im :=
  ha.clm Complex.imCLM

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
  {A : ℂ → Matrix m n ℂ} {d : Matrix m n ℂ}

lemma trace {f : ℂ → Matrix m m ℂ} {a : Matrix m m ℂ} (ha : Jet z v f a) :
    Jet z v (fun t => (f t).trace) a.trace :=
  ha.linear (traceLinearMap m ℝ ℂ)

lemma adj (ha : Jet z v A d) :
    Jet z v (fun t => (A t)ᴴ) dᴴ :=
  ha.linear
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := by intros; simp }

lemma mmul {B : ℂ → Matrix n o ℂ} {e : Matrix n o ℂ}
    (ha : Jet z v A d) (hb : Jet z v B e) :
    Jet z v (fun t => A t * B t) (d * B z + A z * e) :=
  ha.bilinear hb
    { toFun := fun x =>
        { toFun := (x * ·)
          map_add' := Matrix.mul_add x
          map_smul' := by intros; simp }
      map_add' := by intros; ext1; exact Matrix.add_mul _ _ _
      map_smul' := by intros; ext1; exact Matrix.smul_mul _ _ _ }

lemma left (ha : Jet z v A d) (B : Matrix o m ℂ) :
    Jet z v (fun t => B * A t) (B * d) :=
  ((jet_const B).mmul ha).adjust (by simp)

lemma right (ha : Jet z v A d) (B : Matrix n o ℂ) :
    Jet z v (fun t => A t * B) (d * B) :=
  (ha.mmul (jet_const B)).adjust (by simp)

end Jet

section
variable [CompleteSpace E]

lemma an_dd (hf : AnalyticAt ℝ f z) (i : ℂ) :
    AnalyticAt ℝ (dd i f) z :=
  ((ContinuousLinearMap.apply ℝ E i).analyticAt _).comp hf.fderiv

lemma dd_dd (hf : AnalyticAt ℝ f z) (i j : ℂ) :
    dd i (dd j f) z = fderiv ℝ (fderiv ℝ f) z i j :=
  ((jet i hf.fderiv).clm (ContinuousLinearMap.apply ℝ E j)).der

lemma dd_comm (hf : AnalyticAt ℝ f z) (i j : ℂ) :
    dd i (dd j f) z = dd j (dd i f) z := by
  rw [dd_dd hf,dd_dd hf]
  exact hf.contDiffAt.isSymmSndFDerivAt le_rfl i j

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}

lemma an_inv (ha : AnalyticAt ℝ A z) (hu : IsUnit (A z)) :
    AnalyticAt ℝ (fun t => (A t)⁻¹) z := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse (𝕜 := ℝ) hu.unit).comp_of_eq ha rfl

lemma Jet.inv {d : Matrix ι ι ℂ} (ha : Jet z v A d) (hu : IsUnit (A z)) :
    Jet z v (fun t => (A t)⁻¹) (-((A z)⁻¹ * d * (A z)⁻¹)) := by
  let B := fun t => (A t)⁻¹
  have j : Jet z v B (dd v B z) := jet _ (an_inv ha.an hu)
  have he : (fun t => A t * B t) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [ha.an.continuousAt (Units.isOpen.mem_nhds hu)] with t ht
    exact (A t).mul_nonsing_inv ((A t).isUnit_iff_isUnit_det.mp ht)
  have h := (ha.mul j).compare (jet_const 1) he
  refine j.adjust (hu.mul_left_cancel ?_)
  rw [mul_neg,← mul_assoc,← mul_assoc, (A z).mul_nonsing_inv
    ((A z).isUnit_iff_isUnit_det.mp hu),one_mul]
  exact eq_neg_of_add_eq_zero_right h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
