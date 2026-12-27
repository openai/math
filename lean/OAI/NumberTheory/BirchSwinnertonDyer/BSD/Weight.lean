module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.WeightCost

/-!
# Weight bridge

Explicit matrices on finite powers vs. evaluation of Raw morphisms;
the concrete weight used for Lie approximation vs. P3 Weight and Plot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P3.Vol.Ban

open Probe Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}
variable {R : Type*} [Ring R] (ρ : R →+* End W) (X : Raw R)

def evalVec : (evalRaw ρ).obj X ⟶ W.vec X.shape := liftPi (evalProj ρ X)
def vecEval : W.vec X.shape ⟶ (evalRaw ρ).obj X := descPi (evalIncl ρ X)

@[reassoc] theorem evalVec_coord (i) : evalVec ρ X ≫ coord W i = evalProj ρ X i :=
  liftPi_π ..

@[reassoc] theorem basis_vecEval (i) : basis W i ≫ vecEval ρ X = evalIncl ρ X i :=
  ι_descPi ..


@[reassoc] theorem evalVec_vecEval : evalVec ρ X ≫ vecEval ρ X = 𝟙 _ := by
  rw [vecEval,descPi_eq_sum,Preadditive.comp_sum]
  simp_rw [← Category.assoc, evalVec, liftPi_π]
  exact (rawFrame ρ X).total

variable {X} {Y : Raw R}

theorem vecMat_map (f : X ⟶ Y) :
    vecMat (f.matrix.map ρ) = vecEval ρ X ≫ (evalRaw ρ).map f ≫ evalVec ρ Y := by
  apply pi_ext
  intro i
  apply pi_ext'
  intro j
  change basis W j ≫ _ ≫ coord W i = basis W j ≫ _ ≫ coord W i
  rw [vecMat_ext, Category.assoc, basis_vecEval_assoc, Category.assoc,
    evalVec_coord]
  exact (evalIncl_map_proj ..).symm

@[reassoc] theorem map_evalVec (f : X ⟶ Y) :
    (evalRaw ρ).map f ≫ evalVec ρ Y = evalVec ρ X ≫ vecMat (f.matrix.map ρ) := by
  rw [vecMat_map,evalVec_vecEval_assoc]


@[reassoc] theorem vecEval_evalVec (X : Raw R) :
    vecEval ρ X ≫ evalVec ρ X = vecMat (X.proj.map ρ) := by
  have h := vecMat_map ρ (𝟙 X)
  rw [(evalRaw ρ).map_id,Category.id_comp] at h
  exact h.symm

@[reassoc] theorem vecEval_evalVec_free (a : Shape) :
    vecEval ρ (Raw.free R a) ≫ evalVec ρ (Raw.free R a) = 𝟙 _ := by
  rw [vecEval_evalVec]
  change vecMat ((1 : Matrix a a R).map ρ) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), vecMat_one]
  rfl

theorem ocost_evalVec (X : Raw R) : ocost (evalVec ρ X) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ x hx => (evalRaw_mem_ball ..).mp hx


theorem ocost_comp_evalVec {A : Ban 𝕜 P} (f : A ⟶ (evalRaw ρ).obj X) (t : ℝ) :
    ocost (f ≫ evalVec ρ X) t = ocost f t := by
  rw [ocost_preimage,ocost_preimage]
  congr 1
  ext
  exact (evalRaw_mem_ball ..).symm

theorem ocost_vecEval_free (a : Shape) :
    ocost (vecEval ρ (Raw.free R a)) 0 = 0 := by
  rw [← ocost_comp_evalVec ρ, vecEval_evalVec_free]
  exact ocost_id _ le_rfl

theorem ocost_eval_le_vecMat (f : X ⟶ Y) (t : ℝ) :
    ocost ((evalRaw ρ).map f) t ≤ ocost (vecMat (f.matrix.map ρ)) t := by
  rw [← ocost_comp_evalVec ρ,map_evalVec]
  simpa only [zero_add, ocost_evalVec] using ocost_comp
    (evalVec ρ X) (vecMat (f.matrix.map ρ)) 0 t

theorem ocost_eval_eq_vecMat {a : Shape} (f : Raw.free R a ⟶ Y) (t : ℝ) :
    ocost ((evalRaw ρ).map f) t = ocost (vecMat (f.matrix.map ρ)) t := by
  apply le_antisymm (ocost_eval_le_vecMat ..)
  rw [vecMat_map, ← Category.assoc, ocost_comp_evalVec]
  simpa only [zero_add, ocost_vecEval_free] using ocost_comp
    (vecEval ρ (Raw.free R a)) ((evalRaw ρ).map f) 0 t


variable {I : Type*} {v T w : I → ℝ} {a b : I → Shape}

theorem scaledWeight_vecMat {M : ∀ i, Matrix (a i) (b i) (End W)}
    (ha : ScaledMSize v T a) (hb : ScaledMSize v T b) :
    ScaledWeight v T w (fun i => vecMat (M i)) ↔ ScaledMWeight v T w M := by
  let Q := End W
  let r := RingHom.id Q
  let f (i : I) : Raw.free Q (b i) ⟶ Raw.free Q (a i) :=
    Raw.hom (M i) (Matrix.mul_one _) (Matrix.one_mul _)
  have hx : ScaledMWeight v T (fun _ => 0)
      (fun i => (1 : Matrix (b i) (b i) (End W))) := by
    apply ScaledMWeight.bit
    intro i j k
    rw [Matrix.one_apply]
    split
    · right; rfl
    · left; rfl
  have h : ScaledWeight v T w (fun i => (evalRaw r).map (f i)) ↔ ScaledMWeight v T w M :=
    scaledWeight_evalRaw_iff (ρ := r) (F := f) hb ha hx
  unfold ScaledWeight at h
  simp_rw [ocost_eval_eq_vecMat] at h
  exact h


theorem archPlot_good_vecMat {I : Type} {a b : I → Shape} {B : Budget I}
    {M : CMat (End W) a b} :
    (archPlot W).Good B M ↔ B.Fits a ∧ B.Fits b ∧
      ScaledWeight B.v B.T (fun _ => 0) (fun i => vecMat (M i)) :=
  ⟨fun h => ⟨h.row,h.col,(scaledWeight_vecMat h.row h.col).mpr h.tame⟩,
    fun ⟨ha,hb,h⟩ => ⟨ha,hb,(scaledWeight_vecMat ha hb).mp h⟩⟩

theorem ocost_vecMat_unit (X : Matrix Unit Unit (End W)) (t : ℝ) :
    ocost (vecMat X) t = ocost (X () ()).coeHom t := by
  let f : Raw.unit (End W) ⟶ Raw.unit (End W) :=
    Raw.hom X (Matrix.mul_one _) (Matrix.one_mul _)
  have h := ocost_eval_unit (RingHom.id _) f t
  rw [ocost_eval_eq_vecMat] at h
  exact h

end BSD.P3.Vol.Ban

namespace BSD.P2.Realization

open P3.Vol Log P5.Lie

variable (R : Realization) (p : Nat.Primes)

instance : (R.lie p).Complete where
  cost_sep X h := by
    apply Ban.vecMat.injective
    rw [map_zero]
    exact ocost_sep _ h
  cost_tendsto X := ocost_tendsto (Ban.vecMat X)
  cost_series X h := by
    simp only [lie_cost,map_sub] at h ⊢
    obtain ⟨Y,hY⟩ := ocost_series (fun n => Ban.vecMat (X n)) h
    obtain ⟨Z,rfl⟩ := Ban.vecMat.surjective Y
    exact ⟨Z,hY⟩


theorem lie_weight_iff {I : Type*} {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    {v w : I → ℝ} {M : ∀ i, Matrix (a i) (b i) (End R.W.arch)} :
    (R.lie p).Weight v w M ↔ Weight v w (fun i => Ban.vecMat (M i)) :=
  weight_iff.symm

theorem lie_weight_unit {I : Type*} {v w : I → ℝ}
    {M : I → Matrix Unit Unit (End R.W.arch)} :
    (R.lie p).Weight v w M ↔ Weight v w (fun i => (M i () ()).coeHom) := by
  rw [lie_weight_iff]
  unfold Weight ScaledWeight
  simp only [Ban.ocost_vecMat_unit]

theorem lie_weight_entries {I : Type*} {a b : I → Shape} {v w : I → ℝ}
    {M : ∀ i, Matrix (a i) (b i) (End R.W.arch)}
    (ha : MSize v a) (hb : MSize v b) :
    (R.lie p).Weight v w M ↔ MWeight v w M :=
  (R.lie_weight_iff p).trans (Ban.scaledWeight_vecMat ha hb)

variable {I : Type} {a b : I → Shape} {v : I → ℝ}

theorem lie_good_iff {M : CMat (End R.W.arch) a b} :
    (archPlot R.W.arch).Good (Budget.basic v) M ↔
      MSize v a ∧ MSize v b ∧ (R.lie p).Tame v M := by
  rw [Ban.archPlot_good_vecMat,Ops.Tame,lie_weight_iff]
  rfl


theorem lie_goodAQ_iff {M : CMat R.AQ a b} :
    R.W.plotAQ.Good (Budget.basic v) M ↔
      (MSize v a ∧ MSize v b ∧
        (R.lie p).Tame v (fun i => (R.lie p).Rm (M i))) ∧
      MatLocalDenom R.W.iAQ (Budget.basic v) M := by
  rw [R.W.plotAQ_good_iff,R.lie_good_iff p]
  rfl

omit R p in
theorem clear_iff {A : Type*} [Ring A] (S : Subring A)
    {c d : I → Type} (M : ∀ i, Matrix (c i) (d i) A) :
    MatLocalDenom S (Budget.basic (fun _ => 0)) M ↔ Clear S M := by
  constructor
  · intro h
    obtain ⟨n,hn,h⟩ := h 1
    exact ⟨n,hn,fun i => h i (by simp [Budget.basic,Budget.u])⟩
  · rintro ⟨n,hn,h⟩ _
    exact ⟨n,hn,fun i _ => h i⟩

theorem lie_clearAQ {M : CMat R.AQ a b}
    (h : R.W.plotAQ.Good (Budget.basic (fun _ => 0)) M) :
    (R.lie p).AClear M :=
  (clear_iff _ _).mp ((R.W.plotAQ_good_iff).mp h).2

theorem lie_clearF {M : CMat (R.F p) a b}
    (h : (R.plotF p).Good (Budget.basic (fun _ => 0)) M) :
    (R.lie p).PClear M :=
  (clear_iff _ _).mp ((R.plotF_good_iff p).mp h).2.2

end BSD.P2.Realization


namespace BSD.P2.Realization

open P3.Vol Log P5.Lie

variable (R : Realization) (p : Nat.Primes)

theorem lie_background (h : (R.lie p).Laws) : (R.lie p).Background where
  toLaws := h
  arith := R.W.clears_iAQ
  tower x := by
    obtain ⟨k,hk⟩ := (R.tower p).clear x
    exact ⟨_,pow_pos p.prop.pos _,hk⟩
  cheap x := by
    let := h
    apply Ops.Weight.cheap (u := fun i : ℕ => Bound.ell i) _ _ (.refl _)
    apply (R.lie_weight_unit p).mpr
    exact (R.W.plotAQ_tame_const (fun i : ℕ => Bound.ell i) x).1

end BSD.P2.Realization


namespace BSD.P2.Realization

instance instLieBackground (R : Realization) (p : Nat.Primes) :
    (R.lie p).Background :=
  R.lie_background p (R.lie_laws p)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
