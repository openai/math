module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Split

/-!
# Gaussian columns evaluation laws
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss

namespace OAI.NumberTheory.BSD.RADCOM.Frames
public section

variable {r m : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

@[expose] def evalLin (w : Col r m) : Param m →ₗ[ℝ] Param r where
  toFun := eval w
  map_add' := by
    intro x y
    simp [eval, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp [eval, Finset.smul_sum, smul_smul]

@[simp] theorem evalLin_apply (w : Col r m) (s : Param m) :
    evalLin w s = eval w s := rfl

@[fun_prop] theorem pleasant_eval :
    Pleasant (fun x : Col r m × Param m ↦ eval x.1 x.2) := by
  unfold eval; fun_prop

@[fun_prop] theorem continuous_eval :
    Continuous (fun x : Col r m × Param m ↦ eval x.1 x.2) := by
  unfold eval; fun_prop

theorem avg_eval (s : Param m) (f : Param r → V) (hf : Pleasant f := by fun_prop) :
    avg (gauss (Col r m)) (fun w ↦ f (eval w s)) =
      avg (gauss (Param r)) (fun z ↦
        f (Real.sqrt (s.1 ⬝ᵥ s.1) • z.1, Real.sqrt (s.2 ⬝ᵥ s.2) • z.2)) :=
  prod_congr
    (fun x : Fin m → Half r ↦ ∑ i, s.1 i • x i)
    (fun x : Half r ↦ Real.sqrt (s.1 ⬝ᵥ s.1) • x)
    (fun x : Fin m → Half r ↦ ∑ i, s.2 i • x i)
    (fun x : Half r ↦ Real.sqrt (s.2 ⬝ᵥ s.2) • x)
    (fun _ ↦ avg_mix s.1) (fun _ ↦ avg_mix s.2) f hf

theorem avg_eval_pair (s t : Param m) (h₁ : s.1 ⬝ᵥ t.1 = 0) (h₂ : s.2 ⬝ᵥ t.2 = 0)
    (f : Param r × Param r → V) (hf : Pleasant f := by fun_prop) :
    avg (gauss (Col r m)) (fun w ↦ f (eval w s, eval w t)) =
      avg (gauss (Param r)) (fun z ↦ avg (gauss (Param r)) (fun u ↦
        f ((Real.sqrt (s.1 ⬝ᵥ s.1) • z.1, Real.sqrt (s.2 ⬝ᵥ s.2) • z.2),
           (Real.sqrt (t.1 ⬝ᵥ t.1) • u.1, Real.sqrt (t.2 ⬝ᵥ t.2) • u.2)))) := by
  refine (prod_congr
    (fun x : Fin m → Half r ↦ (∑ i, s.1 i • x i, ∑ i, t.1 i • x i))
    (fun x : Param r ↦ (Real.sqrt (s.1 ⬝ᵥ s.1) • x.1, Real.sqrt (t.1 ⬝ᵥ t.1) • x.2))
    (fun x : Fin m → Half r ↦ (∑ i, s.2 i • x i, ∑ i, t.2 i • x i))
    (fun x : Param r ↦ (Real.sqrt (s.2 ⬝ᵥ s.2) • x.1, Real.sqrt (t.2 ⬝ᵥ t.2) • x.2))
    (avg_mix_pair h₁) (avg_mix_pair h₂)
    (fun x ↦ f ((x.1.1,x.2.1),(x.1.2,x.2.2)))).trans ?_
  rw [← avg_comp preserving_exchange _ (by fun_prop)]
  exact gauss_fubini (by fun_prop)

@[expose] def snoc (w : Col r m) (z : Param r) : Col r (m+1) :=
  (Fin.snoc w.1 z.1, Fin.snoc w.2 z.2)

@[expose] def initCol (w : Col r (m+1)) : Col r m :=
  (fun i ↦ w.1 i.castSucc, fun i ↦ w.2 i.castSucc)

@[expose] def lastCol (w : Col r (m+1)) : Param r :=
  (w.1 (Fin.last m), w.2 (Fin.last m))

@[simp] theorem initCol_snoc (w : Col r m) (z : Param r) :
    initCol (snoc w z) = w := by simp [initCol,snoc]

@[simp] theorem lastCol_snoc (w : Col r m) (z : Param r) :
    lastCol (snoc w z) = z := by simp [lastCol,snoc]

@[simp] theorem snoc_initCol (w : Col r (m+1)) :
    snoc (initCol w) (lastCol w) = w := by
  apply Prod.ext <;> funext i <;>
    cases i using Fin.lastCases <;> simp [initCol,lastCol,snoc]

@[fun_prop] theorem pleasant_initCol : Pleasant (initCol : Col r (m+1) → _) := by
  unfold initCol; fun_prop

@[fun_prop] theorem pleasant_lastCol : Pleasant (lastCol : Col r (m+1) → _) := by
  unfold lastCol; fun_prop

@[fun_prop] theorem pleasant_snoc :
    Pleasant (fun x : Col r m × Param r ↦ snoc x.1 x.2) := by
  unfold snoc
  apply Pleasant.prodMk <;> apply Pleasant.pi <;> intro i <;>
    cases i using Fin.lastCases <;> simp <;> fun_prop

theorem eval_snoc (w : Col r m) (z : Param r) (s : Param m) (a b : ℝ) :
    eval (snoc w z) (Fin.snoc s.1 a, Fin.snoc s.2 b) =
      eval w s + (a • z.1,b • z.2) := by
  simp [eval,snoc,Fin.sum_univ_castSucc]

theorem snoc_preserving :
    MeasurePreserving (fun x ↦ snoc x.1 x.2) (gauss (Col r m × Param r))
      (gauss (Col r (m+1))) :=
  (preserving_snoc.prod preserving_snoc).comp preserving_exchange

theorem avg_snoc (f : Col r (m+1) → V) (hf : Pleasant f := by fun_prop) :
    avg (gauss (Col r (m+1))) f =
      avg (gauss (Col r m)) (fun w ↦
        avg (gauss (Param r)) (fun z ↦ f (snoc w z))) :=
  (avg_comp snoc_preserving f hf).symm.trans (gauss_fubini (by fun_prop))

end
end OAI.NumberTheory.BSD.RADCOM.Frames
