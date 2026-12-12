module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.ColumnBridge
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof

/-!
Cubic preservation of pole clearance and analyticity.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open CompositeHeights
open scoped Matrix.Norms.L2Operator

def way {R : Type} [Monoid R] (b : Bool) (u : Rˣ) : R := (if b then u⁻¹ else u).val

def Clean {X : Type} (a : ℂ) (m : ℕ) (v : ℂ → Matrix X X ℂ) : Prop :=
  Tendsto (fun z => (z-a)^m • v z) (𝓝[≠] a) (𝓝 0)

namespace Clean

variable {X : Type} {a : ℂ} {m n : ℕ} {v w : ℂ → Matrix X X ℂ}

lemma mono (h : Clean a m v) (l : m ≤ n) : Clean a n v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have t : Continuous (fun z => (z-a)^k) := by fun_prop
  simpa only [Clean,smul_zero,add_comm m k,pow_add,mul_smul] using
    (t.continuousAt.continuousWithinAt (x:=a) (s:={a}ᶜ)).tendsto.smul h

lemma const (pos : 0 < m) (b : Matrix X X ℂ) : Clean a m (fun _ => b) := by
  have c : Continuous (fun z => (z-a)^m • b) := by fun_prop
  simpa [Clean,pos.ne'] using (c.continuousAt.continuousWithinAt (x:=a) (s:={a}ᶜ)).tendsto

lemma add (h : Clean a m v) (g : Clean a m w) : Clean a m (fun z => v z + w z) := by
  simpa [Clean,smul_add] using Tendsto.add h g

lemma sub (h : Clean a m v) (g : Clean a m w) : Clean a m (fun z => v z - w z) := by
  simpa [Clean,smul_sub] using Tendsto.sub h g

lemma mul [Fintype X] (h : Clean a m v) (g : Clean a n w) :
    Clean a (m+n) (fun z => v z * w z) := by
  have p := Tendsto.mul h g
  simp only [smul_mul_assoc,zero_mul] at p
  simpa only [Clean,pow_add,mul_smul,mul_smul_comm] using p

end Clean

section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
local notation "M" => Matrix (X × Y) (X × Y) ℂ
local notation "M2" => Matrix (X × Bool × Y) (X × Bool × Y) ℂ
variable {a : ℂ} {n : ℕ} {v w r s : ℂ → Matrix (X × Y) (X × Y) ℂ}

private def stackCL : ((M × M) × (M × M)) →L[ℂ] M2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => stack x.1.1 x.1.2 x.2.1 x.2.2
    map_add' := fun _ _ => (stack_add ..).symm
    map_smul' := by
      intro _ _
      ext ⟨_,i,_⟩ ⟨_,j,_⟩
      cases i <;> cases j <;> rfl }

omit [DecidableEq X] [DecidableEq Y] in
private lemma Clean.stacked (h : Clean a n v) (g : Clean a n w)
    (i : Clean a n r) (j : Clean a n s) :
    Clean a n (fun z => stack (v z) (w z) (r z) (s z)) := by
  have u : Tendsto (fun z => (z-a)^n • ((v z,w z),(r z,s z))) (𝓝[≠] a) (𝓝 0) :=
    (Tendsto.prodMk_nhds h g).prodMk_nhds (Tendsto.prodMk_nhds i j)
  have t := (stackCL.continuous.tendsto _).comp u
  simp only [Function.comp_def,map_smul,map_zero] at t
  exact t

lemma Clean.double (h : Clean a n v) (g : Clean a n w) (pos : 0 < n) (b : Bool) :
    Clean a (3*n) (fun z => way b (double (v z) (w z))) := by
  have c := Clean.const (a:=a) (m:=3*n) (by omega) (1 : M)
  have p := ((h.mul g).mono (by omega)).sub c
  have q := c.sub ((g.mul h).mono (by omega))
  have t : Clean a (3*n) _ :=
    ((h.add h).mono (by omega)).sub (((h.mul g).mul h).mono (by omega))
  cases b
  · simp only [way,Bool.false_eq_true,↓reduceIte,double_eq]
    exact t.stacked p q (g.mono (by omega))
  simp only [way,↓reduceIte,double_inv_eq]
  exact (g.mono (by omega)).stacked q p t

private lemma stack_an (h : AnalyticAt ℂ v a) (g : AnalyticAt ℂ w a)
    (i : AnalyticAt ℂ r a) (j : AnalyticAt ℂ s a) :
    AnalyticAt ℂ (fun z => stack (v z) (w z) (r z) (s z)) a :=
  ((stackCL (X:=X) (Y:=Y)).analyticAt _).comp ((h.prod g).prod (i.prod j))

lemma double_an (h : AnalyticAt ℂ v a) (g : AnalyticAt ℂ w a) (b : Bool) :
    AnalyticAt ℂ (fun z => way b (double (v z) (w z))) a := by
  have c : AnalyticAt ℂ (fun _ => 1 : ℂ → M) a := analyticAt_const
  have p := (h.mul g).sub c
  have q := c.sub (g.mul h)
  have t := (h.add h).sub ((h.mul g).mul h)
  cases b
  · simp only [way,Bool.false_eq_true,↓reduceIte,double_eq]
    exact stack_an t p q g
  simp only [way,↓reduceIte,double_inv_eq]
  exact stack_an g q p t

lemma double_move (A B A' B' P : M) (h : P * A = A' * P) (g : P * B = B' * P) (b) :
    stack P 0 0 P * way b (double A B) = way b (double A' B') * stack P 0 0 P := by
  have e := double_intertwine h.symm g.symm
  cases b
  · exact e.symm
  simp only [way,↓reduceIte]
  rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc,e,mul_assoc,Units.mul_inv,mul_one]

end

lemma clean_of_clears {L : TensorBand} {m : ℕ} {a : ℂ} {f : ℂ → MatrixFamily L} {l i d}
    (h : Clears m a f l i d) : Clean a m (fun z => f z l i d) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_smul,norm_pow,← dist_eq_norm]
  exact h

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
