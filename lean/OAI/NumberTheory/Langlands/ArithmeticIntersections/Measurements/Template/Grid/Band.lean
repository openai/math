module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Polynomial

/-!
# Filtered codes and tensor-valued lifting

We use evaluation codes on packet positions filtered by additive degree.
This file gives elementary rules including substitution into a polynomial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open Oscillator

variable {K Ω : Type} [Field K]

structure Grid (K Ω : Type) [Field K] where
  band : ℕ → Submodule K (Ω → K)
  mono : Monotone band
  const (n) (v : K) : (fun _ => v) ∈ band n
  mul {n m f g} : f ∈ band n → g ∈ band m → (fun i => f i * g i) ∈ band (n + m)

namespace Grid

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

/-- A band-limited signal, vector-valued. -/
inductive Band (g : Grid K Ω) (n : ℕ) : (Ω → V) → Prop
  | gen {f} (h : f ∈ g.band n) (v : V) : Band g n (fun i => f i • v)
  | add {f f'} : Band g n f → Band g n f' → Band g n (fun i => f i + f' i)

variable {g : Grid K Ω} {n m : ℕ} {f : Ω → V}

lemma Band.mono (h : g.Band n f) (l : n ≤ m) : g.Band m f := by
  induction h with
  | gen h v => exact .gen (g.mono l h) v
  | add _ _ a b => exact .add a b

lemma Band.const (v : V) : g.Band n (fun _ => v) := by
  simpa using Band.gen (g.const n 1) v

lemma Band.sum {I : Type} {s : Finset I} {F : I → Ω → V}
    (h : ∀ i ∈ s, g.Band n (F i)) : g.Band n (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h _ (by simp)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

lemma Band.map (h : g.Band n f) (u : V →ₗ[K] W) : g.Band n (fun i => u (f i)) := by
  induction h with
  | gen h v => simpa only [map_smul] using Band.gen h (u v)
  | add _ _ a b => simpa only [map_add] using Band.add a b

lemma Band.smul {c} (h : c ∈ g.band m) (k : g.Band n f) :
    g.Band (m + n) (fun i => c i • f i) := by
  induction k with
  | gen k v => simpa only [mul_smul] using Band.gen (g.mul h k) v
  | add _ _ a b => simpa only [smul_add] using Band.add a b

variable {A : Type} [CommRing A] [Algebra K A]

lemma Band.mul {x y : Ω → A} (h : g.Band m x) (k : g.Band n y) :
    g.Band (m + n) (fun i => x i * y i) := by
  induction h with
  | gen h v =>
    simp only [smul_mul_assoc]
    exact Band.smul h (k.map (LinearMap.mulLeft K v))
  | add _ _ a b => simpa only [add_mul] using Band.add a b

lemma Band.pow {x : Ω → A} (h : g.Band m x) (d : ℕ) :
    g.Band (m * d) (fun i => x i ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact .const _
  | succ d ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul h

lemma Band.prod {I : Type} {s : Finset I} {d : I → ℕ} {F : I → Ω → A}
    (h : ∀ i ∈ s, g.Band (d i) (F i)) :
    g.Band (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact .mul (h _ (by simp)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

open MvPolynomial in
lemma Band.eval {I : Type} (P : MvPolynomial I K) {u : Ω → MvPolynomial I K →ₐ[K] A}
    (h : ∀ i, g.Band n (fun x => u x (X i))) :
    g.Band (n * P.totalDegree) (fun x => u x P) := by
  conv_rhs => ext x; rw [P.as_sum, map_sum]
  refine Band.sum (fun d hd => ?_)
  simp only [monomial_eq, map_mul, map_prod, map_pow, Finsupp.prod]
  simp only [← algebraMap_eq, AlgHom.commutes]
  refine (Band.mul (m := 0) (.const _) (.prod (d := fun i => n * d i)
    (fun i _ => (h i).pow (d i)))).mono ?_
  rw [zero_add, ← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (le_totalDegree hd)

end Grid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
