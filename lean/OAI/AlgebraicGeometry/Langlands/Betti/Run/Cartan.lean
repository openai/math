module

public import OAI.AlgebraicGeometry.Langlands.Betti.Delta
public import OAI.AlgebraicGeometry.Langlands.Betti.Run.Sweep
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! Constant-vector Cartan formula, and a primitive along a translation. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Run

open scoped ContDiff
open Blade

variable {m n : ℕ}

def test (v : V n) : Module.Dual ℂ (Cot n) where
  toFun u := u v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def insertVector (v : V n) : Blade n →ₗ[ℂ] Blade n :=
  CliffordAlgebra.contractLeft (Q := 0) (test v)

lemma insertVector_one (v : V n) : insertVector v 1 = 0 :=
  CliffordAlgebra.contractLeft_one (Q := 0) (d := test v)

lemma insertVector_cov_mul (v : V n) (u : Cot n) (b : Blade n) :
    insertVector v (cov u * b) = u v • b - cov u * insertVector v b :=
  CliffordAlgebra.contractLeft_ι_mul (Q := 0) (d := test v) u b

lemma insertVector_pull (v : V n) (L : V n →L[ℝ] V m) (a : Blade m) :
    insertVector v (pull L a) = pull L (insertVector (L v) a) := by
  induction a using Blade.induction with
  | one => rw [map_one, insertVector_one, insertVector_one, map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | smul r a ha => rw [map_smul,map_smul,ha,map_smul,map_smul]
  | cov u a ha =>
    rw [map_mul,pull_cov,insertVector_cov_mul,ha,insertVector_cov_mul,
      map_sub,map_smul,map_mul,pull_cov]
    rfl

variable {v x : V n} {f : V n → Blade n}

lemma cartan (v : V n) (hf : ContDiffAt ℝ ∞ f x) :
    insertVector v (δ .id f x) + δ .id (fun y => insertVector v (f y)) x =
      fderiv ℝ f x v := by
  rw [δ, δ, map_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [← vec.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pd (vec i) (fun y => insertVector v (f y)) x = insertVector v (pd (vec i) f x) :=
    pd_lin _ ((insertVector v).restrictScalars ℝ) hf
  rw [h, LinearMap.id_apply, insertVector_cov_mul, sub_add_cancel, dual_apply,
    map_smul, Complex.coe_smul]
  rfl

def symbol (n : ℕ) : (V n →L[ℝ] Blade n) →ₗ[ℝ] Blade n where
  toFun D := ∑ i, cov (dual i) * D (vec i)
  map_add' _ _ := by simp only [add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [smul_apply, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]

lemma d_sweep (h : OnTrack v f x) :
    δ .id (sweep v f) x = sweep v (δ .id f) x := by
  change symbol n (fderiv ℝ (sweep v f) x) = _
  rw [h.hasFDerivAt.fderiv]
  exact (h.deriv.natural (symbol n).toContinuousLinearMap).symm

def shadow (v : V n) (f : V n → Blade n) (x : V n) :=
  insertVector v (sweep v f x)

lemma shadow_cd (h : OnTrack v f x) :
    ContDiffAt ℝ ∞ (shadow v f) x :=
  cdLinC (insertVector v) h.smooth

lemma d_shadow (h : OnTrack v f x)
    (c : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → δ .id f (x + t • v) = 0) :
    δ .id (shadow v f) x = f (x + v) - f x := by
  have k := cartan v h.smooth
  rw [d_sweep h, sweep_zero c, map_zero, zero_add, h.along] at k
  exact k

lemma shadow_pull {w y : V m} (L : V n →L[ℝ] V m) (h : L v = w) {g : V m → Blade m}
    (hy : OnTrack w g y)
    (c : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      f (x + t • v) = pull L (g (y + t • w))) :
    shadow v f x = pull L (shadow w g y) := by
  have s : sweep v f x = pull L (sweep w g y) :=
    (sweep_congr (g := (pull L) ∘ g) c).trans
      (hy.natural ((pull L).toLinearMap.restrictScalars ℝ).toContinuousLinearMap)
  rw [shadow,s,insertVector_pull,h,shadow]

end OAI.AlgebraicGeometry.Langlands.Betti.Run
