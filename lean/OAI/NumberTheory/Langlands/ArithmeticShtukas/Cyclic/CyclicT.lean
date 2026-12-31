module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Term
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Reynolds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ShiftGauge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cyclic operators
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-! Coefficient independence principle. -/

section Dinatural

open LatticeModifications Step

universe u
variable {n : ℕ} {E : Type} (O : Coordinate n E) (θ : Equiv.Perm E)
    {A : Word n E} {Y : Type u} [AddCommGroup Y] [Module ℂ Y]

/-- Slide (dinaturality) condition for a family of operations on terms. -/
@[expose] public def Dinatural (t : ∀ W, Mat (loopWord θ W) A ℂ →ₗ[ℂ] Y) : Prop :=
  ∀ {B C} (u : Mat B C ℂ), Intertwines u →
    ∀ f : Mat (relabel θ C ++ dual B) A ℂ,
      t B (f * tensor (rename θ u) (1 : Mat (dual B) (dual B) ℂ)) =
        t C (f * tensor (1 : Mat (relabel θ C) (relabel θ C) ℂ) (dualMat u))

variable (t : ∀ W, Mat (loopWord θ W) A ℂ →ₗ[ℂ] ℂ)

/-- Read the loop index of a matrix column as a pair of indices. -/
private def reshaped (m : ∀ W, Mat A (loopWord θ W) ℂ) (a : Idxs A) (W : Word n E) :
    Mat W W ℂ :=
  Matrix.of fun i j => m W (Idxs.rename θ W i ⊕ₜ Idxs.dual W j) a

private lemma reshaped_natural (h : Dinatural θ t)
    (m : ∀ W, Mat A (loopWord θ W) ℂ) (hm : ∀ W f, t W f = (m W * f).trace)
    (a : Idxs A) :
    Natural allMaps (reshaped θ m a) := by
  intro B C u hu
  let l := tensor (rename θ u) (1 : Mat (dual B) (dual B) ℂ)
  let r := tensor (1 : Mat (relabel θ C) (relabel θ C) ℂ) (dualMat u)
  have e : l * m B = r * m C := by
    apply eq_of_trace
    intro f
    have he : t B (f * l) = t C (f * r) := h u hu f
    rwa [hm, hm, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
        ← Matrix.mul_assoc (m C), Matrix.trace_mul_cycle (m C)] at he
  ext i j
  have hij := Matrix.ext_iff.mpr e (Idxs.rename θ C i ⊕ₜ Idxs.dual B j) a
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_join, sum_join,
    ← (Idxs.rename θ B).sum_comp] at hij
  simp [l, r, tensor_apply, rename_apply, Matrix.one_apply] at hij
  rw [← (Idxs.dual C).sum_comp] at hij
  simp only [dualMat_apply] at hij
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ hij.symm
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def readEntries (ℓ : Idxs A → (O →ₗ[ℂ] ℂ)) : Vec A O →ₗ[ℂ] ℂ where
  toFun v := ∑ a, ℓ a (v a Idxs.empty)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

variable [NeZero n]

private lemma scalar_lift (h : Dinatural θ t) :
    ∃ L : Vec A O →ₗ[ℂ] ℂ, ∀ W f, t W f = L (term O θ W f) := by
  choose m hm using fun W => exists_trace (t W)
  choose ℓ hℓ using fun a =>
    natural_functional allKit O ⟨_, reshaped_natural θ t h m hm a⟩
  refine ⟨readEntries O ℓ, ?_⟩
  have hcoeff W a k : m W k a = ℓ a (coeff θ W O.x k Idxs.empty) := by
    obtain ⟨i, j, rfl⟩ := split k
    obtain ⟨_, rfl⟩ := (Idxs.rename θ W).surjective i
    obtain ⟨_, rfl⟩ := (Idxs.dual W).surjective j
    rw [coeff_apply]
    exact hℓ a W _ _
  intro W f
  rw [hm, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply, term_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [extend_apply, ← Algebra.smul_def, map_smul, hcoeff]; rfl

/-- A dinatural operation depends only on the value of the indicated term. -/
public lemma dinatural_lift (t : ∀ W, Mat (loopWord θ W) A ℂ →ₗ[ℂ] Y)
    (h : Dinatural θ t) :
    ∃ L : Vec A O →ₗ[ℂ] Y, ∀ W f, L (term O θ W f) = t W f := by
  choose L hL using fun φ : Module.Dual ℂ Y =>
    scalar_lift O θ (fun W => φ.comp (t W)) (by
      intro B C u hu f; exact congrArg φ (h u hu f))
  let inc : Y →ₗ[ℂ] (Module.Dual ℂ Y → ℂ) := LinearMap.pi (fun φ => φ)
  have inj : Function.Injective inc := by
    intro x y hxy
    apply (Module.Free.chooseBasis ℂ Y).eval_injective
    exact LinearMap.ext (fun φ => congrFun hxy φ)
  obtain ⟨g, hg⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨g.comp (LinearMap.pi L), fun W f => ?_⟩
  have e : LinearMap.pi L (term O θ W f) = inc (t W f) :=
    funext fun φ => (hL φ W f).symm
  rw [LinearMap.comp_apply, e]
  exact LinearMap.congr_fun hg _

end Dinatural

/-! Construction of the operators of cyc:coeffrule. -/

section CyclicT

open LatticeModifications Step

namespace Cycles

universe u
variable {n : ℕ} {E : Type} {θ : Equiv.Perm E}
    (S : Cycles.{u} n E θ)
    {A B C : Word n E}

public lemma act_mul_apply {f : Mat B C ℂ} {g : Mat A B ℂ}
    (hf : Intertwines f) (hg : Intertwines g) (x) :
    S.act (f * g) x = S.act f (S.act g x) := by rw [S.act_mul hf hg]; rfl

/-- Cup followed by rotation. -/
@[expose] public def orbit (W) : S.space [] →ₗ[ℂ] S.space (loopWord θ W) :=
  (S.rotate (dual W) W).comp (S.act (cup W))

private lemma orbit_slide (u : Mat B C ℂ) (hu : Intertwines u) (x) :
    S.act (tensor (rename θ u) (1 : Mat (dual B) (dual B) ℂ)) (S.orbit B x) =
    S.act (tensor (1 : Mat (relabel θ C) (relabel θ C) ℂ) (dualMat u)) (S.orbit C x) := by
  simp only [orbit, LinearMap.comp_apply]
  rw [← S.rotate_tensor intertwines_one hu,
    ← S.act_mul_apply (intertwines_one.tensor hu) intertwines_cup, slide,
    S.act_mul_apply (hu.dualMat.tensor intertwines_one) intertwines_cup,
    S.rotate_tensor hu.dualMat intertwines_one, rename_one]

variable [NeZero n]

private def raw (A W : Word n E) :
    Mat (loopWord θ W) A ℂ →ₗ[ℂ] S.space [] →ₗ[ℂ] S.space A where
  toFun f := (S.act (average f)).comp (S.orbit W)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma raw_ok : Dinatural θ (S.raw A) := by
  intro B C u hu f
  have l := (hu.rename θ).tensor (intertwines_one (A := dual B))
  have r := (intertwines_one (A := relabel θ C)).tensor hu.dualMat
  ext x
  simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  rw [average_mul_right _ l, average_mul_right _ r,
    S.act_mul_apply (intertwines_average _) l, S.act_mul_apply (intertwines_average _) r,
    S.orbit_slide u hu]

variable (O : Coordinate n E)

/-- Operators on vectors of regular functions. -/
public def T (S : Cycles.{u} n E θ) (O : Coordinate n E) (A) :
    Vec A O →ₗ[ℂ] S.space [] →ₗ[ℂ] S.space A :=
  (dinatural_lift O θ (S.raw A) S.raw_ok).choose

public lemma T_term (W) (f : Mat (loopWord θ W) A ℂ) (x) :
    S.T O A (term O θ W f) x = S.act (average f) (S.orbit W x) :=
  LinearMap.congr_fun ((dinatural_lift O θ (S.raw A) S.raw_ok).choose_spec W f) x

public lemma T_term' {W} {f : Mat (loopWord θ W) A ℂ} (hf : Intertwines f) (x) :
    S.T O A (term O θ W f) x = S.act f (S.orbit W x) := by
  rw [T_term, hf.average]

public lemma T_mul {f : Mat A B ℂ} (hf : Intertwines f) (u : Vec A O) (x) :
    S.T O B (extend O f * u) x = S.act f (S.T O A u x) := by
  induction u using term_induction O θ with
  | add u v hu hv =>
    simp [Matrix.mul_add, hu, hv]
  | terms W g =>
    have e : extend O f * term O θ W g = term O θ W (f * g) := by
      rw [term_apply, term_apply, extend_mul, Matrix.mul_assoc]
    rw [e, T_term, average_mul_left hf, S.act_mul_apply hf (intertwines_average g), T_term]

omit [NeZero n] in
private lemma cup_empty : cup [] = (1 : Vec ([] : Word n E) ℂ) := by
  apply vec_ext (A := [])
  intro i
  rw [Matrix.one_apply, ite_eq_left (Idxs.eq_empty i)]
  have h := cup_apply (R := ℂ) (A := ([] : Word n E)) Idxs.empty Idxs.empty Idxs.empty
  rw [ite_eq_left rfl] at h
  have e : i = Idxs.dual [] Idxs.empty ⊕ₜ Idxs.empty :=
    (Idxs.eq_empty i).trans (Idxs.eq_empty _).symm
  exact e.symm ▸ h

omit [NeZero n] in
public lemma orbit_empty (x) : S.orbit [] x = x := by
  change S.rotate [] [] ((S.act (B := []) _) x) = _
  erw [S.law.rotate_nil, cup_empty, S.act_one]
  rfl

public lemma T_one (x) : S.T O [] 1 x = x := by
  have e : term O θ [] (1 : Mat [] [] ℂ) = (1 : Vec [] O) := by
    erw [term_apply, extend_one, coeff_empty, Matrix.one_mul]
  erw [← e, T_term' (W := []) S O intertwines_one, S.act_one, orbit_empty]

end Cycles

end CyclicT

/-! Utilities for reducing checks on operators to terms with intertwiners. -/

section TInvariant

open LatticeModifications Step
namespace Cycles

universe u
variable {n : ℕ} {E : Type} {θ : Equiv.Perm E} [NeZero n]
    (S : Cycles.{u} n E θ) (O : Coordinate n E) {A B : Word n E}

public lemma T_gauge (g) (u : Vec A O) :
    S.T O A (gauge O θ g u) = S.T O A u := by
  induction u using term_induction O θ with
  | add _ _ h k => rw [gauge_add, map_add, map_add, h, k]
  | terms W f =>
    ext x
    rw [gauge_term, T_term, average_invariant, T_term]

private lemma T_reduce (H : Vec A O →ₗ[ℂ] Vec B O)
    (hH : ∀ g u, H (gauge O θ g u) = gauge O θ g (H u))
    (W) (f : Mat (loopWord θ W) A ℂ) :
    S.T O B (H (term O θ W f)) = S.T O B (H (term O θ W (average f))) := by
  let L := S.T O B ∘ₗ H ∘ₗ term O θ W
  have h : ∀ g f, L (rho A g * f * rho _ g⁻¹) = L f := by
    intro g f
    simp only [L, LinearMap.comp_apply, ← gauge_term, hH, T_gauge]
  exact (invariant_average L h f).symm

public lemma T_turn_reduce (W) (f : Mat (loopWord θ W) (A ++ B) ℂ) :
    S.T O _ (turn θ A B O.x * term O θ W f) =
      S.T O _ (turn θ A B O.x * term O θ W (average f)) := by
  let H : Vec (A ++ B) O →ₗ[ℂ] Vec (relabel θ B ++ A) O := {
    toFun v := turn θ A B O.x * v
    map_add' := Matrix.mul_add _
    map_smul' c v := Matrix.mul_smul _ _ _
  }
  exact S.T_reduce O H (fun g u => (gauge_turn O θ g u).symm) W f

public lemma T_smul_reduce {a : O} (ha : O.Invariant θ a)
    (W) (f : Mat (loopWord θ W) A ℂ) :
    S.T O _ (a • term O θ W f) =
      S.T O _ (a • term O θ W (average f)) := by
  refine S.T_reduce O (a • LinearMap.id) ?_ W f
  intro g u
  change a • gauge O θ g u = gauge O θ g (a • u)
  rw [gauge_smul, invariant_fixed O θ g ha]

end Cycles

end TInvariant

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
