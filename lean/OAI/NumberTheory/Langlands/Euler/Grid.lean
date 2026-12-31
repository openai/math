module

public import OAI.NumberTheory.Langlands.Euler.Degree
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Interpolation of Euler polynomials

For measurements extended to continuous price variables, interpolate from evaluations
on finite tensor grids.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial

variable {k σ : Type*}

/-- Indices of a tensor grid for degree bounds `d`. -/
abbrev BoxPt (d : σ → ℕ) := ∀ i, Fin (d i + 1)

section Semiring
variable (k) [CommSemiring k]

/-- Polynomial space with given coordinate degree bounds. -/
def subbox (d : σ → ℕ) : Submodule k (MvPolynomial σ k) :=
  restrictSupport k {m | ∀ i, m i ≤ d i}

variable {k} {d : σ → ℕ}

lemma mem_subbox {p : MvPolynomial σ k} :
    p ∈ subbox k d ↔ ∀ i, p.degreeOf i ≤ d i := by
  rw [subbox, mem_restrictSupport_iff]
  simp only [degreeOf_le_iff]
  exact ⟨fun h i m hm ↦ h hm i, fun h m hm i ↦ h i m hm⟩

lemma mem_subbox_of_totalDegree {n : ℕ} {p : MvPolynomial σ k} (hp : p.totalDegree ≤ n) :
    p ∈ subbox k (fun _ ↦ n) :=
  mem_subbox.mpr fun i ↦ (degreeOf_le_totalDegree p i).trans hp

lemma totalDegree_of_mem_subbox [Fintype σ] {p : MvPolynomial σ k}
    (hp : p ∈ subbox k d) : p.totalDegree ≤ ∑ i, d i := by
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_le_sum fun i _ ↦ degreeOf_le_iff.mp (mem_subbox.mp hp i) m hm

variable [Finite σ]

def boxIndices (d : σ → ℕ) :
    {m : σ →₀ ℕ | ∀ i, m i ≤ d i} ≃ BoxPt d where
  toFun m i := ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ a i), fun i ↦ Nat.le_of_lt_succ (a i).2⟩
  left_inv m := by ext; rfl
  right_inv a := rfl

def boxBasis (k : Type*) [CommSemiring k] (d : σ → ℕ) :
    Module.Basis (BoxPt d) k (subbox k d) :=
  (basisRestrictSupport k _).reindex (boxIndices d)

instance : Module.Finite k (subbox k d) :=
  Module.Finite.of_basis (boxBasis k d)

end Semiring

variable [Field k] {d : σ → ℕ}
variable {α : σ → Type*}

section Separate
variable [DecidableEq σ]

/-- Separately polynomial on a product; `ι i` picks out the tested coordinate values. -/
def Separate (d : σ → ℕ) (ι : ∀ i, α i → k) (f : (∀ i, α i) → k) : Prop :=
  ∀ (i : σ) (x : ∀ i, α i), ∃ p : Polynomial k, p.natDegree ≤ d i ∧
    ∀ t, f (Function.update x i t) = p.eval (ι i t)

lemma separate_eval (ι : ∀ i, α i → k) {p : MvPolynomial σ k} (hp : p ∈ subbox k d) :
    Separate d ι (fun x ↦ eval (fun i ↦ ι i (x i)) p) := by
  intro i x
  let y := Function.update (fun j ↦ ι j (x j)) i 0
  refine ⟨line y (axis i) p, (natDegree_line_axis_le ..).trans (mem_subbox.mp hp i), fun t ↦ ?_⟩
  rw [eval_line]
  refine congrArg (eval · p) ?_
  ext j
  obtain rfl | h := eq_or_ne j i
  · simp [y, axis_eq_single]
  · simp [y, axis_eq_single, h]

lemma univar_ext_grid {p q : Polynomial k} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) {x : Fin (n + 1) → k} (hx : Function.Injective x)
    (h : ∀ j, p.eval (x j) = q.eval (x j)) : p = q := by
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hx h ?_
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (max_le hp hq)

theorem Separate.ext [Finite σ] {ι : ∀ i, α i → k} {f g : (∀ i, α i) → k}
    (hf : Separate d ι f) (hg : Separate d ι g)
    (x : ∀ i, Fin (d i + 1) → α i) (hx : ∀ i, Function.Injective (ι i ∘ x i))
    (h : ∀ j : BoxPt d, f (fun i ↦ x i (j i)) = g (fun i ↦ x i (j i))) : f = g := by
  have aux (s : Finset σ) (y : ∀ i, α i) (hy : ∀ i ∉ s, y i ∈ Set.range (x i)) :
      f y = g y := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      choose j hj using fun i ↦ hy i (Finset.notMem_empty _)
      rw [← _root_.funext hj]
      exact h j
    | @insert i s _ ih =>
      obtain ⟨p, hp, ep⟩ := hf i y
      obtain ⟨q, hq, eq⟩ := hg i y
      have he : p = q := by
        refine univar_ext_grid hp hq (hx i) (fun r ↦ ?_)
        rw [Function.comp_apply, ← ep, ← eq]
        apply ih
        intro j hj
        obtain rfl | hji := eq_or_ne j i
        · rw [Function.update_self]
          exact Set.mem_range_self _
        · rw [Function.update_of_ne hji]
          exact hy j (by simp [hji, hj])
      subst q
      simpa using (ep (y i)).trans (eq (y i)).symm
  let := Fintype.ofFinite σ
  exact _root_.funext fun y ↦ aux Finset.univ y (by simp)

end Separate

variable [Finite σ] [Infinite k] {x : ∀ i, Fin (d i + 1) → k}

theorem ext_grid {p q : MvPolynomial σ k} (hp : p ∈ subbox k d) (hq : q ∈ subbox k d)
    (hx : ∀ i, Function.Injective (x i))
    (h : ∀ j : BoxPt d, eval (fun i ↦ x i (j i)) p = eval (fun i ↦ x i (j i)) q) :
    p = q := by
  classical
  have e := (separate_eval (fun _ ↦ id) hp).ext (separate_eval _ hq) x hx h
  exact MvPolynomial.funext (congrFun e)

def boxEval (d : σ → ℕ) (x : ∀ i, Fin (d i + 1) → k) :
    subbox k d →ₗ[k] (BoxPt d → k) :=
  LinearMap.pi fun j ↦ (aeval (fun i ↦ x i (j i))).toLinearMap.comp (subbox k d).subtype

omit [Finite σ] [Infinite k] in
lemma boxEval_apply (p : subbox k d) (j : BoxPt d) :
    boxEval d x p j = eval (fun i ↦ x i (j i)) p := by
  rw [← aeval_eq_eval]
  rfl

lemma boxEval_bijective (hx : ∀ i, Function.Injective (x i)) :
    Function.Bijective (boxEval d x) := by
  have hi : Function.Injective (boxEval d x) := by
    intro p q hpq
    refine Subtype.ext (ext_grid p.2 q.2 hx (fun j ↦ ?_))
    rw [← boxEval_apply, ← boxEval_apply, hpq]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (boxBasis k d).equivFun.finrank_eq).mp hi⟩

open Classical in
def boxInterp (d : σ → ℕ) (x : ∀ i, Fin (d i + 1) → k) :
    (BoxPt d → k) →ₗ[k] subbox k d :=
  if h : Function.Bijective (boxEval d x)
  then (LinearEquiv.ofBijective _ h).symm.toLinearMap else 0

/-- Tensor-grid polynomial interpolation. -/
def interp (d : σ → ℕ) (x : ∀ i, Fin (d i + 1) → k) :
    (BoxPt d → k) →ₗ[k] MvPolynomial σ k :=
  (subbox k d).subtype.comp (boxInterp d x)

omit [Finite σ] [Infinite k] in
lemma interp_mem (d : σ → ℕ) (x : ∀ i, Fin (d i + 1) → k) (f : BoxPt d → k) :
    interp d x f ∈ subbox k d :=
  (boxInterp d x f).2

lemma eval_interp (hx : ∀ i, Function.Injective (x i)) (f : BoxPt d → k) (j : BoxPt d) :
    eval (fun i ↦ x i (j i)) (interp d x f) = f j := by
  change eval _ (boxInterp d x f : MvPolynomial σ k) = _
  rw [← boxEval_apply, boxInterp, dite_eq_left (boxEval_bijective hx)]
  exact congrFun ((LinearEquiv.ofBijective _ (boxEval_bijective hx)).apply_symm_apply f) j

lemma interp_eval (hx : ∀ i, Function.Injective (x i))
    {p : MvPolynomial σ k} (hp : p ∈ subbox k d) :
    interp d x (fun j ↦ eval (fun i ↦ x i (j i)) p) = p :=
  ext_grid (interp_mem ..) hp hx fun j ↦ eval_interp hx _ j

/-- Separate polynomiality implies polynomiality on a product; any tensor grid
reconstructs the polynomial. -/
theorem Separate.eval_interp [DecidableEq σ] {ι : ∀ i, α i → k} {f : (∀ i, α i) → k}
    (hf : Separate d ι f) (x : ∀ i, Fin (d i + 1) → α i)
    (hx : ∀ i, Function.Injective (ι i ∘ x i)) (y : ∀ i, α i) :
    eval (fun i ↦ ι i (y i))
      (interp d (fun i ↦ ι i ∘ x i) (fun j ↦ f (fun i ↦ x i (j i)))) = f y := by
  exact congrFun ((separate_eval ι (interp_mem d (fun i ↦ ι i ∘ x i)
    (fun j ↦ f (fun i ↦ x i (j i))))).ext hf x hx (Euler.eval_interp hx _)) y

section NatGrid
omit [Infinite k]

/-- Interpolate from nonnegative integer samples `0, …, d i` in each coordinate. -/
def natInterp (d : σ → ℕ) : (BoxPt d → k) →ₗ[k] MvPolynomial σ k :=
  interp d fun _ j ↦ ((j : ℕ) : k)

omit [Finite σ] in
lemma natInterp_mem (d : σ → ℕ) (f : BoxPt d → k) :
    natInterp d f ∈ subbox k d :=
  interp_mem ..

variable [CharZero k]

lemma finCast_injective (n : ℕ) : Function.Injective (fun i : Fin n ↦ ((i : ℕ) : k)) :=
  Nat.cast_injective.comp Fin.val_injective

lemma eval_natInterp (d : σ → ℕ) (f : BoxPt d → k) (j : BoxPt d) :
    eval (fun i ↦ (((j i) : ℕ) : k)) (natInterp d f) = f j :=
  eval_interp (fun i ↦ finCast_injective (d i + 1)) f j

lemma natInterp_eval {p : MvPolynomial σ k} (hp : p ∈ subbox k d) :
    natInterp d (fun j ↦ eval (fun i ↦ (((j i) : ℕ) : k)) p) = p :=
  interp_eval (fun i ↦ finCast_injective (d i + 1)) hp

lemma ext_natGrid {p q : MvPolynomial σ k} (hp : p ∈ subbox k d) (hq : q ∈ subbox k d)
    (h : ∀ j : BoxPt d, eval (fun i ↦ (((j i) : ℕ) : k)) p =
      eval (fun i ↦ (((j i) : ℕ) : k)) q) : p = q :=
  ext_grid hp hq (fun i ↦ finCast_injective (d i + 1)) h

end NatGrid

end OAI.NumberTheory.Langlands.Euler
