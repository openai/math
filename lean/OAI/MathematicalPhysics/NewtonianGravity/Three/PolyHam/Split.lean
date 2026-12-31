module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Change
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Splitting polynomial Hamiltonians into degrees

## Symplectic action on polynomial Hamiltonians (§CHwords)

* `PolyHam.push`: pushforward by a rational linear symplectic map. An
  action preserving the Poisson bracket. It has finite-dimensional orbits.
* `PolyHam.Split`: splits by degree and monomial with common coefficient
  space per degree. Implies invariance under the action; we will prove
  a strong converse.

We work in the canonical polynomial coordinates. The action also has
the same formula on normalized coefficients since it preserves degree.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam

open MvPolynomial

variable {d : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The action on Hamiltonians: pull back by the inverse symplectic matrix. -/
@[no_expose] def push (g : Sp d ℚ) : PolyHam d R →ₐ[R] PolyHam d R :=
  aeval (Sp.map (algebraMap ℚ _) g⁻¹ X)

variable (g : Sp d ℚ) (p : PolyHam d R)

theorem push_X (a : Axis d) :
    push g (X a : PolyHam d R) = Sp.map (algebraMap ℚ _) g⁻¹ X a :=
  aeval_X ..

theorem push_C (r : R) : push g (C r) = C r := aeval_C ..

theorem push_one : push 1 p = p :=
  have h : push 1 = AlgHom.id R (PolyHam d R) := algHom_ext fun a => by
    rw [push_X, inv_one, map_one, Sp.one_apply, AlgHom.id_apply]
  DFunLike.congr_fun h p

variable {S : Type*} [CommRing S] [Algebra ℚ S]

open Pairs (bracket castVec)

/-- Pushing through evaluation. -/
theorem apply_push_X (φ : PolyHam d R →+* S) (a : Axis d) :
    φ (push g (X a)) = Sp.map (algebraMap ℚ _) g⁻¹ (φ ∘ X) a := by
  rw [push_X]
  change castVec φ _ _ = Sp.map _ _ (castVec φ X) _
  rw [Subsingleton.elim (algebraMap ℚ S) (φ.comp (algebraMap ℚ _)),
    Sp.map_comp, Sp.map_castVec]

theorem push_mul (h : Sp d ℚ) (p : PolyHam d R) : push (g * h) p = push g (push h p) := by
  suffices @push d R _ _ (g * h) = (push g).comp (push h) from DFunLike.congr_fun this p
  refine algHom_ext fun a => ?_
  rw [push_X, mul_inv_rev, map_mul, Sp.mul_apply, AlgHom.comp_apply]
  have xv : (push g).toRingHom ∘ X =
      Sp.map (algebraMap ℚ (PolyHam d R)) g⁻¹ X := funext (push_X g)
  rw [← xv, ← apply_push_X]
  rfl

theorem push_inv_push : push g⁻¹ (push g p) = p := by
  rw [← push_mul, inv_mul_cancel, push_one]

theorem push_push_inv : push g (push g⁻¹ p) = p := by
  rw [← push_mul, mul_inv_cancel, push_one]

theorem push_smul (t : ℚ) : push g (t • p) = t • push g p :=
  map_rat_smul ..

theorem eval_push (φ : R →+* S) (z : Axis d → S) :
    eval₂Hom φ z (push g p) = eval₂Hom φ (Sp.map (algebraMap ℚ _) g⁻¹ z) p := by
  suffices (eval₂Hom φ z).comp (push g).toRingHom =
      eval₂Hom φ (Sp.map (algebraMap ℚ _) g⁻¹ z) from DFunLike.congr_fun this p
  apply ringHom_ext
  · intro a
    change eval₂Hom _ _ (push g _) = _
    rw [push_C, eval₂Hom_C, eval₂Hom_C]
  · intro a
    change eval₂Hom _ _ (push g _) = _
    rw [apply_push_X, eval₂Hom_X',
      show eval₂Hom φ z ∘ X = z from funext (eval₂Hom_X' _ _)]

theorem map_push (φ : R →+* S) : map φ (push g p) = push g (map φ p) := by
  suffices (map φ).comp (push g).toRingHom = (push g).toRingHom.comp (map φ) from
    DFunLike.congr_fun this p
  apply ringHom_ext
  · intro a
    change map φ (push g _) = push g (map φ _)
    rw [push_C, map_C, push_C]
  · intro a
    change map φ (push g _) = push g (map φ _)
    rw [apply_push_X, map_X, push_X, show map φ ∘ X = (X : Axis d → _) from funext (map_X _)]

/-! ### Preservation of the bracket -/

private theorem vec_ind {P : Pairs d ℚ → Prop} (x : Pairs d ℚ) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (t : ℚ) y, P y → P (t • y))
    (vec : ∀ a : Axis d, P a.vec) : P x := by
  rw [← Finset.univ_sum_single x]
  refine Finset.sum_induction _ P add zero (fun a _ => ?_)
  cases a with
  | inl i =>
    have h := smul (x (.inl i)) _ (vec (.inr i))
    rwa [Axis.vec, Axis.sign, ← Pi.single_smul', smul_eq_mul, mul_one] at h
  | inr i =>
    have h := smul (-x (.inr i)) _ (vec (.inl i))
    rwa [Axis.vec, Axis.sign, ← Pi.single_smul', smul_eq_mul, neg_mul_neg, mul_one] at h

private theorem vec_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f g : Pairs d ℚ →+ V) (h : ∀ a : Axis d, f a.vec = g a.vec) (x) :
    f x = g x := by
  induction x using vec_ind with
  | zero => rw [map_zero, map_zero]
  | add x y u v => rw [map_add, map_add, u, v]
  | smul t x u => rw [map_rat_smul, map_rat_smul, u]
  | vec a => exact h a

private def lin : Pairs d ℚ →+ PolyHam d R :=
  AddMonoidHom.mk' (fun x => bracket (castVec (algebraMap ℚ _) x) X) fun x y => by
    rw [Pairs.castVec_add, map_add, LinearMap.add_apply]

private theorem lin_vec (a : Axis d) : lin a.vec = (X a : PolyHam d R) := by
  change bracket (castVec _ _) _ = _
  rw [Pairs.castVec_vec, Pairs.bracket_vec_left]

private theorem push_X_lin (a : Axis d) :
    push g (X a : PolyHam d R) = lin (g a.vec) := by
  rw [push_X]
  change bracket (castVec _ ((g⁻¹)⁻¹ _)) _ = _
  rw [inv_inv]
  rfl

section
open Poisson
variable [Poisson R]

private theorem pb_C_lin (r : R) (x : Pairs d ℚ) : pb (C r) (lin x) = 0 := by
  refine vec_ext ((pbHom (C r)).comp lin) 0 (fun a => ?_) x
  change pb (C r) _ = 0
  rw [lin_vec, pb_C_X]

private theorem pb_lin (x y : Pairs d ℚ) :
    pb (lin x) (lin y) = algebraMap ℚ (PolyHam d R) (bracket x y) := by
  let P x y := pb (lin x) (lin y) = algebraMap ℚ (PolyHam d R) (bracket x y)
  have grow x (h : ∀ a : Axis d, P x a.vec) (y) : P x y :=
    vec_ext ((pbHom (lin x)).comp lin)
      ((algebraMap ℚ _).toAddMonoidHom.comp (bracket x).toAddMonoidHom) h y
  have swap x y (h : P y x) : P x y := by
    unfold P at *
    rw [← pb_skew, h, ← map_neg, Pairs.bracket_swap]
  refine grow x (fun a => swap _ _ (grow _ (fun b => ?_) x)) y
  unfold P
  rw [lin_vec, lin_vec, Pairs.bracket_vec_right, Axis.vec_apply, map_neg]
  split
  · subst b
    cases a with
    | inl => rw [pb_q, pderiv_X, Sum.swap_inl, Pi.single_eq_same, Axis.sign, map_neg,
        map_one, neg_neg]
    | inr => rw [pb_p, pderiv_X, Sum.swap_inr, Pi.single_eq_same, Axis.sign, map_one]
  · rename_i h
    cases a with
    | inl =>
      rw [Sum.swap_inl] at h
      rw [pb_q, pderiv_X, Pi.single_eq_of_ne h, map_zero, neg_zero]
    | inr =>
      rw [Sum.swap_inr] at h
      rw [pb_p, pderiv_X, Pi.single_eq_of_ne h, map_zero]

theorem push_pb (q : PolyHam d R) :
    push g (pb p q) = pb (push g p) (push g q) := by
  refine map_pb_of_generators (push g).toRingHom ?_ ?_ ?_ p q
  · intro a b
    change push g _ = pb (push g _) (push g _)
    rw [pb_C_C, push_C, push_C, push_C, pb_C_C]
  · intro a i
    change push g _ = pb (push g _) (push g _)
    rw [pb_C_X, map_zero, push_C, push_X_lin, pb_C_lin]
  · intro i j
    change push g _ = pb (push g _) (push g _)
    rw [push_X_lin, push_X_lin, ← lin_vec, ← lin_vec, pb_lin, pb_lin, Sp.bracket_apply]
    exact DFunLike.congr_fun
      (Subsingleton.elim ((push g).toRingHom.comp (algebraMap ℚ (PolyHam d R)))
        (algebraMap ℚ (PolyHam d R))) _

end

/-! ### Rational matrix on each degree -/

/-- Matrix entry, with indices output then input. -/
def entry (m n : Index d) : ℚ := (push g (monomial n 1)).coeff m

theorem coeff_push_monomial (m n : Index d) (x : R) :
    (push g (monomial n x)).coeff m = entry g m n • x := by
  let φ := algebraMap ℚ R
  rw [show monomial n x = C x * map φ (monomial n 1) by
      rw [map_monomial, map_one, C_mul_monomial, mul_one],
    map_mul, push_C, coeff_C_mul, ← map_push, coeff_map, mul_comm]
  exact (Algebra.smul_def _ x).symm

private theorem lin_homogeneous (x : Pairs d ℚ) :
    IsHomogeneous (lin x : PolyHam d ℚ) 1 := by
  induction x using vec_ind with
  | zero => rw [map_zero]; exact isHomogeneous_zero ..
  | add x y h k => rw [map_add]; exact h.add k
  | smul t x h =>
    rw [map_rat_smul, Algebra.smul_def]
    exact h.C_mul _
  | vec => rw [lin_vec]; exact isHomogeneous_X ..

theorem entry_eq_zero {m n : Index d} (e : m.degree ≠ n.degree) : entry g m n = 0 := by
  refine IsHomogeneous.coeff_eq_zero ?_ e
  rw [← one_mul n.degree]
  apply (isHomogeneous_monomial _ rfl).aeval
  intro i
  rw [← push_X, push_X_lin]
  exact lin_homogeneous _

def degreeSet (k : ℕ) : Finset (Index d) := (Finsupp.finite_of_degree_eq k).toFinset

theorem mem_degreeSet {k : ℕ} {m : Index d} : m ∈ degreeSet k ↔ m.degree = k :=
  Set.Finite.mem_toFinset _

theorem coeff_push (m : Index d) :
    (push g p).coeff m = ∑ n ∈ degreeSet m.degree, entry g m n • p.coeff n := by
  induction p using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [coeff_push_monomial, coeff_monomial, smul_ite, smul_zero,
      Finset.sum_ite_eq, mem_degreeSet]
    split
    · rfl
    · rename_i e
      rw [entry_eq_zero g (Ne.symm e), zero_smul]
  | add p q h k =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, k, smul_add,
      Finset.sum_add_distrib]

theorem ncoeff_push (s : Rˣ) (m : Index d) :
    ncoeff s m (push g p) = ∑ n ∈ degreeSet m.degree, entry g m n • ncoeff s n p := by
  rw [ncoeff_def, coeff_push, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn => by
    rw [mul_smul_comm, ncoeff_def, mem_degreeSet.mp hn]

/-- To contain a pushforward it's enough to contain every input monomial
moved to every index of its degree. -/
theorem push_mem {M : Submodule ℚ (PolyHam d R)}
    (h : ∀ m n : Index d, n.degree = m.degree → monomial n (p.coeff m) ∈ M) :
    push g p ∈ M := by
  rw [as_sum (push g p)]
  refine M.sum_mem fun n _ => ?_
  rw [coeff_push, map_sum]
  exact M.sum_mem fun m hm => by
    rw [map_rat_smul]
    exact M.smul_mem _ (h _ _ (mem_degreeSet.mp hm).symm)

theorem push_orbit :
    ∃ M : Submodule ℚ (PolyHam d R), FiniteDimensional ℚ M ∧ ∀ g, push g p ∈ M := by
  classical
  let U := p.support.biUnion fun m =>
    (degreeSet m.degree).image (fun n : Index d => monomial n (p.coeff m))
  refine ⟨_, FiniteDimensional.span_of_finite ℚ U.finite_toSet,
    fun g => push_mem g p (fun m n e => ?_)⟩
  by_cases h : p.coeff m = 0
  · rw [h, map_zero]; exact Submodule.zero_mem _
  · exact Submodule.subset_span (Finset.mem_biUnion.mpr
      ⟨m, mem_support_iff.mpr h, Finset.mem_image.mpr ⟨n, mem_degreeSet.mpr e, rfl⟩⟩)

/-! ### Split spaces -/

/-- Splits by monomial, with a common coefficient space within each degree. -/
def Split (M : Submodule ℚ (PolyHam d R)) : Prop :=
  ∀ ⦃p⦄, p ∈ M → ∀ m n : Index d, m.degree = n.degree → monomial n (p.coeff m) ∈ M

namespace Split

variable {p} {M N : Submodule ℚ (PolyHam d R)}
  (h : Split M) {m n : Index d} {x : R}

include h

theorem inf (k : Split N) : Split (M ⊓ N) :=
  fun _ hp m n e => ⟨h hp.1 m n e, k hp.2 m n e⟩

theorem part (hp : p ∈ M) (m : Index d) : monomial m (p.coeff m) ∈ M :=
  h hp m m rfl

theorem mem_iff : p ∈ M ↔ ∀ m, monomial m (p.coeff m) ∈ M :=
  ⟨h.part, fun hp => (as_sum p).symm ▸ M.sum_mem fun m _ => hp m⟩

theorem move (hx : monomial m x ∈ M) (e : m.degree = n.degree) : monomial n x ∈ M := by
  have s := h hx m n e
  rwa [coeff_monomial, ite_eq_left rfl] at s

theorem nmove {s : Rˣ} (hx : nmono s m x ∈ M) (e : m.degree = n.degree) :
    nmono s n x ∈ M := by
  rw [nmono_def, ← e]
  rw [nmono_def] at hx
  exact h.move hx e

theorem npart (s : Rˣ) (hp : p ∈ M) (m : Index d) : nmono s m (ncoeff s m p) ∈ M := by
  rw [nmono_def, factor_ncoeff]
  exact h.part hp m

/-- Split spaces are invariant. -/
theorem push_mem (hp : p ∈ M) : push g p ∈ M :=
  PolyHam.push_mem g p fun m n e => h hp m n e.symm

/-- Reduce an additive property to monomials in a split space. -/
theorem induction {f : PolyHam d R → Prop} (hp : p ∈ M)
    (mono : ∀ m x, monomial m x ∈ M → f (monomial m x))
    (add : ∀ p q, f p → f q → f (p + q)) : f p := by
  have hz : f 0 := by simpa only [map_zero] using mono 0 0 (by rw [map_zero]; exact M.zero_mem)
  rw [as_sum p]
  exact Finset.sum_induction _ f add hz fun m _ => mono m _ (h.part hp m)

end Split

theorem split_space (s : Rˣ) (P : Submodule ℚ R)
    {A : Index d → Submodule ℚ R} (ha : ∀ m n, m.degree = n.degree → A m ≤ A n) :
    Split (space s P A) := by
  intro p hp m n e
  refine space_induction (mot := fun p => monomial n (p.coeff m) ∈ space s P A) hp ?_ ?_ ?_
  · intro x hx
    rw [coeff_C]
    split
    · subst m
      rw [map_zero] at e
      rw [(Finsupp.degree_eq_zero_iff _).mp e.symm, ← C_apply]
      exact C_mem_space hx
    · rw [map_zero]
      exact Submodule.zero_mem _
  · intro k x hx
    rw [nmono_def, coeff_monomial]
    split
    · subst k
      rw [e, ← nmono_def]
      exact nmono_mem_space (ha _ _ e hx)
    · rw [map_zero]
      exact Submodule.zero_mem _
  · intro p q h k
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    exact Submodule.add_mem _ h k

/-! ### Splitting the quotient map -/

section

variable (f : Index d → R →ₗ[ℚ] S)

private def mapFn : PolyHam d S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.support
    (fun m => f m (p.coeff m)) fun m h =>
      mem_support_iff.mpr (fun e => h ((congrArg (f m) e).trans (map_zero _))))

private theorem coeffFn (m) : (mapFn p f).coeff m = f m (p.coeff m) := rfl

/-- Apply linear maps to coefficients. -/
@[no_expose] def coeffMap : PolyHam d R →ₗ[ℚ] PolyHam d S where
  toFun p := mapFn p f
  map_add' x y := MvPolynomial.ext _ _ fun m => by
    rw [coeffFn, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeffFn, coeffFn, map_add]
  map_smul' t x := MvPolynomial.ext _ _ fun m => by
    rw [coeffFn, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, coeffFn, map_smul]
    rfl

theorem coeffMap_apply (m) : (coeffMap f p).coeff m = f m (p.coeff m) := coeffFn p f m

theorem coeffMap_push (h : ∀ m n, m.degree = n.degree → f m = f n) :
    coeffMap f (push g p) = push g (coeffMap f p) := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeffMap_apply, coeff_push, coeff_push, map_sum]
  exact Finset.sum_congr rfl fun n hn => by
    rw [map_smul, coeffMap_apply, h n m (mem_degreeSet.mp hn)]

end

/-- Choose representatives modulo a split space equivariantly and linearly. -/
theorem Split.exists_reps {M : Submodule ℚ (PolyHam d R)} (h : Split M) :
    ∃ r : Module.End ℚ (PolyHam d R), (∀ p ∈ M, r p = 0) ∧ (∀ p, p - r p ∈ M) ∧
      ∀ g p, r (push g p) = push g (r p) := by
  let A (m : Index d) := M.comap ((monomial m).restrictScalars ℚ)
  let f (U : Submodule ℚ R) := U.projection _ U.exists_isCompl.choose_spec
  let π := coeffMap (f ∘ A)
  refine ⟨LinearMap.id - π, ?_, ?_, ?_⟩
  · intro p hp
    refine sub_eq_zero.mpr (MvPolynomial.ext _ _ fun m => ?_)
    change p.coeff m = (π p).coeff m
    rw [coeffMap_apply]
    exact (Submodule.projection_apply_left _
      (⟨_, h.part hp m⟩ : A m)).symm
  · intro p
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
    refine h.mem_iff.mpr fun m => ?_
    rw [coeffMap_apply]
    change (A m).projection _ _ _ ∈ A m
    exact Submodule.projection_apply_mem ..
  · intro g p
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply,
      map_sub, coeffMap_push]
    intro m n e
    exact congrArg f (le_antisymm (fun _ hx => h.move hx e) (fun _ hx => h.move hx e.symm))

/-! ### Squeeze and shear actions -/

@[elab_as_elim]
theorem index_ind {P : Index d → Prop} (m : Index d) (zero : P 0)
    (step : ∀ m a, P m → P (m + Finsupp.single a 1)) : P m := by
  induction m using Finsupp.induction₂ with
  | zero => exact zero
  | add_single a n m _ _ h =>
    suffices ∀ n, P (m + Finsupp.single a n) from this n
    intro k
    induction k with
    | zero => rwa [Finsupp.single_zero, add_zero]
    | succ k ih =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ a ih

/-- The exponent of the scaling action on a monomial. -/
def squeezeWt (i : Fin d) : Index d →+ ℤ where
  toFun m := m (.inr i) - (m (.inl i) : ℤ)
  map_zero' := by simp
  map_add' m n := by
    simp only [Finsupp.add_apply, Nat.cast_add]
    exact add_sub_add_comm ..

variable (i : Fin d) (u : ℚˣ)

theorem squeezeWt_apply (m : Index d) :
    squeezeWt i m = m (.inr i) - (m (.inl i) : ℤ) := rfl

theorem squeezeWt_p (r : ℕ) :
    squeezeWt i (Finsupp.single (.inr i) r) = r := by simp [squeezeWt_apply]

theorem squeezeWt_q (r : ℕ) :
    squeezeWt i (Finsupp.single (.inl i) r) = -(r : ℤ) := by simp [squeezeWt_apply]

theorem squeezeWt_off {a : Axis d} (h : a.pair ≠ i) (r : ℕ) :
    squeezeWt i (Finsupp.single a r) = 0 := by
  have hq : a ≠ .inl i := by rintro rfl; exact h rfl
  have hp : a ≠ .inr i := by rintro rfl; exact h rfl
  simp [squeezeWt_apply, hq, hp]

theorem push_squeeze_X (a : Axis d) :
    push (Sp.squeeze i u) (X a : PolyHam d R) =
      (u.val ^ squeezeWt i (Finsupp.single a 1)) • X a := by
  rw [push_X, ← Sp.squeeze_inv, Sp.map_squeeze]
  by_cases h : a.pair = i
  · subst i
    cases a with
    | inl =>
      rw [Axis.pair_inl, Sp.squeeze_q, squeezeWt_q, zpow_neg, Nat.cast_one, zpow_one,
        Algebra.smul_def, ← Units.val_inv_eq_inv_val]
      rfl
    | inr =>
      rw [Axis.pair_inr, Sp.squeeze_p, ← map_inv, inv_inv, squeezeWt_p, Nat.cast_one,
        zpow_one, Algebra.smul_def]
      rfl
  · rw [Sp.squeeze_off _ _ _ _ h, squeezeWt_off _ h, zpow_zero, one_smul]

theorem push_squeeze_monomial (m : Index d) (x : R) :
    push (Sp.squeeze i u) (monomial m x) = (u.val ^ squeezeWt i m) • monomial m x := by
  induction m using index_ind with
  | zero => rw [← C_apply, push_C, map_zero, zpow_zero, one_smul]
  | step m a h =>
    rw [monomial_add_single, pow_one, map_mul, h, push_squeeze_X,
      smul_mul_assoc, mul_smul_comm, smul_smul, map_add, zpow_add₀ u.ne_zero]

theorem coeff_push_squeeze (m : Index d) :
    (push (Sp.squeeze i u) p).coeff m = (u.val ^ squeezeWt i m) • p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial n =>
    rw [push_squeeze_monomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_monomial]
    split
    · subst n; rfl
    · rw [smul_zero, smul_zero]
  | add p q h k => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, k, smul_add]

theorem push_sp_X (r : Root d) (t : ℚ) (a : Axis d) :
    push (r.sp t) (X a : PolyHam d R) = X a + (-t) • r.shape.X X a := by
  rw [push_X, ← Root.sp_neg, Sp.map_sp, Root.sp_apply, Shape.step,
    Pi.add_apply, Pi.smul_apply, Algebra.smul_def (-t), smul_eq_mul]

private theorem sign_map (a : Axis d) :
    algebraMap ℚ R a.sign = a.sign := by
  cases a <;> simp [Axis.sign]

private theorem smul_vec_swap (a : Axis d) (t : ℚ) (x : R) :
    (-t) • (x • a.vec) a.swap = (-t * a.sign) • x := by
  rw [Pi.smul_apply, Axis.vec_apply, ite_eq_left rfl, smul_eq_mul, Algebra.smul_def,
    Algebra.smul_def, map_mul, sign_map, mul_assoc, mul_comm x]

omit [Algebra ℚ R] in
private theorem smul_vec_off {a b : Axis d} (h : b ≠ a.swap) (x : R) : (x • a.vec) b = (0 : R) := by
  rw [Pi.smul_apply, Axis.vec_apply, ite_eq_right h, smul_zero]

theorem push_long_X (a : Axis d) (t : ℚ) :
    push ((Root.long a).sp t) (X a.swap : PolyHam d R) = X a.swap + (-t * a.sign) • X a := by
  rw [push_sp_X, Root.shape, Shape.X, smul_vec_swap]

theorem push_long_X_off {a b : Axis d} (h : b ≠ a.swap) (t : ℚ) :
    push ((Root.long a).sp t) (X b : PolyHam d R) = X b := by
  rw [push_sp_X, Root.shape, Shape.X, smul_vec_off h, smul_zero, add_zero]

variable {a b c : Axis d}

theorem swap_ne_swap (h : a.pair ≠ b.pair) : a.swap ≠ b.swap :=
  fun e => h (by rw [← Axis.pair_swap, e, Axis.pair_swap])

theorem push_short_X_left (h : a.pair ≠ b.pair) (t : ℚ) :
    push ((Root.short a b).sp t) (X a.swap : PolyHam d R) =
      X a.swap + (-t * a.sign) • X b := by
  rw [push_sp_X, Root.shape, Shape.X, ite_eq_right h, Pi.add_apply,
    smul_vec_off (swap_ne_swap h), zero_add, smul_vec_swap]

theorem push_short_X_right (h : a.pair ≠ b.pair) (t : ℚ) :
    push ((Root.short a b).sp t) (X b.swap : PolyHam d R) =
      X b.swap + (-t * b.sign) • X a := by
  rw [push_sp_X, Root.shape, Shape.X, ite_eq_right h, Pi.add_apply,
    smul_vec_off (swap_ne_swap h).symm, add_zero, smul_vec_swap]

theorem push_short_X_off (h : a.pair ≠ b.pair)
    (ha : c ≠ a.swap) (hb : c ≠ b.swap) (t : ℚ) :
    push ((Root.short a b).sp t) (X c : PolyHam d R) = X c := by
  rw [push_sp_X, Root.shape, Shape.X, ite_eq_right h, Pi.add_apply, smul_vec_off hb,
    smul_vec_off ha, add_zero, smul_zero, add_zero]

end OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam

end

/-!
## Separating degrees (§CHwords)

Any rational vector subspace invariant under the pushforwards along
roots is split. It suffices that for each root it is invariant under
a single nonzero step.

Indeed we get the infinitesimal actions too (finite exponential). Within
a single pair these give `Xᵢ ∂ⱼ` and `Xⱼ ∂ᵢ`. Their composites are diagonal,
and taken for all pairs they distinguish monomials. This splits off each
monomial, and using also the short roots we can then replace a monomial
by any other one in the same degree. Thus we don't need density.
-/

/-! ### Transfers -/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam

open MvPolynomial
open BCH (FinExp)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {d : ℕ}

open Finsupp (single)

variable (a b : Axis d) (p q : PolyHam d R)

/-- `Xₐ ∂ᵦ`, transferring one power from `b` to `a`. -/
@[no_expose] def xfer : Module.End ℚ (PolyHam d R) where
  toFun x := X a * pderiv b x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' t x := by rw [map_rat_smul, mul_smul_comm]; rfl

theorem xfer_apply : xfer a b p = X a * pderiv b p := by rfl

theorem xfer_mul : xfer a b (p * q) = xfer a b p * q + p * xfer a b q := by
  rw [xfer_apply, pderiv_mul, mul_add, xfer_apply, xfer_apply, mul_assoc, mul_left_comm _ p]

theorem xfer_C (x : R) : xfer a b (C x) = 0 := by
  rw [xfer_apply, pderiv_C, mul_zero]

theorem xfer_X : xfer a b (X b) = (X a : PolyHam d R) := by
  rw [xfer_apply, pderiv_X, Pi.single_eq_same, mul_one]

theorem xfer_X_of_ne {b c : Axis d} (h : c ≠ b) : xfer a b (X c : PolyHam d R) = 0 := by
  rw [xfer_apply, pderiv_X, Pi.single_eq_of_ne h, mul_zero]

variable {a b} {m : Index d}

/-- Cases according to presence of an axis. -/
theorem index_cases (a : Axis d) (m : Index d) :
    m a = 0 ∨ ∃ n, m = n + single a 1 :=
  or_iff_not_imp_left.mpr fun h => ⟨_, (Finsupp.sub_add_single_one_cancel h).symm⟩

private theorem mul_cast (x : R) (n : ℕ) : x * n = (n : ℚ) • x := by
  rw [Algebra.smul_def, map_natCast, mul_comm]

theorem plus_one_ne (n : ℕ) : (n : ℚ) + 1 ≠ 0 := by
  rw [← Nat.cast_succ]
  exact_mod_cast Nat.succ_ne_zero n

theorem xfer_monomial (a b : Axis d) (m : Index d) (x : R) :
    xfer a b (monomial (m + single b 1) x) =
      ((m b : ℚ) + 1) • monomial (m + single a 1) x := by
  rw [xfer_apply, pderiv_monomial, Finsupp.add_apply, Finsupp.single_eq_same,
    add_tsub_cancel_right, mul_cast, map_rat_smul, mul_smul_comm, monomial_add_single,
    pow_one, Nat.cast_succ, mul_comm]

theorem coeff_xfer_zero (b : Axis d) (h : m a = 0) : (xfer a b p).coeff m = 0 := by
  rw [xfer_apply, coeff_X_mul', ite_eq_right (fun h' => Finsupp.mem_support_iff.mp h' h)]

theorem coeff_xfer (a b : Axis d) (m : Index d) :
    (xfer a b p).coeff (m + single a 1) =
      ((m b : ℚ) + 1) • p.coeff (m + single b 1) := by
  rw [xfer_apply, add_comm m, coeff_X_mul, coeff_pderiv, ← Nat.cast_succ, mul_cast, Nat.cast_succ]

/-! ### Infinitesimal actions -/

theorem sign_ne (a : Axis d) : (a.sign : ℚ) ≠ 0 := by
  cases a with
  | inl => exact neg_ne_zero.mpr one_ne_zero
  | inr => exact one_ne_zero

/-- Push is a finite exponential when identified on generators. -/
theorem push_flow (g : Sp d ℚ) (D : Module.End ℚ (PolyHam d R)) (u : ℚ)
    (der : ∀ x y, D (x * y) = D x * y + x * D y)
    (const : ∀ r, D (C r) = 0)
    (vars : ∀ c, D (D (X c)) = 0 ∧ push g (X c) = X c + u • D (X c)) :
    FinExp (u • D) (push g) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C x =>
    rw [push_C]
    exact .fixed (by rw [LinearMap.smul_apply, const, smul_zero])
  | add p q h k => rw [map_add]; exact h.add k
  | mul_X p c h =>
    rw [map_mul, (vars c).2]
    refine h.mul_linear (z := X c) (fun x y => ?_) ?_
    · simp only [LinearMap.smul_apply, der, smul_add, smul_mul_assoc, mul_smul_comm]
    · simp only [LinearMap.smul_apply, map_smul, (vars c).1, smul_zero]

theorem long_flow (a : Axis d) (t : ℚ) :
    FinExp ((-t * a.sign) • xfer (R := R) a a.swap) (push ((Root.long a).sp t)) := by
  refine push_flow _ _ _ (xfer_mul _ _) (xfer_C _ _) fun c => ?_
  by_cases h : c = a.swap
  · subst c
    rw [xfer_X, xfer_X_of_ne _ a.swap_ne_self.symm, push_long_X]; exact ⟨rfl, rfl⟩
  · rw [xfer_X_of_ne _ h, map_zero, push_long_X_off h, smul_zero, add_zero]; exact ⟨rfl, rfl⟩

/-- Short-root infinitesimal action up to sign. -/
@[no_expose] def crossD (a b : Axis d) : Module.End ℚ (PolyHam d R) :=
  (a.sign : ℚ) • xfer b a.swap + (b.sign : ℚ) • xfer a b.swap

theorem crossD_apply :
    crossD a b p = (a.sign : ℚ) • xfer b a.swap p + (b.sign : ℚ) • xfer a b.swap p := by rfl

theorem crossD_mul : crossD a b (p * q) = crossD a b p * q + p * crossD a b q := by
  simp only [crossD_apply, xfer_mul, smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  exact add_add_add_comm ..

theorem crossD_C (x : R) : crossD a b (C x) = 0 := by
  rw [crossD_apply, xfer_C, xfer_C, smul_zero, smul_zero, add_zero]

theorem crossD_X_off {c : Axis d} (ha : c ≠ a.swap) (hb : c ≠ b.swap) :
    crossD a b (X c : PolyHam d R) = 0 := by
  rw [crossD_apply, xfer_X_of_ne _ ha, xfer_X_of_ne _ hb, smul_zero, smul_zero, add_zero]

theorem ne_swap (h : a.pair ≠ b.pair) : a ≠ b.swap := by
  rintro rfl
  exact h (Axis.pair_swap _)

theorem crossD_X_left (h : a.pair ≠ b.pair) :
    crossD a b (X a.swap : PolyHam d R) = (a.sign : ℚ) • X b := by
  rw [crossD_apply, xfer_X, xfer_X_of_ne _ (swap_ne_swap h), smul_zero, add_zero]

theorem crossD_X_right (h : a.pair ≠ b.pair) :
    crossD a b (X b.swap : PolyHam d R) = (b.sign : ℚ) • X a := by
  rw [crossD_apply, xfer_X, xfer_X_of_ne _ (swap_ne_swap h).symm, smul_zero, zero_add]

theorem short_flow (h : a.pair ≠ b.pair) (t : ℚ) :
    FinExp (-t • crossD (R := R) a b) (push ((Root.short a b).sp t)) := by
  refine push_flow _ _ _ crossD_mul crossD_C fun c => ?_
  by_cases ha : c = a.swap
  · subst c
    rw [crossD_X_left h, map_smul, crossD_X_off (ne_swap h.symm) b.swap_ne_self.symm, smul_zero,
      push_short_X_left h, smul_smul]
    exact ⟨rfl, rfl⟩
  by_cases hb : c = b.swap
  · subst c
    rw [crossD_X_right h, map_smul, crossD_X_off a.swap_ne_self.symm (ne_swap h), smul_zero,
      push_short_X_right h, smul_smul]
    exact ⟨rfl, rfl⟩
  rw [crossD_X_off ha hb, map_zero, smul_zero, add_zero, push_short_X_off h ha hb]
  exact ⟨rfl, rfl⟩

/-! ### Separating and moving monomials -/

/-- Invariance under some nonzero step along every root. -/
def RootStable (M : Submodule ℚ (PolyHam d R)) : Prop :=
  ∀ r : Root d, ∃ t : ℚ, t ≠ 0 ∧ ∀ p ∈ M, push (r.sp t) p ∈ M

theorem Split.rootStable {M : Submodule ℚ (PolyHam d R)} (h : Split M) :
    RootStable M :=
  fun _ => ⟨1, one_ne_zero, fun _ hp => h.push_mem _ hp⟩

namespace RootStable

private def eigen (a : Axis d) (m : Index d) := m a * (m a.swap + 1)

private theorem coeff_double (a : Axis d) (p : PolyHam d R) (m : Index d) :
    (xfer a a.swap (xfer a.swap a p)).coeff m = (eigen a m : ℚ) • p.coeff m := by
  rcases index_cases a m with h | ⟨m, rfl⟩
  · rw [coeff_xfer_zero _ _ h, eigen, h, zero_mul, Nat.cast_zero, zero_smul]
  · rw [coeff_xfer, coeff_xfer, smul_smul, eigen, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.add_apply, Finsupp.single_eq_of_ne a.swap_ne_self, add_zero, Nat.cast_mul,
      Nat.cast_succ, Nat.cast_succ, mul_comm]

private theorem eigen_aux {x y u v : ℕ}
    (h : x * (y + 1) = u * (v + 1)) (k : y * (x + 1) = v * (u + 1)) : x = u := by
  have d : x + v = u + y := by
    rw [Nat.mul_succ, Nat.mul_succ] at h k
    rw [mul_comm y, mul_comm v] at k
    omega
  rcases lt_trichotomy x u with l | e | l
  · exact ((Nat.mul_lt_mul_of_lt_of_le l (by omega) (Nat.succ_pos _)).ne h).elim
  · exact e
  · exact ((Nat.mul_lt_mul_of_lt_of_le l (by omega) (Nat.succ_pos _)).ne h.symm).elim

private theorem eigen_sep {m n : Index d} (e : m ≠ n) :
    ∃ a, (eigen a m : ℚ) ≠ (eigen a n : ℚ) := by
  by_contra! f
  have h a : eigen a m = eigen a n := Nat.cast_injective (f a)
  exact e (Finsupp.ext fun a => eigen_aux (h a) (by
    have := h a.swap
    rwa [eigen, eigen, Sum.swap_swap] at this))

variable {M : Submodule ℚ (PolyHam d R)} (h : RootStable M) {p}

include h

theorem xfer_mem (hp : p ∈ M) (a : Axis d) : xfer a a.swap p ∈ M := by
  obtain ⟨t, ht, inv⟩ := h (.long a)
  exact (M.smul_mem_iff (mul_ne_zero (neg_ne_zero.mpr ht) (sign_ne a))).mp
    ((long_flow a t).invariant inv hp)

theorem crossD_mem (hp : p ∈ M) (e : a.pair ≠ b.pair) : crossD a b p ∈ M := by
  obtain ⟨t, ht, inv⟩ := h (.short a b)
  exact (M.smul_mem_iff (neg_ne_zero.mpr ht)).mp ((short_flow e t).invariant inv hp)

theorem part (hp : p ∈ M) (m : Index d) : monomial m (p.coeff m) ∈ M := by
  suffices ∀ S : Finset (Index d), ∀ p ∈ M, (∀ n ≠ m, n ∉ S → p.coeff n = 0) →
      monomial m (p.coeff m) ∈ M from
    this p.support p hp (fun _ _ e => not_not.mp (e ∘ mem_support_iff.mpr))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro p hp hs
    have e : monomial m (p.coeff m) = p := MvPolynomial.ext _ _ fun n => by
      rw [coeff_monomial]
      split
      · subst n; rfl
      · rename_i ne
        exact (hs n (Ne.symm ne) (Finset.notMem_empty n)).symm
    exact e.symm ▸ hp
  | @insert n S _ ih =>
    intro p hp hs
    have hs' k (km : k ≠ m) (nk : k ≠ n) (kS : k ∉ S) := hs k km (fun i =>
      (Finset.mem_insert.mp i).elim nk kS)
    by_cases e : m = n
    · subst n
      exact ih p hp (fun k ne => hs' k ne ne)
    obtain ⟨a, ha⟩ := eigen_sep e
    have hq := M.sub_mem (h.xfer_mem (h.xfer_mem hp a.swap) a)
      (M.smul_mem (eigen a n : ℚ) hp)
    rw [Sum.swap_swap] at hq
    have hh := ih _ hq (fun k km kS => by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_double, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply]
      by_cases t : k = n
      · rw [t, sub_self]
      · rw [hs' k km t kS, smul_zero, smul_zero, sub_self])
    rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_double, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, ← sub_smul, map_rat_smul,
      M.smul_mem_iff (sub_ne_zero.mpr ha)] at hh

omit h in
private theorem vanish {c : Axis d} {n : Index d} (ha : c ≠ a) (hb : c ≠ b)
    (e : m c ≠ n c) (x : R) :
    (xfer a b (monomial m x)).coeff n = 0 := by
  rcases index_cases a n with h | ⟨n, rfl⟩
  · exact coeff_xfer_zero _ _ h
  have ne : m ≠ n + single b 1 := by
    rintro rfl
    apply e
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hb,
      Finsupp.single_eq_of_ne ha]
  rw [coeff_xfer, coeff_monomial, ite_eq_right ne, smul_zero]

omit h in
theorem pair_eq (e : a.pair = b.pair) : b = a ∨ b = a.swap := by
  cases a <;> cases b <;> rw [Axis.pair, Axis.pair] at e <;> subst e <;>
    first | exact .inl rfl | exact .inr rfl

theorem transfer {x : R} (hx : monomial (m + single b 1) x ∈ M) (a : Axis d) :
    monomial (m + single a 1) x ∈ M := by
  by_cases e : a.pair = b.pair
  · rcases pair_eq e with rfl | rfl
    · exact hx
    · have k := h.xfer_mem hx a
      rwa [xfer_monomial, M.smul_mem_iff (plus_one_ne _)] at k
  have k : Axis.pair b.swap ≠ a.pair := by rw [Axis.pair_swap]; exact Ne.symm e
  have hh := h.part (h.crossD_mem hx k) (m + single a 1)
  rw [crossD_apply, Sum.swap_swap, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    vanish b.swap_ne_self.symm (ne_swap (Ne.symm e))] at hh
  · rwa [smul_zero, add_zero, coeff_xfer, coeff_monomial, ite_eq_left rfl,
      map_rat_smul, map_rat_smul, M.smul_mem_iff (sign_ne _),
      M.smul_mem_iff (plus_one_ne _)] at hh
  · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show b ≠ a from fun eq => e (congrArg _ eq.symm)), add_zero]
    exact Nat.succ_ne_self _

private theorem consolidate_aux (a : Axis d) (x : R) (m n : Index d) :
    monomial (m + n) x ∈ M ↔ monomial (single a m.degree + n) x ∈ M := by
  induction m using index_ind generalizing n with
  | zero => rw [map_zero, Finsupp.single_zero]
  | step m b ih =>
    rw [add_right_comm, map_add, Finsupp.degree_single, Finsupp.single_add]
    exact (@Iff.trans _ (monomial (m + n + single a 1) x ∈ M) _
      ⟨(h.transfer · a), (h.transfer · b)⟩ (by rw [add_right_comm _ (single a 1) n,
        add_assoc, ih, add_assoc]))

private theorem consolidate (a : Axis d) (x : R) (m : Index d) :
    monomial m x ∈ M ↔ monomial (single a m.degree) x ∈ M := by
  simpa only [add_zero] using h.consolidate_aux a x m 0

/-- Degree separation and irreducibility. -/
theorem split : Split M := by
  intro p hp m n e
  cases isEmpty_or_nonempty (Axis d) with
  | inl => rw [Subsingleton.elim n m]; exact h.part hp m
  | inr u =>
    obtain ⟨a⟩ := u
    rw [h.consolidate a, ← e, ← h.consolidate]
    exact h.part hp m

end RootStable

/-! ### Support tests -/

/-- Requiring all support indices to satisfy a predicate. -/
def zone (P : Index d → Prop) : Submodule ℚ (PolyHam d R) where
  carrier := {p | ∀ m, ¬ P m → p.coeff m = 0}
  zero_mem' _ _ := by simp
  add_mem' h k m e := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h m e, k m e, add_zero]
  smul_mem' _ _ h m e := by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h m e, smul_zero]

variable {p q} {P Q : Index d → Prop}

theorem mem_zone : p ∈ zone P ↔ ∀ m, p.coeff m ≠ 0 → P m :=
  forall_congr' fun _ => not_imp_comm

theorem zone_mono (e : ∀ m, P m → Q m) : (zone P : Submodule ℚ (PolyHam d R)) ≤ zone Q :=
  fun _ hp => mem_zone.mpr fun m h => e _ (mem_zone.mp hp m h)

theorem z_monomial (e : P m) (x : R) : monomial m x ∈ zone P := by
  intro n en
  rw [coeff_monomial, ite_eq_right (show m ≠ n from by rintro rfl; exact en e)]

theorem xfer_zone (e : ∀ m, P (m + single b 1) → Q (m + single a 1))
    (hp : p ∈ zone P) : xfer a b p ∈ zone Q := by
  intro m em
  rcases index_cases a m with h | ⟨m, rfl⟩
  · exact coeff_xfer_zero _ _ h
  · rw [coeff_xfer, hp _ (fun i => em (e m i)), smul_zero]

/-- Polynomials independent of an axis. -/
def skip (b : Axis d) : Submodule ℚ (PolyHam d R) :=
  zone (fun m => m b = 0)

theorem xfer_zero_iff : xfer a b p = 0 ↔ p ∈ skip b := by
  constructor
  · intro e m h
    have k := coeff_xfer p a b (m - single b 1)
    rw [e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.sub_add_single_one_cancel h] at k
    exact (smul_eq_zero.mp k.symm).resolve_left (plus_one_ne _)
  · intro hp
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rcases index_cases a m with h | ⟨m, rfl⟩
    · exact coeff_xfer_zero _ _ h
    · rw [coeff_xfer, hp, smul_zero]
      dsimp only
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      exact Nat.succ_ne_zero _

theorem long_fixed (hp : p ∈ skip a.swap) (t : ℚ) :
    push ((Root.long a).sp t) p = p :=
  (long_flow _ _).fixed (by rw [LinearMap.smul_apply, xfer_zero_iff.mpr hp, smul_zero])

theorem long_fixed_iff {t : ℚ} (ht : t ≠ 0) :
    push ((Root.long a).sp t) p = p ↔ p ∈ skip a.swap := by
  rw [(long_flow _ _).fixed_iff, LinearMap.smul_apply, smul_eq_zero,
    or_iff_right (mul_ne_zero (neg_ne_zero.mpr ht) (sign_ne _)), xfer_zero_iff]

theorem crossD_left_zero (ha : p ∈ skip a.swap) :
    crossD a b p = 0 ↔ p ∈ skip b.swap := by
  rw [crossD_apply, xfer_zero_iff.mpr ha, smul_zero, zero_add, smul_eq_zero,
    or_iff_right (sign_ne _), xfer_zero_iff]

theorem short_fixed (e : a.pair ≠ b.pair)
    (ha : p ∈ skip a.swap) (hb : p ∈ skip b.swap) (t : ℚ) :
    push ((Root.short a b).sp t) p = p :=
  (short_flow e _).fixed (by rw [LinearMap.smul_apply, (crossD_left_zero ha).mpr hb, smul_zero])

theorem short_fixed_iff (e : a.pair ≠ b.pair) (ha : p ∈ skip a.swap) {t : ℚ} (ht : t ≠ 0) :
    push ((Root.short a b).sp t) p = p ↔ p ∈ skip b.swap := by
  rw [(short_flow e _).fixed_iff, LinearMap.smul_apply, smul_eq_zero,
    or_iff_right (neg_ne_zero.mpr ht), crossD_left_zero ha]

variable {u : ℚˣ} {i : Fin d}

theorem squeeze_eigen_iff (hu : 1 < (u : ℚ)) (k : ℤ) :
    push (Sp.squeeze i u) p = (u.val ^ k) • p ↔ p ∈ zone (fun m => squeezeWt i m = k) := by
  rw [mem_zone]
  constructor
  · intro e m hm
    have h := coeff_push_squeeze p i u m
    rw [e, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h
    exact (zpow_right_strictMono₀ hu).injective (smul_left_injective ℚ hm h.symm)
  · intro h
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [coeff_push_squeeze, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    by_cases hm : p.coeff m = 0
    · rw [hm, smul_zero, smul_zero]
    · rw [h m hm]

theorem squeeze_fixed_iff (hu : 1 < (u : ℚ)) :
    push (Sp.squeeze i u) p = p ↔ p ∈ zone (fun m => squeezeWt i m = 0) := by
  rw [← squeeze_eigen_iff hu, zpow_zero, one_smul]

/-- Extract an axis monomial modulo a split space (§CHwords,
the leading coefficient of a lifted logarithm). All that is needed:
scaling covariance and invariance under the long-root shears fixing
the axis. One nonzero step per shear suffices. -/
theorem Split.axis {M : Submodule ℚ (PolyHam d R)} (h : Split M)
    (hu : 1 < (u : ℚ)) (k : ℕ)
    (scale : push (Sp.squeeze i u) p - (u.val ^ k) • p ∈ M)
    (fixed : ∀ a : Axis d, a.swap ≠ .inr i →
      ∃ t : ℚ, t ≠ 0 ∧ push ((Root.long a).sp t) p - p ∈ M) :
    p - monomial (single (.inr i) k) (p.coeff (single (.inr i) k)) ∈ M := by
  obtain ⟨r, hr, rep, comm⟩ := h.exists_reps
  have alone m (hm : (r p).coeff m ≠ 0) : m = single (.inr i) k := by
    have off (b : Axis d) (hb : b ≠ .inr i) : m b = 0 := by
      obtain ⟨t, ht, e⟩ := fixed b.swap (by rwa [Sum.swap_swap])
      have z := hr _ e
      rw [map_sub, comm, sub_eq_zero, long_fixed_iff ht, Sum.swap_swap] at z
      exact mem_zone.mp z m hm
    have z := hr _ scale
    rw [map_sub, comm, map_smul, sub_eq_zero, ← zpow_natCast, squeeze_eigen_iff hu] at z
    have wt : squeezeWt i m = k := mem_zone.mp z m hm
    rw [squeezeWt_apply, off (.inl i) (by nofun), Nat.cast_zero, sub_zero] at wt
    exact Finsupp.ext fun b => by
      rw [Finsupp.single_apply]
      split
      · subst b; exact Int.ofNat_inj.mp wt
      · exact off b (by symm; assumption)
  apply h.mem_iff.mpr
  intro m
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_monomial]
  split
  · subst m
    rw [sub_self, map_zero]
    exact M.zero_mem
  · rename_i e
    have k := h.part (rep p) m
    rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, show (r p).coeff m = 0 from not_not.mp
      (fun hm => e (alone m hm).symm)] at k

end OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam
