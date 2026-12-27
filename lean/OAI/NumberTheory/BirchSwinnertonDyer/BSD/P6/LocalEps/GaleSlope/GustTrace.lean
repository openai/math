module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Leaf.Rotation
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Character of the rotation construction

On a dense set. Zero unless the degree is a multiple of the cycle
length; in that case the character is recovered from the inertia
trace on Air.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

open scoped Fin.CommRing

variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
variable {m : ℕ}

namespace Leaf

variable (L : Leaf V m)

/-- Inertia on the summand. -/
def mist (τ : localInertia ℚ_[p]) : End (Snow p) L.D :=
  (Air.weil p V (WeilP.inertia p τ)).restrict fun x hx => by
    rw [Air.weil_inertia]
    exact L.gal_mem _ hx

def fog (τ : localInertia ℚ_[p]) : End (Snow p) L.Stack where
  toFun x i := L.mist τ (x i)
  map_add' x y := funext fun i => map_add (L.mist τ) (x i) (y i)
  map_smul' c x := funext fun i => map_smul (L.mist τ) c (x i)

lemma fog_trace (τ : localInertia ℚ_[p]) :
    LinearMap.trace _ _ (L.fog τ) = m * LinearMap.trace _ _ (L.mist τ) := by
  rw [Representation.trace_pi]
  simp_rw [show ∀ i, (LinearMap.proj i ∘ₗ L.fog τ) ∘ₗ LinearMap.single _ _ i = L.mist τ from
    fun i => LinearMap.ext fun x =>
      show L.mist τ ((Pi.single i x : L.Stack) i) = L.mist τ x by rw [Pi.single_eq_same]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


def gustStepAt [NeZero m] (i : Fin m) : End (Snow p) L.D :=
  (algebraMap _ (Snow p) (L.w (i+1))⁻¹) •
    (Air.weil p V (WeilP.frob p)).restrict L.wind_mem

variable [NeZero m]

def gustStep : End (Snow p) L.Stack where
  toFun x i := L.gustStepAt i (x (i+1))
  map_add' x y := funext fun i => map_add (L.gustStepAt i) (x (i+1)) (y (i+1))
  map_smul' c x := funext fun i => map_smul (L.gustStepAt i) c (x (i+1))

lemma thaw_fog (τ : localInertia ℚ_[p]) (x : L.hail) :
    L.thaw (L.hail.ρ τ x) = L.fog τ (L.thaw x) := by
  funext i
  apply Subtype.ext
  exact (Air.weil_inertia τ (L.thaw x i).val).symm

lemma thaw_frob (x : L.hail) :
    L.thaw (L.hail.ρ (localFrob ℚ_[p]) x) = L.gustStep (L.thaw x) := by
  funext i
  apply Subtype.ext
  have h := Air.weil_gal (WeilP.frob p) (L.thaw x i).val
  rw [WeilP.deg_frob, zpow_one, WeilP.gal_frob, thaw_phi,
    ← IsScalarTower.algebraMap_smul (Snow p), map_smul] at h
  exact h.symm

lemma thaw_frob_iter (x : L.hail) (k : ℕ) :
    L.thaw (L.hail.ρ (localFrob ℚ_[p] ^ k) x) = (L.gustStep ^ k) (L.thaw x) := by
  induction k with
  | zero => rw [pow_zero, map_one, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ', map_mul, End.mul_apply, thaw_frob, ih, pow_succ']
    rfl


lemma gustStep_zero (k : ℕ) (x : L.Stack) (i : Fin m) (h : x (i+k) = 0) :
    (L.gustStep ^ k) x i = 0 := by
  induction k generalizing i with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ']
    change L.gustStepAt i ((L.gustStep ^ k) x (i+1)) = 0
    rw [ih, map_zero]
    simpa [add_assoc, add_comm, add_left_comm] using h

lemma gustStep_trace (τ : localInertia ℚ_[p]) (k : ℕ) (h : ¬ m ∣ k) :
    LinearMap.trace _ _ (L.gustStep ^ k * L.fog τ) = 0 := by
  rw [Representation.trace_pi]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (LinearMap.proj i ∘ₗ (L.gustStep ^ k * L.fog τ)) ∘ₗ LinearMap.single _ _ i = 0 from ?_,
    map_zero]
  refine LinearMap.ext fun x => L.gustStep_zero k _ i ?_
  have ha : i+k ≠ i := by
    rw [Ne, add_eq_left, CharP.cast_eq_zero_iff (Fin m) m]
    exact h
  change L.mist τ ((Pi.single i x : L.Stack) (i+k)) = 0
  rw [Pi.single_eq_of_ne ha, map_zero]


lemma thaw_repr (x : L.hail) (i : L.ix) :
    L.cloud.repr (L.thaw x) i = algebraMap _ _ (L.hailBasis.repr x i) := by
  let c : L.ix → Snow p := fun j => algebraMap _ _ (L.hailBasis.repr x j)
  have e : L.cloud.equivFun.symm c = L.thaw x := by
    rw [Basis.equivFun_symm_apply]
    simp_rw [c, algebraMap_smul, ← thaw_basis, ← map_smul]
    rw [← map_sum, Basis.sum_repr]
  exact congrFun (show L.cloud.equivFun (L.thaw x) = c by rw [← e, LinearEquiv.apply_symm_apply]) i

lemma thaw_trace (g : Gp p) (f : End (Snow p) L.Stack)
    (h : ∀ x : L.hail, L.thaw (L.hail.ρ g x) = f (L.thaw x)) :
    algebraMap _ (Snow p) (LinearMap.trace _ _ (L.hail.ρ g)) = LinearMap.trace _ _ f := by
  rw [LinearMap.trace_eq_matrix_trace _ L.hailBasis, LinearMap.trace_eq_matrix_trace _ L.cloud,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    ← thaw_repr, h, thaw_basis]


lemma hail_trace (τ : localInertia ℚ_[p]) (k : ℕ) :
    algebraMap _ (Snow p)
      (LinearMap.trace _ _ (L.hail.ρ (localFrob ℚ_[p] ^ k * τ))) =
    if m ∣ k then m * LinearMap.trace _ _ (L.mist τ) else 0 := by
  split
  next h =>
    obtain ⟨j,rfl⟩ := h
    rw [pow_mul, map_mul, map_pow, hail_cycle, one_pow, one_mul,
      L.thaw_trace τ (L.fog τ) (L.thaw_fog τ), fog_trace]
  next h =>
    rw [L.thaw_trace _ (L.gustStep ^ k * L.fog τ) ?_, L.gustStep_trace τ k h]
    intro x
    rw [map_mul, End.mul_apply, End.mul_apply, thaw_frob_iter, thaw_fog]

end Leaf

theorem Fan.hail_trace [NeZero m] (P : Fan V m) (τ : localInertia ℚ_[p]) (k : ℕ) :
    algebraMap _ (Snow p)
      (∑ i, LinearMap.trace _ _ ((P.l i).hail.ρ (localFrob ℚ_[p] ^ k * τ))) =
    if m ∣ k then m * smoke V τ else 0 := by
  rw [map_sum]
  simp_rw [Leaf.hail_trace]
  by_cases h : m ∣ k
  · simp_rw [_root_.ite_eq_left h]
    have hs (i) : Set.MapsTo (Air.weil p V (WeilP.inertia p τ)) (P.l i).D (P.l i).D :=
      fun x hx => by rw [Air.weil_inertia]; exact (P.l i).gal_mem _ hx
    rw [← Finset.mul_sum, smoke, LinearMap.trace_eq_sum_trace_restrict P.decmp hs]
    rfl
  · simp_rw [_root_.ite_eq_right h]
    exact Finset.sum_const_zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
