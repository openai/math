module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Motion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Intertwines
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate.CoordinateBasic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Full-turn identities on the scheme fiber; finiteness. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open Polynomial
open scoped Matrix

variable {n : ℕ} {E : Type} (d : Lists n E)
variable {θ : Equiv.Perm E} (O : Coordinate n E)
variable {s : D n E ℂ} {roots : E → Fin n → ℂˣ}

private lemma freeze (θ : Equiv.Perm E) (O : Coordinate n E) (s : D n E ℂ)
    (a : ∀ {R : Type} [CommRing R], D n E R → R)
    (h : ∀ {R : Type} [CommRing R] (f : O.ring →+* R), f (a O.x) = a (mapD f O.x))
    (ih : ∀ g y : D n E ℂ, a (twist θ g y) = a y) :
    a (O.point θ s) = algebraMap ℂ (O.Fiber θ s) (a s) := by
  have e (y : D n E ℂ) : O.eval y (a O.x) = a y :=
    (h (O.eval y).toRingHom).trans (congrArg a (O.eval_x y))
  have inv : O.Invariant θ (a O.x) := fun g y => by rw [e, e, ih]
  rw [Coordinate.point, ← h, AlgHom.toRingHom_eq_coe]
  change O.specialize θ s _ = _
  rw [O.specialize_eq θ s inv, e]

private lemma transport {ι : Type} [Fintype ι] [DecidableEq ι]
    {Y : Type} (t : Matrix ι ι ℂ → Y)
    (ht : ∀ A B, t (A * B) = t (B * A))
    (A B U V : Matrix ι ι ℂ) (hu : U * V = 1) (hv : V * U = 1)
    (h : A * U = U * B) : t A = t B := by
  conv_lhs => rw [← Matrix.mul_one A, ← hu]
  rw [← Matrix.mul_assoc, h, ht, ← Matrix.mul_assoc, hv, Matrix.one_mul]

public lemma fiber_trace (hs : Diagonal θ s roots) (a k) :
    (lap θ (O.point θ s) a k).trace =
      algebraMap ℂ _ (∑ j, (Letter.root roots a j : ℂ) ^ k) := by
  calc
    _ = algebraMap ℂ _ (lap θ s a k).trace := by
      apply freeze θ O s (fun x => (lap θ x a k).trace)
      · intro R _ f
        rw [← map_lap]
        simp [Matrix.trace]
      · intro g y
        exact transport Matrix.trace Matrix.trace_mul_comm _ _
          (leg a.down (g a.factor)) (leg a.down ((g a.factor)⁻¹))
          (by rw [← leg_mul, mul_inv_cancel, leg_one])
          (by rw [← leg_mul, inv_mul_cancel, leg_one])
          (lap_twist ..)
    _ = _ := by rw [hs.lap, Matrix.trace_diagonal]

variable [NeZero n]

public lemma fiber_contract (k) (i j) :
    ((creator d (O.Fiber θ s))ᵀ * (motion d θ (O.point θ s) k * creator d (O.Fiber θ s))) i j =
      algebraMap ℂ (O.Fiber θ s) (((creator d ℂ)ᵀ * (motion d θ s k * creator d ℂ)) i j) := by
  apply freeze θ O s (fun {R} _ x => ((creator d R)ᵀ * (motion d θ x k * creator d R)) i j)
  · intro R _ f
    change ((creator d O)ᵀ * (motion d θ O.x k * creator d O)).map f i j = _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
      map_creator, map_motion]
  · intro g y
    have h : rho (initialWord d) g * creator d ℂ = creator d ℂ := by
      rw [intertwines_creator d g, rho_nil, Matrix.mul_one]
    have h' := (intertwines_creator (R := ℂ) d).transpose g
    apply Matrix.ext_iff.mpr _ i j
    conv_lhs => enter [2,2]; rw [← h]
    rw [← Matrix.mul_assoc (motion d θ _ k), motion_twist, Matrix.mul_assoc (rho _ g),
      ← Matrix.mul_assoc, ← h', rho_nil, Matrix.one_mul]

private lemma fiber_integral (k) : IsIntegral ℂ (motion d θ (O.point θ s) k) := by
  let p := (motion d θ s k).charpoly
  let R := O.Fiber θ s
  let M := motion d θ (O.point θ s) k
  have h : M.charpoly = p.map (algebraMap ℂ R) := by
    ext l
    rw [coeff_map]
    apply freeze θ O s (fun x => (motion d θ x k).charpoly.coeff l)
    · intro B _ f
      rw [← map_motion, Matrix.charpoly_map, coeff_map]
    · intro g y
      have e := transport Matrix.charpoly Matrix.charpoly_mul_comm _ _
        (rho (initialWord d) g) (rho (initialWord d) g⁻¹)
        (by rw [← rho_mul, mul_inv_cancel, rho_one])
        (by rw [← rho_mul, inv_mul_cancel, rho_one])
        (motion_twist d θ y g k)
      rw [e]
  refine ⟨p, Matrix.charpoly_monic _, ?_⟩
  change aeval M p = 0
  rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℂ R _).symm, ← h, Matrix.aeval_self_charpoly]

private lemma finite_movers {κ : Type} [Fintype κ] {A : Type} [Ring A] [Algebra ℂ A]
    (m : (κ → ℤ) → A) (m0 : m 0 = 1) (ma : ∀ k l, m (k + l) = m k * m l)
    (hi : ∀ k, IsIntegral ℂ (m k)) :
    (Submodule.span ℂ (Set.range m)).FG := by
  classical
  let p (k : κ → ℤ) := (Algebra.adjoin ℂ ({m k} : Set A))
  have pow (k : κ → ℤ) (a : ℕ) : m (a • k) ∈ p k := by
    induction a with
    | zero => rw [zero_smul, m0]; exact (p k).one_mem
    | succ a ih =>
      rw [succ_nsmul, ma]
      exact (p k).mul_mem ih (Algebra.subset_adjoin rfl)
  have slot (i : κ) : ∃ V : Submodule ℂ A, V.FG ∧ ∀ b, m (Pi.single i b) ∈ V := by
    refine ⟨(p (Pi.single i 1)).toSubmodule ⊔ (p (Pi.single i (-1))).toSubmodule,
      (hi _).fg_adjoin_singleton.sup (hi _).fg_adjoin_singleton, fun b => ?_⟩
    have step (t : ℤ) (a : ℕ) : m (Pi.single i ((a : ℤ) * t)) ∈ p (Pi.single i t) := by
      have e : Pi.single i ((a : ℤ) * t) = a • (Pi.single i t : κ → ℤ) := by
        funext j
        by_cases h : j = i <;> simp [h]
      rw [e]
      exact pow _ _
    cases b with
    | ofNat a =>
      apply Submodule.mem_sup_left
      simpa using step 1 a
    | negSucc a =>
      apply Submodule.mem_sup_right
      change m (Pi.single i (-((a + 1 : ℕ) : ℤ))) ∈ p (Pi.single i (-1))
      simpa only [mul_neg_one] using step (-1) (a + 1)
  have part (s : Finset κ) : ∃ V : Submodule ℂ A, V.FG ∧
      ∀ k : κ → ℤ, m (∑ i ∈ s, Pi.single i (k i)) ∈ V := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, Submodule.fg_span_singleton (m 0), fun _ => by
        rw [Finset.sum_empty]; exact Submodule.subset_span rfl⟩
    | insert i s his ih =>
      obtain ⟨U, hU, h⟩ := slot i
      obtain ⟨V, hV, g⟩ := ih
      exact ⟨U * V, hU.mul hV, fun k => by
        rw [Finset.sum_insert his, ma]
        exact Submodule.mul_mem_mul (h _) (g k)⟩
  obtain ⟨V, hV, h⟩ := part Finset.univ
  refine hV.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  change m k ∈ V
  simpa only [Finset.univ_sum_single] using h k

variable (θ) (s)

/-- Determinant orbit inside tensors over the Satake scheme fiber. -/
@[expose] public def motionOrbit : Submodule ℂ (Vec (initialWord d) (O.Fiber θ s)) :=
  Submodule.span ℂ (Set.range (fun k =>
    motion d θ (O.point θ s) k * creator d (O.Fiber θ s)))

public lemma finite_motionOrbit : Module.Finite ℂ (motionOrbit d θ O s) := by
  let m := motion d θ (O.point θ s)
  have h := finite_movers m (motion_zero ..) (motion_add _ _ _) (fiber_integral d O)
  let R := O.Fiber θ s
  let L : Mat (initialWord d) (initialWord d) R →ₗ[ℂ] Vec (initialWord d) R := {
    toFun v := v * creator d R
    map_add' _ _ := Matrix.add_mul ..
    map_smul' _ _ := Matrix.smul_mul ..
  }
  refine Module.Finite.of_fg ((h.map L).of_le (Submodule.span_le.mpr ?_))
  rintro _ ⟨k, rfl⟩
  exact ⟨m k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
