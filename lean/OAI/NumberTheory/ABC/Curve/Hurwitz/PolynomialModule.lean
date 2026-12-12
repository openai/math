module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.Filtration
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Finiteness and freeness
-/

public section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

namespace DegreeFiltration

variable (h : DegreeFiltration V N g)
include h

lemma eventually_mem (x : A) : ∀ᶠ i in atTop, x ∈ V i := by
  obtain ⟨j, hj⟩ := h.exhaustive x
  exact eventually_atTop.mpr ⟨j, fun _ hi ↦ h.mono hi hj⟩

lemma pow_mem {i : ℕ} {x : A} (hx : x ∈ V i) (m : ℕ) :
    x ^ m ∈ V (i * m) := by
  induction m with
  | zero => simpa using h.one
  | succ m ih => simpa only [pow_succ, Nat.mul_succ] using h.mul ih hx

variable [IsScalarTower k k[X] A]

lemma of_degree {d} {p : k[X]} (hp : p.natDegree ≤ d) : algebraMap k[X] A p ∈ V d := by
  classical
  suffices H : degreeLE k d ≤
      (V d).comap (IsScalarTower.toAlgHom k k[X] A).toLinearMap from
    H (mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp))
  rw [degreeLE_eq_span_X_pow, Submodule.span_le]
  rintro _ hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  have hi' := Finset.mem_range.mp hi
  change algebraMap k[X] A (X ^ i) ∈ V d
  rw [map_pow]
  exact h.mono (show 1 * i ≤ d by omega) (h.pow_mem h.variable_mem i)

lemma of_smul {i d} {p : k[X]} {x : A} (hp : p.natDegree ≤ d) (hx : x ∈ V i) :
    p • x ∈ V (d + i) := by
  rw [Algebra.smul_def]
  exact h.mul (h.of_degree hp) hx

lemma moduleFinite : Module.Finite k[X] A := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h.generation
  let M := Submodule.span k[X] (V s : Set A)
  have hgen : M = ⊤ := by
    refine eq_top_iff.mpr fun x hx ↦ ?_
    clear hx
    obtain ⟨i, hi, hx⟩ := ((eventually_ge_atTop s).and (h.eventually_mem x)).exists
    induction i, hi using Nat.le_induction generalizing x with
    | base => exact Submodule.subset_span hx
    | succ i hi ih =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hs i hi x hx
      rw [parameter, ← Algebra.smul_def]
      exact M.add_mem (ih y hy) (M.smul_mem _ (ih z hz))
  constructor
  rw [← hgen]
  exact (Module.Finite.iff_fg.mp (h.finite s)).span

omit [IsScalarTower k k[X] A] in
lemma transcendental [IsDomain A] [IsAlgClosed k] : Transcendental k (parameter k A) := by
  rintro ⟨p, hp, he⟩
  obtain ⟨c, hc⟩ : parameter k A ∈ (algebraMap k A).range :=
    (IsAlgClosed.splits p).mem_range_of_isRoot hp (by simpa only [IsRoot, eval_map_algebraMap] using he)
  -- Scalar parameter would force V to stabilize.
  obtain ⟨i, hi⟩ := eventually_atTop.mp (h.generation.and h.hilbert)
  obtain ⟨gen, hilb⟩ := hi i le_rfl
  have H : V (i + 1) = V i := by
    refine le_antisymm (fun x hx ↦ ?_) (h.mono (Nat.le_succ _))
    obtain ⟨y, hy, z, hz, rfl⟩ := gen x hx
    rw [← hc, ← Algebra.smul_def]
    exact (V i).add_mem hy ((V i).smul_mem c hz)
  have hilb' := (hi (i + 1) (Nat.le_succ i)).2
  rw [H, Nat.mul_succ] at hilb'
  have := h.positive
  omega

lemma moduleFree [IsDomain A] [IsAlgClosed k] : Module.Free k[X] A := by
  have := h.moduleFinite
  rw [free_iff_isTorsionFree, isTorsionFree_iff_algebraMap_injective]
  change Function.Injective (IsScalarTower.toAlgHom k k[X] A)
  rw [show IsScalarTower.toAlgHom k k[X] A = aeval (parameter k A) by ext; simp [parameter]]
  exact transcendental_iff_injective.mp h.transcendental

end DegreeFiltration
end OAI.NumberTheory.ABC.Curve.Hurwitz
