module

public import OAI.Geometry.PlaneColoring.Sea.CrossingCochains
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Linear duality tools for constructing cochains.
-/
@[expose] public section

noncomputable section
namespace OAI.Geometry.PlaneColoring.Sea
open Submodule CharTwo

variable {ι V : Type*}

lemma bit_ne : ∀ x : F₂, x ≠ 0 → x = 1 := by decide

/-- Linear constraints over F₂ are consistent iff all finite dependencies are. -/
lemma lin_dual [AddCommGroup V] [Module F₂ V] (x : ι → V) (b : ι → F₂)
    (H : ∀ z : Finset ι, ∑ t ∈ z, x t = 0 → ∑ t ∈ z, b t = 0) :
    ∃ L : V →ₗ[F₂] F₂, ∀ t, L (x t) = b t := by
  let y t := (x t, b t)
  have hn : (0,1) ∉ span F₂ (Set.range y) := by
    intro e
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp e
    have hh : ∑ i ∈ c.support, y i = (0,1) := by
      rw [← hc]
      exact Finset.sum_congr rfl (fun i hi => by
        simp only [bit_ne _ (Finsupp.mem_support_iff.mp hi), one_smul])
    simp only [y, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at hh
    exact one_ne_zero (hh.2.symm.trans (H _ hh.1))
  obtain ⟨L, hn, hk⟩ := exists_le_ker_of_notMem hn
  refine ⟨L.comp (LinearMap.inl ..), fun t => ?_⟩
  have : L ((x t, 0) + b t • (0,1)) = 0 := by
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
    exact LinearMap.mem_ker.mp (hk (subset_span ⟨t, rfl⟩))
  rw [map_add, map_smul, bit_ne _ hn, smul_eq_mul, mul_one] at this
  exact CharTwo.add_eq_zero.mp this

/-- Triangle equations with support. `far` may restrict attention to tested edges. -/
lemma triangle_dual
    (a b c : ι → V) (far : V → V → Prop) (q : ι → F₂)
    (H : ∀ z : Finset ι,
      (∀ f : V → V → F₂, (∀ u v, far u v → f u v = 0) →
        ∑ t ∈ z, (f (a t) (b t) + f (b t) (c t) + f (a t) (c t)) = 0) →
      ∑ t ∈ z, q t = 0) :
    ∃ f : V → V → F₂,
      (∀ u v, far u v → f u v = 0) ∧
      ∀ t, f (a t) (b t) + f (b t) (c t) + f (a t) (c t) = q t := by
  let S := {f : V → V → F₂ // ∀ u v, far u v → f u v = 0}
  let e (u v : V) (f : S) := f.val u v
  let x t := e (a t) (b t) + e (b t) (c t) + e (a t) (c t)
  have hx : ∀ z : Finset ι, ∑ t ∈ z, x t = 0 → ∑ t ∈ z, q t = 0 := by
    intro z hz
    exact H z fun f hf => by
      have hp := congrFun hz ⟨f,hf⟩
      rw [Finset.sum_apply] at hp
      exact hp
  obtain ⟨L,hL⟩ := lin_dual x q hx
  refine ⟨fun u v => L (e u v), fun u v h => ?_, fun t => ?_⟩
  · simp only [show e u v = 0 from funext (fun f => f.property u v h), map_zero]
  · rw [← map_add, ← map_add]
    exact hL t

/-- The mod 2 self-pairing sees only the diagonal. -/
lemma diagonal_sum (z : Finset ι) (f : ι → ι → F₂)
    (hs : ∀ x y, f x y = f y x) :
    ∑ t ∈ z, ∑ s ∈ z, f t s = ∑ t ∈ z, f t t := by
  classical
  induction z using Finset.induction_on with
  | empty => simp
  | @insert t z h ih =>
    simp only [Finset.sum_insert h, Finset.sum_add_distrib, ih]
    have : ∑ s ∈ z, f t s = ∑ s ∈ z, f s t :=
      Finset.sum_congr rfl fun s _ => hs t s
    rw [this, ← add_assoc, CharTwo.add_cancel_right]
