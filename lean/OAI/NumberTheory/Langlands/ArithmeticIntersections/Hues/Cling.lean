module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Adhere
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Base change with full lengths.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Submodule TensorProduct
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M] {n : ℕ} {r : ℚ}
variable {S : Type} [CommRing S] [Algebra (AinfC p) S]

open Function
variable {v : S → ℝ≥0∞}

lemma Adhere.all (hv : Adhere p v) (h : BoxBound p M n r) :
    mass v (S ⊗[A] M) ≤ boxLen p M := by
  let Y (s : Finset M) := span A (s : Set M)
  let Z s := emit (drip A S) (Y s)
  have d : Directed (· ≤ ·) Z := by
    classical
    exact fun s t ↦ ⟨s ∪ t, emit_mono (span_mono (by simp)), emit_mono (span_mono (by simp))⟩
  have e : ⨆ s, Z s = ⊤ := by
    refine top_unique ?_
    conv_lhs => rw [← emit_drip_top]
    refine emit_le.mpr (fun x _ ↦ ?_)
    have hx : x ∈ Y {x} := subset_span (by simp)
    exact (le_iSup Z {x}) (mem_emit _ hx)
  rw [mass, ← e, valGap_iSup Z d, boxLen, boxOut_eq]
  refine iSup_le (fun s ↦ ?_)
  have g := emit_le_gap (baseGrav p) hv.toGrav (fun a ↦ (hv.base a).le)
    (drip A S) (kill_base h) ⊥ (show (Y s).FG from ⟨_, rfl⟩)
  rw [emit_bot] at g
  exact g.trans (valGap_mono le_top le_rfl)

structure Cling (p : ℕ) [Fact p.Prime] [Algebra (AinfC p) S]
    (v : S → ℝ≥0∞) : Prop extends Adhere p v where
  regular (r : ℚ) : BoxRegularMod (p : S) (algebraMap (AinfC p) S (boxBracket p r))

namespace Cling

variable (hv : Cling p v)
include hv

lemma rect (n : ℕ) (r : ℚ) :
    mass v (S ⊗[A] (A ⧸ boxRect p n r)) = boxLen p (A ⧸ boxRect p n r) := by
  have e : (boxRect p n r).map (algebraMap A S) =
      boxPair ((p : S)^n) (algebraMap A S (boxBracket p r)) := by
    rw [boxRect, boxPair, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_pow, map_natCast]
    rfl
  rw [← mass_congr v (Ideal.qoutMapEquivTensorQout S), boxLen_rect, e,
      hv.toGrav.mass_rect (hv.regular r), hv.base, boxVal_boxBracket]

lemma fin (h : mass v (S ⊗[A] M) = boxLen p M) (k : ℕ) :
    mass v (S ⊗[A] (Fin k → M)) = boxLen p (Fin k → M) := by
  rw [mass_congr v (piRight A S S (fun _ : Fin k ↦ M)), hv.toGrav.mass_fin, h,
    boxLen_pi_const, Nat.card_fin]

lemma descend {N : Type} [AddCommGroup N] [Module A N]
    (g : M →ₗ[A] N) (hg : Surjective g) (h : BoxBound p M n r)
    (hf : boxLen p M ≠ ∞) (he : mass v (S ⊗[A] M) = boxLen p M) :
    mass v (S ⊗[A] N) = boxLen p N := by
  have e := boxLen_exact g.ker.subtype g g.ker.subtype_injective g.exact_subtype_ker_map hg
  rw [e] at hf
  refine le_antisymm (hv.toAdhere.all (h.of_surjective g hg)) ?_
  refine ENNReal.le_of_add_le_add_left (ENNReal.add_ne_top.mp hf).1 ?_
  rw [← e, ← he, hv.toGrav.mass_exact (g.ker.subtype.baseChange S) (g.baseChange S)
    (lTensor_exact S g.exact_subtype_ker_map hg) (LinearMap.baseChange_surjective S hg)]
  exact add_le_add ((valGap_mono le_rfl bot_le).trans (hv.toAdhere.all (h.submodule _))) le_rfl

theorem tensor [Module.Finite (AinfC p) M] (h : BoxBound p M n r) :
    mass v (S ⊗[A] M) = boxLen p M := by
  obtain ⟨k,g,hg⟩ := h.cover
  have hc : BoxBound p (Fin k → A ⧸ boxRect p n r) n r :=
    BoxBound.pi (fun _ ↦ boxBound_rect ..)
  exact hv.descend g hg hc hc.len_ne_top (hv.fin (hv.rect n r) k)
