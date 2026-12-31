module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Ream
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Spread
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.KerGap
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Specialization of kernel rank via stacks.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]
variable (d : Disk (Tilt p (Cp p)))
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M] {n : ℕ} {r : ℚ}

section
variable {S T : Type} [CommRing S] [CommRing T] [Algebra (AinfC p) S] [Algebra (AinfC p) T]

omit [IsAlgClosed (Tilt p (Cp p))] in
lemma range_relay (c : D →+ S ⊗[A] M) (σ : S →ₐ[A] T) :
    (relay σ c).range = emit (spout σ) (ream c).range := by
  rw [relay, ream_range, ream_range, emit_span, ← Set.range_comp]
  rfl

omit [IsAlgClosed (Tilt p (Cp p))] in
lemma range_flush (c : D →+ S ⊗[A] M) (τ : S →ₐ[A] A) :
    (flush τ c).range = emit (soak τ) (ream c).range := by
  rw [flush, extend_range, ream_range, emit_span, ← Set.range_comp]
  rfl

omit [IsAlgClosed (Tilt p (Cp p))] in
lemma fg_ream [Finite D] (c : D →+ S ⊗[A] M) : (ream c).range.FG := by
  rw [ream_range]
  exact Submodule.fg_span (Set.finite_range _)
end

variable [Module.Finite (AinfC p) M] [Finite D]

lemma spread_range (h : BoxBound p M n r) (c : D →+ Film d ⊗[A] M) :
    Tendsto (fun z ↦ valGap (boxVal p) (flush (blot d z) c).range ⊥) d.fronds
      (𝓝 (valGap (hazeVal d) (relay (mistify d) c).range ⊥)) := by
  simp_rw [range_flush, ← boxOut_eq, range_relay]
  exact spread_gap d h (fg_ream _)

lemma spread_ker (h : BoxBound p M n r) (c e : D →+ Film d ⊗[A] M) :
    Tendsto (fun z ↦ boxOut p (flush (blot d z) c).ker (flush (blot d z) e).ker)
      d.fronds (𝓝 (valGap (hazeVal d) (relay (mistify d) c).ker
        (relay (mistify d) e).ker)) := by
  have hc := (hazeAdhere d).finite h (relay (mistify d) c).range ⊥
  rw [(hazeAdhere d).toGrav.ker (ker_relay c e _) hc]
  refine (ENNReal.Tendsto.sub (spread_range d (h.prod h) (stitch c e))
    (spread_range d h c) (.inr hc.ne)).congr (fun z ↦ ?_)
  rw [boxOut_eq]
  refine ((baseGrav p).ker (ker_flush c e _) ?_).symm
  rw [← boxOut_eq]
  exact (boxOut_le_boxLen _ _).trans_lt (lt_top_iff_ne_top.mpr h.len_ne_top)
