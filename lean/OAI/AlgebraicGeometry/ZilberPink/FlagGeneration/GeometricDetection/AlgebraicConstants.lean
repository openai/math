/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.FieldTheory.IsAlgClosed.Basic
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/

module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Algebraic constants characterized by derivations
-/

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems KaehlerDifferential

variable {L : Type} [Field L] [CharZero L]

lemma frozen {x : L} (h : IsAlgebraic ℚ x)
    {R : Type} [CommRing R] [Algebra ℚ R] (f : L →+* R) :
    D ℚ R (f x) = 0 := by
  rw [← forms_D, Fields.D_eq_zero.mpr h, map_zero]

lemma deriv_frozen {x : L} (h : IsAlgebraic ℚ x)
    {R : Type} [CommRing R] [Algebra ℚ R] (f : L →+* R)
    (δ : Derivation ℚ R R) : δ (f x) = 0 := by
  rw [← Derivation.liftKaehlerDifferential_comp_D δ, frozen h, map_zero]

lemma algebraic_mem {x : L} (K : Subfield L) [IsAlgClosed K] (h : IsAlgebraic ℚ x) : x ∈ K := by
  obtain ⟨y,hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
    (⟨x,mem_algebraicClosure_iff.mpr (h.tower_top K)⟩ : algebraicClosure K L)
  exact (show (y:L) = x from congrArg Subtype.val hy) ▸ y.prop

lemma prolong (K : Subfield L) (δ : Derivation ℚ K K) :
    ∃ d : Derivation ℚ L L, ∀ x : K, d x = (δ x : L) := by
  obtain ⟨d,e⟩ := Fields.extend_derivation (E := L) ((Algebra.linearMap K L).compDer δ)
  exact ⟨d,fun x => DFunLike.congr_fun e x⟩
