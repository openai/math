module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Commutator
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# From commutation with coordinates to scalar linearity
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

variable {K : Type} [Field K] [CharZero K] {I : Type}

def key (B : Coords K) : Option B.ι → K⟦X⟧
  | none => PowerSeries.X
  | some i => PowerSeries.C (B.z i)

lemma notch_zero {T : Op K I} {a : K⟦X⟧} :
    coordCommutator a T = 0 ↔ ∀ v, T (a • v) = a • T v := by
  rw [LinearMap.ext_iff]
  simp only [notch_apply, LinearMap.zero_apply, sub_eq_zero]

open PowerSeries in
private lemma clears_aux [Finite I] (B : Coords K) (T : Op K I)
    (h : ∀ i, coordCommutator (key B i) T = 0)
    (h' : ∀ a b, coordCommutator b (coordCommutator a T) = 0) (a : K⟦X⟧) :
    coordCommutator a T = 0 := by
  have s : Rich (insert X (Set.range (C (R := K)))) :=
    ⟨fun c => ⟨C c, Set.mem_insert_of_mem _ (Set.mem_range_self c), constantCoeff_C c⟩,
      1, by simp⟩
  refine LinearMap.ext fun u => (notch_extend s ⊤ ⊥ ?_ a u Submodule.mem_top :
    coordCommutator a T u ∈ (⊥ : Submodule K⟦X⟧ _))
  rintro _ (rfl|⟨b,rfl⟩) v -
  · rw [show coordCommutator X T = 0 from h none]; exact Submodule.zero_mem _
  let L : K →+ (I → K⟦X⟧) :=
    { toFun := fun x => coordCommutator (C x) T v
      map_zero' := by simp [notch_apply]
      map_add' := fun _ _ => by simp [notch_apply, add_smul, add_sub_add_comm] }
  let D : Derivation ℚ K (I → K⟦X⟧) :=
    ⟨{ L with map_smul' := map_rat_smul L }, by
      show coordCommutator (C 1) T v = 0; simp [notch_apply], by
      intro x y
      have sm (c : K) (w : I → K⟦X⟧) : c • w = C c • w :=
        (IsScalarTower.algebraMap_smul K⟦X⟧ c w).symm
      change coordCommutator (C (x*y)) T v = x • coordCommutator (C y) T v + y • coordCommutator (C x) T v
      rw [map_mul, sm, sm, ← notch_zero.mp (h' (C x) (C y)) v]
      simp only [notch_apply, smul_sub, mul_smul]
      abel⟩
  have e : D = 0 := Fields.deriv_ext B.tb (fun i => by
    change coordCommutator (key B (some i)) T v = _
    rw [h]; rfl)
  exact DFunLike.congr_fun e b

namespace FlagCategory

lemma clears {C : FlagCategory K} (rich : C.Rich) (B : Coords K)
    [DecidableEq I] [Fintype I] (X : C.FlagObject I) :
    ∀ m, ∀ T : C.FilteredOperator m, (∀ i, coordCommutator (key B i) (T.op X) = 0) →
      ∀ a, coordCommutator a (T.op X) = 0 := by
  apply X.loss_induction
  · intro m T h _ a; rw [h, map_zero]
  intro m ih T h
  apply clears_aux B _ h
  exact fun a => ih (T.drop rich a) fun i => by
    change coordCommutator _ (coordCommutator a _) = 0
    rw [notch_comm, h, map_zero]

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
