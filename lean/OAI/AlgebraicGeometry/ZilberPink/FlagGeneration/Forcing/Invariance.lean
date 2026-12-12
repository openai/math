module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Loss
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Operations
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Stabilization
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.CoordsProof

/-!
# Filtered operators preserve transverse flags on objects with scalar action
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

variable {K : Type} [Field K] [CharZero K]
section
variable {n : Type} [DecidableEq n] [Fintype n]

private lemma place {T : Op K n}
    (h : ∀ a : K⟦X⟧, ∀ v, T (a • v) = a • T v) :
    ∃ M, ∀ v, T v = M *ᵥ v := by
  let D : Module.End K⟦X⟧ (n → K⟦X⟧) := { T with map_smul' := h }
  obtain ⟨M,e⟩ := Matrix.toLin'.surjective D
  exact ⟨M, fun v => congr($e v).symm⟩

omit [DecidableEq n] in
private lemma margin {T : Op K n} {M} (e : ∀ v, T v = M *ᵥ v) {l F} (g : Loss l F T) :
    ∀ i, ∀ v ∈ F i, M.map (algebraMap _ _) *ᵥ v ∈ F (i-l) := by
  intro i v hv
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K⟦X⟧) v
  choose w hw using hb
  let a := algebraMap _ K⸨X⸩ b.val
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
    (nonZeroDivisors.ne_zero b.property)
  have h : latticeCoord w = a • v := funext fun j => (hw j).trans (Algebra.smul_def _ _)
  have hw : w ∈ F.integral i := by
    rw [ModuleFlag.mem_integral, h]
    exact (F i).smul_mem a hv
  have hy := g i _ hw
  rwa [ModuleFlag.mem_integral, e, latticeCoord_mulVec, h, mulVec_smul,
    Submodule.smul_mem_iff _ ha] at hy

end
namespace FlagCategory

variable {C : FlagCategory K} {I : Type} [DecidableEq I] [Fintype I] {X : C.FlagObject I}
  {F : ModuleFlag K I}

private lemma linear_loss (pin : X.HasScalarAction) (anti : Antitone F)
    {m} (T : C.FilteredOperator m)
    (lin : ∀ {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I)
      (a : K⟦X⟧) v, T.op X (a • v) = a • T.op X v) :
    ∀ i, ∀ v ∈ F i, centerCoord (T.op X (PowerSeries.C ∘ v)) ∈ F (i-m) := by
  let M {I : Type} [DecidableEq I] [Fintype I] (Y : C.FlagObject I) := (place (lin Y)).choose
  have e {I : Type} [DecidableEq I] [Fintype I] (Y : C.FlagObject I) :
      ∀ v, T.op Y v = M Y *ᵥ v := (place (lin Y)).choose_spec
  let ι := algebraMap K⟦X⟧ K⸨X⸩
  let D : C.CompatibleOperator m :=
    { mat := fun Y => (M Y).map ι
      loss := fun {I} _ _ {Y} _ h => margin (e Y) (T.loss h)
      natural := by
        intro _ _ _ _ _ _ Y Z f hf
        have h : M Z * castA f = castA f * M Y := ext_of_mulVec_single fun j => by
          rw [← mulVec_mulVec, ← e, T.natural hf, e, mulVec_mulVec]
        simpa only [Matrix.map_mul, mapCastA_L] using
          congrArg (fun g => Matrix.map g (algebraMap _ K⸨X⸩)) h }
  let a := M C.one () ()
  have sc : M X = a • (1 : Matrix I I _) := by
    have h : (M X).map ι = (ι a) • (1 : Matrix I I _) := pin m D
    ext1 i j
    have inj : Function.Injective ι := IsFractionRing.injective ..
    apply inj
    simpa only [map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, map_mul,
      apply_ite ι, map_one, map_zero] using congrFun (congrFun h i) j
  intro i v hv
  rw [e, sc, smul_mulVec, one_mulVec, centerCoord_smul, centerCoord_C]
  by_cases hm : 0 ≤ m
  · exact Submodule.smul_mem _ _ (anti (by omega) hv)
  · have h := T.loss C.test_one 0 (fun _ => 1)
    rw [ModuleFlag.integral_jump, ModuleFlag.jump, ite_eq_left (le_refl _), ModuleFlag.jump, ite_eq_right (by omega), e] at h
    have ha : a = 0 := by
      simpa [a, mulVec, dotProduct] using congrFun
        (Submodule.mem_bot _ |>.mp (h Submodule.mem_top)) ()
    rw [ha, map_zero, zero_smul]
    exact Submodule.zero_mem _

theorem FlagObject.HasScalarAction.regulated (pin : X.HasScalarAction) (rich : C.Rich)
    (finite : Algebra.trdeg ℚ K < Cardinal.aleph0) (anti : Antitone F)
    (griff : ∀ d, F.Griff (covK X.conn d)) : X.PreservesTransverse F := by
  obtain ⟨B⟩ := nonempty_coords finite
  let := Fintype.ofFinite B.ι
  unfold PreservesTransverse
  apply X.loss_induction
  · intro m T h i v _
    rw [h, LinearMap.zero_apply, map_zero]
    exact Submodule.zero_mem _
  intro m ih T i v hv
  obtain ⟨U, lin, hu⟩ := exists_linear_pruned rich B T
  obtain ⟨n,h⟩ := hu X
  have ok := linear_loss pin anti U lin i v hv
  rw [h] at ok
  clear h
  induction n with
  | zero => exact ok
  | succ n inner =>
    apply inner
    rw [prune_succ, LinearMap.sub_apply, _root_.map_sub] at ok
    apply (F (i-m)).sub_mem_iff_left _ |>.mp ok
    rw [LinearMap.smul_apply, map_rat_smul]
    apply ((F (i-m)).restrictScalars ℚ).smul_mem
    obtain ⟨V,hV⟩ := exists_pruned rich B T n
    rw [← hV, euler_apply, LinearMap.sum_apply, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [LinearMap.comp_apply]
    cases j with
    | none =>
      rw [Coords.dirA, Option.map_none, covA_none_C, map_zero, map_zero]
      exact Submodule.zero_mem _
    | some j =>
      rw [Coords.dirA, Option.map_some, covA_C, show i-m = (i-1)-(m-1) by omega]
      exact ih (V.drop rich (key B (some j))) _ _ (griff _ _ _ hv)

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
