module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.FrameCriterion
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Transversality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.CoordsProof

/-!
# Realizing transverse flags
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open scoped PowerSeries

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L]

namespace Loop

variable (d : Loop K R L)

open scoped LaurentSeries

variable [IsDomain R] [CharZero L]
variable {i j : Type} [Fintype i] [Fintype j]

lemma run_injective : Injective d.run := by
  refine (injective_iff_map_eq_zero d.run).mpr fun f h => Subtype.ext ?_
  by_contra hn
  exact (d.run_spec f).ne hn h

variable [DecidableEq i]

def omega (M : GL i d.shelf) : Matrix i i d.shelf :=
  (M⁻¹).val * M.val.map (fun f => ⟨_, d.shelf_D f.2⟩)

lemma omega_run (M : GL i d.shelf) :
    (d.omega M).map d.run =
      (M.val.map d.run)⁻¹ * (M.val.map d.run).map d.D := by
  rw [omega, Matrix.map_mul]
  congr 1
  · change ((M⁻¹).map d.run.toRingHom).val = (M.map d.run.toRingHom).val⁻¹
    simp
  · exact Matrix.ext fun _ _ => (d.run_D _).symm

variable [CharZero K]

lemma omega_formal (M : GL i d.shelf) :
    (d.omega M).map d.includePS = FlagGeneration.mount dsA 0 (M.map d.includePS) := by
  rw [omega, Matrix.map_mul, FlagGeneration.mount_zero, ← map_inv]
  rfl

lemma griff_laurent (M : GL i K⟦X⟧) (a : i → ℤ) :
    (framed (M.val.map (algebraMap K⟦X⟧ K⸨X⸩)) a).Griff (cov dsLaurent 0) ↔
    ∀ r s, a r < a s - 1 → FlagGeneration.mount dsA 0 M r s = 0 := by
  have e := FlagGeneration.griff_map_framed dsA 0 M (algebraMap K⟦X⟧ K⸨X⸩)
    dsLaurent (by rw [LaurentSeries.coe_algebraMap]; exact dsLaurent_coe' (K := K)) (IsFractionRing.injective ..) a
  rw [Matrix.map_zero _ (_root_.map_zero _), FlagGeneration.griff_framed] at e
  exact e

lemma FrameExists.horizontal {d : Loop K R L} {F : ModuleFlag K⸨X⸩ i} {a : i → ℤ} {X : Matrix i i R}
    (h : d.FrameExists F a X) :
    F.Griff (cov dsLaurent 0) ↔ ∀ r s, a r < a s - 1 → (X⁻¹ * X.map d.D) r s = 0 := by
  obtain ⟨M,rfl,rfl⟩ := h
  refine (griff_laurent (M.map d.includePS) a).trans ?_
  rw [← d.omega_formal, ← d.omega_run]
  have hi : Injective d.includePS := Subtype.val_injective
  simp only [Matrix.map_apply, map_eq_zero_iff _ hi, map_eq_zero_iff _ d.run_injective]

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability
