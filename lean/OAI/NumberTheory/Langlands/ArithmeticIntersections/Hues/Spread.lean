module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.TinVal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Adhere
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.Vanish
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.FogPerfect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Scroll

/-!
# Specialization of module length along a residue disk filter.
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

lemma hazeAdhere : Adhere p (hazeVal d) := by
  refine ⟨tinGrav p (Fog d), fun x ↦ ?_⟩
  have h : ‖(algebraMap A (Haze d) x).coeff 0‖ = ‖x.coeff 0‖ :=
    norm_embed d _
  unfold hazeVal boxVal
  rw [h]

lemma hazeTransfer (h : BoxBound p M n r) :
    Transfer p (hazeVal d) (boxVal p) d.fronds (spout (M := M) (mistify d))
      (fun z ↦ soak (blot d z)) where
  gv := (hazeAdhere d).toGrav
  gw := baseGrav p
  onto := mistify_surj d
  spread := soak_zero _ _ _ (mistify_surj d) (fun a ha x =>
    (blot_vanish d h a ha).mono (fun _ h ↦ h x))
  fare a := by
    change ∀ᶠ z in d.fronds, boxVal p (blot d z a) ≤ hazeVal d (mistify d a)
    by_cases hz : ‖(mistify d a).coeff 0‖ = 0
    · exact .of_forall (fun _ ↦ by rw [hazeVal, ite_eq_left hz]; exact le_top)
    filter_upwards [coeff_exact d a 0 hz] with z he
    rw [boxVal, hazeVal, he]

lemma spread_gap [Module.Finite (AinfC p) M] (h : BoxBound p M n r)
    {Y : Submodule (Film d) (Film d ⊗[A] M)} (hy : Y.FG) :
    Tendsto (fun z ↦ boxOut p (emit (soak (blot d z)) Y) ⊥) d.fronds
      (𝓝 (valGap (hazeVal d) (emit (spout (mistify d)) Y) ⊥)) := by
  simp_rw [boxOut_eq]
  refine (hazeTransfer d h).tendsto (kill_tensor h) Module.Finite.fg_top
    ((hazeAdhere d).finite h _ _) (fun i ↦ ?_) hy
  have hs : Function.Surjective (soak (M := M) (blot d i)) :=
    fun x ↦ ⟨_, soak_drip _ x⟩
  rw [emit_top (spout_surj _ (mistify_surj d)), emit_top hs, ← boxOut_eq]
  exact (hazeAdhere d).le h
