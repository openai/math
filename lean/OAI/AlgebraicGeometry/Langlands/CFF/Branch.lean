module

public import OAI.AlgebraicGeometry.Langlands.CFF.Place
public import Mathlib.Analysis.Normed.Field.Basic

/-! # Classical points on a branch of the constant curve -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable (K : Type*) [NormedField K]
  (k F : Type*) [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k] [Algebra k K]

/-- A `K`-point of the complete curve, specializing to `w`. -/
structure Branch where
  w : Place k F
  ρ : w.ring →ₐ[k] K
  le_one (x) : ‖ρ x‖ ≤ 1
  param : ‖ρ w.param‖ < 1

variable {K k F}

namespace Branch

variable (b : Branch K k F)

/-- Modulus of local parameter. -/
def paramNorm : ℝ := ‖b.ρ b.w.param‖

theorem paramNorm_nonneg : 0 ≤ b.paramNorm := norm_nonneg _

theorem paramNorm_lt_one : b.paramNorm < 1 := b.param

open Classical in
/-- Evaluation of a meromorphic function. Set to zero at poles. -/
def eval (f : F) : K :=
  if h : f ∈ b.w.ring then b.ρ ⟨f, h⟩ else (b.ρ ⟨f⁻¹, (b.w.valuation f).resolve_left h⟩)⁻¹

/-- Point in the affine chart with pole set `S`. -/
def Valid (S : Set (Place k F)) : Prop := b.w ∈ S → 0 < b.paramNorm

@[simp]
theorem eval_coe (x : b.w.ring) : b.eval x = b.ρ x :=
  dite_eq_left x.property

theorem eval_of_mem {x : F} (hx : x ∈ b.w.ring) :
    b.eval x = b.ρ ⟨x, hx⟩ := dite_eq_left hx

theorem norm_of_unit {u : b.w.ring} (hu : IsUnit u) : ‖b.ρ u‖ = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  exact le_antisymm (b.le_one _) (calc
    1 = ‖b.ρ u‖ * ‖b.ρ v‖ := by rw [← norm_mul, ← map_mul, hv, map_one, norm_one]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (b.le_one _))

private theorem norm_aux (x : b.w.ring) (hx : (x : F) ≠ 0) :
    ‖b.ρ x‖ = b.paramNorm ^ b.w.ord x := by
  obtain ⟨u, hu, he⟩ := b.w.exists_factor hx
  let n := b.w.ord x
  have hn : b.w.ord x = n.toNat := (Int.toNat_of_nonneg (b.w.ord_nonneg x.property)).symm
  rw [hn, zpow_natCast] at he ⊢
  have h : x = u * b.w.param ^ n.toNat := Subtype.ext he
  rw [h, map_mul, norm_mul, b.norm_of_unit hu, one_mul, map_pow, norm_pow]
  rfl

theorem norm_eval {x : F} (hx : x ≠ 0) :
    ‖b.eval x‖ = b.paramNorm ^ b.w.ord x := by
  unfold eval
  split
  · exact b.norm_aux _ hx
  · rw [norm_inv, b.norm_aux _ (inv_ne_zero hx)]
    simp

@[ext]
theorem ext (b' : Branch K k F) (hw : b.w = b'.w) (he : b.eval = b'.eval) : b = b' := by
  cases b; cases b'; cases hw
  congr
  ext x
  simpa using congrFun he x

theorem injective (hb : 0 < b.paramNorm) : Function.Injective b.ρ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  change (x : F) = 0
  by_contra h
  have : 0 < ‖b.ρ x‖ := (b.norm_aux x h).symm ▸ zpow_pos hb _
  rw [hx, norm_zero] at this
  exact this.false

def evalField (hb : 0 < b.paramNorm) : F →ₐ[k] K :=
  IsFractionRing.liftAlgHom (b.injective hb)

theorem evalField_apply (hb : 0 < b.paramNorm) (x : F) :
    b.evalField hb x = b.eval x := by
  have he (y : b.w.ring) : b.evalField hb y = b.ρ y := by
    change b.evalField hb (algebraMap b.w.ring F y) = _
    rw [evalField, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  unfold eval
  split
  · exact he ⟨_, _⟩
  · rw [← he]; simp

variable {S : Set (Place k F)}

open Classical in
def evalAffine (hb : b.Valid S) : affine S →ₐ[k] K :=
  if h : b.w ∈ S then
    (b.evalField (hb h)).comp (affine S).val
  else
    b.ρ.comp (Subalgebra.inclusion (fun _ hx ↦ mem_affine.mp hx _ h))

theorem evalAffine_apply (hb : b.Valid S) (x : affine S) :
    b.evalAffine hb x = b.eval x := by
  unfold evalAffine
  split
  · exact b.evalField_apply (hb ‹_›) _
  · exact (b.eval_of_mem (mem_affine.mp x.property _ ‹_›)).symm

end Branch

end OAI.AlgebraicGeometry.Langlands.CFF
