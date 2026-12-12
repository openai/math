module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Block

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}

open Matrix OAI.NumberTheory.Transcendence.Groups
variable {I J : Type} [FrameIx I] [FrameIx J]

local notation "φ" => algebraMap (★ ℤ) (★ ℂ)

theorem maps_pin [Finite I] (X : I → b.Orb Unit) (i : I) :
    Maps (pin _ i) (X i) (stack X) := by
  let := Fintype.ofFinite I
  rw [← map_pin φ,maps_integral]
  intro K
  rw [band_stack]
  exact arr_send (fun i => band K (X i)) i

theorem maps_eye [Finite I] (X : I → b.Orb Unit) (i : I) :
    Maps (eye _ i) (stack X) (X i) := by
  let := Fintype.ofFinite I
  rw [← map_eye φ,maps_integral]
  intro K
  rw [band_stack]
  exact arr_read (fun i => band K (X i)) i

theorem stack_maps [Fintype I] [Finite J] (f : Matrix J I (★ ℂ)) (X : I → b.Orb Unit)
    (Y : b.Orb J) :
    Maps f (stack X) Y ↔ ∀ i, Maps (f * pin _ i) (X i) Y := by
  classical
  refine ⟨fun h i => h.comp (maps_pin _ i),fun h => ?_⟩
  rw [← Matrix.mul_one f, ← sum_pin_eye, Matrix.mul_sum]
  refine maps_sum fun i _ => ?_
  rw [← Matrix.mul_assoc]
  exact (h i).comp (maps_eye _ i)

theorem maps_stack [Finite I] [Fintype J] (f : Matrix J I (★ ℂ)) (X : b.Orb I)
    (Y : J → b.Orb Unit) :
    Maps f X (stack Y) ↔ ∀ j, Maps (eye _ j * f) X (Y j) := by
  classical
  refine ⟨fun h i => (maps_eye _ i).comp h,fun h => ?_⟩
  rw [← Matrix.one_mul f, ← sum_pin_eye, Matrix.sum_mul]
  refine maps_sum fun i _ => ?_
  rw [Matrix.mul_assoc]
  exact (maps_pin _ i).comp (h i)

theorem stack_le [Finite I] (X : I → b.Orb Unit) (Y : b.Orb I) :
    stack X ≤ Y ↔ ∀ i, Maps (pin _ i) (X i) Y := by
  classical
  let := Fintype.ofFinite I
  rw [← maps_one,stack_maps]
  simp

theorem le_stack [Finite I] (Y : b.Orb I) (X : I → b.Orb Unit) :
    Y ≤ stack X ↔ ∀ i, Maps (eye _ i) Y (X i) := by
  classical
  let := Fintype.ofFinite I
  rw [← maps_one,maps_stack]
  simp

theorem maps_unit (f : Matrix Unit Unit (★ ℂ)) (X Y : b.Orb Unit) :
    Maps f X Y ↔ (f () () ≠ 0 → scale (f () ()) X ≤ Y) := by
  have e : f = f () () • (1 : Matrix Unit Unit (★ ℂ)) := by ext ⟨⟩ ⟨⟩; simp
  exact (congrArg (fun z => Maps z X Y) e).to_iff.trans (maps_scalar ..)

/-- Scalar arrow test. -/
theorem maps_stacks [Finite I] [Finite J] (f : Matrix J I (★ ℂ))
    (X : I → b.Orb Unit) (Y : J → b.Orb Unit) :
    Maps f (stack X) (stack Y) ↔ ∀ j i, f j i ≠ 0 → scale (f j i) (X i) ≤ Y j := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [maps_stack]
  simp [stack_maps, maps_unit, mul_pin, eye_mul]

section
variable [Finite I]

theorem conj_stack (X : I → b.Orb Unit) :
    conj (stack X) = stack (fun i => conj (X i)) := by
  rw [le_antisymm_iff]
  rw [le_stack, stack_le]
  exact ⟨fun i => (map_eye (starRingEnd (★ ℂ)) i) ▸ (maps_eye X i).conjugate,
    fun i => (map_pin (starRingEnd (★ ℂ)) i) ▸ (maps_pin X i).conjugate⟩

theorem scale_stack {z : ★ ℂ} (hz : z ≠ 0) (X : I → b.Orb Unit) :
    scale z (stack X) = stack (fun i => scale z (X i)) :=
  le_antisymm ((le_stack ..).mpr fun i => (maps_eye X i).scale hz)
    ((stack_le ..).mpr fun i => (maps_pin X i).scale hz)

end

theorem stack_unit (X : Unit → b.Orb Unit) : stack X = X () := by
  have p : pin (★ ℂ) () = 1 := by ext ⟨⟩ ⟨⟩; simp [pin_apply]
  have e : eye (★ ℂ) () = 1 := by simp [eye,p]
  exact le_antisymm (by simpa [e] using maps_eye X ()) (by simpa [p] using maps_pin X ())

theorem tensor_stack [Finite I] [Finite J] (X : I → b.Orb Unit) (Y : J → b.Orb Unit) :
    tensor (stack X) (stack Y) = stack (Sum.elim X Y) := by
  classical
  apply eq_of_ht_le
  · rw [tensor_le,maps_stacks,maps_stacks]
    constructor <;> rintro (j|j) i <;> simp [matInl,matInr,one_apply] <;> rintro rfl <;> simp
  · let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    simp [ht_stack,Fintype.sum_sum_type]

theorem stack_sum [Finite I] [Finite J] (X : I ⊕ J → b.Orb Unit) :
    stack X = tensor (stack (fun i => X (.inl i))) (stack (fun j => X (.inr j))) := by
  rw [tensor_stack]
  congr; funext i; cases i <;> rfl

open OAI.NumberTheory.Transcendence.MatrixApprox in
theorem maps_basisMap [Finite I] [Finite J] (p : I → J)
    (X : I → b.Orb Unit) (Y : J → b.Orb Unit) :
    Maps (basisMap _ p) (stack X) (stack Y) ↔ ∀ i, X i ≤ Y (p i) := by
  classical
  rw [maps_stacks]
  refine ⟨fun h i => ?_,fun h j i => ?_⟩
  · simpa [basisMap_apply] using h (p i) i
  · by_cases e : j = p i
    · subst j; simpa [basisMap_apply] using h i
    simp [basisMap_apply,e]

theorem play_stack_le [Fintype I] [DecidableEq I]
    {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X Y : I → b.Orb Unit) :
    play g (stack X) ≤ stack Y ↔ ∀ j i, g j i ≠ 0 → scale (g j i) (X i) ≤ Y j := by
  rw [← maps_gl hg,maps_stacks]

theorem play_diagonal [Finite I] [DecidableEq I] {f : I → ★ ℂ} (ne : ∀ i, f i ≠ 0)
    (X : I → b.Orb Unit) :
    play (diagonal f) (stack X) = stack (fun i => scale (f i) (X i)) := by
  let := Fintype.ofFinite I
  have d : (diagonal f).det ≠ 0 := by simp [Finset.prod_eq_zero_iff,ne]
  have inv : (diagonal f)⁻¹ = diagonal (fun i => (f i)⁻¹) := by
    apply inv_eq_left_inv
    simp [ne]
  apply le_antisymm
  · rw [play_stack_le d]
    intro j i
    obtain rfl|e := eq_or_ne j i <;> simp [*]
  · rw [le_play d, play_stack_le (inv_det_ne d), inv]
    intro j i
    obtain rfl|e := eq_or_ne j i
    · simpa [ne] using (scale_inv_scale (ne j) (X j)).le
    simp [e]

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
