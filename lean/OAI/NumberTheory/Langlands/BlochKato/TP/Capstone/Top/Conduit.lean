module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Temperature

/-!
# Temperature of a row matrix isomorphism

This elementary fact serves as a guard for interpreting the
arithmetic comparison using the assembly of mode copies.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
namespace Top
open Scale

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {E : Point} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Module E.R X] [Module E.R Y]
  (A : ACloud E X) (B : ACloud E Y)
  (T : Zoom E)
  {ι : Type} [Fintype ι]

private theorem arrow_add (f g : A.tame →ₗ[E.R] B.tame) :
    A.tmap T B (f + g) = A.tmap T B f + A.tmap T B g := by
  rw [← sub_eq_iff_eq_add, ← A.tmap_sub, add_sub_cancel_right]

private theorem arrow_sum (f : ι → A.tame →ₗ[E.R] B.tame) :
    A.tmap T B (∑ i, f i) = ∑ i, A.tmap T B (f i) := by
  let F : (A.tame →ₗ[E.R] B.tame) →+ (A.Temp T →ₗ[T.target.R] B.Temp T) :=
    ⟨⟨A.tmap T B, A.tmap_zero ..⟩, arrow_add A B T⟩
  exact map_sum F _ _

/-- If a row matrix of actual arrows is an isomorphism, the row matrix on
temperatures (apply tmap to each entry) is an isomorphism too. -/
theorem conduit [DecidableEq ι] (f : (ι → A.tame) ≃ₗ[E.R] B.tame) :
    Function.Bijective (fun x : ι → A.Temp T =>
      ∑ i, A.tmap T B (f.toLinearMap.comp (LinearMap.single E.R (fun _ => A.tame) i)) (x i)) := by
  let c (i : ι) : A.tame →ₗ[E.R] B.tame :=
    f.toLinearMap.comp (LinearMap.single E.R (fun _ => A.tame) i)
  let r (i : ι) : B.tame →ₗ[E.R] A.tame :=
    (LinearMap.proj i).comp f.symm.toLinearMap
  have rc (i j : ι) :
      (r i).comp (c j) = if i = j then LinearMap.id else 0 := by
    apply LinearMap.ext
    intro x
    change (f.symm (f (Pi.single j x))) i = _
    rw [f.symm_apply_apply]
    by_cases h : i = j
    · subst i; simp
    · simp [h]
  have cr : ∑ i, (c i).comp (r i) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    change ∑ i, f (Pi.single i ((f.symm y) i)) = y
    rw [← map_sum, Finset.univ_sum_single, f.apply_symm_apply]
  let forward (x : ι → A.Temp T) := ∑ i, A.tmap T B (c i) (x i)
  let back (y : B.Temp T) (i : ι) := B.tmap T A (r i) y
  have left : Function.LeftInverse back forward := by
    intro x
    funext i
    unfold back forward
    rw [map_sum, Finset.sum_eq_single i]
    · rw [← LinearMap.comp_apply, ← A.tmap_comp, rc, ite_eq_left rfl, A.tmap_id]
      rfl
    · intro j _ h
      rw [← LinearMap.comp_apply, ← A.tmap_comp, rc, ite_eq_right (Ne.symm h), A.tmap_zero]
      rfl
    exact fun h => False.elim (h (Finset.mem_univ i))
  have right : Function.RightInverse back forward := by
    intro y
    calc
      forward (back y) =
          (∑ i, B.tmap T B ((c i).comp (r i))) y := by
            rw [LinearMap.sum_apply]
            simp only [B.tmap_comp]
            rfl
      _ = y := by rw [← arrow_sum, cr, B.tmap_id]; rfl
  exact ⟨left.injective, right.surjective⟩

end Top
end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
