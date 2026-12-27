module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cancel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Descent to arbitrary twists via pairs of increases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
open P2 SharedCat Log
open scoped Cut

variable {p : Nat.Primes} {I : Type} [Finite I]

/-- Once a property of refined twists is established in green and can be
pushed down a unary or separated square, it holds everywhere. -/
theorem below {P : Fine p I → Prop} (D : Fine p I)
    (green : ∀ D, D.Green → P D)
    (unary : ∀ D i (x y : Cut (RefinedPole p)), apart x.val y.val →
      P (D + .unary i x.val) → P (D + .unary i y.val) → P D)
    (pair : ∀ D i j (s t : Cut Seam), i ≠ j → Separated s.val t.val →
      P (D + .pair i j s.val) → P (D + .pair i j t.val) → P D) : P D := by
  classical
  have rise (s : Finset I) (D : Fine p I) (n : D.Null)
      (w : ∀ j ∉ s, 0 ≤ D.width j) : P D := by
    induction s using Finset.induction_on generalizing D with
    | empty => exact green _ ⟨n, fun j => w j (by simp)⟩
    | @insert i s _ ih =>
      let A := atlas (RefinedPole p)
      let t := max (-D.width i) 0
      have ht : 0 ≤ t := le_max_right ..
      let x (b) : Cut (RefinedPole p) := ⟨A.ray b t, map_nonneg _ ht⟩
      have step (b) : P (D + .unary i (x b).val) := by
        apply ih
        · simpa [Twist.Null]
        intro j hj
        rw [Twist.width_add,Pi.add_apply,Twist.width_unary,A.mass_ray]
        split <;> rename_i e
        · subst j; exact neg_le_iff_add_nonneg'.mp (le_max_left ..)
        · rw [add_zero]; exact w j (by simp [e,hj])
      exact unary D i _ _ (A.apart_ray ht ht) (step _) (step _)
  obtain ⟨m,h⟩ : ∃ m, D.WideWith m := by
    obtain ⟨c,hc⟩ := D.seam.exists_bill
    exact ⟨_, Twist.wideWith_iff.mpr ⟨c,hc,(add_sub_cancel _ D.width).le⟩⟩
  induction D, h using Twist.WideWith.cancel_induction with
  | null D _ n =>
    let := Fintype.ofFinite I
    exact rise .univ _ n (by simp)
  | step D _ i j ij _ s t sep _ _ _ _ _ hx hy =>
    exact pair D i j s t ij sep hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
