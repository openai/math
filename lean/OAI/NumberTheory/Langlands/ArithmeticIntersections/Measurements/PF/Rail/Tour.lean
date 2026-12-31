module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Coupon
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Outside budget dictionary
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

/-- Incorporate Tour budgets over E, preserving exact outside degree.
Compose with budget coverage in D: any Tour budget with a twist D
(split, bounded above by a nonnegative twist), where entries are paid
at D. `Outside` then uses the very same D. -/
theorem tour {B : Base} [B.Regular] (h : Function.Injective (B.place ⊥))
    {E : Finset Nat.Primes} (hne : E.Nonempty) :
    ∃ t : Tour B.ground E, (∀ p, t.spot p = post B p) ∧
      ∀ (D : B.R.Twist) (b : E → ℝ),
        (∃ e, 0 ≤ e ∧ D ≤ e) → (∀ p, D.Split (t.spot p) (b p)) →
        ∃ o : Outside B E, o.D = D ∧ (∀ p : E, o.b p = b p) ∧
          o.degree = t.outside D b := by
  classical
  let : Nonempty (E : Type) := hne.to_subtype
  let t : Tour B.ground E := {
    spot p := post B p
    inj := fun _ _ e => Subtype.ext
      (botPrime_injective (Place.finite.inj (h (congrArg Subtype.val e))))
    bonus := 0
    bonus_nonneg := le_rfl
    positive := add_pos_of_nonneg_of_pos le_rfl
      (Finset.sum_pos (fun p _ => (B.prime p).weight_pos) Finset.univ_nonempty)
  }
  refine ⟨t, fun _ => rfl, ?_⟩
  intro D b hb hs
  let o : Outside B E := {
    D := D
    b p := if hp : p ∈ E then b ⟨p, hp⟩ else 0
    bounded := hb
    split p hp := by rw [dite_eq_left hp]; exact hs ⟨p, hp⟩
  }
  have w (p : E) : t.wt p = 1 := B.weight_prime p
  have eq (p : E) : o.b p = b p := dite_eq_left p.prop
  refine ⟨o, rfl, eq, ?_⟩
  rw [Outside.degree, ← Finset.sum_attach, Tour.outside]
  simp only [eq, w, one_mul, Finset.attach_eq_univ]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
