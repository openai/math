module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line

/-!
# Pointwise closed subfunctors

A minimal closedness predicate: after pullback to each local-ring point,
membership is given by equations in the ring. Useful for density arguments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A} {R S : LR A}

namespace Space.Sub

/-- Membership is given by equations on local-ring charts. -/
def PointClosed (Z : X.Sub) : Prop :=
  ∀ ⦃R⦄ (x : X R), ∃ s : Set R, ∀ {S : LR A} (f : R →ₐ[A] S),
    Z (X.mapOne f x) ↔ ∀ r ∈ s, f r = 0

namespace PointClosed

variable {Z : X.Sub}

theorem pull (h : Z.PointClosed) (p : Y ⟶ X) : (Z.pull p).PointClosed := by
  intro R y
  obtain ⟨s, hs⟩ := h (p y)
  exact ⟨s, fun f => by rw [pull_apply, p.natural_one, hs]⟩

theorem base (h : Z.PointClosed) (φ : A →+* B) : (Z.base φ).PointClosed := by
  intro R x
  obtain ⟨s, hs⟩ := h (R := R.restrict φ) x
  refine ⟨s, fun {S} f => ?_⟩
  exact hs (S := S.restrict φ) ⟨f.toRingHom, fun a => f.commutes (φ a)⟩

theorem top : (⊤ : X.Sub).PointClosed :=
  fun _ _ => ⟨∅, fun _ => by simp⟩

/-- Reflect membership by a collectively detecting family. -/
theorem detect (h : Z.PointClosed) (x : X R)
    (hd : ∀ r : R, (∀ (S : LR A) (f : R →ₐ[A] S), Z (X.mapOne f x) → f r = 0) → r = 0) :
    Z x := by
  obtain ⟨s, hs⟩ := h x
  rw [← mapOne_id x, hs]
  intro r hr
  exact hd r (fun S f hf => (hs f).mp hf r hr)

theorem of_mapOne (h : Z.PointClosed) {x : X R} {f : R →ₐ[A] S}
    (hf : Function.Injective f) (hx : Z (X.mapOne f x)) : Z x :=
  h.detect x fun _ hr => hf ((hr S f hx).trans (map_zero f).symm)

end PointClosed
end Space.Sub

namespace Line

variable {L : Line X} {s : X.Fn}

theorem pointClosed_V (hs : s ∈ L.sects) : (L.V hs).PointClosed := by
  intro R x
  refine ⟨{s x}, ?_⟩
  intro S f
  let t : X.Test S := ⟨.one f, fun _ => x⟩
  change t.tgt s = 0 ↔ _
  rw [hs t, (L.act t).isUnit.mul_right_eq_zero]
  simp only [Set.mem_singleton_iff, forall_eq]
  rfl

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
