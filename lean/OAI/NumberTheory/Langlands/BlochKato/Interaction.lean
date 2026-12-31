module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Interactions

For the ordinary local pairings `J` of Paper 9 SW-R2. The law here isolates
what is needed from sector products to obtain additivity after replication,
and from the Busemann formula for grading/optimization. Intended for a
cone `G`, but the law doesn't include that assumption.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {K : LabelKit}

/-- A pairing, not necessarily itself solar (e.g. a mixture). -/
structure Interaction (G H : Geo K) where
  val : {A : Lab K} → State G A → State H A → ℝ

namespace Interaction

variable {G H : Geo K}

instance : CoeFun (Interaction G H)
    (fun _ => {A : Lab K} → State G A → State H A → ℝ) := ⟨fun J => @val _ _ _ J⟩
attribute [coe] val

/-- Generic interaction (same geometry), by polarization. -/
def id (G : Geo K) : Interaction G G := ⟨pairing⟩

structure Law (J : Interaction G H) : Prop where
  zero_left {A} (z : State H A) : J 0 z = 0
  zero_right {A} (x : State G A) : J x 0 = 0
  lip {A} (x y : State G A) (z w) :
    (J x z - J x w) - (J y z - J y w) ≤ dist z w * dist x y
  dilate_left {A} (x : State G A) (z) {t : ℝ} (ht : 0 ≤ t) :
    J (dilate t x) z = t * J x z
  concave {A} (x : State G A) : GeoConcaveOn Set.univ (J x)
  push_both {A B} (e : Gate A B) (x : State G A) (z) :
    J (push e x) (push e z) = J x z
  warm_left {A} (x : State G A) (z t) :
    J (warm x t) z = J x z + t * lon z
  warm_right {A} (x : State G A) (z t) :
    J x (warm z t) = J x z + t * lon x
  passive_left {A B} (x : State G A) (y : State G B) (z) :
    J (x ⊗ₑ y) (z ⊗ₑ 0) = J x z
  passive_right {A B} (x : State G A) (z : State H A) (w : State H B) :
    J (x ⊗ₑ 0) (z ⊗ₑ w) = J x z
  /-- Superadditivity on separate registers, with spectator. -/
  sector {A B C} (x : State G A) (y : State G B) (u : State G C)
      (z : State H ((A.prod B).prod C)) :
    J ((x ⊗ₑ 0) ⊗ₑ u) z + J ((0 ⊗ₑ y) ⊗ₑ u) z ≤ J ((x ⊗ₑ y) ⊗ₑ dilate 2 u) z

/-- Additivity on split inputs. -/
def Adds (J : Interaction G H) : Prop :=
  ∀ {A B} (x : State G A) (y : State G B) z w, J (x ⊗ₑ y) (z ⊗ₑ w) = J x z + J y w

end Interaction
end OAI.NumberTheory.Langlands.BlochKato
