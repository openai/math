module

public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR

/-- Order dual with reversed axis and the other WBT geometry unchanged. -/
def Mirror (X : Type*) := Xᵒᵈ

namespace Mirror

variable {X : Type*}

def turn : X ≃ Mirror X := Equiv.refl _

instance [MetricSpace X] : MetricSpace (Mirror X) :=
  inferInstanceAs (MetricSpace X)

instance [Zero X] : Zero (Mirror X) :=
  inferInstanceAs (Zero X)

instance [Cat X] : Cat (Mirror X) :=
  inferInstanceAs (Cat X)

theorem turn_zero [Zero X] : turn (0 : X) = 0 := rfl

theorem dist_turn [MetricSpace X] (x y : X) : dist (turn x) (turn y) = dist x y := rfl

section

variable [WBT X]

instance : WBT (Mirror X) where
  toCat := inferInstanceAs (Cat X)
  toLattice := inferInstanceAs (Lattice Xᵒᵈ)
  len x := -len (turn.symm x)
  rate := rate X
  shift x s := turn (shift (turn.symm x) (-s))
  len_mono := by
    intro x y h
    exact neg_le_neg (len_mono (L := X) h)
  len_val := by
    change ∀ x y : X, -len (x ⊔ y) + -len (x ⊓ y) = -len x + -len y
    intro x y
    rw [add_comm, ← neg_add, ← neg_add, len_val]
  rate_nonneg := rate_nonneg (X:=X)
  shift_zero := by
    change ∀ x : X, shift x (-0) = x
    intro x
    rw [neg_zero, shift_zero]
  shift_shift := by
    change ∀ (x : X) s t, shift (shift x (-s)) (-t) = shift x (-(s+t))
    intro x s t
    rw [shift_shift, neg_add]
  len_zero := by
    change -len (0:X) = 0
    rw [len_zero, neg_zero]
  len_shift := by
    change ∀ (x : X) s, -len (shift x (-s)) = -len x + rate X * s
    intro x s
    rw [len_shift, neg_add, mul_neg, neg_neg]
  shift_mono := by
    change ∀ s, ∀ ⦃x y : X⦄, y ≤ x → shift y (-s) ≤ shift x (-s)
    exact fun s _ _ h => shift_mono (-s) h
  monotone_shift := by
    change ∀ x : X, ∀ ⦃s t : ℝ⦄, s ≤ t → shift x (-t) ≤ shift x (-s)
    exact fun x _ _ h => monotone_shift x (neg_le_neg h)
  dist_sq_shift := by
    change ∀ (x y : X) s, dist (shift x (-s)) y ^ 2 =
      dist x y ^ 2 + 2 * s * (-len x - -len y) + rate X * s ^ 2
    intro x y s
    rw [dist_sq_shift]
    ring
  dist_sq_sort := by
    change ∀ x y z w : X,
      dist (x ⊔ y) (z ⊔ w) ^ 2 + dist (x ⊓ y) (z ⊓ w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2
    intro x y z w
    rw [add_comm]
    exact dist_sq_sort x y z w


theorem turn_le {x y : X} : turn x ≤ turn y ↔ y ≤ x := Iff.rfl
theorem turn_inf (x y : X) : turn (x ⊓ y) = turn x ⊔ turn y := rfl
theorem turn_sup (x y : X) : turn (x ⊔ y) = turn x ⊓ turn y := rfl
theorem len_turn (x : X) : len (turn x) = -len x := rfl
theorem shift_turn (x : X) (t : ℝ) : shift (turn x) t = turn (shift x (-t)) := rfl

theorem capped_turn (x : X) : Capped (turn x) ↔ Capped x := by
  change (∃ a b, x ≤ anchor (-a) ∧ anchor (-b) ≤ x) ↔ _
  constructor
  · rintro ⟨a,b,h,k⟩
    exact ⟨_, _, k, h⟩
  · rintro ⟨a,b,h,k⟩
    refine ⟨-b, -a, ?_⟩
    rw [neg_neg, neg_neg]
    exact ⟨k,h⟩

theorem tight_turn (x : X) : Tight (turn x) ↔ Tight x := by
  change x ∈ closure {y : X | Capped (turn y)} ↔ x ∈ closure {y : X | Capped y}
  simp only [capped_turn]

end


instance [BT X] : BT (Mirror X) where
  tight x := (tight_turn (turn.symm x)).mpr (BT.tight _)

instance [Cone X] : Cone (Mirror X) := inferInstanceAs (Cone X)

instance [WBTCone X] : WBTCone (Mirror X) where
  dil_mono := by
    change ∀ t, ∀ ⦃x y : X⦄, y ≤ x → dil t y ≤ dil t x
    exact fun t _ _ h => dil_mono t h

instance [BTCone X] : BTCone (Mirror X) where

end Mirror

end OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.HeckeWeil.G

open HeckeWeil.AR

variable {F : Frame}

/-- Same web with a new carrier to accept reversed-order instances. -/
@[implicit_reducible]
def Web.rev (W : Web F) : Web F := { W with Pt A := Mirror (W A) }

variable (W : Web F) {A B : F}

/-- Turn a point around. -/
def Web.mirror : W A ≃ W.rev A := Mirror.turn

instance [Lat W] : Lat W.rev where
  toCompleteCat := inferInstanceAs (CompleteCat W)
  kit A := LatKit.of (Mirror (W A))
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := Lat.act_sup (W := W) g x y
  act_shift g x s := Lat.act_shift (W := W) g x (-s)
  inf_ten x y z := Lat.sup_ten (W := W) x y z
  sup_ten x y z := Lat.inf_ten (W := W) x y z
  shift_ten x s y := Lat.shift_ten (W := W) x (-s) y

instance [Lat W] [Conic W] : Conic W.rev where
  cone A := ConeKit.of (Mirror (W A))

instance [Lat W] [AllTight W] : AllTight W.rev where
  tight x := (Mirror.tight_turn (W.mirror.symm x)).mpr (AllTight.tight _)

instance [Lat W] [TrivialCenter W] : TrivialCenter W.rev where
  center x hx := TrivialCenter.center (W.mirror.symm x) (neg_eq_zero.mp hx)

namespace Web

theorem dist_mirror (x y : W A) : dist (W.mirror x) (W.mirror y) = dist x y := rfl

theorem size_mirror (x : W A) : size (W.mirror x) = size x := rfl

theorem pair_mirror (x y : W A) : pair (W.mirror x) (W.mirror y) = pair x y := rfl

theorem mirror_zero : W.mirror (0 : W A) = 0 := rfl

theorem mirror_act (g : A ⟶ᵍ B) (x : W A) :
    W.mirror (g ▷ᵍ x) = g ▷ᵍ W.mirror x := rfl

theorem mirror_ten (x : W A) (y : W B) :
    W.mirror (x ⊗ᵍ y) = W.mirror x ⊗ᵍ W.mirror y := rfl

variable [Lat W]

theorem mirror_le {x y : W A} : W.mirror x ≤ W.mirror y ↔ y ≤ x := Iff.rfl

theorem mirror_inf (x y : W A) :
    W.mirror (x ⊓ y) = W.mirror x ⊔ W.mirror y := rfl

theorem mirror_sup (x y : W A) :
    W.mirror (x ⊔ y) = W.mirror x ⊓ W.mirror y := rfl

theorem len_mirror (x : W A) : len (W.mirror x) = -len x := rfl

theorem shift_mirror (x : W A) (s : ℝ) :
    shift (W.mirror x) s = W.mirror (shift x (-s)) := rfl

theorem mirror_shift (x : W A) (s : ℝ) :
    W.mirror (shift x s) = shift (W.mirror x) (-s) := by
  rw [shift_mirror, neg_neg]

theorem mirror_anchor (s : ℝ) :
    W.mirror (anchor s : W A) = anchor (-s) :=
  W.mirror_shift 0 s

theorem mirror_dil [Conic W] (x : W A) (s : ℝ) :
    W.mirror (dil s x) = dil s (W.mirror x) := rfl

end Web

end OAI.NumberTheory.HeckeWeil.G
