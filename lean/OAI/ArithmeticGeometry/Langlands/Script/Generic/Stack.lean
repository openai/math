module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.Corner
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Rep.Central

/-!
# Stacking a repeated corner move
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z B B' B'' : C}

namespace Stack

open Leg

def box (X Y Z : C) : ℕ → C :=
  Nat.rec Z (fun _ => tObj (bip X Y))

variable (Z : C) (n : ℕ)

/-- Add one leg in each corner position, inside a tensor product ancilla.
`Z` is an extra spectator ancilla (for final normalization). -/
def run (a : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) :
    Mor (box X Y Z n ⊗ₒ B) (box X Y Z n ⊗ₒ B') :=
  Nat.rec (motive := fun i => Mor (box X Y Z i ⊗ₒ B) (box X Y Z i ⊗ₒ B'))
    0 (fun _ => step a) n

variable (a : Mor (X ⊗ₒ B) (Y ⊗ₒ B'))

theorem run_add (a') : run Z n (a+a') = run Z n a + run Z n a' := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ n ih =>
    change step (a+a') (run Z n _) = _
    rw [ih, step_add]; rfl

theorem run_pre (h : Mor B'' B) :
    run Z n (X ◁ₐ h ≫ₐ a) = box X Y Z n ◁ₐ h ≫ₐ run Z n a := by
  induction n with
  | zero => exact (Mor.seq_zero _ _).symm
  | succ n ih =>
    change step _ (run Z n _) = _
    rw [ih, step_pre]; rfl

theorem run_post (h : Mor B' B'') :
    run Z n (a ≫ₐ Y ◁ₐ h) = run Z n a ≫ₐ box X Y Z n ◁ₐ h := by
  induction n with
  | zero => exact (Mor.zero_seq _ _).symm
  | succ n ih =>
    change step _ (run Z n _) = _
    rw [ih, step_post]; rfl

theorem run_natural {a : Leg B X Y} {b : Leg B' X Y} (h : Mor B B')
    (e : a ≫ₐ Y ◁ₐ h = X ◁ₐ h ≫ₐ b) :
    run Z n a ≫ₐ box X Y Z n ◁ₐ h = box X Y Z n ◁ₐ h ≫ₐ run Z n b := by
  rw [← run_pre, ← run_post, e]

open ED
open scoped Scalar

variable [Scalar C] [TensorScalar C]

def linear : Mor (X ⊗ₒ B) (Y ⊗ₒ B') →ₗ[K0]
    Mor (box X Y Z n ⊗ₒ B) (box X Y Z n ⊗ₒ B') where
  toFun := run Z n
  map_add' := run_add _ _
  map_smul' c f := by
    rw [RingHom.id_apply, Scalar.smul_mor, Scalar.smul_mor,
      ← TensorScalar.left, run_post, TensorScalar.left]

variable {R : Type} [CommRing R] [Algebra K0 R] {r : Rep R B}
variable {a b : Leg B X Y}

theorem own (ha : r.Own a) : r.Own (run Z n a) := fun c =>
  (run_natural Z n (r c) (a := a) (b := a) (ha c).symm).symm

private theorem cross (ha : r.Central a) {p : Leg B Z Z} (hp : r.Own p) :
    bip X Y ◁ₐ p ≫ₐ rise (slide Z a) = rise (slide Z a) ≫ₐ bip X Y ◁ₐ p := by
  rw [← rise_pre, ha.swap p hp, rise_post]

private theorem exchange (ha : r.Central a) (hb : r.Central b)
    {p q : Leg B Z Z} (hp : r.Own p) (hq : r.Own q)
    (comm : p ≫ₐ q = q ≫ₐ p) :
    step a p ≫ₐ step b q = step b q ≫ₐ step a p := by
  simp only [step, ← pack_seq, pair]
  congr 1
  simp only [Mor.seq_add, Mor.add_seq, rise_kills, ← wl_seq, comm,
    cross Z ha hq, cross Z hb hp]
  abel

/-- All central legs commute when stacked. -/
theorem commute (ha : r.Central a) (hb : r.Central b) :
    run Z n a ≫ₐ run Z n b = run Z n b ≫ₐ run Z n a := by
  induction n with
  | zero => rfl
  | succ n ih => exact exchange _ ha hb (own _ _ ha.own) (own _ _ hb.own) ih

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic
