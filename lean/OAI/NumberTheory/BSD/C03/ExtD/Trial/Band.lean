module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Zoom
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Bands of an auxiliary object

Suppose we have a scaled slice of `B`: an interval in `B` identified
with an object `A` up to scaling by `m`. This file records two properties
of having such a slice compatibly when tensoring on the right by an
arbitrary object. They behave well under composition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial

open ShaFiniteness Stage Obj

variable {C : Stage} [C.Full] [C.Tensor]
variable {A B D X Y : C.Obj}

/-- Right cylinder. -/
def rc (Y : C.Obj) (U : (A ⊗ₒ X).Cut) : (A ⊗ₒ X ⊗ₒ Y).Cut :=
  (assoc A X Y).hom.map (Y.tensRight.cut U)

/-- A family of slices on objects `B ⊗ X` indexed naturally by `X`. -/
structure Band (m : ℝ)
    (u : ∀ X : C.Obj, (A ⊗ₒ X).Cut → (B ⊗ₒ X).Cut) : Prop where
  slice X : Zoom m (u X)
  right {X : C.Obj} (Y : C.Obj) (U : (A ⊗ₒ X).Cut) :
    u _ (rc Y U) = rc Y (u X U)
  comap {X Y : C.Obj} (f : X ⟶ₒ Y) (U : (A ⊗ₒ Y).Cut) :
    u X ((A.id ⊗ₕ f).comap U) = u X ⊤ ⊓ (B.id ⊗ₕ f).comap (u Y U)

namespace Band

variable {m n : ℝ}
variable {u : ∀ X : C.Obj, (A ⊗ₒ X).Cut → (B ⊗ₒ X).Cut}
variable {v : ∀ X : C.Obj, (B ⊗ₒ X).Cut → (D ⊗ₒ X).Cut}

theorem then_band (p : Band m u) (q : Band n v) :
    Band (n * m) (fun X w => v X (u X w)) where
  slice X := (p.slice X).then_slice (q.slice X)
  right Y U := by rw [p.right, q.right]
  comap {X} {_} f U := by
    rw [p.comap, (q.slice X).map_inf, q.comap, ← inf_assoc,
      inf_eq_left.mpr ((q.slice X).mono le_top)]

theorem then_one (p : Band m u) (q : Band 1 v) :
    Band m (fun X w => v X (u X w)) := by
  simpa only [one_mul] using p.then_band q

end Band
end OAI.NumberTheory.BSD.C03.ExtD.Trial
