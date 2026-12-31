module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Thread monoid and section ring

Think of a probe family of section rings with restriction maps as contravariant
diagram. Take the product and give it the action of rethreading, copying into
each coordinate the restriction of some chosen other coordinate along some
chosen arrow. Every arrow gives such a rethreading focusing on one coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe

variable {T K A : Type} [CommRing A] {P : Palette T K A} {U V W : Obj P}

def Thread (P : Palette T K A) := (U : Obj P) → (V : Obj P) × Ar U V

instance : Monoid (Thread P) where
  one U := ⟨U,Ar.id U⟩
  mul a b U := ⟨(b (a U).1).1,(b (a U).1).2.comp (a U).2⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

open scoped Classical in
def Ar.trivial (U V : Obj P) : Ar U V :=
  if h : U = V then h ▸ Ar.id U else .zero U V

@[simp] theorem Ar.trivial_eq (U : Obj P) : Ar.trivial U U = Ar.id U := by
  simp [Ar.trivial]

def focus (f : Ar U V) : Thread P := fun W => ⟨V, f.comp (.trivial W U)⟩

theorem focus_comp (g : Ar V W) (f : Ar U V) :
    focus (g.comp f) = focus f * focus g := by
  funext I
  change focus _ I = ⟨W,(g.comp (.trivial V V)).comp _⟩
  rw [Ar.trivial_eq]; rfl

abbrev Coord (P : Palette T K A) := (U : Obj P) × U.Sol

def observed (P : Palette T K A) : Subring (Coord P → A) where
  carrier := {z | ∀ U, Obs U (fun x => z ⟨U,x⟩)}
  mul_mem' h k U := (h U).mul (k U)
  add_mem' h k U := (h U).add (k U)
  neg_mem' h U := by simpa using (obs_int (-1)).mul (h U)
  zero_mem' U := by simpa using obs_int (U := U) 0
  one_mem' U := by simpa using obs_int (U := U) 1

def Data (P : Palette T K A) := ↥(observed P)

instance : CommRing (Data P) := inferInstanceAs (CommRing (observed P))

def Data.eval : Data P →+* (Coord P → A) := (observed P).subtype

theorem Data.eval_injective : Function.Injective (@Data.eval _ _ _ _ P) :=
  Subtype.val_injective

def Thread.coord (m : Thread P) : Coord P → Coord P
  | ⟨U,x⟩ => ⟨_,(m U).2.fn x⟩

instance : MulSemiringAction (Thread P) (Data P) where
  smul m z := ⟨z.val ∘ m.coord, fun U => (z.property _).comp (m U).2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

def Data.cut (b : ℝ) (z : Data P) : Data P :=
  ⟨P.cut b ∘ z.val, fun _ => (z.property _).cut b⟩

def Data.atom (P : Palette T K A) (t : T) : Data P :=
  ⟨fun _ => P.atom t, fun _ => obs_atom _⟩

def testVar (U : Obj P) (i : U.shape.index) : Data P :=
  ⟨fun ⟨V,y⟩ => ((Ar.trivial V U).fn y).val i, fun _ => (Ar.trivial _ _).obs i⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe
