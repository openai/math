module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cup

/-!
# Choosing the transverse direction of a bank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

def either {α : Bool → Sort*} (i : Bool) (x : α i) (y : α (!i)) (j : Bool) : α j :=
  match i, j with
  | false, false => x
  | false, true => y
  | true, false => y
  | true, true => x

variable {i : Bool}

@[simp] theorem either_self {α : Bool → Sort*} (x : α i) (y : α (!i)) :
    either i x y i = x := by cases i <;> rfl

@[simp] theorem either_other {α : Bool → Sort*} (x : α i) (y : α (!i)) :
    either i x y (!i) = y := by cases i <;> rfl

def post (x : Shelf F i) (y : Shelf F (!i)) : Money F :=
  fun p => either (α := Shelf F) i x y p.1 p.2

@[simp] theorem post_self (x : Shelf F i) (y) (p) : post x y (i,p) = x p :=
  congrFun (either_self ..) p

@[simp] theorem post_other (x : Shelf F i) (y) (p) : post x y (!i,p) = y p :=
  congrFun (either_other ..) p

private theorem bank_all {A : Bank B → Prop} :
    (∀ p, A p) ↔ (∀ p, A (false,p)) ∧ (∀ p, A (true,p)) := by
  simp

theorem bank_forall (i) {A : Bank B → Prop} :
    (∀ p, A p) ↔ (∀ p, A (i,p)) ∧ (∀ p, A (!i,p)) := by
  cases i <;> rw [bank_all] <;> simp [and_comm]

theorem continuous_post :
    Continuous (fun x : Shelf F i × Shelf F (!i) => post x.1 x.2) := by
  refine continuous_pi ((bank_forall i).mpr ⟨fun p => ?_,fun p => ?_⟩)
  · simp only [post_self]; fun_prop
  · simp only [post_other]; fun_prop

abbrev Goblets (F : Fam B.D) := (j : Bool) → Trayful F j

def fill (x : Trayful F i) (y : Trayful F (!i)) : Goblets F :=
  either i x y

@[simp] theorem fill_self (x : Trayful F i) (y) : fill x y i = x := either_self ..
@[simp] theorem fill_other (x : Trayful F i) (y) : fill x y (!i) = y := either_other ..

namespace Goblets

variable (z : Goblets F)

abbrev atBank (p : Bank B) := z p.1 p.2

def m : Mint F := fun p => (z.atBank p).raised

theorem cash_eq (i : Bool) : cash z.m = post (z i).notes (z (!i)).notes :=
  funext ((bank_forall i).mpr
    ⟨fun _ => by rw [post_self]; rfl, fun _ => by rw [post_other]; rfl⟩)

variable [F.Sound] [BasicAPI] [AxisAPI]

theorem coin (A : F.Affine) : Coin z.m := fun p => (z.atBank p).far A

end Goblets

end Descent
end OAI.NumberTheory.Langlands.BlochKato
