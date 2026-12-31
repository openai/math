module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Ladder
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Tower
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Series

/-!
# The series ladder
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

namespace Series
open Finsupp
variable [Finite s] (C : Pre O K s)

lemma marks (m) : (pre C).mark m = single 0 (C.mark m) :=
  op_single C _ _ 0 _

lemma label_at (m x n) : (pre C).label m x n = C.label m (x n) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; simp
  | add _ _ h k => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, h, k]
  | single d v =>
    rw [Pre.label, marks]
    change (base C).t _ _ n = _
    rw [t_single, zero_add, single_apply, single_apply]
    split
    · rfl
    · rw [map_zero]

lemma pair_at (p x y n) : (pre C).pair p x y n = C.pair p (x n) (y n) := by
  simp only [Pre.pair, Pre.tag, Finsupp.add_apply]
  rw [label_at, label_at]

end Series

namespace Tower
variable (C : Pre O K s) (A : ℕ → Type) [Finite s] [∀ n, Finite (A n)]

lemma marks (m n j) : (pre C A).mark m n j = C.mark m :=
  op C A _ _ _ n j

lemma label_at (m x n j) : (pre C A).label m x n j = C.label m (x n j) := by
  change (base C A).t ((pre C A).mark _) x n j = _
  rw [t, marks]
  rfl

lemma pair_at (p x y n j) : (pre C A).pair p x y n j = C.pair p (x n j) (y n j) := by
  simp only [Pre.pair, Pre.tag, Pi.add_apply]
  rw [label_at, label_at]

local notation "T" => pre C A
local notation "D" => Series.pre (pre C A)

def spot (n) (x : (D).V) := C.note (x n n)

lemma spot_pair (n x y) :
    spot C A n ((D).pair (Pre.patch s) x y) = spot C A n x + spot C A n y := by
  unfold spot
  rw [Series.pair_at, ← C.note_pair_patch]
  congr 1
  funext j
  exact pair_at ..

lemma spot_le (n) {x y} (h : (D).bill x ≤ (D).bill y) :
    spot C A n x ≤ spot C A n y := by
  obtain ⟨p, hp, a, e⟩ := Pre.bill_le_iff.mp h
  have e : (Series.base (T)).op p a y = x := e ()
  rw [← e]
  unfold spot
  rw [Series.op_at]
  apply Pre.Gives.note_le (p := s)
  exact ⟨p, hp, atLevel C A n a, fun j => (op C A p a (y n) n j).symm⟩

def glance (n) (d : (D).Doc Unit) := spot C A n (d.rep ())

lemma glance_bill (n x) : glance C A n ((D).bill x) = spot C A n x := by
  have e : (D).bill (((D).bill x).rep ()) = (D).bill x :=
    Pre.note_rep _
  exact le_antisymm (spot_le C A n e.le) (spot_le C A n e.ge)

def lift : Ladder C A where
  «D» := Series.pre (pre C A)
  inc := (Series.hom _).comp (hom C A)
  embed := Finsupp.lsingle
  const _ := rfl
  marks m := by
    rw [Series.marks]
    exact congrArg (Finsupp.single 0)
      (funext fun n => funext fun j => (marks C A m n j).symm)
  tensor d e x y := Series.t_single (pre C A) d x e y
  read n := {
    toFun := glance C A n
    map_zero' := by
      rw [← (D).bill_zero, glance_bill]
      exact Pre.note_zero
    map_add' := by
      intro d e
      obtain ⟨x, rfl⟩ := (D).bill_surjective d
      obtain ⟨y, rfl⟩ := (D).bill_surjective e
      rw [← (D).bill_pair_patch, glance_bill, glance_bill, glance_bill, spot_pair]
  }
  draws n := by
    let f (i : A n) : (Series.pre (pre C A)).V →ₗ[K] C.V := {
      toFun := fun x => x n n i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    refine ⟨f, glance_bill C A n, ?_⟩
    intro i m x
    change ((Series.pre (pre C A)).label m x) n n i = _
    rw [Series.label_at, label_at]
    rfl
  mono n := by
    intro d e
    obtain ⟨x, rfl⟩ := (D).bill_surjective d
    obtain ⟨y, rfl⟩ := (D).bill_surjective e
    intro h
    change glance C A n _ ≤ glance C A n _
    rw [glance_bill, glance_bill]
    exact spot_le C A n h
  coeff d n x := by
    change glance C A n ((D).bill (Finsupp.single d x)) = _
    rw [glance_bill, spot, Finsupp.single_apply]
    split
    · rfl
    · exact Pre.note_zero

end Tower

theorem ladder : LadderAPI := by
  intro _ _ _ _ _ _ _ _ C A _
  exact ⟨Tower.lift C A⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
