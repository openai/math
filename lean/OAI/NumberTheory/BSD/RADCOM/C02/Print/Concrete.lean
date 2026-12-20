module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Table
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Stack

/-!
# Constructing a table

Use principal ideals as representatives modulo mutual convertibility.
Sup by concatenation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print
open Stamp Printer OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G Moment
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] [CharZero K]

namespace Concrete

variable (S : Setup K I)

def ideal {A : Rows I} (x : Slip K A) : Set (Slip K A) := {y | Before S y x}

-- Avoid subtype Semilattice issue via dedicated wrapper.
@[ext]
structure Q (A : Rows I) where
  carrier : Set (Slip K A)
  repr : ∃ x, Near S.u x ∧ ideal S x = carrier

def deck (A) (x : Slip K A) : Q S A :=
  if h : Near S.u x then
    ⟨ideal S x, x, h, rfl⟩
  else
    ⟨ideal S (fun _ => Gen.wire K _ 0), _, .wire, rfl⟩

variable {S} {A B : Rows I} {x y : Slip K A}

instance : PartialOrder (Q S A) :=
  PartialOrder.lift Q.carrier fun _ _ => Q.ext

lemma carrier (hx : Near S.u x) : (deck S A x).carrier = ideal S x := by simp [deck, hx]

lemma le_iff (hx : Near S.u x) (hy : Near S.u y) :
    deck S A x ≤ deck S A y ↔ Before S x y := by
  change _root_.Set.Subset (deck S A x).carrier (deck S A y).carrier ↔ _
  rw [carrier hx, carrier hy]
  exact ⟨fun h => h (Before.refl hx), fun h _ hi => Before.trans hi h⟩

lemma le (h : Before S x y) : deck S A x ≤ deck S A y :=
  (le_iff h.near_out h.near_in).mpr h

lemma eq (h : Before S x y) (k : Before S y x) : deck S A x = deck S A y :=
  le_antisymm (le h) (le k)

def repr (a : Q S A) : Slip K A := a.repr.choose

lemma near_repr (a : Q S A) : Near S.u (repr a) := a.repr.choose_spec.1

lemma deck_repr (a : Q S A) : deck S A (repr a) = a :=
  Q.ext ((carrier (near_repr a)).trans a.repr.choose_spec.2)

lemma reps (a : Q S A) : ∃ x, Near S.u x ∧ deck S A x = a := ⟨_, near_repr a, deck_repr a⟩

lemma fwd (hx : Near S.u x) : Before S x (repr (deck S A x)) :=
  (le_iff hx (near_repr _)).mp (deck_repr _).ge

lemma rev (hx : Near S.u x) : Before S (repr (deck S A x)) x :=
  (le_iff (near_repr _) hx).mp (deck_repr _).le

lemma lub (x : Bool → Slip K A) (hx : ∀ j, Near S.u (x j)) (b : Q S A) :
    deck S A (fun i => Gen.concat ∅ (fun j => x j i)) ≤ b ↔
      deck S A (x false) ≤ b ∧ deck S A (x true) ≤ b := by
  rw [← Bool.forall_bool (p := fun j => deck S A (x j) ≤ b)]
  refine ⟨fun h j => (le (.branch hx .empty j)).trans h, ?_⟩
  obtain ⟨y, hy, rfl⟩ := reps b
  exact fun h => le (.concat hy (fun j => (le_iff (hx j) hy).mp (h j)) .empty)

def join (a b : Q S A) : Q S A :=
  deck S A (fun i => Gen.concat ∅ (fun j : Bool => repr (if j then b else a) i))

lemma join_le (a b c : Q S A) : join a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  rw [join, lub (fun j => repr (if j then b else a)) (fun _ => near_repr _),
    deck_repr, deck_repr]
  rfl

instance : SemilatticeSup (Q S A) where
  sup := join
  le_sup_left _ _ := ((join_le ..).mp le_rfl).1
  le_sup_right _ _ := ((join_le ..).mp le_rfl).2
  sup_le _ _ _ ha hb := (join_le ..).mpr ⟨ha, hb⟩

def lift (a : Q S A) (r : ℝ) : Q S A :=
  deck S A (fun i => (repr a i).shift r)

lemma deck_shift (hx : Near S.u x) (r) :
    deck S A (fun i => (x i).shift r) = lift (deck S A x) r :=
  eq ((fwd hx).shift _) ((rev hx).shift _)

lemma lift_zero (a : Q S A) : lift a 0 = a := by
  simp [lift, Gen.shift]
  exact deck_repr a

lemma lift_lift (a : Q S A) (r t) : lift (lift a r) t = lift a (r+t) := by
  change lift (deck S A (fun i => (repr a i).shift r)) t = _
  rw [← deck_shift ((near_repr a).shift _), lift]
  simp [Gen.shift, add_assoc]

lemma mono (r : ℝ) : Monotone (fun a : Q S A => lift a r) := by
  intro a b h
  exact le (((le_iff (near_repr a) (near_repr b)).mp
    ((deck_repr a).le.trans (h.trans (deck_repr b).ge))).shift _)

lemma adj (r : ℝ) : GaloisConnection (fun a : Q S A => lift a r) (fun b => lift b (-r)) := by
  intro a b
  constructor
  · intro h; simpa [lift_lift, lift_zero] using mono (-r) h
  · intro h; simpa [lift_lift, lift_zero] using mono r h

variable (S)

abbrev plate (A : Rows I) : Plate where
  carrier := Q S A
  o := deck S A (fun _ => Gen.wire K _ 0)
  lift := lift
  lift_zero := lift_zero
  lift_lift := lift_lift
  lift_mono a := fun _ _ h => le ((Before.refl (near_repr a)).shift_le
    fun _ hδ => .of_forall fun _ => h.trans (le_add_of_nonneg_right hδ.le))
  lift_sup _ _ r := (adj r).l_sup

def table : Table S where
  X := plate S
  deck := deck S
  perm g a := deck S _ (fun i => (repr a i).rows (g i).symm)
  prod a b := deck S _ (fun i => (repr a i).prod (repr b i))
  stk P _ a := deck S _ (fun i => stackGen P fun j => repr (a j) i)
  mix P _ g a := deck S _ (fun i => mixGen P g (repr a i))
  repr := reps
  deck_le_iff := le_iff
  deck_wire _ := rfl
  deck_shift := deck_shift
  deck_concat x hx := eq_of_forall_ge_iff fun _ => (lub x hx _).trans sup_le_iff.symm
  deck_perm _ _ hx := eq ((fwd hx).rows _) ((rev hx).rows _)
  deck_prod hx hy := eq ((fwd hx).prod (fwd hy)) ((rev hx).prod (rev hy))
  deck_stack _ _ _ hx := eq (.stack (fun j => fwd (hx j))) (.stack (fun j => rev (hx j)))
  deck_mix _ _ g _ hx := eq ((fwd hx).mix g) ((rev hx).mix g)

end Concrete

public theorem table_exists (S : Setup K I) : Nonempty (Table S) :=
  ⟨Concrete.table S⟩

end OAI.NumberTheory.BSD.RADCOM.Print
