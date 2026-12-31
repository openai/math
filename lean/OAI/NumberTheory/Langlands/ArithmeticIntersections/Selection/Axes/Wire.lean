module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Slots

/-! # Slot charts for P1 selection

Strengthening the link with the axis criterion of `realization:En:state`.
Expansion into binary axes, with coherence certified on **slots**:
the same axes always read the same bits and toggle slots the same way.
We can use as chart domains just

  a finite initial segment of ℕ + a finite list of distinct spare axes,

a cofinal choice of finite cubes. Wire coherence here avoids having
to compare two monoidal diagrams by a giant tensor reindexing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes
open Filter Slot Function

/-- Binary coordinate, including the identification of the two slices. -/
structure Port (α : Type) where
  read : α → Bool
  toggle : α → α

namespace Port
variable {α β γ : Type}

def head : Port (Bool × α) :=
  ⟨Prod.fst, fun (b, x) => (!b, x)⟩

def tail (p : Port α) : Port (Bool × α) :=
  ⟨fun x => p.read x.2, fun (b, x) => (b, p.toggle x)⟩

/-- An axis in common between charts. -/
def Matches (p : Port α) (q : Port β) (f : α → β) : Prop :=
  ∀ x, q.read (f x) = p.read x ∧ q.toggle (f x) = f (p.toggle x)

lemma Matches.trans {p : Port α} {q : Port β} {r : Port γ} {f g}
    (h : p.Matches q f) (k : q.Matches r g) : p.Matches r (g ∘ f) := by
  intro x
  simp only [comp_apply, (k _).1, (k _).2, (h _).1, (h _).2, and_self]

lemma matches_head (f : α → β) : Matches head head (Prod.map id f) :=
  fun _ => ⟨rfl, rfl⟩

lemma Matches.tail {p : Port α} {q : Port β} {f} (h : p.Matches q f) :
    p.tail.Matches q.tail (Prod.map id f) := by
  rintro ⟨b, x⟩
  exact ⟨(h x).1, congrArg (Prod.mk b) (h x).2⟩

def send (p : Port α) (f : α → β) [Nonempty α] : Port β :=
  ⟨p.read ∘ invFun f, f ∘ p.toggle ∘ invFun f⟩

lemma matches_send (p : Port α) {f : α → β} [Nonempty α]
    (h : Bijective f) : p.Matches (p.send f) f := by
  intro x
  simp [send, leftInverse_invFun h.injective x]

end Port

/-- Concatenation slice (also called a plus step). -/
abbrev front (t : Time) := Slice.plus t.half t.half t (add_halves _)

abbrev Cut := Option Axis
def slice : Cut → Time → Slice
| none => front
| some i => .half i

open Classical in
/-- Slots on one side to slots on top; arbitrary at bad finite levels. -/
def one (t : Time) (n : ℕ) : Cut → Bool × Slot t.half n → Slot t n
| none => if ok : (front t).OK n then
     Slot.combine (front t) ok ∘ (Equiv.boolProdEquivSum _)
   else Classical.ofNonempty
| some i => if ok : (Slice.half i t).OK n then
     Slot.combine (.half i t) ok ∘ (Equiv.boolProdEquivSum _)
   else Classical.ofNonempty

lemma bijective_one (t : Time) (e : Cut) :
    ∀ᶠ n in atTop, Bijective (one t n e) := by
  cases e with
  | none =>
    filter_upwards [(front t).eventually_OK] with n ok
    rw [one, dite_eq_left ok]
    exact (Equiv.bijective _).comp (Equiv.bijective _)
  | some i =>
    filter_upwards [(Slice.half i t).eventually_OK] with n ok
    rw [one, dite_eq_left ok]
    exact (Equiv.bijective _).comp (Equiv.bijective _)

/-- Ports corresponding to spare axes. -/
def spare (t : Time) (n : ℕ) (i : Axis) : Port (Slot t n) :=
  ⟨fun x => x.2 (dim i n), Slot.flip i t n⟩

/-- Ports for the distinguished countable axes. -/
def initial (t : Time) (n : ℕ) : ℕ → Port (Slot t n)
| 0 => Port.head.send (one t n none)
| k+1 => (initial t.half n k).tail.send (one t n none)

lemma spare_bits (t : Time) (n : ℕ) (i : Axis) (ok : (Slice.half i t).OK n)
    (b : Bool) (x : Slot t.half n) :
    (combine (.half i t) ok (Equiv.boolProdEquivSum _ (b, x))).2 =
      update x.2 (dim i n) b := by
  cases b <;> cases h : x.2 (dim i n) <;> simp [combine, twist, pair, h] <;> rfl

lemma spare_head (t : Time) (i : Axis) :
    ∀ᶠ n in atTop, Port.head.Matches (spare t n i) (one t n (some i)) := by
  filter_upwards [(Slice.half i t).eventually_OK] with n ok
  rw [one, dite_eq_left ok]
  rintro ⟨b, x⟩
  constructor
  · change (combine _ ok _).2 _ = b
    rw [spare_bits, update_self]
  · refine (Slot.flip_half ..).trans ?_
    cases b <;> rfl

lemma spare_tail (t : Time) (i : Axis) {e : Cut} (h : e ≠ some i) :
    ∀ᶠ n in atTop, (spare t.half n i).tail.Matches (spare t n i) (one t n e) := by
  have k : (slice e t).axis ≠ some i := by cases e <;> exact h
  have f := Slot.flip_combine i (slice e t) k
  cases e with
  | none =>
    filter_upwards [(front t).eventually_OK, f] with n ok he
    rw [one, dite_eq_left ok]
    rintro ⟨b, x⟩
    exact ⟨by cases b <;> rfl, (he ok _).trans (by cases b <;> rfl)⟩
  | some j =>
    have h' : i ≠ j := by rintro rfl; exact h rfl
    filter_upwards [(Slice.half j t).eventually_OK, f, dim_ne h'] with n ok he ne
    rw [one, dite_eq_left ok]
    rintro ⟨b, x⟩
    refine ⟨?_, (he ok _).trans (by cases b <;> rfl)⟩
    change (combine _ ok _).2 _ = _
    rw [spare_bits, update_of_ne ne]
    rfl

/-- Chart domain: bits ending with the residual slot. -/
@[implicit_reducible] def Face (t : Time) (n : ℕ) : List Cut → Type
| [] => Slot t n
| _ :: cs => Bool × Face t.half n cs

def bit (t : Time) (n : ℕ) : (cs : List Cut) → ℕ → Port (Face t n cs)
| [], _ => ⟨fun _ => false, id⟩
| _ :: _, 0 => .head
| _ :: cs, k+1 => (bit t.half n cs k).tail

/-- The wiring, from bits-and-residual slots to slots on top.
Uses `Slot.combine` at each step (at good finite levels). -/
def wire (t : Time) (n : ℕ) : (cs : List Cut) → Face t n cs → Slot t n
| [] => id
| e :: cs => one t n e ∘ Prod.map id (wire t.half n cs)

lemma bij_wire (t : Time) (cs : List Cut) :
    ∀ᶠ n in atTop, Bijective (wire t n cs) := by
  induction cs generalizing t with
  | nil => exact .of_forall fun _ => bijective_id
  | cons e cs ih =>
    filter_upwards [bijective_one t e, ih t.half] with n f g
    exact f.comp (bijective_id.prodMap g)

def route (m : ℕ) (l : List Axis) : List Cut :=
  List.replicate m none ++ l.map some

lemma initial_wire (t : Time) {m} (l : List Axis) {k : ℕ} (h : k < m) :
    ∀ᶠ n in atTop, (bit t n (route m l) k).Matches (initial t n k) (wire t n (route m l)) := by
  induction m generalizing t k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      filter_upwards [bijective_one t none] with n f
      exact (Port.matches_head (wire _ n (route m l))).trans (Port.matches_send _ f)
    | succ k =>
      filter_upwards [bijective_one t none, ih t.half (Nat.lt_of_succ_lt_succ h)] with n f g
      exact g.tail.trans (Port.matches_send _ f)

lemma spare_wire (t : Time) (m) {l : List Axis} (h : l.Nodup) (j) (hj : j < l.length) :
    ∀ᶠ n in atTop, (bit t n (route m l) (m+j)).Matches (spare t n l[j]) (wire t n (route m l)) := by
  induction m generalizing t with
  | succ m ih =>
    have hx : none ≠ some l[j] := by simp
    filter_upwards [spare_tail t _ hx, ih t.half] with n f g
    rw [Nat.succ_add]
    exact g.tail.trans f
  | zero =>
    rw [zero_add]
    induction l generalizing t j with
    | nil => cases hj
    | cons i l ih =>
      cases j with
      | zero =>
        filter_upwards [spare_head t i] with n f
        exact (Port.matches_head (wire _ n (route 0 l))).trans f
      | succ j =>
        have k := Nat.lt_of_succ_lt_succ hj
        obtain ⟨hi, h⟩ := List.nodup_cons.mp h
        have hx : some i ≠ some l[j] := by
          simp
          rintro rfl
          exact hi (List.getElem_mem k)
        filter_upwards [spare_tail t _ hx, ih h j k t.half] with n f g
        exact g.tail.trans f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes
