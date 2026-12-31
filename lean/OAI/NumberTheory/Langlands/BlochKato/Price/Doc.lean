module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Give

/-!
# Documents

A document is a class of tuples under locally simultaneous supply.
All comparisons of documents are simultaneous on **each finite subtuple**.
This allows arbitrary tuples and reindexing, without finiteness hypotheses.
In particular tensor products of documents are genuinely associative
and commutative. See `note_le_iff`, `note_le_iff_forall`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Pre
open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

variable (C : Pre O K s) (α : Type)

def down (x : α → C.V) : Set (α → C.V) :=
  {y | ∀ (β : Type) [Finite β] (f : β → α), C.Gives s (x ∘ f) (y ∘ f)}

def Doc : Type := Set.range (C.down α)

instance : PartialOrder (C.Doc α) := inferInstanceAs (PartialOrder (Set.range (C.down α)))

variable {α}

/-- Class of a tuple under locally simultaneous supply. -/
def note (x : α → C.V) : C.Doc α := ⟨C.down α x, x, rfl⟩

lemma note_surjective : Function.Surjective (C.note (α := α)) :=
  fun ⟨_, x, h⟩ => ⟨x, Subtype.ext h⟩

variable {C} {x y : α → C.V}

lemma note_le_iff_forall :
    C.note x ≤ C.note y ↔
      ∀ (β : Type) [Finite β] (f : β → α), C.Gives s (y ∘ f) (x ∘ f) :=
  ⟨fun h => h (show x ∈ C.down α x from fun _ _ _ => .refl _),
   fun h _ g β _ f => (h β f).trans (g β f)⟩

lemma Gives.note_le {p} (h : C.Gives p x y) : C.note y ≤ C.note x :=
  note_le_iff_forall.mpr fun _ _ f => h.full.pre f

lemma note_le_iff [Finite α] : C.note x ≤ C.note y ↔ C.Gives s y x :=
  ⟨fun h => note_le_iff_forall.mp h α id, Gives.note_le⟩

lemma note_le_pre (h : C.note x ≤ C.note y) {β : Type} (f : β → α) :
    C.note (x ∘ f) ≤ C.note (y ∘ f) :=
  note_le_iff_forall.mpr fun γ _ g => note_le_iff_forall.mp h γ (f ∘ g)

lemma note_pre (h : C.note x = C.note y) {β : Type} (f : β → α) :
    C.note (x ∘ f) = C.note (y ∘ f) :=
  (note_le_pre h.le f).antisymm (note_le_pre h.ge f)

/-- If the supplying side has finite range, a genuine simultaneous supply exists.
(Indeed, only finite generation of its span is needed.) -/
lemma note_le_iff_of_finite (hy : (Set.range y).Finite) :
    C.note x ≤ C.note y ↔ C.Gives s y x := by
  refine ⟨fun h => ?_, Gives.note_le⟩
  have eq (i j) (e : y i = y j) : x i = x j := by
    obtain ⟨_,_,_,q⟩ := note_le_iff_forall.mp h Bool (cond · i j)
    exact (q true).symm.trans ((congrArg _ e).trans (q false))
  choose f hf using fun i : Set.range y => i.property
  let := hy.fintype
  obtain ⟨p, hp,a,q⟩ := note_le_iff_forall.mp h _ f
  refine ⟨p,hp,a, fun i => ?_⟩
  let j : Set.range y := ⟨y i, i, rfl⟩
  have e : y i = y (f j) := (hf j).symm
  rw [e, eq _ _ e]
  exact q j

def Doc.rep (d : C.Doc α) : α → C.V := (C.note_surjective d).choose

@[simp] lemma note_rep (d : C.Doc α) : C.note d.rep = d :=
  (C.note_surjective d).choose_spec

section
variable {T : Type} [PartialOrder T] (f : (α → C.V) → (α → C.V) → T)

def Doc.lift₂ (h : ∀ x y z w, C.note x ≤ C.note z → C.note y ≤ C.note w →
    f x y ≤ f z w) (x y : C.Doc α) : T :=
  let _ := h
  f x.rep y.rep

@[simp] lemma Doc.lift₂_note (h) (x y) :
    Doc.lift₂ f h (C.note x) (C.note y) = f x y :=
  (h _ _ _ _ (note_rep _).le (note_rep _).le).antisymm
    (h _ _ _ _ (note_rep _).ge (note_rep _).ge)
end

instance : One (C.Doc α) := ⟨C.note fun _ => C.u⟩
instance : Zero (C.Doc α) := ⟨C.note fun _ => 0⟩

@[simp] lemma note_zero : C.note (fun _ : α => 0) = 0 := rfl
@[simp] lemma note_u : C.note (fun _ : α => C.u) = 1 := rfl

lemma Doc.zero_le [Nonempty s] (x : C.Doc α) : 0 ≤ x := by
  obtain ⟨i⟩ := ‹Nonempty s›
  obtain ⟨x,rfl⟩ := C.note_surjective x
  simpa using (gives_act i.property 0 x).note_le

lemma tensor_mono (x y z w : α → C.V)
    (hx : C.note x ≤ C.note z) (hy : C.note y ≤ C.note w) :
    C.note (fun i => C.t (x i) (y i)) ≤ C.note (fun i => C.t (z i) (w i)) :=
  note_le_iff_forall.mpr fun β _ f =>
    (note_le_iff_forall.mp hx β f).t (note_le_iff_forall.mp hy β f)

instance : Mul (C.Doc α) :=
  ⟨Doc.lift₂ _ tensor_mono⟩

@[simp] lemma note_t (C : Pre O K s) (x y : α → C.V) :
    C.note (fun i => C.t (x i) (y i)) = C.note x * C.note y :=
  (Doc.lift₂_note _ tensor_mono x y).symm

lemma Doc.mul_mono {a b c d : C.Doc α} (h : a ≤ c) (k : b ≤ d) : a * b ≤ c * d :=
  tensor_mono _ _ _ _ (by simpa using h) (by simpa using k)

instance : MulLeftMono (C.Doc α) := ⟨fun _ _ _ h => Doc.mul_mono le_rfl h⟩
instance : MulRightMono (C.Doc α) := ⟨fun _ _ _ h => Doc.mul_mono h le_rfl⟩

lemma Doc.braid (a b : C.Doc α) : a * b = b * a := by
  obtain ⟨x,rfl⟩ := C.note_surjective a
  obtain ⟨y,rfl⟩ := C.note_surjective b
  rw [← note_t, ← note_t]
  exact le_antisymm
    (note_le_iff_forall.mpr fun _ _ f => C.gives_braid (y ∘ f) (x ∘ f))
    (note_le_iff_forall.mpr fun _ _ f => C.gives_braid (x ∘ f) (y ∘ f))

namespace Doc

lemma assoc_le (a b c : C.Doc α) : a * (b * c) ≤ a * b * c := by
  obtain ⟨x,rfl⟩ := C.note_surjective a
  obtain ⟨y,rfl⟩ := C.note_surjective b
  obtain ⟨z,rfl⟩ := C.note_surjective c
  simp only [← note_t]
  exact note_le_iff_forall.mpr fun _ _ f => C.gives_assoc (x ∘ f) (y ∘ f) (z ∘ f)

lemma unit_left (a : C.Doc α) : 1 * a = a := by
  obtain ⟨x,rfl⟩ := C.note_surjective a
  rw [← note_u, ← note_t]
  exact le_antisymm
    (note_le_iff_forall.mpr fun _ _ f => (C.gives_left (x ∘ f)).2)
    (note_le_iff_forall.mpr fun _ _ f => (C.gives_left (x ∘ f)).1)

lemma zero_left (a : C.Doc α) : 0 * a = 0 := by
  obtain ⟨x,rfl⟩ := C.note_surjective a
  rw [← note_zero, ← note_t]
  simp

instance : CommMonoidWithZero (C.Doc α) where
  mul_comm := braid
  mul_assoc a b c := (assoc_le _ _ _).antisymm' (by
    rw [braid _ c, braid a b, braid a, braid b c]
    exact assoc_le _ _ _)
  one_mul := unit_left
  mul_one _ := by rw [braid, unit_left]
  zero_mul := zero_left
  mul_zero _ := by rw [braid, zero_left]

end Doc

def bill (C : Pre O K s) (x : C.V) : C.Doc Unit := C.note fun _ => x

lemma bill_surjective (C : Pre O K s) : Function.Surjective C.bill := by
  intro a
  obtain ⟨x,rfl⟩ := C.note_surjective a
  exact ⟨x (),rfl⟩

lemma bill_le_iff {u v} : C.bill u ≤ C.bill v ↔ C.Supply s v u :=
  note_le_iff

lemma Supply.bill_le {p u v} (h : C.Supply p u v) : C.bill v ≤ C.bill u :=
  bill_le_iff.mpr h.full

lemma bill_le {x y : α → C.V} (h : C.note x ≤ C.note y) (i) :
    C.bill (x i) ≤ C.bill (y i) :=
  note_le_pre h _

lemma bill_eq {x y : α → C.V} (h : C.note x = C.note y) (i) :
    C.bill (x i) = C.bill (y i) :=
  note_pre h _

variable (C)

@[simp] lemma bill_zero : C.bill 0 = 0 := rfl
@[simp] lemma bill_u : C.bill C.u = 1 := rfl
@[simp] lemma bill_t (v w) : C.bill (C.t v w) = C.bill v * C.bill w :=
  C.note_t _ _

variable {β : Type}

/-- Left-associated power with initial unit. -/
def power (x : C.V) : ℕ → C.V
  | 0 => C.u
  | n+1 => C.t (power x n) x

@[simp] lemma note_power (x : α → C.V) (n) :
    C.note (fun i => C.power (x i) n) = C.note x ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power, ih, pow_succ]

@[simp] lemma bill_power (x n) : C.bill (C.power x n) = C.bill x ^ n :=
  C.note_power _ n

def tlist (l : List α) (x : α → C.V) :=
  l.foldr (fun i => C.t (x i)) C.u

@[simp] lemma tlist_nil (x : α → C.V) : C.tlist [] x = C.u := rfl

@[simp] lemma tlist_cons (i l) (x : α → C.V) :
    C.tlist (i :: l) x = C.t (x i) (C.tlist l x) := rfl

@[simp] lemma note_tlist (l : List α) (x : β → α → C.V) :
    C.note (fun i => C.tlist l (x i)) =
      (l.map fun j => C.note (fun i => x i j)).prod := by
  induction l <;> simp [*]

def tprod (p : Finset α) := C.tlist p.toList

@[simp] lemma note_tprod (p : Finset α) (x : β → α → C.V) :
    C.note (fun i => C.tprod p (x i)) =
      ∏ j ∈ p, C.note (fun i => x i j) := by simp [tprod]

@[simp] lemma bill_tprod (p : Finset α) (x) :
    C.bill (C.tprod p x) = ∏ j ∈ p, C.bill (x j) :=
  C.note_tprod _ _

variable {C} {p : Set I}

lemma Lives.power {u} (h : C.Lives p u) (n) : C.Lives p (C.power u n) := by
  induction n with
  | zero => simp [Pre.power]
  | succ n ih => rw [Pre.power]; exact ih.t h

lemma Lives.tlist {l : List α} (h : ∀ i ∈ l, C.Lives p (x i)) :
    C.Lives p (C.tlist l x) := by
  induction l with
  | nil => simp
  | cons i l ih => exact (h i (by simp)).t (ih (fun j hj => h j (by simp [hj])))

lemma Lives.tprod {q : Finset α} (h : ∀ i ∈ q, C.Lives p (x i)) :
    C.Lives p (C.tprod q x) :=
  Lives.tlist (by simpa using h)

open Filter

variable {u v : β → C.V}

/-- A simultaneous supply transports through linear combinations.
Here the phrase "(u,v) are corresponding linear combinations of (x,y)"
is expressed by asking for universal linear equalities `lin`: any two linear
maps taking equal values on x,y take equal values on u,v. -/
lemma note_lin_le (h : C.note x ≤ C.note y)
    (lin : ∀ {T : Type} [AddCommGroup T] [Module K T]
      (f g : C.V →ₗ[K] T), (∀ i, f (x i) = g (y i)) → ∀ j, f (u j) = g (v j)) :
    C.note u ≤ C.note v := by
  have ex (t : Finset α) : ∃ p a, ∀ i ∈ t, x i = C.op p a (y i) := by
    obtain ⟨p,_,a,e⟩ := note_le_iff_forall.mp h t Subtype.val
    exact ⟨p,a, fun i hi => (e ⟨i,hi⟩).symm⟩
  choose r a eq using ex
  let N : Submodule K (Finset α → C.V) := {
    carrier := {z | ∀ᶠ t in atTop, z t = 0}
    zero_mem' := Eventually.of_forall fun _ => rfl
    add_mem' hz hw := (hz.and hw).mono fun _ e => by rw [Pi.add_apply, e.1, e.2, add_zero]
    smul_mem' _ _ hz := hz.mono fun _ e => by rw [Pi.smul_apply, e, smul_zero] }
  let f := N.mkQ.comp (LinearMap.pi fun _ => LinearMap.id)
  let g := N.mkQ.comp (LinearMap.pi fun t => C.op (r t) (a t))
  have E (z w) : f z = g w ↔ ∀ᶠ t in atTop, z = C.op (r t) (a t) w := by
    refine (Submodule.Quotient.eq N).trans ?_
    change (∀ᶠ t in atTop, z - C.op (r t) (a t) w = 0) ↔ _
    simp [sub_eq_zero]
  have fg (i) : f (x i) = g (y i) :=
    (E _ _).mpr ((eventually_ge_atTop {i}).mono fun t ht => eq t i (ht (by simp)))
  refine note_le_iff_forall.mpr fun γ _ b => ?_
  have all : ∀ᶠ t in atTop, ∀ j, u (b j) = C.op (r t) (a t) (v (b j)) :=
    eventually_all.mpr fun j => (E _ _).mp (lin f g fg _)
  obtain ⟨_, h⟩ := all.exists
  exact ⟨_, fun i _ => i.property, _, fun j => (h j).symm⟩

lemma note_lin (h : C.note x = C.note y)
    (lin : ∀ {T : Type} [AddCommGroup T] [Module K T]
      (f g : C.V →ₗ[K] T), (∀ i, f (x i) = g (y i)) → ∀ j, f (u j) = g (v j)) :
    C.note u = C.note v :=
  (note_lin_le h.le lin).antisymm (note_lin_le h.ge
    (fun f g h j => (lin g f (fun i => (h i).symm) j).symm))

lemma bill_lin_le (h : C.note x ≤ C.note y) {u v}
    (lin : ∀ {T : Type} [AddCommGroup T] [Module K T]
      (f g : C.V →ₗ[K] T), (∀ i, f (x i) = g (y i)) → f u = g v) :
    C.bill u ≤ C.bill v :=
  note_lin_le h (fun f g h _ => lin f g h)

lemma bill_lin (h : C.note x = C.note y) {u v}
    (lin : ∀ {T : Type} [AddCommGroup T] [Module K T]
      (f g : C.V →ₗ[K] T), (∀ i, f (x i) = g (y i)) → f u = g v) :
    C.bill u = C.bill v :=
  note_lin h (fun f g h _ => lin f g h)

end Pre

namespace Charge
open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {C : Pre O K s} (P : Charge C)

lemma op (p) (a) (x) : P.h (C.op p a x) ≤ P.h x := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    rw [C.op_insert hi, Module.End.mul_apply]
    exact (P.act _ _ _).trans ih

lemma supply {p x y} (h : C.Supply p x y) : P.h y ≤ P.h x := by
  obtain ⟨_, _, _, rfl⟩ := Pre.supply_iff.mp h
  exact P.op _ _ _

lemma bill_le {x y} (h : C.bill x ≤ C.bill y) : P.h x ≤ P.h y :=
  P.supply (Pre.bill_le_iff.mp h)

lemma bill_eq {x y} (h : C.bill x = C.bill y) : P.h x = P.h y :=
  (P.bill_le h.le).antisymm (P.bill_le h.ge)

def ofBillFun (d : C.Doc Unit) := P.h (d.rep ())

lemma ofBillFun_bill (x) : P.ofBillFun (C.bill x) = P.h x :=
  P.bill_eq (Pre.note_rep (C.bill x))

def ofBill : C.Doc Unit →*₀ ℝ where
  toFun := P.ofBillFun
  map_one' := by rw [← C.bill_u, ofBillFun_bill, P.unit]
  map_zero' := by rw [← C.bill_zero, ofBillFun_bill, P.zero]
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := C.bill_surjective x
    obtain ⟨y,rfl⟩ := C.bill_surjective y
    simp only [← C.bill_t, ofBillFun_bill, P.prod]

@[simp] lemma ofBill_bill (x) : P.ofBill (C.bill x) = P.h x :=
  P.ofBillFun_bill x

lemma ofBill_mono : Monotone P.ofBill := by
  intro x y le
  obtain ⟨x,rfl⟩ := C.bill_surjective x
  obtain ⟨y,rfl⟩ := C.bill_surjective y
  simpa using P.bill_le le

lemma ofBill_nn (x) : 0 ≤ P.ofBill x :=
  P.nn _

lemma power (x n) : P.h (C.power x n) = P.h x ^ n := by
  simp only [← P.ofBill_bill, C.bill_power, map_pow]

lemma tprod {α : Type} (p : Finset α) (x) :
    P.h (C.tprod p x) = ∏ i ∈ p, P.h (x i) := by
  simp only [← P.ofBill_bill, C.bill_tprod, map_prod]

end Charge

end OAI.NumberTheory.Langlands.BlochKato.Price
