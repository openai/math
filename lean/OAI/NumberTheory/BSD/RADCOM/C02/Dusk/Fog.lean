module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Purse
public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Group.Pi.Basic

/-! # Filter-limit purses -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter

universe u v w
variable {ι : Type u} (l : Filter ι) (A : ι → Type v)
  [∀ i, AddCommMonoid (A i)] [∀ i, PartialOrder (A i)]
  [∀ i, IsOrderedAddMonoid (A i)] [∀ i, Purse (A i)]

namespace Fog

/-- Eventual affordability up to arbitrarily small cash slack. -/
def rel (x y : ∀ i, A i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, x i ≤ y i + cash ε

structure Venue where
  carrier : Type (max u v)
  [order : PartialOrder carrier]
  of : (∀ i, A i) → carrier
  surj : Function.Surjective of
  test {x y} : of x ≤ of y ↔ rel l A x y

variable {l A} {x y x' y' : ∀ i, A i}

lemma rel_of_eventually (h : ∀ᶠ i in l, x i ≤ y i) : rel l A x y :=
  fun _ he => h.mono fun _ hi => hi.trans (le_add_of_nonneg_right (cash_nonneg he.le))

lemma rel.refl : rel l A x x := rel_of_eventually (.of_forall fun _ => le_rfl)

lemma rel.trans (h : rel l A x y) (g : rel l A y y') : rel l A x y' := by
  intro e he
  filter_upwards [h _ (half_pos he), g _ (half_pos he)] with i hx hy
  refine hx.trans ((add_le_add_left hy _).trans ?_)
  rw [add_assoc, ← map_add, add_halves]

lemma rel.add (h : rel l A x y) (g : rel l A x' y') :
    rel l A (fun i => x i + x' i) (fun i => y i + y' i) := by
  intro e he
  filter_upwards [h _ (half_pos he), g _ (half_pos he)] with i hx hy
  refine (add_le_add hx hy).trans ?_
  rw [add_add_add_comm, ← map_add, add_halves]

variable (l A)

opaque venue : Venue l A := {
  carrier := Set.range fun y => {x | rel l A x y}
  of y := ⟨_, y, rfl⟩
  surj := by rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩
  test := by
    intro x y
    change (∀ ⦃z⦄, rel l A z x → rel l A z y) ↔ _
    exact ⟨fun h => h rel.refl, fun h _ g => rel.trans g h⟩
}

end Fog

/-- Families modulo eventual mutual approximation. -/
def Fog : Type (max u v) := (Fog.venue l A).carrier

namespace Fog
variable {A}

instance : PartialOrder (Fog l A) := (venue l A).order

def of : (∀ i, A i) → Fog l A := (venue l A).of

lemma surj : Function.Surjective (of (A:=A) l) := (venue l A).surj

variable {l} {x y : ∀ i, A i}

@[elab_as_elim]
lemma ind {motive : Fog l A → Prop} (z : Fog l A) (of : ∀ x, motive (of l x)) :
    motive z := by
  obtain ⟨x,rfl⟩ := surj l z
  exact of x

lemma le_iff : of l x ≤ of l y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, x i ≤ y i + cash ε :=
  (venue l A).test


lemma mk_mono (h : ∀ᶠ i in l, x i ≤ y i) : of l x ≤ of l y :=
  le_iff.mpr (rel_of_eventually h)

lemma mk_congr (h : ∀ᶠ i in l, x i = y i) : of l x = of l y :=
  le_antisymm (mk_mono (h.mono fun _ => Eq.le)) (mk_mono (h.mono fun _ => Eq.ge))

def out (x : Fog l A) := (surj l x).choose

@[simp] lemma of_out (x : Fog l A) : of l (out x) = x := (surj l x).choose_spec

instance : Zero (Fog l A) := ⟨of l fun _ => 0⟩

instance : Add (Fog l A) := ⟨fun a b => of l fun i => out a i + out b i⟩

@[simp] lemma of_zero : of (A:=A) l (fun _ => 0) = 0 := rfl

lemma of_add_mono {x' y' : ∀ i, A i}
    (h : of l x ≤ of l y) (g : of l x' ≤ of l y') :
    of l (fun i => x i + x' i) ≤ of l (fun i => y i + y' i) :=
  le_iff.mpr (rel.add (le_iff.mp h) (le_iff.mp g))


lemma of_add (l : Filter ι) (x y : ∀ i, A i) :
    of l (fun i => x i + y i) = of l x + of l y :=
  le_antisymm (of_add_mono (of_out _).ge (of_out _).ge)
    (of_add_mono (of_out _).le (of_out _).le)

instance : AddCommMonoid (Fog l A) where
  nsmul := nsmulRec
  add_zero a := by
    obtain ⟨x,rfl⟩ := surj l a
    rw [← of_zero, ← of_add]
    simp
  zero_add a := by
    obtain ⟨x,rfl⟩ := surj l a
    rw [← of_zero, ← of_add]
    simp
  add_comm a b := by
    obtain ⟨x,rfl⟩ := surj l a
    obtain ⟨y,rfl⟩ := surj l b
    simp only [← of_add, add_comm]
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := surj l a
    obtain ⟨y,rfl⟩ := surj l b
    obtain ⟨z,rfl⟩ := surj l c
    simp only [← of_add, add_assoc]

instance : IsOrderedAddMonoid (Fog l A) where
  add_le_add_left _ _ h _ :=
    of_add_mono (by simpa using h) le_rfl

def embed (l : Filter ι) : (∀ i, A i) →+ Fog l A where
  toFun := of l
  map_zero' := rfl
  map_add' := of_add l


lemma of_sum (l : Filter ι) {J : Type*} (s : Finset J) (f : J → ∀ i, A i) :
    of l (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, of l (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [← ih, ← of_add]

instance : Purse (Fog l A) where
  cash :=
    { toFun := fun c => of l fun _ => cash c
      map_zero' := by simp
      map_add' := by intros; rw [← of_add]; simp }
  mono := fun _ _ h => mk_mono (.of_forall fun _ => cash_le_cash h)
  closed := by
    intro a b
    obtain ⟨x,rfl⟩ := surj l a
    obtain ⟨y,rfl⟩ := surj l b
    change (∀ c : ℝ, 0 < c → of l x ≤ of l y + of l (fun _ => cash c)) → _
    simp only [← of_add, le_iff]
    intro h ε hε
    simpa only [add_assoc, ← map_add, add_halves] using
      h _ (half_pos hε) _ (half_pos hε)

@[simp] lemma of_cash (c : ℝ) : of (A:=A) l (fun _ => cash c) = cash c := rfl

lemma token_of (h : ∀ᶠ i in l, Token (x i)) : Token (of l x) where
  nonneg := mk_mono (h.mono fun _ hi => hi.nonneg)
  idem := by
    rw [← of_add]
    exact mk_congr (h.mono fun _ hi => hi.idem)

instance [∀ i, Token (x i)] : Token (of l x) :=
  token_of (.of_forall fun _ => inferInstance)


section
variable (l) {B : Type w} [PartialOrder B]
  (f : (∀ i, A i) → B) (h : ∀ ⦃x y⦄, of l x ≤ of l y → f x ≤ f y)

def lift (h : ∀ ⦃x y⦄, of l x ≤ of l y → f x ≤ f y) : Fog l A →o B where
  toFun := fun x => f (out x)
  monotone' := fun _ _ e => h (by simpa using e)

@[simp] lemma lift_of (x) : lift l f h (of l x) = f x :=
  le_antisymm (h (of_out _).le) (h (of_out _).ge)

end

variable {B : ι → Type w}
  [∀ i, AddCommMonoid (B i)] [∀ i, PartialOrder (B i)]
  [∀ i, IsOrderedAddMonoid (B i)] [∀ i, Purse (B i)]

section map
variable (l) (f : ∀ i, A i → B i)
  (hf : ∀ i, Monotone (f i))
  (hc : ∀ i a c, f i (a + cash c) = f i a + cash c)

include hf hc in
lemma map_rel (h : of l x ≤ of l y) :
    of l (fun i => f i (x i)) ≤ of l (fun i => f i (y i)) := by
  refine le_iff.mpr fun ε hε => ?_
  filter_upwards [le_iff.mp h ε hε] with i hi
  rw [← hc]
  exact hf i hi

def map : Fog l A →o Fog l B :=
  lift l _ (fun _ _ => map_rel l f hf hc)

@[simp] lemma map_of (x) : map l f hf hc (of l x) = of l (fun i => f i (x i)) :=
  lift_of ..

end map

section
variable (l) (f : ∀ i, A i →+o B i) (hc : ∀ i c, f i (cash c) = cash c)

def amap : Fog l A →+o Fog l B where
  toFun := map l (fun i => f i) (fun i => (f i).monotone')
    (fun i a c => by rw [map_add, hc])
  monotone' := OrderHom.monotone _
  map_zero' := by rw [← of_zero, map_of]; simp
  map_add' := by
    intro a b
    obtain ⟨x,rfl⟩ := surj l a
    obtain ⟨y,rfl⟩ := surj l b
    simp only [← of_add, map_of, map_add]

@[simp] lemma amap_of (x) : amap l f hc (of l x) = of l (fun i => f i (x i)) :=
  map_of l (fun i => f i) (fun i => (f i).monotone') (fun i a c => by rw [map_add, hc]) _

@[simp] lemma amap_cash (c) : amap l f hc (cash c) = cash c := by
  rw [← of_cash, amap_of]
  simp [hc]
