module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs

/-!
# Returning rank ultraproducts

Interface for neutral categories of the monster. The map back preserves
PP calculus, lengths and symmetric tensor structure; it can be chosen
to fix small sets of prescribed constant data.

This does not assert preservation of arbitrary formulas (nor of cut
metrics not from the given length).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Filter

variable [UPTheory] {ι : Type} (C : Sheet) [C.Length] [C.Reg]
  [C.Tensor] [C.Rectangle] [C.ProductLength]

/-- A return map for rank-ultraproducts back to the same category,
designating some "fixed" object parameters with strict tensor coherence. -/
structure Ret (U : Ultrafilter ι) where
  φ : (UP U (fun _ => C)).Map C
  [total : φ.Total]
  [pp : φ.PP]
  [len : φ.LengthPreserving]
  [sym : φ.Sym]
  unit : φ.unit = 1
  Fixed : C.Ob → Prop
  ob_eq {X} : Fixed X → φ.ob (UP.ob U (fun _ => X)) = X
  split_eq {X Y} : Fixed X → Fixed Y →
    φ.split (UP.ob U (fun _ => X)) (UP.ob U (fun _ => Y)) = (X * Y).id

attribute [instance] Ret.total Ret.pp Ret.len Ret.sym

variable {C} {U : Ultrafilter ι}

/-- Fixed arrow with fixed endpoints. -/
structure Ret.Keeps (r : C.Ret U) (f : C.Arr) : Prop where
  src : r.Fixed f.src
  tgt : r.Fixed f.tgt
  arr_eq : r.φ.arr (UP.arr U (fun _ => f)) = f

variable (C)

/-- Can return fixing any small parameters. -/
class Sat : Prop where
  pin {ι : Type} (U : Ultrafilter ι) [FreeUl U] (Z : Set C.Arr) [Small.{0} Z] :
    ∃ r : C.Ret U, ∀ f ∈ Z, r.Keeps f

/-- Filter of returning while fixing more and more parameters. -/
def returns (U : Ultrafilter ι) : Filter (C.Ret U) where
  sets := {S | ∃ Z : Set C.Arr, Small.{0} Z ∧
    ∀ r : C.Ret U, (∀ f ∈ Z, r.Keeps f) → r ∈ S}
  univ_sets := ⟨∅, inferInstance, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨Z,hZ,h⟩ sub
    exact ⟨Z,hZ,fun r hr => sub (h r hr)⟩
  inter_sets := by
    rintro S T ⟨Z,hZ,h⟩ ⟨Y,hY,h'⟩
    exact ⟨Z ∪ Y, small_union _ _, fun r hr =>
      ⟨h _ (fun _ hf => hr _ (.inl hf)), h' _ (fun _ hf => hr _ (.inr hf))⟩⟩

instance [C.Sat] [FreeUl U] : (C.returns U).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have : ∅ ∈ C.returns U := by simp [h]
  obtain ⟨Z,hZ,h⟩ := this
  obtain ⟨r, hr⟩ := Sat.pin U Z
  exact h r hr

variable {C}

lemma eventually_keeps (U : Ultrafilter ι) (f : C.Arr) :
    ∀ᶠ r in C.returns U, r.Keeps f :=
  ⟨{f}, inferInstance, fun _ hr => hr _ rfl⟩

lemma eventually_fixed (U : Ultrafilter ι) (X : C.Ob) :
    ∀ᶠ r in C.returns U, r.Fixed X :=
  (eventually_keeps U X.id).mono (fun _ h => h.src)

private lemma forall_returns' {α : Type*} [Small.{0} α] {P : C.Ret U → α → Prop}
    (h : ∀ x, ∀ᶠ r in C.returns U, P r x) :
    ∀ᶠ r in C.returns U, ∀ x, P r x := by
  change ∀ x, ∃ Z : Set C.Arr, Small.{0} Z ∧
    ∀ r : C.Ret U, (∀ f ∈ Z, r.Keeps f) → P r x at h
  choose Z hZ h using h
  exact ⟨⋃ x, Z x, small_iUnion _, fun r hr x =>
    h x r (fun f hf => hr f (Set.mem_iUnion.mpr ⟨x,hf⟩))⟩

/-- Fixing any small family of conditions. -/
lemma returns_all {α : Sort*} [Small.{0} (PLift α)] {P : C.Ret U → α → Prop}
    (h : ∀ x, ∀ᶠ r in C.returns U, P r x) :
    ∀ᶠ r in C.returns U, ∀ x, P r x := by
  have : ∀ᶠ r in C.returns U, ∀ x : PLift α, P r x.down :=
    forall_returns' fun x => h x.down
  exact this.mono fun _ hr x => hr ⟨x⟩

example (U : Ultrafilter ι) {α : Type*} [Small.{0} α] (p : α → Prop) (f : α → C.Arr) :
    ∀ᶠ r in C.returns U, ∀ x, p x → r.Keeps (f x) :=
  returns_all fun _ => returns_all fun _ => eventually_keeps ..

end OAI.NumberTheory.BSD.RADCOM.Sheet
