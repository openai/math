module
public import Mathlib.Algebra.Ring.Subring.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P3.Support

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {I J : Type} [Finite I] [Finite J]

/-- Ambient finite power for PP relations. -/
abbrev Power (X : C) (I : Type) [Finite I] : C :=
  ⨁ (fun _ : I => X)

/-- The tuple map (identity,`f`); boolean coordinates (false,true). -/
def graphMap (f : X ⟶ X) : X ⟶ Power X Bool :=
  biproduct.lift (fun i => if i then f else 𝟙 X)

/-- Graph of `f` as a relation. -/
def graphRel (f : X ⟶ X) : Subobject (Power X Bool) :=
  imageSubobject (graphMap f)

@[reassoc (attr := simp)] lemma graphMap_π (f : X ⟶ X) (i : Bool) :
    graphMap f ≫ biproduct.π _ i = if i then f else 𝟙 X := by
  exact biproduct.lift_π _ _

variable [SubobjectComplete C]

@[ext]
structure PPSystem (X : C) where
  Good {I : Type} [Finite I] (R : Subobject (Power X I)) : Prop
  zero' : Good (graphRel (0 : X ⟶ X))
  id' : Good (graphRel (𝟙 X))
  neg' : Good (graphRel (-𝟙 X))
  sInf' {I : Type} [Finite I] {S : Set (Subobject (Power X I))} :
    (∀ R ∈ S, Good R) → Good (sInf S)
  sSup' {I : Type} [Finite I] {S : Set (Subobject (Power X I))} :
    (∀ R ∈ S, Good R) → Good (sSup S)
  push' {I J : Type} [Finite I] [Finite J] (f : Power X I ⟶ Power X J) :
    (∀ i j, Good (graphRel (biproduct.components f i j))) →
    ∀ ⦃R⦄, Good R → Good (Subobject.push f R)
  pull' {I J : Type} [Finite I] [Finite J] (f : Power X I ⟶ Power X J) :
    (∀ i j, Good (graphRel (biproduct.components f i j))) →
    ∀ ⦃R⦄, Good R → Good (Subobject.pull f R)

namespace PPSystem

variable (P Q : PPSystem X)

/-- `Admits` uses morphism-type arguments, as opposed to `maps`  (`End`). -/
def Admits (f : X ⟶ X) : Prop :=
  P.Good (graphRel f)

private lemma admits_madd {f g h : X ⟶ X} (hf : P.Admits f) (hg : P.Admits g) (hh : P.Admits h) :
    P.Admits (h + f ≫ g) := by
  let m : Power X Bool ⟶ Power X Bool := biproduct.matrix
    (fun i j => if i then (if j then g else 0) else (if j then h else 𝟙 X))
  have hm : graphMap (h + f ≫ g) = graphMap f ≫ m := by
    unfold graphMap m
    rw [biproduct.lift_matrix]
    congr 1
    funext i
    cases i <;> simp [add_comm]
  simp only [Admits, graphRel, hm, Subobject.image_comp]
  refine P.push' m (fun i j => ?_) hf
  unfold m
  rw [biproduct.matrix_components]
  cases i <;> cases j
  · exact P.id'
  · exact hh
  · exact P.zero'
  · exact hg

/-- Ring of admitted operators. -/
def maps : Subring (End X) where
  carrier := {f | P.Admits f.asHom}
  zero_mem' := P.zero'
  one_mem' := P.id'
  add_mem' {f g} hf hg := by
    simpa using! P.admits_madd hg P.id' hf
  neg_mem' {f} hf := by
    simpa using! P.admits_madd hf P.neg' P.zero'
  mul_mem' {f g} hf hg := by
    simpa using! P.admits_madd hg hf P.zero'

lemma mem_maps {f : End X} : f ∈ P.maps ↔ P.Admits f.asHom := .rfl

lemma admits_iff {f : X ⟶ X} : P.Admits f ↔ End.of f ∈ P.maps := .rfl

@[simp] lemma good_graphRel (f : X ⟶ X) : P.Good (graphRel f) ↔ P.Admits f := .rfl

@[simp] lemma admits_zero : P.Admits 0 := P.zero'
@[simp] lemma admits_id : P.Admits (𝟙 X) := P.id'

variable {P Q} {f g : X ⟶ X}

lemma Admits.add (hf : P.Admits f) (hg : P.Admits g) : P.Admits (f + g) :=
  P.maps.add_mem (x := End.of f) (y := End.of g) hf hg

lemma Admits.neg (hf : P.Admits f) : P.Admits (-f) :=
  P.maps.neg_mem (x := End.of f) hf

lemma Admits.sub (hf : P.Admits f) (hg : P.Admits g) : P.Admits (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Admits.comp (hf : P.Admits f) (hg : P.Admits g) : P.Admits (f ≫ g) :=
  P.maps.mul_mem (x := End.of g) (y := End.of f) hg hf

lemma Admits.zsmul (hf : P.Admits f) (n : ℤ) : P.Admits (n • f) :=
  P.maps.zsmul_mem (x := End.of f) hf n

lemma admits_sum {α : Type*} (s : Finset α) {f : α → (X ⟶ X)}
    (hf : ∀ a ∈ s, P.Admits (f a)) : P.Admits (∑ a ∈ s, f a) :=
  P.maps.sum_mem (f := fun a => End.of (f a)) hf

variable {R S : Subobject (Power X I)}

lemma Good.push (hR : P.Good R) (f : Power X I ⟶ Power X J)
    (hf : ∀ i j, P.Admits (biproduct.components f i j)) :
    P.Good (R.push f) :=
  P.push' f hf hR

lemma Good.pull (hR : P.Good R) (f : Power X J ⟶ Power X I)
    (hf : ∀ i j, P.Admits (biproduct.components f i j)) :
    P.Good (R.pull f) :=
  P.pull' f hf hR

lemma good_iSup {α : Sort*} {r : α → Subobject (Power X I)} (hr : ∀ a, P.Good (r a)) :
    P.Good (⨆ a, r a) :=
  P.sSup' (by rintro _ ⟨a,rfl⟩; exact hr _)

@[simp] lemma good_bot (P : PPSystem X) : P.Good (⊥ : Subobject (Power X I)) := by
  rw [← sSup_empty]
  exact P.sSup' (by simp)

lemma Good.sup (hR : P.Good R) (hS : P.Good S) : P.Good (R ⊔ S) := by
  rw [← sSup_pair]
  exact P.sSup' (by simp [hR,hS])

lemma good_iInf {α : Sort*} {r : α → Subobject (Power X I)} (hr : ∀ a, P.Good (r a)) :
    P.Good (⨅ a, r a) :=
  P.sInf' (by rintro _ ⟨a,rfl⟩; exact hr _)

@[simp] lemma good_top (P : PPSystem X) : P.Good (⊤ : Subobject (Power X I)) := by
  rw [← sInf_empty]
  exact P.sInf' (by simp)

lemma Good.inf (hR : P.Good R) (hS : P.Good S) : P.Good (R ⊓ S) := by
  rw [← sInf_pair]
  exact P.sInf' (by simp [hR,hS])

lemma good_image (f : Power X I ⟶ Power X J)
    (hf : ∀ i j, P.Admits (biproduct.components f i j)) : P.Good (imageSubobject f) := by
  rw [← Subobject.push_top]
  exact P.good_top.push f hf

lemma good_kernel (f : Power X I ⟶ Power X J)
    (hf : ∀ i j, P.Admits (biproduct.components f i j)) : P.Good (kernelSubobject f) := by
  rw [← Subobject.pull_bot]
  exact P.good_bot.pull f hf

instance : PartialOrder (PPSystem X) where
  le P Q := ∀ ⦃I : Type⦄ ⦃_ : Finite I⦄ ⦃R : Subobject (Power X I)⦄, P.Good R → Q.Good R
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ hR := k (h hR)
  le_antisymm P Q h k := by
    apply PPSystem.ext
    funext I _ R
    exact propext ⟨fun x => h x, fun x => k x⟩

lemma Good.mono (hR : P.Good R) (h : P ≤ Q) : Q.Good R := h hR

lemma Admits.mono (hf : P.Admits f) (h : P ≤ Q) : Q.Admits f := h hf

lemma maps_mono : Monotone (maps (X := X)) :=
  fun _ _ h _ hf => h hf

instance : InfSet (PPSystem X) where
  sInf S := {
    Good := fun R => ∀ P ∈ S, P.Good R
    zero' := fun P _ => P.zero'
    id' := fun P _ => P.id'
    neg' := fun P _ => P.neg'
    sInf' := fun h P hP => P.sInf' (fun R hR => h R hR P hP)
    sSup' := fun h P hP => P.sSup' (fun R hR => h R hR P hP)
    push' := fun f hf _ hR P hP => P.push' f (fun i j => hf i j P hP) (hR P hP)
    pull' := fun f hf _ hR P hP => P.pull' f (fun i j => hf i j P hP) (hR P hP)
  }

instance : CompleteLattice (PPSystem X) :=
  completeLatticeOfInf _ (fun _ =>
    ⟨fun P hP _ _ _ h => h P hP, fun _ h _ _ _ hR _ hP => h hP hR⟩)

@[simp] lemma sInf_good {s : Set (PPSystem X)} :
    (sInf s).Good R ↔ ∀ P ∈ s, P.Good R := .rfl

@[simp] lemma iInf_good {α : Sort*} {p : α → PPSystem X} :
    (⨅ a, p a).Good R ↔ ∀ a, (p a).Good R := by
  simp [iInf]

@[simp] lemma inf_good :
    (P ⊓ Q).Good R ↔ P.Good R ∧ Q.Good R := by
  rw [← sInf_pair, sInf_good]
  simp

@[simp] lemma top_good : (⊤ : PPSystem X).Good R := by
  simp [← sInf_empty]

@[simp] lemma iInf_maps {α : Sort*} (p : α → PPSystem X) :
    (⨅ a, p a).maps = ⨅ a, (p a).maps := by
  ext f
  rw [Subring.mem_iInf]
  exact iInf_good

@[simp] lemma inf_maps (P Q : PPSystem X) :
    (P ⊓ Q).maps = P.maps ⊓ Q.maps :=
  Subring.ext (fun _ => inf_good)

/-- System generated by graphs of operators. -/
def ofOps (s : Set (End X)) : PPSystem X :=
  sInf {P | s ⊆ P.maps}

lemma subset_ofOps (s : Set (End X)) : s ⊆ (ofOps s).maps :=
  fun _ hf _ hP => hP hf

lemma ofOps_le {s : Set (End X)} : ofOps s ≤ P ↔ s ⊆ P.maps :=
  ⟨fun h _ hf => maps_mono h (subset_ofOps s hf), fun h => sInf_le h⟩

end PPSystem

end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
