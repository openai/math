module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Direct sum of subobjects across a sparse frame

See also `OAI.NumberTheory.BirchSwinnertonDyer.DirectSum` (finite biproduct).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.Parts

variable {I : Type*} {C : Type*} [Category* C] [Abelian C]
variable {X Y : I → C} {A B : C} (p : Parts X A) (q : Parts Y B)

/-- Direct sum of subobjects. -/
def stack (s : ∀ i, Subobject (X i)) : Subobject A :=
  p.support.sup fun i => (s i).push (p.ι i)

variable {s t : ∀ i, Subobject (X i)} {u : Subobject A}

lemma stack_le : p.stack s ≤ u ↔ ∀ i, (s i).push (p.ι i) ≤ u := by
  rw [stack, Finset.sup_le_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : i ∈ p.support
  · exact h i hi
  · rw [(p.isZero hi).eq_of_src (p.ι i) 0, Subobject.push_zero]
    exact bot_le

lemma push_ι_le_stack (s : ∀ i, Subobject (X i)) (i) :
    (s i).push (p.ι i) ≤ p.stack s := p.stack_le.mp le_rfl i

lemma push_stack_le (f : A ⟶ B) (v : Subobject B) :
    (p.stack s).push f ≤ v ↔ ∀ i, (s i).push (p.ι i ≫ f) ≤ v := by
  rw [Subobject.push_le_iff_le_pull, stack_le]
  simp only [Subobject.push_comp, ← Subobject.push_le_iff_le_pull]

@[simp] lemma push_π_stack (s : ∀ i, Subobject (X i)) (i) :
    (p.stack s).push (p.π i) = s i := by
  apply le_antisymm
  · rw [push_stack_le]
    intro j
    by_cases he : j = i
    · subst j; simp
    · simp [p.ι_π_ne he]
  · have h := Subobject.push_mono (p.π i) (p.push_ι_le_stack s i)
    rwa [← Subobject.push_comp, p.ι_π, Subobject.push_id] at h

lemma le_stack : u ≤ p.stack s ↔ ∀ i, u.push (p.π i) ≤ s i := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · simpa using Subobject.push_mono (p.π i) h
  rw [← Subobject.push_id u, ← p.total_support, Subobject.push_le_iff,
    Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Subobject.push_le_iff, Subobject.push_comp]
  exact (Subobject.push_mono _ (h i)).trans (p.push_ι_le_stack s i)

lemma le_pull_stack (f : B ⟶ A) (v : Subobject B) :
    v ≤ (p.stack s).pull f ↔ ∀ i, v ≤ (s i).pull (f ≫ p.π i) := by
  rw [← Subobject.push_le_iff_le_pull, le_stack]
  simp only [← Subobject.push_le_iff_le_pull, Subobject.push_comp]

@[simp] lemma pull_ι_stack (s : ∀ i, Subobject (X i)) (i) :
    (p.stack s).pull (p.ι i) = s i := by
  apply le_antisymm
  · simpa using ((p.le_pull_stack (s := s) (p.ι i) _).mp le_rfl i)
  · exact Subobject.push_le_iff_le_pull.mp (p.push_ι_le_stack s i)

lemma gc_stack :
    GaloisConnection p.stack (fun u i => u.pull (p.ι i)) :=
  fun _ _ => p.stack_le.trans (forall_congr' fun _ => Subobject.push_le_iff_le_pull)

lemma gc_stack' :
    GaloisConnection (fun u i => u.push (p.π i)) p.stack :=
  fun _ _ => p.le_stack.symm

@[simp] lemma stack_le_stack : p.stack s ≤ p.stack t ↔ s ≤ t := by
  simp [le_stack, Pi.le_def]

lemma stack_mono : Monotone p.stack := p.gc_stack.monotone_l

lemma stack_injective : Function.Injective p.stack :=
  fun _ _ h => le_antisymm (p.stack_le_stack.mp h.le) (p.stack_le_stack.mp h.ge)

@[simp] lemma stack_bot : p.stack ⊥ = ⊥ := p.gc_stack.l_bot
@[simp] lemma stack_top : p.stack ⊤ = ⊤ := p.gc_stack'.u_top

variable (s t)

lemma stack_sup : p.stack (fun i => s i ⊔ t i) = p.stack s ⊔ p.stack t :=
  p.gc_stack.l_sup (a₁ := s) (a₂ := t)
lemma stack_inf : p.stack (fun i => s i ⊓ t i) = p.stack s ⊓ p.stack t :=
  p.gc_stack'.u_inf (b₁ := s) (b₂ := t)

lemma push_stack (f : A ⟶ B) (g : ∀ i, X i ⟶ Y i)
    (h : ∀ i, p.ι i ≫ f = g i ≫ q.ι i) :
    (p.stack s).push f = q.stack (fun i => (s i).push (g i)) := by
  apply eq_of_forall_ge_iff
  intro u
  rw [push_stack_le, stack_le]
  simp only [h,Subobject.push_comp]

lemma pull_stack (f : B ⟶ A) (g : ∀ i, Y i ⟶ X i)
    (h : ∀ i, f ≫ p.π i = q.π i ≫ g i) :
    (p.stack s).pull f = q.stack (fun i => (s i).pull (g i)) := by
  apply eq_of_forall_le_iff
  intro u
  rw [le_pull_stack, le_stack]
  simp only [h, ← Subobject.push_le_iff_le_pull, Subobject.push_comp]

lemma stack_eq_sup [Fintype I] :
    p.stack s = Finset.univ.sup (fun i => (s i).push (p.ι i)) := by
  apply eq_of_forall_ge_iff
  simp [stack_le]

lemma stack_eq_inf [Fintype I] :
    p.stack s = Finset.univ.inf (fun i => (s i).pull (p.π i)) := by
  apply eq_of_forall_le_iff
  simp [le_stack, Subobject.push_le_iff_le_pull]

lemma mapsTo_ι (i) : Subobject.MapsTo (p.ι i) (s i) (p.stack s) :=
  p.push_ι_le_stack s i

lemma mapsTo_π (i) : Subobject.MapsTo (p.π i) (p.stack s) (s i) :=
  (p.push_π_stack s i).le

/-- Frame on a stack of subobjects. -/
def stacked : Parts (fun i => (s i : C)) (p.stack s : C) where
  ι i := (p.mapsTo_ι s i).restrict
  π i := (p.mapsTo_π s i).restrict
  ι_π i := by rw [← cancel_mono (s i).arrow]; simp
  ι_π_ne {i j} he := by rw [← cancel_mono (s j).arrow]; simp [p.ι_π_ne he]
  sum_id := by
    use p.support
    rw [← cancel_mono (p.stack s).arrow, Preadditive.sum_comp]
    simp [← Preadditive.comp_sum, total_support]

@[reassoc] lemma stacked_ι_arrow (i) :
    (p.stacked s).ι i ≫ (p.stack s).arrow = (s i).arrow ≫ p.ι i :=
  (p.mapsTo_ι s i).restrict_arrow

@[reassoc] lemma stacked_π_arrow (i) :
    (p.stacked s).π i ≫ (s i).arrow = (p.stack s).arrow ≫ p.π i :=
  (p.mapsTo_π s i).restrict_arrow

section

variable (X) [Finite I]

/-- Finite biproduct as a frame. -/
def ofBiproduct : Parts X (⨁ X) :=
  Parts.ofEpi (biproduct.ι X) (biproduct.π X)
    (biproduct.ι_π_self X) (biproduct.ι_π_ne X) Sparse.finite
    (fun _ _ => biproduct.hom_ext' _ _)

lemma ofBiproduct_ι (i) : (ofBiproduct X).ι i = biproduct.ι X i := rfl

lemma ofBiproduct_π (i) : (ofBiproduct X).π i = biproduct.π X i := rfl

end

section

variable [Fintype I] {M : Type*} [AddCommMonoid M] [PartialOrder M] (L : Len C M)

include p in
lemma len_eq_sum : L A = ∑ i, L (X i) :=
  (L.len_iso (p.diagIso (ofBiproduct X) (fun _ => Iso.refl _))).trans (L.len_biproduct X)

lemma len_stack : L (p.stack s : C) = ∑ i, L (s i : C) :=
  (p.stacked s).len_eq_sum L

end

lemma fmap_stack {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] :
    (p.stack s).fmap F = (p.map F).stack (fun i => (s i).fmap F) := by
  apply le_antisymm
  · rw [le_stack]
    intro i
    exact (Subobject.push_fmap_le F (p.π i) _).trans
      (Subobject.fmap_mono F (p.push_π_stack s i).le)
  · rw [stack_le]
    intro i
    exact (Subobject.push_fmap_le F (p.ι i) _).trans
      (Subobject.fmap_mono F (p.push_ι_le_stack s i))

/-- Stability under all frame projectors, i.e., split subobject. -/
def Woven (u : Subobject A) : Prop :=
  ∀ i, u.push (p.π i ≫ p.ι i) ≤ u

lemma woven_stack : p.Woven (p.stack s) := by
  intro i
  rw [Subobject.push_comp,push_π_stack]
  exact p.push_ι_le_stack s i

lemma woven_iff :
    p.Woven u ↔ p.stack (fun i => u.push (p.π i)) = u := by
  constructor
  · intro h
    apply le_antisymm
    · rw [stack_le]
      intro i
      rw [← Subobject.push_comp]
      exact h i
    · exact p.le_stack.mpr (fun _ => le_rfl)
  · intro h
    rw [← h]
    exact p.woven_stack _

end BSD.SharedCat.Parts

end OAI.NumberTheory.BirchSwinnertonDyer
