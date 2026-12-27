module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameShear


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v u w

namespace BSD.H2

noncomputable section

variable {L : Type u} [Category.{v} L] [Preadditive L]

/-- Predicate data (identity tests order; composition; additive). -/
structure Pred (X : L → Type w) [∀ A, PartialOrder (X A)] where
  carry {A B : L} (x : X A) (f : A ⟶ B) (y : X B) : Prop
  carry_id {A} {x y : X A} : carry x (𝟙 _) y ↔ x ≤ y
  comp {A B C} {x : X A} {y : X B} {z : X C} {f g} :
    carry x f y → carry y g z → carry x (f ≫ g) z
  zero {A B} (x : X A) (y : X B) : carry x 0 y
  add {A B} {x : X A} {y : X B} {f g} :
    carry x f y → carry x g y → carry x (f + g) y
  neg {A B} {x : X A} {y : X B} {f} : carry x f y → carry x (-f) y

namespace Pred

variable {X : L → Type w} [∀ A, PartialOrder (X A)]
  (P : Pred X)
  {A B C D T : L}

attribute [simp] carry_id zero

lemma id (x : X A) : P.carry x (𝟙 _) x := by simp

lemma sub {x : X A} {y : X B} {f g}
    (hf : P.carry x f y) (hg : P.carry x g y) :
    P.carry x (f - g) y := by
  rw [sub_eq_add_neg]; exact P.add hf (P.neg hg)

@[simp]
lemma carry_neg {x : X A} {y : X B} {f} :
    P.carry x (-f) y ↔ P.carry x f y :=
  ⟨fun h ↦ by simpa using P.neg h, P.neg⟩

lemma left {x x' : X A} {y : X B} {f} (h : x ≤ x') (hf : P.carry x' f y) :
    P.carry x f y := by
  simpa using P.comp (P.carry_id.mpr h) hf

lemma right {x : X A} {y y' : X B} {f} (hf : P.carry x f y) (h : y ≤ y') :
    P.carry x f y' := by
  simpa using P.comp hf (P.carry_id.mpr h)

/-- Transport along an isomorphism. -/
structure Trans (x : X A) (e : A ≅ B) (y : X B) : Prop where
  hom : P.carry x e.hom y
  inv : P.carry y e.inv x

namespace Trans

variable {P} {x : X A} {e : A ≅ B} {y : X B}
  (h : P.Trans x e y)
include h

lemma symm : P.Trans y e.symm x := ⟨h.inv, h.hom⟩

lemma trans {g : B ≅ C} {z : X C} (h' : P.Trans y g z) :
    P.Trans x (e ≪≫ g) z :=
  ⟨P.comp h.hom h'.hom, P.comp h'.inv h.inv⟩

lemma carry_from {f : B ⟶ C} {z : X C} :
    P.carry y f z ↔ P.carry x (e.hom ≫ f) z :=
  ⟨P.comp h.hom, fun h' ↦ by simpa using P.comp h.inv h'⟩

lemma carry_into {f : C ⟶ B} {z : X C} :
    P.carry z f y ↔ P.carry z (f ≫ e.inv) x :=
  ⟨fun h' ↦ P.comp h' h.inv, fun h' ↦ by simpa using P.comp h' h.hom⟩

lemma unique {y'} (h' : P.Trans x e y') : y = y' := by
  apply le_antisymm
  · simpa using P.comp h.inv h'.hom
  · simpa using P.comp h'.inv h.hom

end Trans

/-- Direct sum of predicates. -/
structure Split (s : SumFrame A B T) (x : X A) (y : X B) (z : X T) : Prop where
  fst : P.carry z s.fst x
  snd : P.carry z s.snd y
  inl : P.carry x s.inl z
  inr : P.carry y s.inr z

namespace Split

variable {P} {s : SumFrame A B T} {x : X A} {y : X B} {z : X T}
  (h : P.Split s x y z)
include h

lemma swap : P.Split s.swap y x z := ⟨h.snd, h.fst, h.inr, h.inl⟩

lemma carry_from {t : X C} {f : T ⟶ C} :
    P.carry z f t ↔ P.carry x (s.inl ≫ f) t ∧ P.carry y (s.inr ≫ f) t := by
  refine ⟨fun hf ↦ ⟨P.comp h.inl hf, P.comp h.inr hf⟩, fun hf ↦ ?_⟩
  rw [← Category.id_comp f, ← s.total]
  simpa [-SumFrame.total] using P.add (P.comp h.fst hf.1) (P.comp h.snd hf.2)

lemma carry_into {t : X C} {f : C ⟶ T} :
    P.carry t f z ↔ P.carry t (f ≫ s.fst) x ∧ P.carry t (f ≫ s.snd) y := by
  refine ⟨fun hf ↦ ⟨P.comp hf h.fst, P.comp hf h.snd⟩, fun hf ↦ ?_⟩
  rw [← Category.comp_id f, ← s.total]
  simpa [-SumFrame.total] using P.add (P.comp hf.1 h.inl) (P.comp hf.2 h.inr)

lemma le_iff {x' y' z'} (h' : P.Split s x' y' z') :
    z ≤ z' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [← P.carry_id, h.carry_from, h'.carry_into, h'.carry_into]
  simp

lemma unique {z'} (h' : P.Split s x y z') : z = z' :=
  le_antisymm ((h.le_iff h').mpr ⟨le_rfl, le_rfl⟩) ((h'.le_iff h).mpr ⟨le_rfl, le_rfl⟩)

end Split

/-- Direct image along a label map, by its universal property. -/
def Push (x : X A) (f : A ⟶ B) (i : X B) : Prop :=
  ∀ ⦃C : L⦄ ⦃g : B ⟶ C⦄ ⦃t : X C⦄, P.carry i g t ↔ P.carry x (f ≫ g) t

/-- Inverse image along a label map, by its universal property. -/
def Pull (y : X B) (f : A ⟶ B) (k : X A) : Prop :=
  ∀ ⦃C : L⦄ ⦃g : C ⟶ A⦄ ⦃t : X C⦄, P.carry t g k ↔ P.carry t (g ≫ f) y

section

variable {P} {x : X A} {f : A ⟶ B} {y : X B} {k : X A} {i : X B}

lemma Push.le_iff (h : P.Push x f i) :
    i ≤ y ↔ P.carry x f y := by rw [← P.carry_id, h, Category.comp_id]

lemma Pull.le_iff (h : P.Pull y f k) :
    x ≤ k ↔ P.carry x f y := by rw [← P.carry_id, h, Category.id_comp]

lemma Push.carry (h : P.Push x f i) : P.carry x f i := h.le_iff.mp le_rfl

lemma Pull.carry (h : P.Pull y f k) : P.carry k f y := h.le_iff.mp le_rfl

lemma Push.unique (h : P.Push x f i) (h' : P.Push x f y) : i = y :=
  le_antisymm (h.le_iff.mpr h'.carry) (h'.le_iff.mpr h.carry)

lemma Pull.unique (h : P.Pull y f k) (h' : P.Pull y f x) : k = x :=
  le_antisymm (h'.le_iff.mpr h.carry) (h.le_iff.mpr h'.carry)

end

/-- Projection and restriction along a split of labels. -/
structure Grade (s : SumFrame A B T) (z : X T) (p : X A) (r : X B) : Prop where
  push : P.Push z s.fst p
  pull : P.Pull z s.inr r

lemma Split.grade {P : Pred X} {s : SumFrame A B T} {x y z} (h : P.Split s x y z) :
    P.Grade s z x y where
  push := by intro _ _ _; rw [h.carry_from]; simp
  pull := by intro _ _ _; rw [h.carry_into]; simp

/-- The pair of predicates k = x ∩ f⁻¹(y) and i = f(x) + y, by universal properties. -/
structure Sorts (x : X A) (f : A ⟶ B) (y : X B) (k : X A) (i : X B) : Prop where
  ker {C : L} {g : C ⟶ A} {t : X C} :
    P.carry t g k ↔ P.carry t g x ∧ P.carry t (g ≫ f) y
  im {C : L} {g : B ⟶ C} {t : X C} :
    P.carry i g t ↔ P.carry y g t ∧ P.carry x (f ≫ g) t

variable {P}

lemma sorts_of_grade {x : X A} {f : A ⟶ B} {y : X B} {k i}
    {s : SumFrame B A T} {z z' : X T}
    (h : P.Split s y x z)
    (he : P.Trans z (s.swap.shearIso f) z')
    (hg : P.Grade s z' i k) :
    P.Sorts x f y k i where
  ker := by intros; rw [hg.pull, he.carry_into, h.carry_into]; simp [and_comm]
  im := by intros; rw [hg.push, he.carry_from, h.carry_from]; simp

section

variable {x : X A} {f : A ⟶ B} {y : X B} {k : X A} {i : X B}
  (h : P.Sorts x f y k i)
include h

lemma Sorts.le_ker {t : X A} :
    t ≤ k ↔ t ≤ x ∧ P.carry t f y := by rw [← P.carry_id, h.ker]; simp

lemma Sorts.im_le {t : X B} :
    i ≤ t ↔ y ≤ t ∧ P.carry x f t := by rw [← P.carry_id, h.im]; simp

lemma Sorts.unique {k' i'} (h' : P.Sorts x f y k' i') : k = k' ∧ i = i' :=
  ⟨le_antisymm (h'.le_ker.mpr (h.le_ker.mp le_rfl)) (h.le_ker.mpr (h'.le_ker.mp le_rfl)),
    le_antisymm (h.im_le.mpr (h'.im_le.mp le_rfl)) (h'.im_le.mpr (h.im_le.mp le_rfl))⟩

end

section

variable {x y k i : X A} (h : P.Sorts x (𝟙 _) y k i)
include h

lemma Sorts.le_inf {t : X A} : t ≤ k ↔ t ≤ x ∧ t ≤ y := h.le_ker.trans (by simp)

lemma Sorts.sup_le {t : X A} : i ≤ t ↔ x ≤ t ∧ y ≤ t := h.im_le.trans (by simp [and_comm])

end

/-- Binary sortings for identity give a lattice structure. -/
@[instance_reducible]
def lattice (h : ∀ x y : X A, ∃ k i, P.Sorts x (𝟙 _) y k i) :
    Lattice (X A) where
  inf x y := (h x y).choose
  sup x y := (h x y).choose_spec.choose
  inf_le_left x y := ((h x y).choose_spec.choose_spec.le_inf.mp le_rfl).1
  inf_le_right x y := ((h x y).choose_spec.choose_spec.le_inf.mp le_rfl).2
  le_inf _ x y h₁ h₂ := (h x y).choose_spec.choose_spec.le_inf.mpr ⟨h₁, h₂⟩
  le_sup_left x y := ((h x y).choose_spec.choose_spec.sup_le.mp le_rfl).1
  le_sup_right x y := ((h x y).choose_spec.choose_spec.sup_le.mp le_rfl).2
  sup_le x y _ h₁ h₂ := (h x y).choose_spec.choose_spec.sup_le.mpr ⟨h₁, h₂⟩

section Reindex

variable {L' : Type*} [Category L'] [Preadditive L']
  {X' : L' → Type*} [∀ A, PartialOrder (X' A)]
  (P) (F : L' ⥤ L) [F.Additive] (u : ∀ A, X' A ↪o X (F.obj A))

/-- Restrict predicates and/or labels. -/
@[simps]
def reindex : Pred X' where
  carry x f y := P.carry (u _ x) (F.map f) (u _ y)
  carry_id := by simp
  comp h₁ h₂ := by simpa using P.comp h₁ h₂
  zero := by simp
  add h₁ h₂ := by simpa using P.add h₁ h₂
  neg h := by simpa using P.neg h

variable {P F u} {A' B' T' : L'}

lemma Trans.reindex {x : X' A'} {y : X' B'} {e : A' ≅ B'}
    (h : P.Trans (u _ x) (F.mapIso e) (u _ y)) :
    (P.reindex F u).Trans x e y := ⟨h.hom, h.inv⟩

lemma Split.reindex {s : SumFrame A' B' T'} {x y z}
    (h : P.Split (s.image F) (u _ x) (u _ y) (u _ z)) :
    (P.reindex F u).Split s x y z := ⟨h.fst, h.snd, h.inl, h.inr⟩

lemma Push.reindex {x} {f : A' ⟶ B'} {i}
    (h : P.Push (u _ x) (F.map f) (u _ i)) :
    (P.reindex F u).Push x f i := by
  intro _ _ _
  rw [reindex_carry, reindex_carry, F.map_comp, h]

lemma Pull.reindex {y} {f : A' ⟶ B'} {k}
    (h : P.Pull (u _ y) (F.map f) (u _ k)) :
    (P.reindex F u).Pull y f k := by
  intro _ _ _
  rw [reindex_carry, reindex_carry, F.map_comp, h]

lemma Grade.reindex {s : SumFrame A' B' T'} {z p r}
    (h : P.Grade (s.image F) (u _ z) (u _ p) (u _ r)) :
    (P.reindex F u).Grade s z p r :=
  ⟨Push.reindex h.push, Pull.reindex h.pull⟩

lemma Sorts.reindex {x} {f : A' ⟶ B'} {y k i}
    (h : P.Sorts (u _ x) (F.map f) (u _ y) (u _ k) (u _ i)) :
    (P.reindex F u).Sorts x f y k i where
  ker := by intros; simp only [reindex_carry, Functor.map_comp, h.ker]
  im := by intros; simp only [reindex_carry, Functor.map_comp, h.im]

end Reindex

variable (P)

/-- Admits direct sums of predicates over binary sums of labels. -/
def Sums : Prop :=
  ∀ ⦃A B⦄ (x : X A) (y : X B), ∃ (T : L) (s : SumFrame A B T) (z : X T), P.Split s x y z

variable [∀ A, BoundedOrder (X A)]

structure Bounded : Prop where
  bot {A B : L} (f : A ⟶ B) (y : X B) : P.carry ⊥ f y
  top {A B : L} (x : X A) (f : A ⟶ B) : P.carry x f ⊤

variable {P}

lemma Sorts.push (hP : P.Bounded) {x : X A} {f : A ⟶ B} {k i}
    (h : P.Sorts x f ⊥ k i) : P.Push x f i := by
  intro _ _ _
  rw [h.im, and_iff_right (hP.bot ..)]

lemma Sorts.pull (hP : P.Bounded) {f : A ⟶ B} {y : X B} {k i}
    (h : P.Sorts ⊤ f y k i) : P.Pull y f k := by
  intro _ _ _
  rw [h.ker, and_iff_right (hP.top ..)]

end Pred

end

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
