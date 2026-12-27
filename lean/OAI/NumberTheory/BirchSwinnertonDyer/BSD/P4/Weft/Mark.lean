module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Page

/-!
# Marking bins of a single axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open P5.Delta

variable {ι : Type} {k : Schedule ι}
  {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}

/-- A complete family of orthogonal idempotents, indexed by phase bins. -/
@[ext]
structure Mark (k : Schedule ι) (X : C) where
  cut (x : k.Bin) : X ⟶ X
  sum : ∑ x, cut x = 𝟙 X
  idem (x) : cut x ≫ cut x = cut x
  orth {x y} : x ≠ y → cut x ≫ cut y = 0

variable (m : Mark k X) (n : Mark k Y) (o : Mark k Z)

attribute [reassoc] Mark.idem Mark.orth

/-- One block. -/
def block (f : X ⟶ Y) (x y : k.Bin) : X ⟶ Y := m.cut x ≫ f ≫ n.cut y

lemma block_zero (x y) : block m n 0 x y = 0 := by simp [block]

lemma block_add (f g : X ⟶ Y) (x y) :
    block m n (f + g) x y = block m n f x y + block m n g x y := by
  simp [block]

lemma block_neg (f : X ⟶ Y) (x y) :
    block m n (-f) x y = -block m n f x y := by
  simp [block]

lemma block_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (x y) :
    block m n (∑ j ∈ s, f j) x y = ∑ j ∈ s, block m n (f j) x y := by
  simp [block, Preadditive.comp_sum, Preadditive.sum_comp]

lemma block_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x z) :
    block m o (f ≫ g) x z =
      ∑ y, block m n f x y ≫ block n o g y z := by
  simp only [block, Category.assoc, Mark.idem_assoc, ← Preadditive.comp_sum]
  rw [← Preadditive.sum_comp, n.sum, Category.id_comp]

lemma block_block (f : X ⟶ Y) (i j x y) :
    block m n (block m n f i j) x y =
      if i = x ∧ j = y then block m n f i j else 0 := by
  by_cases hi : i = x
  · subst i
    by_cases hj : j = y
    · subst j
      simp [block, m.idem_assoc, n.idem]
    simp [hj, block, n.orth hj]
  simp [hi, block, m.orth_assoc (Ne.symm hi)]

lemma sum_block (f : X ⟶ Y) : ∑ x, ∑ y, block m n f x y = f := by
  simp only [block, ← Preadditive.comp_sum, n.sum, Category.comp_id]
  rw [← Preadditive.sum_comp, m.sum, Category.id_comp]

lemma block_ext {f g : X ⟶ Y} (e : ∀ x y, block m n f x y = block m n g x y) :
    f = g :=
  (sum_block m n f).symm.trans (by simp only [e, sum_block])

lemma assemble_block (f : k.Bin → k.Bin → (X ⟶ Y)) (x y) :
    block m n (∑ i, ∑ j, block m n (f i j) i j) x y = block m n (f x y) x y := by
  simp [block_sum, block_block, ite_and, Finset.sum_ite_irrel]

/-- Intertwining cuts. -/
def Twine (f : X ⟶ Y) : Prop :=
  ∀ x, m.cut x ≫ f = f ≫ n.cut x

lemma Twine.id : Twine m m (𝟙 X) := by intro; simp

lemma Twine.zero : Twine m n 0 := by intro; simp

namespace Twine

variable {m n o} {f g : X ⟶ Y}

@[reassoc]
lemma comm (h : Twine m n f) (x) : m.cut x ≫ f = f ≫ n.cut x := h x

lemma add (h : Twine m n f) (k : Twine m n g) : Twine m n (f + g) := by
  intro x
  rw [Preadditive.comp_add, Preadditive.add_comp, h.comm, k.comm]

lemma neg (h : Twine m n f) : Twine m n (-f) := by intro x; simp [h.comm]

lemma sum {J : Type*} {s : Finset J} {f : J → (X ⟶ Y)}
    (h : ∀ j ∈ s, Twine m n (f j)) : Twine m n (∑ j ∈ s, f j) := by
  intro x
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j hj => (h j hj).comm x

lemma comp (h : Twine m n f) {g : Y ⟶ Z} (k : Twine n o g) :
    Twine m o (f ≫ g) := by
  intro x
  rw [h.comm_assoc, k.comm, Category.assoc]

lemma off (h : Twine m n f) {x y} (d : x ≠ y) : block m n f x y = 0 := by
  rw [block, h.comm_assoc, n.orth d, comp_zero]

end Twine

section
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- Pushforward along an additive functor. -/
@[instance_reducible]
def Mark.map : Mark k (F.obj X) where
  cut x := F.map (m.cut x)
  sum := by rw [← F.map_sum, m.sum, F.map_id]
  idem x := by rw [← F.map_comp, m.idem]
  orth d := by rw [← F.map_comp, m.orth d, F.map_zero]

lemma block_map (f : X ⟶ Y) (x y) :
    block (m.map F) (n.map F) (F.map f) x y = F.map (block m n f x y) := by
  rw [block, block, F.map_comp, F.map_comp]
  rfl

variable {m n} {f : X ⟶ Y}

lemma Twine.map (h : Twine m n f) : Twine (m.map F) (n.map F) (F.map f) := by
  intro x
  simpa only [F.map_comp] using! congrArg F.map (h.comm x)

end

/-! ## On a tile system -/

section
variable [DecidableEq ι]

variable (k) in
/-- Bins give cells on a single axis. -/
@[instance_reducible]
def strip (i : ι) : k.Bin ≃ k.Cell {i} where
  toFun x _ := x
  invFun c := c ⟨i, by simp⟩
  left_inv _ := rfl
  right_inv c := by
    funext j
    rcases j with ⟨j,hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    rfl

variable {A B : Finset ι} (t : Tiles k.toCalendar A X) {i : ι}

-- The calendar alone doesn't determine k, so specify it explicitly.

variable (k) in
/-- Mark by single-axis tiles. -/
@[instance_reducible]
def stripe (hi : i ∈ A) : Mark k X where
  cut x := t.cut (Finset.singleton_subset_iff.mpr hi) (strip k i x)
  sum := by rw [Equiv.sum_comp, t.sum]
  idem _ := t.idem ..
  orth h := t.disjoint _ ((strip k i).injective.ne h)

lemma twine_stripe {u : Tiles k.toCalendar B Y} {f : X ⟶ Y} (h : t.Twine u f)
    (hi : i ∈ A) (hj : i ∈ B) :
    Twine (stripe k t hi) (stripe k u hj) f :=
  fun x => h (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_subset_iff.mpr hj) (strip k i x)

variable {L : Ledger k C}

/-- Root tiles. -/
abbrev rootMark (P : Page L) (S : Venue k) : Mark k (L.star S) :=
  stripe k (P.star S) (k.active_sub S.root_mem)

/-- Hypothesis used for transporting steps: tiles compatible at
axes available on both sides. -/
def Threaded (P : Page L) : Prop :=
  ∀ {S T} (a : L.admits S T), (P.star S).Twine (P.star T) (L.step a)

lemma Threaded.map {P : Page L} (h : Threaded P)
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Threaded (P.map F) :=
  fun a => (h a).map F

lemma Threaded.fixed {P : Page L} (h : Threaded P) {S T}
    (a : L.admits S T) (e : S.root = T.root) :
    Twine (rootMark P S) (rootMark P T) (L.step a) := by
  unfold rootMark
  simp only [e]
  exact twine_stripe _ (h a) _ _

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
