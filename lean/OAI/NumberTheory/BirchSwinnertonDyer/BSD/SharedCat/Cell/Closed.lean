module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cobound

/-!
# Closed cell embeddings

A cell embedding (`Cell.Embedding`) respects order, degree and incidences.
It is `Lower` if closed under faces (incoming nonzero incidence), and
`Upper` if closed in the other direction. A `Cell.Decomp lo hi` says the
ranges are complementary with `lo` lower and `hi` upper.

Such a decomposition will give a short exact sequence on cellular
cochain complexes. We do not require that the subsets are lower/upper
for the order itself: this is convenient for the degree filtration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]
  (c : Cell I)

/-- Closed under faces (incoming incidence). -/
def ClosedLower (s : Set I) : Prop := ∀ ⦃i j⦄, c.inc i j ≠ 0 → j ∈ s → i ∈ s

/-- Closed under outgoing incidence. -/
def ClosedUpper (s : Set I) : Prop := ∀ ⦃i j⦄, c.inc i j ≠ 0 → i ∈ s → j ∈ s

/-- Closed under two-step incidence paths. -/
def ClosedTwo (s : Set I) : Prop :=
  ∀ ⦃i j k⦄, c.inc i j ≠ 0 → c.inc j k ≠ 0 → i ∈ s → k ∈ s → j ∈ s

lemma closedLower {s} (h : IsLowerSet s) : c.ClosedLower s := fun _ _ e => h (c.le e)
lemma closedUpper {s} (h : IsUpperSet s) : c.ClosedUpper s := fun _ _ e => h (c.le e)

/-- Restrict to a two-step closed subset. -/
@[simps]
def part (s : Set I) (h : c.ClosedTwo s) : Cell s where
  deg i := c.deg i
  inc i j := c.inc i j
  le e := c.le e
  step e := c.step e
  finite j := (c.finite j).preimage Subtype.val_injective.injOn
  sq i k := by
    refine Eq.trans (finsum_emb (fun j => c.inc i j * c.inc j k)
      Subtype.val Subtype.val_injective ?_) (c.sq _ _)
    exact fun j e => ⟨⟨j, h (left_ne_zero_of_mul e) (right_ne_zero_of_mul e) i.2 k.2⟩, rfl⟩

variable {c} {d : Cell J} {e : Cell K}

lemma ClosedLower.two {s} (h : c.ClosedLower s) : c.ClosedTwo s :=
  fun _ _ _ _ e _ => h e
lemma ClosedUpper.two {s} (h : c.ClosedUpper s) : c.ClosedTwo s :=
  fun _ _ _ e _ hi _ => h e hi
lemma ClosedLower.compl {s} (h : c.ClosedLower s) : c.ClosedUpper sᶜ :=
  fun _ _ e => mt (h e)
lemma ClosedUpper.compl {s} (h : c.ClosedUpper s) : c.ClosedLower sᶜ :=
  fun _ _ e => mt (h e)

/-- Embedding of cells. -/
@[ext]
structure Embedding (c : Cell I) (d : Cell J) where
  e : I ↪o J
  deg (i) : c.deg i = d.deg (e i)
  inc (i j) : c.inc i j = d.inc (e i) (e j)

namespace Embedding

instance : CoeFun (Embedding c d) (fun _ => I → J) := ⟨fun f => f.e⟩

variable (f : Embedding c d)

lemma injective : Function.Injective f := f.e.injective

abbrev functor : I ⥤ J where
  obj := f
  map a := homOfLE (f.e.monotone a.le)

variable {C : Type*} [Category* C]

/-- Restricted diagram, definitionally `f.functor ⋙ X`. -/
abbrev pull (X : J ⥤ C) : I ⥤ C where
  obj i := X.obj (f i)
  map a := X.map (f.functor.map a)
  map_id _ := by rw [f.functor.map_id, X.map_id]
  map_comp _ _ := by rw [f.functor.map_comp, X.map_comp]

abbrev pullMap {X Y : J ⥤ C} (a : X ⟶ Y) : f.pull X ⟶ f.pull Y where
  app i := a.app (f i)
  naturality _ _ b := a.naturality (f.functor.map b)

abbrev Lower : Prop := d.ClosedLower (Set.range f)
abbrev Upper : Prop := d.ClosedUpper (Set.range f)

lemma lower (h : IsLowerSet (Set.range f)) : f.Lower := d.closedLower h
lemma upper (h : IsUpperSet (Set.range f)) : f.Upper := d.closedUpper h

/-- Identity embedding. -/
def id (c : Cell I) : Embedding c c where
  e := .refl _
  deg _ := rfl
  inc _ _ := rfl

def trans (g : Embedding d e) : Embedding c e where
  e := f.e.trans g.e
  deg i := (f.deg i).trans (g.deg _)
  inc i j := (f.inc i j).trans (g.inc _ _)

@[simp] lemma id_apply (c : Cell I) (i) : (id c) i = i := rfl
@[simp] lemma trans_apply (g : Embedding d e) (i) : f.trans g i = g (f i) := rfl

lemma lower_trans (g : Embedding d e) (hf : f.Lower) (hg : g.Lower) : (f.trans g).Lower := by
  rintro x _ h ⟨i,rfl⟩
  obtain ⟨y,rfl⟩ := hg h ⟨_, rfl⟩
  rw [trans_apply, ← g.inc] at h
  obtain ⟨i',rfl⟩ := hf h ⟨_, rfl⟩
  exact ⟨_,rfl⟩

lemma upper_trans (g : Embedding d e) (hf : f.Upper) (hg : g.Upper) : (f.trans g).Upper := by
  rintro _ x h ⟨i,rfl⟩
  obtain ⟨y,rfl⟩ := hg h ⟨_, rfl⟩
  rw [trans_apply, ← g.inc] at h
  obtain ⟨i',rfl⟩ := hf h ⟨_, rfl⟩
  exact ⟨_,rfl⟩

end Embedding

/-- Part embedding. -/
def partEmb (c : Cell I) (s : Set I) (h : c.ClosedTwo s) : Embedding (c.part s h) c where
  e := .subtype _
  deg _ := rfl
  inc _ _ := rfl

/-- Convex restriction embedding. -/
def restrictEmb (c : Cell I) (s : Set I) (h : s.OrdConnected) : Embedding (c.restrict s h) c where
  e := .subtype _
  deg _ := rfl
  inc _ _ := rfl

@[simp] lemma partEmb_apply (c : Cell I) (s h i) : c.partEmb s h i = i.val := rfl
@[simp] lemma restrictEmb_apply (c : Cell I) (s h i) : c.restrictEmb s h i = i.val := rfl

@[simp] lemma range_partEmb (c : Cell I) (s h) : Set.range (c.partEmb s h) = s :=
  Subtype.range_coe
@[simp] lemma range_restrictEmb (c : Cell I) (s h) : Set.range (c.restrictEmb s h) = s :=
  Subtype.range_coe

/-- Complementary lower and upper parts. -/
structure Decomp (lo : Embedding c e) (hi : Embedding d e) : Prop where
  isCompl : IsCompl (Set.range lo) (Set.range hi)
  lower : lo.Lower

namespace Decomp

variable {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)

include h

lemma upper : hi.Upper := by
  rw [Embedding.Upper, ← h.isCompl.compl_eq]
  exact h.lower.compl

lemma cover (k) : k ∈ Set.range lo ∨ k ∈ Set.range hi := by
  rw [← h.isCompl.compl_eq]
  exact Classical.em _

lemma left (i) : lo i ∉ Set.range hi :=
  Set.disjoint_left.mp h.isCompl.disjoint ⟨_,rfl⟩

lemma right (j) : hi j ∉ Set.range lo :=
  Set.disjoint_left.mp h.isCompl.symm.disjoint ⟨_,rfl⟩

lemma ne (i j) : lo i ≠ hi j := fun h' => h.right j ⟨_,h'⟩

end Decomp

lemma ClosedLower.decomp {s} (h : c.ClosedLower s) :
    Decomp (c.partEmb s h.two) (c.partEmb sᶜ h.compl.two) where
  isCompl := by rw [range_partEmb, range_partEmb]; exact isCompl_compl
  lower := by simpa only [Embedding.Lower, range_partEmb]

lemma decomp_restrict (c : Cell I) (s) (h : IsLowerSet s) :
    Decomp (c.restrictEmb s h.ordConnected) (c.restrictEmb sᶜ h.compl.ordConnected) :=
  (c.closedLower h).decomp

namespace Embedding

variable {C : Type*} [Category* C] [Preadditive C]
  (f : Embedding c d) (X : J ⥤ C) {A : C}

lemma edge (i j) : c.edge (f.pull X) i j = d.edge X (f i) (f j) := by
  by_cases h : i ≤ j
  · rw [edge_of_le _ _ h, edge_of_le _ _ (f.e.monotone h), f.inc]
  · have h' := mt f.e.le_iff_le.mp h
    rw [edge_zero _ _ (c.inc_eq_zero h), edge_zero _ _ (d.inc_eq_zero h')]

lemma δ (g : ∀ j, A ⟶ X.obj j) (i)
    (hg : ∀ j, d.inc j (f i) ≠ 0 → j ∉ Set.range f → g j = 0) :
    d.δ X g (f i) = c.δ (f.pull X) (fun a => g (f a)) i := by
  classical
  calc
    _ = ∑ j ∈ (c.faces i).image f, g j ≫ d.edge X j (f i) := by
      symm
      apply Finset.sum_subset
      · intro j hj
        obtain ⟨i',hi',rfl⟩ := Finset.mem_image.mp hj
        simpa only [mem_faces, ← f.inc] using hi'
      · intro j hj h
        rw [hg j (d.mem_faces.mp hj) ?_, zero_comp]
        rintro ⟨i',rfl⟩
        exact h (Finset.mem_image_of_mem _ (by simpa only [mem_faces, ← f.inc] using hj))
    _ = _ := by
      rw [Finset.sum_image f.injective.injOn, Cell.δ]
      simp [edge]

lemma δ_lower (h : f.Lower) (g : ∀ j, A ⟶ X.obj j) (i) :
    d.δ X g (f i) = c.δ (f.pull X) (fun a => g (f a)) i :=
  f.δ X g i (fun _ hj h' => (h' (h hj ⟨_,rfl⟩)).elim)

lemma δ_zero_upper (h : f.Upper) (g : ∀ j, A ⟶ X.obj j)
    (hg : ∀ j, j ∉ Set.range f → g j = 0) (j) (hj : j ∉ Set.range f) :
    d.δ X g j = 0 :=
  d.δ_zero X g j (fun _ hi => hg _ (mt (h hi) hj))

end Embedding

namespace Embedding

variable (f : Embedding c d) {A : J → Type*} [∀ j, Zero (A j)]
  (g : ∀ i, A (f i))

open Classical in
/-- Extend a family by zero. -/
def pad (j) : A j :=
  if h : ∃ i, f i = j then h.choose_spec ▸ g h.choose else 0

lemma pad_zero (j) (h : j ∉ Set.range f) : f.pad g j = 0 := _root_.dite_eq_right h

lemma pad_apply (i) : f.pad g (f i) = g i := by
  have h : ∃ i', f i' = f i := ⟨_,rfl⟩
  rw [pad, _root_.dite_eq_left h]
  suffices ∀ i' (e : f i' = f i), (e ▸ g i' : A (f i)) = g i from this _ h.choose_spec
  intro i' e
  obtain rfl := f.injective e
  rfl

end Embedding
end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
