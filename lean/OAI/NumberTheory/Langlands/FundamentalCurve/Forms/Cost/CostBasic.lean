module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-!
# Catalogs

Dominance and bills need uniform witnesses across lists (also across varying extensions
of a base). We package these witnesses. A `Cost` is a catalog of ring elements with
packing prices, and one uniform constant. Validity means finite union of (ranges of)
lists packed for trusted masks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

variable {k : Type} [Field k]

/-- Catalog with constant. -/
@[ext]
structure Cost (R : CommAlgCat.{0} k) where
  entries : Set (R × ℝ)
  bound : ℝ
  nonneg : 0 ≤ bound

variable {R S T : CommAlgCat.{0} k}

namespace Cost

/-- Approved catalogs. -/
inductive Approved (d : Deco R) : Set (R × ℝ) → Prop where
  | pack {ι : Type} [Countable ι] {x : ι → R} {p : ι → ℝ} {m} (hm : d.Trusted m)
      (hx : m.Packs x p) : Approved d (Set.range fun i => (x i, p i))
  | empty : Approved d ∅
  | union {s t} : Approved d s → Approved d t → Approved d (s ∪ t)

/-- Validity. -/
def Valid (c : Cost R) (d : Deco R) : Prop := Approved d c.entries

/-- Map on catalog entries. -/
def push (f : R ⟶ S) (a : R × ℝ) : S × ℝ := (f a.1, a.2)

/-- Base change. -/
def map (c : Cost R) (f : R ⟶ S) : Cost S := ⟨push f '' c.entries, c.bound, c.nonneg⟩

instance : PartialOrder (Cost R) where
  le c c' := c.entries ⊆ c'.entries ∧ c.bound ≤ c'.bound
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Cost.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

instance : SemilatticeSup (Cost R) where
  sup c c' := ⟨c.entries ∪ c'.entries, max c.bound c'.bound,
    c.nonneg.trans (le_max_left ..)⟩
  le_sup_left _ _ := ⟨Set.subset_union_left, le_max_left ..⟩
  le_sup_right _ _ := ⟨Set.subset_union_right, le_max_right ..⟩
  sup_le _ _ _ h k := ⟨Set.union_subset h.1 k.1, max_le h.2 k.2⟩

instance : OrderBot (Cost R) where
  bot := ⟨∅, 0, le_rfl⟩
  bot_le c := ⟨Set.empty_subset _, c.nonneg⟩

@[simp]
theorem map_id (c : Cost R) : c.map (𝟙 R) = c := Cost.ext (Set.image_id _) rfl

theorem map_comp (c : Cost R) (f : R ⟶ S) (g : S ⟶ T) :
    (c.map f).map g = c.map (f ≫ g) := Cost.ext (Set.image_image ..) rfl

theorem map_mono (f : R ⟶ S) : Monotone (fun c : Cost R => c.map f) :=
  fun _ _ h => ⟨Set.image_mono h.1, h.2⟩

variable {d : Deco R} {d' : Deco S} {s : Set (R × ℝ)} {f : R ⟶ S} {c c' : Cost R}

theorem Approved.map (h : Approved d s) (hf : d.Hom d' f) : Approved d' (push f '' s) := by
  induction h with
  | pack hm hx =>
    rw [← Set.range_comp]
    exact Approved.pack (hf.trusted hm) (hx.map _)
  | empty => rw [Set.image_empty]; exact .empty
  | union _ _ ih₁ ih₂ => rw [Set.image_union]; exact .union ih₁ ih₂

theorem Valid.map (h : c.Valid d) (hf : d.Hom d' f) : (c.map f).Valid d' := Approved.map h hf

theorem Valid.sup (h : c.Valid d) (h' : c'.Valid d) : (c ⊔ c').Valid d := Approved.union h h'

theorem valid_bot (d : Deco R) : (⊥ : Cost R).Valid d := Approved.empty

theorem Approved.price (h : Approved d s) {a : R × ℝ} (ha : a ∈ s) : 1 ≤ a.2 := by
  induction h with
  | pack _ hx =>
    obtain ⟨i, rfl⟩ := ha
    exact hx.1 i
  | empty => cases ha
  | union _ _ ih₁ ih₂ => exact ha.elim ih₁ ih₂

theorem Valid.price (h : c.Valid d) {x : R} {p : ℝ} (hx : (x, p) ∈ c.entries) : 1 ≤ p :=
  Approved.price h hx

end Cost
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
