module

public import OAI.NumberTheory.BSD.C06.XP.Range
public import OAI.NumberTheory.BSD.C06.XP.OneSlot

/-!
# Extension on split grids

* `FParts.sumGridRange`, `FParts₂.addGridRange` for product-indexed families.
* `Iso.ofSplit`, `FParts.extendSplit_eval` (Hom).
* Upgrading `OnGrid` to external product witness; extensionality and
  IsMap on grids.

Also see `Iso.ofRange` (or `Hom.ofRange`) combined with `FParts.natPure`
for extension from a family of split widths, given pure naturality on that
family and range a grid.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD
open LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} {E : Geo}
variable {t : Scope}

open scoped Pointwise

theorem FParts.sumGridRange {ι : Type*} [Fintype ι] {s : ι → Scope}
    (h : FParts s t) {J : ι → Type*} {U : ∀ i, J i → Width}
    (hu : ∀ i, IsGrid (s i) (Set.range (U i))) :
    IsGrid t (Set.range (fun j : ∀ i, J i => ∑ i, U i (j i))) := by
  convert h.sumGrid hu using 1
  ext v
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_, fun i => Set.mem_range_self (j i), rfl⟩
  · rintro ⟨w,hw,rfl⟩
    choose j e using hw
    exact ⟨j,Finset.sum_congr rfl (fun i _ => e i)⟩

theorem FParts₂.addGridRange {s₁ s₂ : Scope}
    (h : FParts₂ s₁ s₂ t) {J : Type*} {K : Type*} {U : J → Width} {V : K → Width}
    (hu : IsGrid s₁ (Set.range U)) (hv : IsGrid s₂ (Set.range V)) :
    IsGrid t (Set.range (fun j : J × K => U j.1 + V j.2)) := by
  convert h.addGrid hu hv using 1
  ext v
  simp only [Set.mem_add, Set.mem_range]
  constructor
  · rintro ⟨⟨j,k⟩,rfl⟩
    exact ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩
  · rintro ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩
    exact ⟨(j,k),rfl⟩

section Nary
variable [stage.GradeAPI] [stage.SetupAPI]
variable {G G' : LexMod (widthChart E t) C}
variable {ι : Type} [Fintype ι] {s : ι → Scope} {D : ι → Set Width}
variable (h : FParts s t) (hD : ∀ i, IsGrid (s i) (D i))

section
variable [LexCogenAPI]

include h hD

theorem FParts.split_ext {f g : G.Hom G'}
    (eq : ∀ (W : ι → Width) (_ : ∀ i, W i ∈ D i),
      f.eval (∑ i, W i) = g.eval (∑ i, W i)) :
    f = g :=
  Hom.range_ext _ (h.sumGridRange (fun i => (hD i).range_val))
    (fun j => eq (fun i => (j i).val) (fun i => (j i).property))

theorem FParts.split_ext_iso {f g : G.Iso G'}
    (eq : ∀ (W : ι → Width) (_ : ∀ i, W i ∈ D i),
      f.eval (∑ i, W i) = g.eval (∑ i, W i)) :
    f = g :=
  Iso.range_ext _ (h.sumGridRange (fun i => (hD i).range_val))
    (fun j => eq (fun i => (j i).val) (fun i => (j i).property))

variable [EncodeAPI] [MarkAPI] [Nonempty ι]

namespace LexMod.Iso

variable (e : ∀ (W : ι → Width) (_ : ∀ i, W i ∈ D i), G.eval (∑ i, W i) ≅ₒ G'.eval (∑ i, W i))
variable (he : SplitNatural D (fun W hW => (e W hW).hom))

/-- Extend an isomorphism given on split grids with pure naturality. -/
def ofSplit : G.Iso G' :=
  ofRange _ (h.sumGridRange (fun i => (hD i).range_val))
    (fun j => e (fun i => (j i).val) (fun i => (j i).property))
    (fun j k => he.act h hD (fun i => (j i).val) (fun i => (j i).property)
      (fun i => (k i).val) (fun i => (k i).property))

theorem ofSplit_eval (W : ι → Width) (hW : ∀ i, W i ∈ D i) :
    (ofSplit h hD e he).eval (∑ i, W i) = e W hW := by
  unfold ofSplit
  exact ofRange_eval _ (h.sumGridRange (fun i => (hD i).range_val)) _ _ (fun i => ⟨W i,hW i⟩)

end LexMod.Iso

theorem FParts.extendSplit_eval
    {p : ∀ (W : ι → Width) (_ : ∀ i, W i ∈ D i), G.eval (∑ i, W i) ⟶ₒ G'.eval (∑ i, W i)}
    (hp : SplitNatural D p) :
    ∀ (W : ι → Width) (hW : ∀ i, W i ∈ D i),
      (extendSplit D p).eval (∑ i, W i) = p W hW := by
  apply extendSplit_spec
  refine ⟨Hom.ofRange _ (h.sumGridRange (fun i => (hD i).range_val))
    (fun j => p (fun i => (j i).val) (fun i => (j i).property))
    (fun j k => hp.act h hD (fun i => (j i).val) (fun i => (j i).property)
      (fun i => (k i).val) (fun i => (k i).property)), ?_⟩
  intro W hW
  exact Hom.ofRange_eval _ (h.sumGridRange (fun i => (hD i).range_val)) _ _ (fun i => ⟨W i,hW i⟩)

end

namespace LexMod

variable [C.Tensor] [XPUpgradeAPI]
variable {F F' : ∀ i, LexMod (widthChart E (s i)) C}

theorem XP.ext_grid {x y : IsBox F G}
    (eq : ∀ (W : ι → Width) (hW : ∀ i, W i ∈ D i),
      x.split h W (fun i => (hD i).valid (hW i)) =
      y.split h W (fun i => (hD i).valid (hW i))) :
    x = y :=
  XP.ext_of_split h (fun i => fun w : D i => w.val)
    (fun i => fun w => (hD i).valid w.property) (fun i => (hD i).cogen E)
    (fun j => eq (fun i => (j i).val) (fun i => (j i).property))

theorem XP.isMap_grid {x : IsBox F G} {y : IsBox F' G'}
    {f : ∀ i, (F i).Hom (F' i)} {g : G.Hom G'}
    (eq : ∀ (W : ι → Width) (hW : ∀ i, W i ∈ D i),
      (y.split h W (fun i => (hD i).valid (hW i))).hom.comp (g.eval _) =
        (Obj.Hom.tensor fun i => (f i).eval (W i)).comp
          (x.split h W (fun i => (hD i).valid (hW i))).hom) :
    x.IsMap y f g :=
  XP.isMap_of_split h (fun i => fun w : D i => w.val)
    (fun i => fun w => (hD i).valid w.property) (fun i => (hD i).cogen E)
    (fun j => eq (fun i => (j i).val) (fun i => (j i).property))

variable [EncodeAPI]

theorem XP.onGrid_injective :
    Function.Injective (fun x : IsBox F G => x.onGrid h hD) :=
  fun _ _ eq => XP.ext_grid h hD fun W hW => congrArg (fun v => v.iso W hW) eq

namespace OnGrid

variable (flat : ∀ i, ∀ U, ((F i).obj U).Flat)

include flat in
theorem exists_upgrade (v : OnGrid D F G) : ∃ x : IsBox F G, x.onGrid h hD = v := by
  refine (XP.splitUpgrade h (fun i => fun w : D i => w.val)
    (fun i => fun w => (hD i).valid w.property) (fun i => (hD i).cogen E)
    flat _ (fun j => rfl)
    (fun j => v.iso (fun i => (j i).val) (fun i => (j i).property))
    (fun j k => v.naturality (fun i => (j i).val) (fun i => (j i).property)
      (fun i => (k i).val) (fun i => (k i).property))).imp ?_
  intro x hx
  exact OnGrid.ext fun W hW => hx (fun i => ⟨W i,hW i⟩)

def upgrade (v : OnGrid D F G) : IsBox F G :=
  (v.exists_upgrade h hD flat).choose

theorem upgrade_onGrid (v : OnGrid D F G) :
    (v.upgrade h hD flat).onGrid h hD = v :=
  (v.exists_upgrade h hD flat).choose_spec

theorem upgrade_split (v : OnGrid D F G) (W : ι → Width) (hW : ∀ i, W i ∈ D i) :
    (v.upgrade h hD flat).split h W (fun i => (hD i).valid (hW i)) = v.iso W hW :=
  congrArg (fun w => w.iso W hW) (v.upgrade_onGrid h hD flat)

end OnGrid
end LexMod
end Nary

section Binary
variable [stage.GradeAPI] [stage.SetupAPI]
variable {G G' : LexMod (widthChart E t) C}
variable {s₁ : Scope} {s₂ : Scope} {D₁ : Set Width} {D₂ : Set Width}
variable (h : FParts₂ s₁ s₂ t) (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂)

section
variable [LexCogenAPI]

include h hD₁ hD₂

theorem FParts₂.split_ext {f g : G.Hom G'}
    (eq : ∀ (W₁ : Width) (W₂ : Width) (_ : W₁ ∈ D₁) (_ : W₂ ∈ D₂),
      f.eval (W₁ + W₂) = g.eval (W₁ + W₂)) :
    f = g :=
  Hom.range_ext _ (h.addGridRange hD₁.range_val hD₂.range_val)
    (fun j => eq j.1.val j.2.val j.1.property j.2.property)

theorem FParts₂.split_ext_iso {f g : G.Iso G'}
    (eq : ∀ (W₁ : Width) (W₂ : Width) (_ : W₁ ∈ D₁) (_ : W₂ ∈ D₂),
      f.eval (W₁ + W₂) = g.eval (W₁ + W₂)) :
    f = g :=
  Iso.range_ext _ (h.addGridRange hD₁.range_val hD₂.range_val)
    (fun j => eq j.1.val j.2.val j.1.property j.2.property)

variable [EncodeAPI] [MarkAPI]

namespace LexMod.Iso

variable (e : ∀ (W₁ : Width) (W₂ : Width) (_ : W₁ ∈ D₁) (_ : W₂ ∈ D₂), G.eval (W₁ + W₂) ≅ₒ G'.eval (W₁ + W₂))
variable (he : SplitNatural₂ D₁ D₂ (fun W₁ W₂ hW₁ hW₂ => (e W₁ W₂ hW₁ hW₂).hom))

/-- Extend an isomorphism given on split grids with pure naturality. -/
def ofSplit₂ : G.Iso G' :=
  ofRange _ (h.addGridRange hD₁.range_val hD₂.range_val)
    (fun j => e j.1.val j.2.val j.1.property j.2.property)
    (fun j k => he.act h hD₁ hD₂ j.1.val j.2.val j.1.property j.2.property
      k.1.val k.2.val k.1.property k.2.property)

theorem ofSplit₂_eval (W₁ : Width) (W₂ : Width) (hW₁ : W₁ ∈ D₁) (hW₂ : W₂ ∈ D₂) :
    (ofSplit₂ h hD₁ hD₂ e he).eval (W₁ + W₂) = e W₁ W₂ hW₁ hW₂ := by
  unfold ofSplit₂
  exact ofRange_eval _ (h.addGridRange hD₁.range_val hD₂.range_val) _ _ (⟨W₁,hW₁⟩,⟨W₂,hW₂⟩)

end LexMod.Iso

theorem FParts₂.extendSplit_eval
    {p : ∀ (W₁ : Width) (W₂ : Width) (_ : W₁ ∈ D₁) (_ : W₂ ∈ D₂), G.eval (W₁ + W₂) ⟶ₒ G'.eval (W₁ + W₂)}
    (hp : SplitNatural₂ D₁ D₂ p) :
    ∀ (W₁ : Width) (W₂ : Width) (hW₁ : W₁ ∈ D₁) (hW₂ : W₂ ∈ D₂),
      (extendSplit₂ D₁ D₂ p).eval (W₁ + W₂) = p W₁ W₂ hW₁ hW₂ := by
  apply extendSplit₂_spec
  refine ⟨Hom.ofRange _ (h.addGridRange hD₁.range_val hD₂.range_val)
    (fun j => p j.1.val j.2.val j.1.property j.2.property)
    (fun j k => hp.act h hD₁ hD₂ j.1.val j.2.val j.1.property j.2.property
      k.1.val k.2.val k.1.property k.2.property), ?_⟩
  intro W₁ W₂ hW₁ hW₂
  exact Hom.ofRange_eval _ (h.addGridRange hD₁.range_val hD₂.range_val) _ _ (⟨W₁,hW₁⟩,⟨W₂,hW₂⟩)

end

namespace LexMod

variable [C.Tensor] [XPUpgradeAPI]
variable {F₁ F₁' : LexMod (widthChart E s₁) C} {F₂ F₂' : LexMod (widthChart E s₂) C}

theorem XP₂.ext_grid {x y : IsBox₂ F₁ F₂ G}
    (eq : ∀ (W₁ : Width) (W₂ : Width) (hW₁ : W₁ ∈ D₁) (hW₂ : W₂ ∈ D₂),
      x.split h W₁ W₂ (hD₁.valid hW₁) (hD₂.valid hW₂) =
      y.split h W₁ W₂ (hD₁.valid hW₁) (hD₂.valid hW₂)) :
    x = y :=
  XP₂.ext_of_split h (fun w : D₁ => w.val) (fun w : D₂ => w.val)
    (fun w => hD₁.valid w.property) (fun w => hD₂.valid w.property) (hD₁.cogen E) (hD₂.cogen E)
    (fun j₁ j₂ => eq j₁.val j₂.val j₁.property j₂.property)

theorem XP₂.isMap_grid {x : IsBox₂ F₁ F₂ G} {y : IsBox₂ F₁' F₂' G'}
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g : G.Hom G'}
    (eq : ∀ (W₁ : Width) (W₂ : Width) (hW₁ : W₁ ∈ D₁) (hW₂ : W₂ ∈ D₂),
      (y.split h W₁ W₂ (hD₁.valid hW₁) (hD₂.valid hW₂)).hom.comp (g.eval _) =
        (f₁.eval W₁ ⊗ₕ f₂.eval W₂).comp
          (x.split h W₁ W₂ (hD₁.valid hW₁) (hD₂.valid hW₂)).hom) :
    x.IsMap y f₁ f₂ g :=
  XP₂.isMap_of_split h (fun w : D₁ => w.val) (fun w : D₂ => w.val)
    (fun w => hD₁.valid w.property) (fun w => hD₂.valid w.property) (hD₁.cogen E) (hD₂.cogen E)
    (fun j₁ j₂ => eq j₁.val j₂.val j₁.property j₂.property)

variable [EncodeAPI]

theorem XP₂.onGrid_injective :
    Function.Injective (fun x : IsBox₂ F₁ F₂ G => x.onGrid h hD₁ hD₂) :=
  fun _ _ eq => XP₂.ext_grid h hD₁ hD₂ fun W₁ W₂ hW₁ hW₂ => congrArg (fun v => v.iso W₁ W₂ hW₁ hW₂) eq

namespace OnGrid₂

variable (flat₁ : ∀ U, (F₁.obj U).Flat) (flat₂ : ∀ U, (F₂.obj U).Flat)

include flat₁ flat₂ in
theorem exists_upgrade (v : OnGrid₂ D₁ D₂ F₁ F₂ G) : ∃ x : IsBox₂ F₁ F₂ G, x.onGrid h hD₁ hD₂ = v := by
  refine (XP₂.splitUpgrade h (fun w : D₁ => w.val) (fun w : D₂ => w.val)
    (fun w => hD₁.valid w.property) (fun w => hD₂.valid w.property) (hD₁.cogen E) (hD₂.cogen E)
    flat₁ flat₂ _ (fun j₁ j₂ => rfl)
    (fun j₁ j₂ => v.iso j₁.val j₂.val j₁.property j₂.property)
    (fun j₁ j₂ k₁ k₂ => v.naturality j₁.val j₂.val j₁.property j₂.property
      k₁.val k₂.val k₁.property k₂.property)).imp ?_
  intro x hx
  exact OnGrid₂.ext fun W₁ W₂ hW₁ hW₂ => hx (⟨W₁,hW₁⟩) (⟨W₂,hW₂⟩)

def upgrade (v : OnGrid₂ D₁ D₂ F₁ F₂ G) : IsBox₂ F₁ F₂ G :=
  (v.exists_upgrade h hD₁ hD₂ flat₁ flat₂).choose

theorem upgrade_onGrid (v : OnGrid₂ D₁ D₂ F₁ F₂ G) :
    (v.upgrade h hD₁ hD₂ flat₁ flat₂).onGrid h hD₁ hD₂ = v :=
  (v.exists_upgrade h hD₁ hD₂ flat₁ flat₂).choose_spec

theorem upgrade_split (v : OnGrid₂ D₁ D₂ F₁ F₂ G) (W₁ : Width) (W₂ : Width) (hW₁ : W₁ ∈ D₁) (hW₂ : W₂ ∈ D₂) :
    (v.upgrade h hD₁ hD₂ flat₁ flat₂).split h W₁ W₂ (hD₁.valid hW₁) (hD₂.valid hW₂) = v.iso W₁ W₂ hW₁ hW₂ :=
  congrArg (fun w => w.iso W₁ W₂ hW₁ hW₂) (v.upgrade_onGrid h hD₁ hD₂ flat₁ flat₂)

end OnGrid₂
end LexMod
end Binary

end OAI.NumberTheory.BSD
