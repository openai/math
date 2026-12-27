module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
# Block decompositions in abelian categories

`b : Blocks ι (End X)` induces the Boolean sublattice of block sums
`b.sub s` for `s : Set ι`. A subobject splits if stable by each `b.p i`;
it can then be studied via its projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

attribute [-simp] End.one_def End.mul_def

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {C D : Type*} [Category* C] [Category* D]

section
variable [Preadditive C] [Preadditive D]
variable {X : C} (b : Blocks ι (End X))


def image (F : C ⥤ D) [F.Additive] : Blocks ι (End (F.obj X)) :=
  b.map (F.mapEndRingHom _)

@[simp] theorem image_p (F : C ⥤ D) [F.Additive] (i) :
    (b.image F).p i = F.mapEndRingHom X (b.p i) := rfl

@[simp] theorem image_sel (F : C ⥤ D) [F.Additive] (s) :
    (b.image F).sel s = F.mapEndRingHom X (b.sel s) :=
  b.map_sel _ _

@[reassoc (attr := simp)]
theorem p_comp (i) : (b.p i).coeHom ≫ (b.p i).coeHom = (b.p i).coeHom :=
  congrArg End.coeHom (b.pp _)

@[reassoc]
theorem p_comp_ne {i j} (h : i ≠ j) : (b.p i).coeHom ≫ (b.p j).coeHom = 0 :=
  congrArg End.coeHom (b.ortho h.symm)

@[simp] theorem sum_id : ∑ i, (b.p i).coeHom = 𝟙 X := by
  rw [← End.coeHom_sum, sum, End.coeHom_one]

@[reassoc (attr := simp)]
theorem sel_comp (s) :
    (b.sel s).coeHom ≫ (b.sel s).coeHom = (b.sel s).coeHom :=
  congrArg End.coeHom (b.sel_mul_self _)


variable {Y : C}

theorem p_comp_ext {f g : X ⟶ Y}
    (h : ∀ i, (b.p i).coeHom ≫ f = (b.p i).coeHom ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← b.sum_id]
  simp_rw [Preadditive.sum_comp,h]

theorem comp_p_ext {f g : Y ⟶ X}
    (h : ∀ i, f ≫ (b.p i).coeHom = g ≫ (b.p i).coeHom) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← b.sum_id]
  simp_rw [Preadditive.comp_sum,h]

@[reassoc]
theorem sel_sq {b : Blocks ι (End X)} {c : Blocks ι (End Y)} {f : X ⟶ Y}
    (h : ∀ i, (b.p i).coeHom ≫ f = f ≫ (c.p i).coeHom) (s) :
    (b.sel s).coeHom ≫ f = f ≫ (c.sel s).coeHom := by
  simp_rw [sel,End.coeHom_sum,Preadditive.sum_comp,Preadditive.comp_sum,h]

end

open Subobject
variable [Abelian C] {X Y : C} {U V : Subobject X}

theorem mapsTo_sum {α : Type*} {s : Finset α} {f : α → (X ⟶ Y)} {W : Subobject Y}
    (h : ∀ i ∈ s, MapsTo (f i) U W) :
    MapsTo (∑ i ∈ s, f i) U W := by
  rw [mapsTo_iff_zero, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i hi ↦ (h i hi).condition

variable (b : Blocks ι (End X))

def Split (U : Subobject X) : Prop := ∀ i, MapsTo (b.p i).coeHom U U

theorem split_top : b.Split ⊤ := fun _ ↦ .top _ _
theorem split_bot : b.Split ⊥ := fun _ ↦ .bot _ _

theorem le_of_push_p (h : ∀ i, U.push (b.p i).coeHom ≤ V) : U ≤ V := by
  rw [← MapsTo.id_iff, ← b.sum_id]
  exact mapsTo_sum (fun i _ ↦ h i)

namespace Split
variable {b}

theorem sel (h : b.Split U) (s) : MapsTo (b.sel s).coeHom U U := by
  rw [Blocks.sel, End.coeHom_sum]
  exact mapsTo_sum (fun i _ ↦ h i)

theorem merge (h : b.Split U) (q : ι → κ) : (b.merge q).Split U := fun _ ↦ h.sel _

theorem sup (h : b.Split U) (k : b.Split V) : b.Split (U ⊔ V) :=
  fun i ↦ (h i).sup (k i)

theorem inf (h : b.Split U) (k : b.Split V) : b.Split (U ⊓ V) :=
  fun i ↦ (h i).inf (k i)

theorem push {c : Blocks ι (End Y)} (h : b.Split U) {f : X ⟶ Y}
    (sq : ∀ i, (b.p i).coeHom ≫ f = f ≫ (c.p i).coeHom) : c.Split (U.push f) :=
  fun i ↦ (h i).sq_push (sq i)

theorem pull {c : Blocks ι (End Y)} (h : b.Split U) {f : Y ⟶ X}
    (sq : ∀ i, (c.p i).coeHom ≫ f = f ≫ (b.p i).coeHom) : c.Split (U.pull f) :=
  fun i ↦ (h i).sq_pull (sq i).symm

theorem push_sel_split (h : b.Split U) (s) : b.Split (U.push (b.sel s).coeHom) :=
  h.push fun i ↦ congrArg End.coeHom (b.commute_p_sel i s).eq.symm

theorem le_iff (h : b.Split U) :
    U ≤ V ↔ ∀ i, U.push (b.p i).coeHom ≤ V :=
  ⟨fun e i ↦ (h i).push_le.trans e, b.le_of_push_p⟩

theorem le_of_push (h : b.Split V)
    (k : ∀ i, U.push (b.p i).coeHom ≤ V.push (b.p i).coeHom) : U ≤ V :=
  b.le_of_push_p fun i ↦ (k i).trans (h i).push_le

theorem ext (h : b.Split U) (k : b.Split V)
    (e : ∀ i, U.push (b.p i).coeHom = V.push (b.p i).coeHom) : U = V :=
  le_antisymm (k.le_of_push fun i ↦ (e i).le) (h.le_of_push fun i ↦ (e i).ge)

theorem sup_push (h : b.Split U) :
    Finset.univ.sup (fun i ↦ U.push (b.p i).coeHom) = U :=
  eq_of_forall_ge_iff fun _ ↦ by rw [Finset.sup_le_iff, h.le_iff]; simp only [Finset.mem_univ,
    forall_true_left]

end Split

def sub (s : Set ι) : Subobject X := imageSubobject (b.sel s).coeHom

theorem sub_eq_push (s) : b.sub s = push (b.sel s).coeHom ⊤ := (push_top _).symm

@[simp] theorem sub_empty : b.sub ∅ = ⊥ := by simp [sub]
@[simp] theorem sub_univ : b.sub Set.univ = ⊤ := by
  rw [sub, ← push_top, sel_univ, End.coeHom_one, push_id]

theorem sub_singleton (i) : b.sub {i} = imageSubobject (b.p i).coeHom := by simp [sub]

theorem split_sub (s) : b.Split (b.sub s) := by
  rw [sub, ← push_top]
  exact b.split_top.push_sel_split _

theorem push_sel_le_sub (s) : U.push (b.sel s).coeHom ≤ b.sub s := by
  rw [sub, ← push_top]
  exact push_mono _ le_top

theorem push_p_le_sub (i) : U.push (b.p i).coeHom ≤ b.sub {i} := by
  simpa only [sel_singleton] using b.push_sel_le_sub (U := U) {i}

theorem le_sub_iff (s) :
    U ≤ b.sub s ↔ U.arrow ≫ (b.sel s).coeHom = U.arrow := by
  simpa [sub,image_arrow] using image_le_image_idem_iff U.arrow (b.sel_comp s)

theorem push_sel_self {s} (h : U ≤ b.sub s) : U.push (b.sel s).coeHom = U := by
  simpa only [image_comp,image_arrow] using congrArg (fun f ↦ imageSubobject f) ((b.le_sub_iff s).mp h)

theorem inf_sub_le_push (s) : U ⊓ b.sub s ≤ U.push (b.sel s).coeHom := by
  rw [← b.push_sel_self (_root_.inf_le_right (a := U) (b := b.sub s))]
  exact push_mono _ _root_.inf_le_left

theorem Split.push_sel {b : Blocks ι (End X)} (h : b.Split U) (s) :
    U.push (b.sel s).coeHom = U ⊓ b.sub s :=
  le_antisymm (le_inf (h.sel s).push_le (b.push_sel_le_sub _)) (b.inf_sub_le_push _)

theorem Split.push_p {b : Blocks ι (End X)} (h : b.Split U) (i) :
    U.push (b.p i).coeHom = U ⊓ b.sub {i} := by
  simpa only [sel_singleton] using h.push_sel {i}

theorem sub_inter (s t) : b.sub (s ∩ t) = b.sub s ⊓ b.sub t := by
  rw [← (b.split_sub t).push_sel s |>.trans (inf_comm _ _)]
  rw [sub, sub, ← image_comp, ← End.coeHom_mul, sel_mul_sel]

theorem sub_mono : Monotone b.sub :=
  fun _ _ h ↦ inf_eq_left.mp ((b.sub_inter ..).symm.trans (congrArg _ (Set.inter_eq_self_of_subset_left h)))

theorem sub_disjoint {s t} (h : Disjoint s t) : Disjoint (b.sub s) (b.sub t) := by
  rw [_root_.disjoint_iff, ← sub_inter, Set.disjoint_iff_inter_eq_empty.mp h, sub_empty]

theorem push_p_of_le_sub {i} (h : U ≤ b.sub {i}) :
    U.push (b.p i).coeHom = U := by
  simpa using b.push_sel_self h

theorem push_p_periodic (i) :
    (U.push (b.p i).coeHom).push (b.p i).coeHom = U.push (b.p i).coeHom :=
  b.push_p_of_le_sub (b.push_p_le_sub _)

theorem push_p_push_sel {s : Set ι} {i} [Decidable (i ∈ s)] :
    (U.push (b.sel s).coeHom).push (b.p i).coeHom =
      if i ∈ s then U.push (b.p i).coeHom else ⊥ := by
  rw [← push_comp, ← End.coeHom_mul, p_sel]
  split
  · rfl
  · simp

theorem push_p_sub (s : Set ι) (i) [Decidable (i ∈ s)] :
    (b.sub s).push (b.p i).coeHom = if i ∈ s then b.sub {i} else ⊥ := by
  rw [sub, ← push_top, push_p_push_sel, push_top, sub_singleton]

theorem split_of_le_sub {i} (h : U ≤ b.sub {i}) : b.Split U := by
  intro j
  by_cases hji : j = i
  · subst j; exact (b.push_p_of_le_sub h).le
  · classical
    exact (push_mono _ h).trans (by rw [push_p_sub, _root_.ite_eq_right (show j ∉ ({i} : Set ι) from hji)]; exact bot_le)

theorem split_push_p (i) : b.Split (U.push (b.p i).coeHom) :=
  b.split_of_le_sub (b.push_p_le_sub _)

theorem sub_le_iff (s) :
    b.sub s ≤ U ↔ ∀ i ∈ s, b.sub {i} ≤ U := by
  classical
  rw [(b.split_sub _).le_iff]
  constructor
  · intro h i hi; simpa only [push_p_sub, _root_.ite_eq_left hi] using h i
  · intro h i; rw [push_p_sub]; split
    · exact h _ ‹_›
    · exact bot_le

theorem sub_union (s t) : b.sub (s ∪ t) = b.sub s ⊔ b.sub t :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [sub_le_iff, _root_.sup_le_iff, sub_le_iff, sub_le_iff]
    simp only [Set.mem_union, or_imp, forall_and]

theorem sub_eq_sup (s : Set ι) [Fintype s] :
    b.sub s = s.toFinset.sup (fun i ↦ b.sub {i}) :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [sub_le_iff, Finset.sup_le_iff]
    simp only [Set.mem_toFinset]

@[simp] theorem sup_sub : Finset.univ.sup (fun i ↦ b.sub {i}) = ⊤ := by
  simpa using (b.sub_eq_sup Set.univ).symm

theorem split_finset_sup {α : Type*} {u : α → Subobject X} {s : Finset α}
    (h : ∀ i ∈ s, b.Split (u i)) : b.Split (s.sup u) := by
  intro i
  rw [MapsTo, push_finset_sup]
  exact Finset.sup_mono_fun (fun j hj ↦ (h j hj i).push_le)

theorem push_p_sup {u : ι → Subobject X} (h : ∀ i, u i ≤ b.sub {i}) (i) :
    (Finset.univ.sup u).push (b.p i).coeHom = u i := by
  classical
  rw [push_finset_sup]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro j _
    by_cases hij : i = j
    · subst j; exact (b.push_p_of_le_sub (h _)).le
    · exact (push_mono _ (h _)).trans (by simp [push_p_sub, hij])
  · exact (b.push_p_of_le_sub (h _)).ge.trans (Finset.le_sup
      (f := fun j ↦ (u j).push (b.p i).coeHom) (Finset.mem_univ i))

variable {b}
theorem Split.push_p_inf (h : b.Split U) (k : b.Split V) (i) :
    (U ⊓ V).push (b.p i).coeHom = U.push (b.p i).coeHom ⊓ V.push (b.p i).coeHom := by
  rw [h.push_p, k.push_p, (h.inf k).push_p]
  rw [inf_inf_inf_comm U _ V, inf_idem]

def Split.cut (h : b.Split U) : Blocks ι (End (U : C)) where
  p i := End.coeEnd (h i).restrict
  pp i := by
    apply End.coeHom_injective
    rw [← cancel_mono U.arrow]
    simp
  ortho e := by
    apply End.coeHom_injective
    rw [← cancel_mono U.arrow]
    simp [b.p_comp_ne e.symm]
  sum := by
    apply End.coeHom_injective
    rw [← cancel_mono U.arrow]
    simp [Preadditive.sum_comp, ← Preadditive.comp_sum]

@[reassoc (attr := simp)]
theorem Split.cut_p_arrow (h : b.Split U) (i) :
    (h.cut.p i).coeHom ≫ U.arrow = U.arrow ≫ (b.p i).coeHom :=
  (h i).restrict_arrow

@[reassoc (attr := simp)]
theorem Split.cut_sel_arrow (h : b.Split U) (s) :
    (h.cut.sel s).coeHom ≫ U.arrow = U.arrow ≫ (b.sel s).coeHom :=
  sel_sq h.cut_p_arrow s

theorem sq_push_sub {c : Blocks ι (End Y)} {f : X ⟶ Y}
    (sq : ∀ i, (b.p i).coeHom ≫ f = f ≫ (c.p i).coeHom) (s) :
    (b.sub s).push f = imageSubobject f ⊓ c.sub s := by
  have h := b.split_top.push sq
  rw [push_top] at h
  rw [sub, ← image_comp, sel_sq sq, image_comp, h.push_sel]

theorem Split.cut_push_sub (h : b.Split U) (s) :
    (h.cut.sub s).push U.arrow = U ⊓ b.sub s := by
  rw [sq_push_sub h.cut_p_arrow, image_arrow]

variable [Abelian D]

theorem Split.fmap (h : b.Split U) (F : C ⥤ D) [F.Additive] :
    (b.image F).Split (U.fmap F) := by
  have k := (h.cut.image F).split_top.push (c := b.image F) (f := F.map U.arrow)
    (fun i ↦ by simp [← Functor.map_comp])
  rwa [push_top] at k


variable (b)

def drop (s) : X ⟶ (b.sub s : C) :=
  (b.sub s).factorThru (b.sel s).coeHom (image_le_iff.mp le_rfl)

@[reassoc (attr := simp)] theorem drop_arrow (s) :
    b.drop s ≫ (b.sub s).arrow = (b.sel s).coeHom :=
  factorThru_arrow ..

@[reassoc (attr := simp)] theorem arrow_sel (s) :
    (b.sub s).arrow ≫ (b.sel s).coeHom = (b.sub s).arrow :=
  (b.le_sub_iff _).mp le_rfl

@[reassoc (attr := simp)] theorem arrow_drop (s) :
    (b.sub s).arrow ≫ b.drop s = 𝟙 _ := by
  rw [← cancel_mono (b.sub s).arrow]; simp

instance (s) : IsSplitEpi (b.drop s) :=
  .mk' ⟨_,b.arrow_drop _⟩

theorem fmap_sub (F : C ⥤ D) [F.Additive] (s) :
    (b.sub s).fmap F = (b.image F).sub s := by
  conv_rhs => rw [sub, ← push_top, image_sel,Functor.mapEndRingHom_coeHom, ← drop_arrow,
    Functor.map_comp, push_comp, push_top]
  have : Epi (F.map (b.drop s)) := by infer_instance
  rw [image_eq_top_iff.mpr this, push_top]
  rfl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks
