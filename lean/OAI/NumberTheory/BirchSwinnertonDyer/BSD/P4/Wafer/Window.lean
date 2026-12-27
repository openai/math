module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
namespace BSD.P4.Wafer
open Depth SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
  {T : TameSys C} [T.Law] [T.RankComplete]

/-! # Functoriality and retention of matrix windows -/

/-- Step forward (`true`) or backward (`false`), reducing on the distinguished slot `here`. -/
abbrev step (b : Bool) (i : ℤ) (k : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) i (fun k _ => if b then i + (k.succ : ℤ) else i - (k.succ : ℤ)) k

lemma step_true (i : ℤ) (k : ℕ) : step true i k = i + k := by
  cases k <;> simp [step]

lemma step_false (i : ℤ) (k : ℕ) : step false i k = i - k := by
  cases k <;> simp [step]

lemma step_zero (b : Bool) (i : ℤ) : step b i 0 = i := rfl

abbrev Idx (n : ℕ) := Fin (n+1)

variable {n : ℕ}

lemma step_inj (b : Bool) (i : ℤ) {k l : Idx n}
    (h : step b i k = step b i l) : k = l := by
  apply Fin.ext
  cases b
  · rw [step_false, step_false] at h
    omega
  · rw [step_true, step_true] at h
    omega

lemma step_range (b : Bool) (i j : ℤ) (k l : Idx n)
    (h : step b i k ≤ j) (h' : j ≤ step b i l) :
    ∃ r : Idx n, step b i r = j := by
  cases b
  · simp only [step_false] at h h' ⊢
    exact ⟨⟨(i-j).toNat, by omega⟩,by simp; omega⟩
  · simp only [step_true] at h h' ⊢
    exact ⟨⟨(j-i).toNat, by omega⟩,by simp; omega⟩

lemma step_poly {u : ℤ → ℝ} (h : Poly u (fun i => i)) (b : Bool) (k : ℕ) :
    Poly u (fun i => step b i k) := by
  cases b
  · simp only [step_false, Int.cast_sub]
    exact h.sub (.const _ _)
  · simp only [step_true, Int.cast_add]
    exact h.add (.const _ _)

abbrev Dia.shift (Z : Dia T) (b : Bool) (k : ℕ) : Dia T where
  x i := Z.x (step b i k)
  good := (Z.good.reindex (fun i => step b i k)).mono (by
    have m : Moderate (fun i : ℤ => ell i) (fun i => i) := Poly.refl _
    cases b
    · simp only [step_false, Int.cast_sub]
      exact (m.sub (.const _ _)).ell
    · simp only [step_true, Int.cast_add]
      exact (m.add (.const _ _)).ell)

variable [Sums T]

section Block
variable {A B D : Idx n → Dia T}

omit [T.RankComplete] [RankCat C] in
lemma components_comp (f : (⨁ A) ⟶ ⨁ B) (g : (⨁ B) ⟶ ⨁ D) (k l) :
    biproduct.components (f ≫ g) k l =
    ∑ j, biproduct.components f k j ≫ biproduct.components g j l := by
  conv_lhs => rw [← Category.id_comp g, ← biproduct.total]
  simp only [biproduct.components, Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]

omit [T.RankComplete] [RankCat C] in
lemma component_ext {f g : (⨁ A) ⟶ ⨁ B}
    (h : ∀ k l i, (biproduct.components f k l).val i = (biproduct.components g k l).val i) :
    f = g :=
  biproduct.matrixEquiv.injective (funext fun k => funext fun l => Dia.ext (h k l))

end Block

variable {X Y : Tri T} (n) (b : Bool)

abbrev pieces (X : Tri T) (k : Idx n) := X.out.shift b k

def pane (f : X ⟶ Y) : (⨁ pieces n b X) ⟶ ⨁ pieces n b Y :=
  biproduct.matrix fun k l => ⟨_, slices f
    (step_poly (.refl _) b k) (step_poly (.refl _) b l)⟩

omit [T.RankComplete] in
lemma pane_entry (f : X ⟶ Y) (k l : Idx n) (i) :
    (biproduct.components (pane n b f) k l).val i =
    f (step b i l) (step b i k) := by
  rw [pane, biproduct.matrix_components]

@[instance_reducible] def win : Tri T ⥤ Dia T where
  obj X := ⨁ pieces n b X
  map := pane n b
  map_id X := component_ext fun k l i => by
    rw [pane_entry, MatSystem.mat_id, biproduct.components, Category.id_comp]
    by_cases h : k = l
    · subst k
      rw [biproduct.ι_π_self, Mat.id_self, Dia.val_id]
    · rw [biproduct.ι_π_ne _ h, Mat.id_ne (mt (step_inj b i) (Ne.symm h)), Dia.val_zero]
  map_comp f g := component_ext fun k l i => by
    rw [components_comp]
    simp only [Dia.val_sum, Dia.val_comp, pane_entry, MatSystem.mat_comp]
    rw [Mat.comp_apply,
      tsum_eq_sum (s := Finset.image (fun r : Idx n => step b i r) Finset.univ),
      Finset.sum_image (fun _ _ _ _ => step_inj b i)]
    intro j hj
    by_cases h : step b i k ≤ j
    · by_cases h' : j ≤ step b i l
      · obtain ⟨r,rfl⟩ := step_range b i j k l h h'
        exact (hj (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)).elim
      · rw [tri_zero g (not_le.mp h'), comp_zero]
    · rw [tri_zero f (not_le.mp h), zero_comp]

lemma win_entry (f : X ⟶ Y) (k l : Idx n) (i) :
    (biproduct.ι _ k ≫ (win n b).map f ≫ biproduct.π _ l).val i =
    f (step b i l) (step b i k) := pane_entry ..

lemma win_block (f : X ⟶ Y) (k l : Idx n) (i) :
    (biproduct.components ((win n b).map f) k l).val i =
    f (step b i l) (step b i k) := pane_entry ..

instance : (win n b (T := T)).Additive where
  map_add := component_ext fun k l i => by
    rw [win_block, biproduct.components, Preadditive.add_comp, Preadditive.comp_add,
      Dia.val_add, win_entry, win_entry]
    rfl

abbrev here : Idx n := ⟨Nat.zero,Nat.zero_lt_succ n⟩
abbrev plus := win n true (T := T)
abbrev minus := win n false (T := T)

lemma pos_offset {k : Idx n} (ne : k ≠ here n) : (0:ℤ) < (k.val:ℤ) :=
  Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun e => ne (Fin.ext e))

lemma project (f : X ⟶ Y) :
    (plus n).map f ≫ biproduct.π _ (here n) =
    biproduct.π (pieces n true X) (here n) ≫ diag.map f := by
  refine biproduct.hom_ext' _ _ fun k => Dia.ext fun i => ?_
  rw [win_entry, ← Category.assoc]
  by_cases h : k = (here n)
  · subst k
    rw [biproduct.ι_π_self, Category.id_comp]
    rfl
  rw [biproduct.ι_π_ne _ h, zero_comp, Dia.val_zero]
  exact tri_zero f (by
    change i < step true i k
    rw [step_true]
    exact lt_add_of_pos_right _ (pos_offset _ h))

lemma insertZero (f : X ⟶ Y) :
    biproduct.ι _ (here n) ≫ (minus n).map f =
    diag.map f ≫ biproduct.ι (pieces n false Y) (here n) := by
  refine biproduct.hom_ext _ _ fun k => Dia.ext fun i => ?_
  rw [Category.assoc, win_entry, Category.assoc]
  by_cases h : (here n) = k
  · subst k
    erw [biproduct.ι_π_self, Category.comp_id]
    rfl
  rw [biproduct.ι_π_ne _ h, comp_zero, Dia.val_zero]
  exact tri_zero f (by
    change step false i k < i
    rw [step_false]
    exact sub_lt_self _ (pos_offset _ (Ne.symm h)))

@[instance_reducible] def retain : plus n (T := T) ⟶ minus n where
  app X := biproduct.π (pieces n true X) (here n) ≫ biproduct.ι (pieces n false X) (here n)
  naturality _ _ f := by
    rw [← Category.assoc, project, Category.assoc, Category.assoc, insertZero]

lemma retain_app (X : Tri T) :
    (retain n).app X = biproduct.π (pieces n true X) (here n) ≫
      biproduct.ι (pieces n false X) (here n) := rfl

/-! ## Extracting rows and columns to build Laurent matrices -/

variable {n} {Z : Tri T}

/-- Row at i, input i+k. -/
def line {k : ℕ} (f : X.out.shift true k ⟶ Y.out) : fast.obj X ⟶ fast.obj Y :=
  let F : Mat X.seq Y.seq := ⟨fun i j =>
    if h : j = step true i k then eqToHom (congrArg X.obj h) ≫ f.val i else 0⟩
  have hf {i j : ℤ} (h : F i j ≠ 0) : j = step true i k :=
    by_contra fun e => h (_root_.dite_eq_right e)
  have hd : F.Drop k := by
    intro i j h
    rw [hf h, step_true]
    change ((i+k:ℤ) : ℝ) - (i:ℤ) ≤ k
    simp
  have hc : IsRMap T .G F := by
    refine sparse F (fun i => step true i k) id (fun j i h => ⟨i,hf h,rfl⟩)
      k (fun i => by rw [step_true]; omega) (by intro i; dsimp; omega)
      (f.property.congr fun i => ?_)
    symm
    exact (_root_.dite_eq_left rfl).trans (Category.id_comp _)
  ⟨⟨F,hd.literal,⟨_,hd.pushes⟩,hc⟩,hd.pushes⟩

omit [Sums T] in
lemma comp_line {k : ℕ} (g : Z ⟶ X) (f : X.out.shift true k ⟶ Y.out) (i j) :
    (fast.map g ≫ line (Y := Y) f).f.mat i j =
    g (step true i k) j ≫ f.val i := by
  change (g.mat.comp _).ent _ _ = _
  rw [Mat.comp_apply, tsum_eq_single (step true i k)]
  · have h : (line (X := X) (Y := Y) f).f.mat i (step true i k) = f.val i :=
      (_root_.dite_eq_left rfl).trans (Category.id_comp _)
    rw [h]
  · intro a e
    have : (line (X := X) (Y := Y) f).f.mat i a = 0 := _root_.dite_eq_right e
    rw [this, comp_zero]

/-- Column at i, output i-k. -/
def column {k : ℕ} (f : X.out ⟶ Y.out.shift false k) : fast.obj X ⟶ fast.obj Y :=
  let F : Mat X.seq Y.seq := ⟨fun j i =>
    if h : j = step false i k then f.val i ≫ eqToHom (congrArg Y.obj h.symm) else 0⟩
  have hf {i j : ℤ} (h : F j i ≠ 0) : j = step false i k :=
    by_contra fun e => h (_root_.dite_eq_right e)
  have hd : F.Drop k := by
    intro j i h
    rw [hf h, step_false]
    change (i:ℤ) - ((i-k:ℤ) : ℝ) ≤ k
    simp
  have hc : IsRMap T .G F := by
    refine sparse F id (fun i => step false i k) (fun i j h => ⟨i,rfl,hf h⟩)
      k (by intro i; dsimp; omega) (fun i => by rw [step_false]; omega)
      (f.property.congr fun i => ?_)
    symm
    exact (_root_.dite_eq_left rfl).trans (Category.comp_id _)
  ⟨⟨F,hd.literal,⟨_,hd.pushes⟩,hc⟩,hd.pushes⟩

omit [Sums T] in
lemma column_comp {k : ℕ} (g : Y ⟶ Z) (f : X.out ⟶ Y.out.shift false k) (j i) :
    (column (X := X) f ≫ fast.map g).f.mat j i =
    f.val i ≫ g j (step false i k) := by
  erw [Fast.comp_f, MatSystem.mat_comp, Mat.comp_apply, tsum_eq_single (step false i k)]
  · have h : (column (X := X) (Y := Y) f).f.mat (step false i k) i = f.val i :=
      (_root_.dite_eq_left rfl).trans (Category.comp_id _)
    rw [h]; rfl
  · intro a e
    have : (column (X := X) (Y := Y) f).f.mat a i = 0 := _root_.dite_eq_right e
    rw [this, zero_comp]

omit [Sums T] in
/-- Endomorphism invertible via triangular criterion after checking
triangularity and unit diagonal. -/
lemma fast_one (a : fast.obj X ⟶ fast.obj X)
    (nd : a.f.mat.Nondec)
    (h : ∀ i, a.f.mat i i = 𝟙 _) : IsIso a := by
  let f : X ⟶ X := ⟨a.f.mat,nd,a.f.good.cost⟩
  have : IsIso f := unit_diag_iso f (Dia.ext h)
  exact fast.map_isIso f

lemma left (g : X ⟶ Y) (l : (plus n).obj Y ⟶ (minus n).obj X)
    (h : (plus n).map g ≫ l = (retain n).app X) :
    ∃ L, IsIso (fast.map g ≫ L : _ ⟶ fast.obj X) := by
  let L : fast.obj Y ⟶ fast.obj X := ∑ k : Idx n, line (biproduct.components l k (here n))
  have entry (i j : ℤ) : (fast.map g ≫ L).f.mat i j =
      ∑ k : Idx n, g (step true i k) j ≫ (biproduct.components l k (here n)).val i := by
    rw [show L = _ from rfl, Preadditive.comp_sum, Fast.sum_f, MatSystem.mat_sum, Mat.sum_apply]
    exact Finset.sum_congr rfl fun k _ => comp_line g _ i j
  have band (i : ℤ) (a : Idx n) : (fast.map g ≫ L).f.mat i (step true i a) =
      (biproduct.ι (pieces n true X) a ≫ biproduct.π _ (here n)).val i := by
    calc
      _ = (biproduct.components ((plus n).map g ≫ l) a (here n)).val i := by
        rw [entry, components_comp, Dia.val_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Dia.val_comp, win_block]
      _ = _ := by
        rw [h, biproduct.components]
        rw [retain_app]
        rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
  refine ⟨L, fast_one _ ?_ ?_⟩
  · intro (i : ℤ) (j : ℤ) hn
    change (j : ℤ) ≤ i
    by_contra! lt
    apply hn
    by_cases m : ∃ a : Idx n, step true i a = j
    · obtain ⟨a,rfl⟩ := m
      have ne : a ≠ here n := by rintro rfl; exact lt_irrefl (i:ℤ) lt
      rw [band, biproduct.ι_π_ne _ ne, Dia.val_zero]
    · rw [entry]
      refine Finset.sum_eq_zero fun k _ => ?_
      have t : step true i k < j :=
        lt_of_not_ge fun e => m (step_range true i j (here n) k lt.le e)
      rw [tri_zero g t, zero_comp]
  · intro i
    exact (band i (here n)).trans (by rw [biproduct.ι_π_self, Dia.val_id]; rfl)

lemma right (g : X ⟶ Y) (r : (plus n).obj Y ⟶ (minus n).obj X)
    (h : r ≫ (minus n).map g = (retain n).app Y) :
    ∃ R, IsIso (R ≫ fast.map g : fast.obj Y ⟶ _) := by
  let R : fast.obj Y ⟶ fast.obj X := ∑ k : Idx n, column (biproduct.components r (here n) k)
  have entry (i j : ℤ) : (R ≫ fast.map g).f.mat j i =
      ∑ k : Idx n, (biproduct.components r (here n) k).val i ≫ g j (step false i k) := by
    rw [show R = _ from rfl, Preadditive.sum_comp, Fast.sum_f, MatSystem.mat_sum, Mat.sum_apply]
    exact Finset.sum_congr rfl fun k _ => column_comp g _ j i
  have band (i : ℤ) (a : Idx n) : (R ≫ fast.map g).f.mat (step false i a) i =
      (biproduct.ι (pieces n false Y) (here n) ≫ biproduct.π _ a).val i := by
    calc
      _ = (biproduct.components (r ≫ (minus n).map g) (here n) a).val i := by
        rw [entry, components_comp, Dia.val_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Dia.val_comp, win_block]
      _ = _ := by
        rw [h, biproduct.components, retain_app, Category.assoc, ← Category.assoc,
          biproduct.ι_π_self, Category.id_comp]
  refine ⟨R, fast_one _ ?_ ?_⟩
  · intro (j : ℤ) (i : ℤ) hn
    change i ≤ j
    by_contra! lt
    apply hn
    by_cases m : ∃ a : Idx n, step false i a = j
    · obtain ⟨a,rfl⟩ := m
      have ne : here n ≠ a := by rintro rfl; exact lt_irrefl i lt
      rw [band, biproduct.ι_π_ne _ ne, Dia.val_zero]
    · rw [entry]
      refine Finset.sum_eq_zero fun k _ => ?_
      have t : j < step false i k :=
        lt_of_not_ge fun e => m (step_range false i j k (here n) e lt.le)
      rw [tri_zero g t, comp_zero]
  · intro i
    exact (band i (here n)).trans (by rw [biproduct.ι_π_self, Dia.val_id]; rfl)

/-- If the two retentions factor through the respective bands of `g`, it becomes
invertible by a Laurent matrix with zero delay bound. -/
lemma win_iso (n : ℕ) (g : X ⟶ Y)
    (hl : ∃ l, (plus n).map g ≫ l = (retain n).app X)
    (hr : ∃ r, r ≫ (minus n).map g = (retain n).app Y) :
    IsIso (fast.map g) := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  obtain ⟨L,hL⟩ := left g l hl
  obtain ⟨R,hR⟩ := right g r hr
  refine ⟨L ≫ inv (fast.map g ≫ L), ?_, ?_⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · rw [← cancel_epi (R ≫ fast.map g), Category.comp_id]
    simp only [Category.assoc]
    rw [← Category.assoc (fast.map g) L, IsIso.hom_inv_id_assoc]

end BSD.P4.Wafer

end OAI.NumberTheory.BirchSwinnertonDyer
