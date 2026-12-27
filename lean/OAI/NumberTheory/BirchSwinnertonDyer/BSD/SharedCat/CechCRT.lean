module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechAug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ChartSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TotalSingle

/-!
# Augmentation is a quasi-isomorphism by square acyclicity

Suppose given a chart diagram that extends to assignments of patches
that may be empty (including the all-empty assignment, giving a cone).
If, for each axis and fixed assignments on all other axes, the resulting
Boolean square has acyclic total complex, then the augmentation to
the Čech total complex is a quasi-isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cech

open Chart HomologicalComplex

variable {I : Type*} {J : Type*} [Preorder J] {C : Type*} [Category* C]

def lowerCone {K : Type*} [Category* K] (z : K ⥤ J)
    (a : J) (h : ∀ x, a ≤ z.obj x) : Cone z where
  pt := a
  π := { app := fun x => homOfLE (h x), naturality := fun _ _ _ => Subsingleton.elim .. }

section factor

variable (i : I) [Preadditive C] [HasFiniteBiproducts C]
  (X : ChDiagram J C)
  (z : Chart I ⥤ J) (z₀ : Chart (Others i) ⥤ J)
  (h : ∀ x p, z₀.obj x ≤ z.obj (combine i x p))

def columnsAug :
    z₀ ⋙ X ⟶ columns i (z ⋙ X) where
  app x := Patch.attach X (column i z x) (z₀.obj x) (h x)
  naturality x y f :=
    Patch.attach_naturality X _ _ (h x) _ _ (h y) (z₀.map f) (columnMap i z f)

lemma columnsAug_π (n x p) (hp : Patch.cell.deg p = 0) :
    ((columnsAug i X z z₀ h).app x).f n ≫
      Patch.cell.totalπ (column i (z ⋙ X) x) n n p =
        (X.map (homOfLE (h x p))).f n :=
  Patch.attach_π X _ _ (h x) n p hp

lemma columnsAug_π_zero (n q x p) (hne : n ≠ q) :
    ((columnsAug i X z z₀ h).app x).f n ≫
      Patch.cell.totalπ (column i (z ⋙ X) x) n q p = 0 :=
  Patch.attach_π_zero X _ _ (h x) n q p hne

lemma aug_eq [LinearOrder I] [Finite I] (last : ∀ j, j ≤ i)
    (s : Cone z) (h₀ : ∀ x, s.pt ≤ z₀.obj x) :
    aug (X.mapCone s) =
      aug (X.mapCone (lowerCone z₀ s.pt h₀)) ≫
      (cech _).totalMap (columnsAug i X z z₀ h) ≫
      (combineIso last (z ⋙ X)).hom := by
  ext n
  apply Cell.totalπ_ext
  intro r y
  obtain ⟨⟨x,p⟩,rfl⟩ := (combineEquiv i).surjective y
  rw [show (combineEquiv i) ⟨x,p⟩ = combine i x p from rfl]
  intro hd
  obtain ⟨q,hq⟩ : ∃ q, n - (cech _).deg x = q := exists_eq'
  erw [comp_f, comp_f, Category.assoc, Category.assoc, combineIso_π _ _ _ _ _ _ _ hq,
    Cell.totalMap_totalπ_assoc]
  have hx := deg_nonneg x
  have hp := Patch.deg_nonneg p
  have hdeg := combine_deg i x p
  by_cases hnr : n = r
  · have : q = n := by omega
    erw [← hnr, this, aug_π _ _ (combine i x p) (by omega),
      columnsAug_π _ _ _ _ _ _ _ p (by omega), aug_π_assoc _ _ x (by omega)]
    change _ = (X.map (homOfLE (h₀ x))).f n ≫ _
    erw [← comp_f, ← X.map_comp]
    rfl
  · erw [aug_π_zero _ _ _ _ hnr]
    by_cases hnq : n = q
    · erw [← hnq, columnsAug_π_zero _ _ _ _ _ _ _ _ _ hnr, comp_zero, comp_zero]
    · erw [aug_π_zero_assoc _ _ _ _ hnq, zero_comp]

end factor

lemma iso_empty [LinearOrder I] [Finite I] [IsEmpty I] [Preadditive C]
    [HasFiniteBiproducts C] (X : ChDiagram J C) {z : Chart I ⥤ J}
    (s : Cone z) (h : ∀ x, s.pt = z.obj x) : IsIso (aug (X.mapCone s)) := by
  let x : Chart I := ⟨isEmptyElim⟩
  have hx : (cech I).deg x = 0 := deg_zero.mpr (fun i => isEmptyElim i)
  let : Subsingleton (Chart I) := ⟨fun _ _ => ext' (fun i => isEmptyElim i)⟩
  let e := (cech I).unitIso (z ⋙ X) x hx
  have : aug (X.mapCone s) ≫ e.hom = X.map (eqToHom (h x)) := by
    ext n
    rw [comp_f, show eqToHom (h x) = s.π.app x from Subsingleton.elim ..]
    exact aug_π (X.mapCone s) n x hx
  have : IsIso (aug (X.mapCone s) ≫ e.hom) := by
    rw [this]
    exact inferInstanceAs (IsIso (X.map (eqToHom (h x))))
  exact IsIso.of_isIso_comp_right _ e.hom

end Cech

namespace Chart

variable {I : Type*}

def entries (x : Chart I) (i : I) : Finset Bool := (x i).toFinset

lemma entries_mono : Monotone (entries (I := I)) :=
  fun _ _ h i => Patch.toFinset_mono (h i)

lemma entries_combine (i : I) (x p) :
    entries (combine i x p) = ins i x.entries p.toFinset := by
  funext j
  cases j using others_cases i <;> simp [entries]

end Chart

namespace Cech

open Chart HomologicalComplex

variable {I : Type*} {J : Type*} [Preorder J] {C : Type*} [Category* C]

section
variable (W : (I → Finset Bool) →o J) (i : I)

def slice (x : Others i → Finset Bool) : Finset Bool ⥤ J :=
  Monotone.functor (f := fun s => W (ins i x s))
    (fun _ _ h => W.monotone ((ins_le ..).mpr ⟨le_rfl,h⟩))

def side : (Others i → Finset Bool) →o J where
  toFun x := W (ins i x ∅)
  monotone' _ _ h := W.monotone ((ins_le ..).mpr ⟨h,le_rfl⟩)

lemma side_bot : side W i ⊥ = W ⊥ := by
  apply congrArg W
  funext j
  cases j using others_cases i
  · exact ins_self ..
  · exact ins_other ..

lemma side_slice (j : Others i) (x) :
    ∃ y, slice (side W i) j x = slice W j.val y := by
  let u (s) := ins i (ins j x s) (∅ : Finset Bool)
  let y : Others j.val → Finset Bool := fun k => u ∅ k
  have aux (s : Finset Bool) (k) (hne : k ≠ j.val) : u s k = u ∅ k := by
    revert hne
    cases k using others_cases i
    · simp [u]
    · rename_i k
      intro h
      dsimp only [u]
      rw [ins_other,ins_other]
      rw [show k = (⟨k,ne_of_apply_ne Subtype.val h⟩ : Others j).val from rfl,
        ins_other,ins_other]
  use y
  refine CategoryTheory.Functor.ext (fun s => ?_) (by intros; exact Subsingleton.elim ..)
  change W (u s) = W (ins j.val y s)
  apply congrArg W
  funext k
  cases k using others_cases j.val
  · simp [u]
  · rename_i k
    rw [ins_other]
    exact aux s k k.property

end

/-- A Čech augmentation is a quasi-isomorphism when all its axial
squares are acyclic (after extending to allow empty patches). -/
theorem quasiIso_aug_of_slices [Abelian C] [LinearOrder I] [Finite I]
    (X : ChDiagram J C) {z : Chart I ⥤ J} (s : Cone z)
    (W : (I → Finset Bool) →o J)
    (h₀ : s.pt = W ⊥)
    (h₁ : ∀ x, z.obj x = W x.entries)
    (h : ∀ i x, ((cube Bool).total (slice W i x ⋙ X)).Acyclic) :
    QuasiIso (aug (X.mapCone s)) := by
  let : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  induction hn : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I
    · have he := iso_empty X s (fun x => by rw [h₀,h₁, Subsingleton.elim x.entries ⊥])
      infer_instance
    let := Fintype.ofFinite I
    obtain ⟨i,last⟩ : ∃ i, ∀ j : I, j ≤ i :=
      ⟨Finset.univ.max' Finset.univ_nonempty,fun j => Finset.le_max' _ _ (Finset.mem_univ j)⟩
    have hlt : Nat.card (Others i) < n := by
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
    let z₀ : Chart (Others i) ⥤ J :=
      ((side W i).monotone.comp entries_mono).functor
    have g : ∀ x, s.pt ≤ z₀.obj x := fun x =>
      (h₀.trans (side_bot W i).symm).le.trans ((side W i).monotone bot_le)
    have ha : QuasiIso (aug (X.mapCone (lowerCone z₀ s.pt g))) := by
      refine ih _ hlt _ (side W i) (h₀.trans (side_bot W i).symm) (fun _ => rfl) ?_ rfl
      intro j x
      obtain ⟨y,hy⟩ := side_slice W i j x
      rw [hy]
      exact h _ y
    have le (x p) : z₀.obj x ≤ z.obj (combine i x p) := by
      rw [h₁, entries_combine]
      exact W.monotone ((ins_le ..).mpr ⟨le_rfl,bot_le⟩)
    have hb : QuasiIso ((cech _).totalMap (columnsAug i X z z₀ le)) := by
      apply Cell.quasiIso_totalMap
      intro x
      exact (Patch.quasiIso_attach X (column i z x) _ (le x)
        (slice W i x.entries) rfl (fun p => by
          rw [column_obj,h₁,entries_combine]
          rfl)).mpr (h i x.entries)
    rw [aug_eq i X z z₀ le last s g]
    exact quasiIso_comp (aug (X.mapCone (lowerCone z₀ s.pt g))) _

variable [LinearOrder I] [Finite I]

open ComplexShape (up)

@[reassoc]
lemma aug_totalSingle₀ [Preadditive C] [HasFiniteBiproducts C] [HasZeroObject C]
    {X : Chart I ⥤ C} (s : Cone X) :
    aug ((single C (up ℤ) 0).mapCone s) ≫ ((cech I).totalSingle₀ X).hom = augObj s := by
  apply from_single_hom_ext
  apply Cell.π_ext
  intro x hx
  erw [comp_f, Category.assoc, Cell.totalSingle₀_π, aug_π_assoc _ _ _ hx,
    augObj_f, Category.assoc _ (lift X s), lift_π _ _ _ hx]
  exact (singleCompEvalIsoSelf C (up ℤ) 0).hom.naturality (s.π.app x)

variable [Abelian C]

lemma quasiIso_augObj_iff_single₀ {X : Chart I ⥤ C} (s : Cone X) :
    QuasiIso (augObj s) ↔ QuasiIso (aug ((single C (up ℤ) 0).mapCone s)) := by
  let : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  rw [← quasiIso_iff_comp_right (aug _) ((cech I).totalSingle₀ X).hom, aug_totalSingle₀]

theorem quasiIso_augObj_of_slices (X : J ⥤ C) {z : Chart I ⥤ J} (s : Cone z)
    (W : (I → Finset Bool) →o J)
    (h₀ : s.pt = W ⊥)
    (h₁ : ∀ x, z.obj x = W x.entries)
    (h : ∀ i x, ((cube Bool).cochain (slice W i x ⋙ X)).Acyclic) :
    QuasiIso (augObj (X.mapCone s)) := by
  rw [quasiIso_augObj_iff_single₀]
  refine quasiIso_aug_of_slices (X ⋙ single C (up ℤ) 0) s W h₀ h₁ ?_
  intro i x n
  exact (exactAt_iff_of_quasiIsoAt
    ((cube Bool).totalSingle₀ (slice W i x ⋙ X)).hom n).mpr (h i x n)

end Cech

namespace Chart

variable {I : Type*} (y : Chart I)

/-- Adjoin a chart. -/
def supDiagram : Chart I ⥤ Chart I :=
  Monotone.functor (f := (· ⊔ y)) (fun _ _ h => sup_le_sup_right h y)

def supCone : Cone y.supDiagram :=
  Cech.lowerCone _ y (fun _ => le_sup_right)

def supPlus : (I → Finset Bool) →o Chart I where
  toFun x := ⟨fun i => ⟨↑(x i) ∪ (y i).val, (y i).property.mono Set.subset_union_right⟩⟩
  monotone' _ _ h i := Set.union_subset_union (h i) le_rfl

lemma supPlus_apply (x i) :
    ((supPlus y x) i).val = ↑(x i) ∪ (y i).val := rfl

lemma supPlus_bot : supPlus y ⊥ = y := by
  apply ext'
  intro i
  ext
  simp [supPlus_apply]

lemma supPlus_entries (x : Chart I) : supPlus y x.entries = x ⊔ y := by
  apply ext'
  intro i
  ext
  simp [supPlus_apply,entries]

lemma supPlus_insert (i : I) (x s b) (hb : b ∈ (y i).val) :
    supPlus y (ins i x (insert b s)) = supPlus y (ins i x s) := by
  apply ext'
  intro j
  apply Subtype.ext
  rw [supPlus_apply,supPlus_apply]
  cases j using others_cases i
  · simp [Set.insert_union, hb]
  · simp

end Chart

namespace Cech

open Chart HomologicalComplex
open ComplexShape (up)

variable {I : Type*} [LinearOrder I] [Finite I]
  {C : Type*} [Category* C] [Abelian C]

private lemma isoEq {J : Type*} [Preorder J] {x y : J} (f : x ⟶ y) (h : x = y) :
    IsIso f := by
  rw [show f = eqToHom h from Subsingleton.elim ..]
  infer_instance

lemma quasiIso_aug_sup (X : ChDiagram (Chart I) C)
    {z : Chart I ⥤ Chart I} (s : Cone z)
    (h : ∀ x, z.obj x = x ⊔ s.pt) :
    QuasiIso (aug (X.mapCone s)) := by
  refine quasiIso_aug_of_slices X s _ (supPlus_bot s.pt).symm
    (fun x => (h x).trans (supPlus_entries s.pt x).symm) ?_
  intro i x
  obtain ⟨b,hb⟩ := (s.pt i).property
  apply Cube.acyclic_total_of_quasiIso _ b
  intro t _
  let f := (slice (supPlus s.pt) i x).map (homOfLE (Finset.subset_insert b t))
  have : IsIso f := isoEq f (supPlus_insert s.pt i x t b hb).symm
  exact inferInstanceAs (QuasiIso (X.map f))

lemma quasiIso_augObj_sup (X : Chart I ⥤ C)
    {z : Chart I ⥤ Chart I} (s : Cone z)
    (h : ∀ x, z.obj x = x ⊔ s.pt) :
    QuasiIso (augObj (X.mapCone s)) := by
  rw [quasiIso_augObj_iff_single₀]
  exact quasiIso_aug_sup (X ⋙ single C (up ℤ) 0) s h

lemma quasiIso_project_sup (X : ChDiagram (Chart I) C) (y : Chart I) :
    QuasiIso (project (y.supDiagram ⋙ X) y) := by
  have := quasiIso_aug_sup X y.supCone (fun _ => rfl)
  rw [← quasiIso_iff_comp_left (aug (X.mapCone y.supCone)), aug_project]
  have : IsIso (y.supCone.π.app y) := isoEq _ (sup_idem y).symm
  exact inferInstanceAs (QuasiIso (X.map (y.supCone.π.app y)))

lemma quasiIso_project (X : ChDiagram (Chart I) C) (y : Chart I)
    (h : ∀ x, QuasiIso (X.map (homOfLE (show x ≤ x ⊔ y from le_sup_left)))) :
    QuasiIso (project X y) := by
  let a : X ⟶ y.supDiagram ⋙ X :=
    { app := fun _ => X.map (homOfLE le_sup_left)
      naturality := fun _ _ _ => by
        dsimp; erw [← X.map_comp,← X.map_comp]; rfl }
  have := (cech I).quasiIso_totalMap a h
  have := quasiIso_project_sup X y
  have : QuasiIso (a.app y) := h y
  rw [← quasiIso_iff_comp_right _ (a.app y), ← project_naturality]
  infer_instance

end Cech

namespace Chart

open HomologicalComplex
open ComplexShape (up)

lemma Inverts.isLE {I : Type*} [LinearOrder I] [Finite I]
    {C : Type*} [Category* C] [Abelian C]
    {y : Chart I} {X : Chart I ⥤ C} (h : y.Inverts X) :
    ((cech I).cochain X).IsLE 0 := by
  let S := single C (up ℤ) 0
  have q : QuasiIso (Cech.project (X ⋙ S) y) := by
    apply Cech.quasiIso_project
    intro x
    let f : x ⟶ x ⊔ y := homOfLE le_sup_left
    have := h f le_rfl
    change QuasiIso (S.map (X.map f))
    infer_instance
  rw [CochainComplex.isLE_iff]
  intro n hn
  rw [← exactAt_iff_of_quasiIsoAt ((cech I).totalSingle₀ X).hom n]
  exact (exactAt_iff_of_quasiIsoAt (Cech.project (X ⋙ S) y) n).mpr
    (exactAt_single_obj _ _ _ _ hn.ne')

end Chart


namespace Cech

open Chart HomologicalComplex Functor
open ComplexShape (up)

variable {I : Type*} [LinearOrder I] [Fintype I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C : Type*} [Category* C]
  (P : I → Bool → Cut T)

def stage (a : T) : (I → Finset Bool) →o T where
  toFun x := a + ∑ i, ∑ b ∈ x i, (P i b).val
  monotone' _ _ h := add_le_add_right (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (h i) (fun b _ _ => (P i b).property))) a

omit [LinearOrder I] in
lemma stage_bot (a) : stage P a ⊥ = a := by simp [stage]

omit [LinearOrder I] in
lemma le_stage (a x) : a ≤ stage P a x :=
  (stage_bot P a).ge.trans ((stage P a).monotone bot_le)

lemma stage_entries (a x) :
    stage P a x.entries = a + (finiteCechFormal P).weight x := rfl

lemma slice_stage (a i x b s) (h : b ∉ s) :
    (slice (stage P a) i x).obj s + (P i b).val =
      (slice (stage P a) i x).obj (insert b s) := by
  let f r j := ∑ k ∈ ins i x r j, (P j k).val
  change a + ∑ j, f s j + (P i b).val = a + ∑ j, f _ j
  rw [add_assoc, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (f (insert b s)) (Finset.mem_univ i), add_assoc]
  have : f s i + (P i b).val = f (insert b s) i := by
    simp [f,h, add_comm]
  rw [this]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  simp [f,ins,(Finset.mem_erase.mp hj).1]

section
variable {p : T → Prop} (hp : ∀ a, p a → ∀ i b, p (a + (P i b).val))

omit [Preorder T] [IsOrderedAddMonoid T] in
private lemma stable_sum {A : Type*} (f : A → T)
    (h : ∀ i a, p a → p (a + f i)) (s : Finset A) (a) (ha : p a) :
    p (a + ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm (f i), ← add_assoc]
    exact h _ _ ih

include hp in
omit [LinearOrder I] in
lemma stable_stage (a) (ha : p a) (x) : p (stage P a x) :=
  stable_sum _ (fun i => stable_sum _ (fun b a ha => hp a ha i b) (x i)) Finset.univ _ ha

def stageSub (a : Subtype p) : (I → Finset Bool) →o Subtype p where
  toFun x := ⟨stage P a.val x, stable_stage P hp a.val a.property x⟩
  monotone' _ _ h := (stage P a.val).monotone h

end

theorem quasiIso_aug_increments [Abelian C]
    (X : ChDiagram T C) {z : Chart I ⥤ T} (s : Cone z)
    (hz : ∀ x, z.obj x = s.pt + (finiteCechFormal P).weight x)
    (h : ∀ i (S : Finset Bool ⥤ T),
      (∀ b t, b ∉ t → S.obj t + (P i b).val = S.obj (insert b t)) →
      ((cube Bool).total (S ⋙ X)).Acyclic) :
    QuasiIso (aug (X.mapCone s)) :=
  quasiIso_aug_of_slices X s (stage P s.pt) (stage_bot P _).symm hz
    (fun i x => h i _ (slice_stage P s.pt i x))

theorem quasiIso_augObj_increments [Abelian C]
    (X : T ⥤ C) {z : Chart I ⥤ T} (s : Cone z)
    (hz : ∀ x, z.obj x = s.pt + (finiteCechFormal P).weight x)
    (h : ∀ i (S : Finset Bool ⥤ T),
      (∀ b t, b ∉ t → S.obj t + (P i b).val = S.obj (insert b t)) →
      ((cube Bool).cochain (S ⋙ X)).Acyclic) :
    QuasiIso (augObj (X.mapCone s)) :=
  quasiIso_augObj_of_slices X s (stage P s.pt) (stage_bot P _).symm hz
    (fun i x => h i _ (slice_stage P s.pt i x))

theorem quasiIso_aug_increments_sub [Abelian C]
    {p : T → Prop} (hp : ∀ a, p a → ∀ i b, p (a + (P i b).val))
    (X : ChDiagram (Subtype p) C) {z : Chart I ⥤ Subtype p} (s : Cone z)
    (hz : ∀ x, (z.obj x).val = s.pt.val + (finiteCechFormal P).weight x)
    (h : ∀ i (S : Finset Bool ⥤ Subtype p),
      (∀ b t, b ∉ t → (S.obj t).val + (P i b).val = (S.obj (insert b t)).val) →
      ((cube Bool).total (S ⋙ X)).Acyclic) :
    QuasiIso (aug (X.mapCone s)) :=
  quasiIso_aug_of_slices X s (stageSub P hp s.pt)
    (Subtype.ext (stage_bot P _).symm) (fun x => Subtype.ext (hz x))
    (fun i x => h i _ (slice_stage P s.pt.val i x))

theorem quasiIso_augObj_increments_sub [Abelian C]
    {p : T → Prop} (hp : ∀ a, p a → ∀ i b, p (a + (P i b).val))
    (X : Subtype p ⥤ C) {z : Chart I ⥤ Subtype p} (s : Cone z)
    (hz : ∀ x, (z.obj x).val = s.pt.val + (finiteCechFormal P).weight x)
    (h : ∀ i (S : Finset Bool ⥤ Subtype p),
      (∀ b t, b ∉ t → (S.obj t).val + (P i b).val = (S.obj (insert b t)).val) →
      ((cube Bool).cochain (S ⋙ X)).Acyclic) :
    QuasiIso (augObj (X.mapCone s)) :=
  quasiIso_augObj_of_slices X s (stageSub P hp s.pt)
    (Subtype.ext (stage_bot P _).symm) (fun x => Subtype.ext (hz x))
    (fun i x => h i _ (slice_stage P s.pt.val i x))

def start (a : T) : Cone ((finiteCechFormal P).shifts.obj a) :=
  lowerCone _ a (fun x => le_stage P a x.entries)

section
variable [Preadditive C] [HasFiniteBiproducts C]

/-- Finite Čech augmentation. -/
def finite (X : ChDiagram T C) :
    X ⟶ (finiteCech P).obj X where
  app a := aug (X.mapCone (start P a))
  naturality a b f := aug_naturality (X.mapCone (start P a)) (X.mapCone (start P b))
    (whiskerRight ((finiteCechFormal P).shifts.map f) X) (X.map f) (fun x => by
      change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
      erw [← X.map_comp, ← X.map_comp]
      rfl)

lemma finite_app (X : ChDiagram T C) (a) :
    (finite P X).app a = aug (X.mapCone (start P a)) := rfl

@[reassoc]
lemma finite_naturality {X Y : ChDiagram T C} (f : X ⟶ Y) :
    f ≫ finite P Y = finite P X ≫ (finiteCech P).map f :=
  NatTrans.ext (funext fun a =>
    aug_naturality (X.mapCone (start P a)) (Y.mapCone (start P a))
      (whiskerLeft _ f) (f.app a) (fun _ => (f.naturality _).symm))

variable [HasZeroObject C]

/-- Finite Čech augmentation. -/
def finiteObj (X : T ⥤ C) :
    X ⋙ single C (up ℤ) 0 ⟶ (finiteCechObj P).obj X where
  app a := augObj (X.mapCone (start P a))
  naturality a b f := augObj_naturality (X.mapCone (start P a)) (X.mapCone (start P b))
    (whiskerRight ((finiteCechFormal P).shifts.map f) X) (X.map f) (fun x => by
      change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
      erw [← X.map_comp, ← X.map_comp]
      rfl)

lemma finiteObj_app (X : T ⥤ C) (a) :
    (finiteObj P X).app a = augObj (X.mapCone (start P a)) := rfl

@[reassoc]
lemma finiteObj_naturality {X Y : T ⥤ C} (f : X ⟶ Y) :
    whiskerRight f (single C (up ℤ) 0) ≫ finiteObj P Y = finiteObj P X ≫ (finiteCechObj P).map f :=
  NatTrans.ext (funext fun a =>
    augObj_naturality (X.mapCone (start P a)) (Y.mapCone (start P a))
      (whiskerLeft _ f) (f.app a) (fun _ => (f.naturality _).symm))

end

variable [Abelian C] [HasFiniteBiproducts C]

theorem quasiIso_finite (X : ChDiagram T C)
    (h : ∀ i (S : Finset Bool ⥤ T),
      (∀ b t, b ∉ t → S.obj t + (P i b).val = S.obj (insert b t)) →
      ((cube Bool).total (S ⋙ X)).Acyclic) (a) :
    QuasiIso ((finite P X).app a) :=
  quasiIso_aug_increments P X (start P a) (fun _ => rfl) h

lemma dqRel_finite (X : ChDiagram T C)
    (h : ∀ i (S : Finset Bool ⥤ T),
      (∀ b t, b ∉ t → S.obj t + (P i b).val = S.obj (insert b t)) →
      ((cube Bool).total (S ⋙ X)).Acyclic) :
    DQRel X ((finiteCech P).obj X) :=
  DQRel.step (finite P X) (quasiIso_finite P X h)

theorem quasiIso_finiteObj (X : T ⥤ C)
    (h : ∀ i (S : Finset Bool ⥤ T),
      (∀ b t, b ∉ t → S.obj t + (P i b).val = S.obj (insert b t)) →
      ((cube Bool).cochain (S ⋙ X)).Acyclic) (a) :
    QuasiIso ((finiteObj P X).app a) :=
  quasiIso_augObj_increments P X (start P a) (fun _ => rfl) h

lemma dqRel_finiteObj (X : T ⥤ C)
    (h : ∀ i (S : Finset Bool ⥤ T),
      (∀ b t, b ∉ t → S.obj t + (P i b).val = S.obj (insert b t)) →
      ((cube Bool).cochain (S ⋙ X)).Acyclic) :
    DQRel (X ⋙ single C (up ℤ) 0) ((finiteCechObj P).obj X) :=
  DQRel.step (finiteObj P X) (quasiIso_finiteObj P X h)

end Cech
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
