module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fubini

/-!
# Splitting off the last axis

For an axis `i`, an order isomorphism
`CellProd (Chart (Others i)) Patch ≃o Chart I`.
When `i` is last, Čech incidence agrees with product incidence.
This induces a Fubini isomorphism on Čech totals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Chart

variable {I : Type*} (i : I)

abbrev Others := {j : I // j ≠ i}

section
variable {A : Type*} (x : Others i → A) (a : A)

open Classical in
def ins (j : I) : A :=
  if h : j ≠ i then x ⟨j,h⟩ else a

@[simp] lemma ins_self : ins i x a i = a := by simp [ins]
@[simp] lemma ins_other (j : Others i) : ins i x a j = x j := by simp [ins,j.property]

lemma ins_le [Preorder A] (y : Others i → A) (b : A) :
    ins i x a ≤ ins i y b ↔ x ≤ y ∧ a ≤ b := by
  refine ⟨fun h => ⟨fun j => by simpa using h j, by simpa using h i⟩, ?_⟩
  rintro ⟨hx,ha⟩ j
  unfold ins
  split
  · exact hx _
  · exact ha

end

@[elab_as_elim]
lemma others_cases (P : I → Prop) (h₁ : P i) (h₂ : ∀ j : Others i, P j) (j : I) : P j := by
  obtain rfl|h := eq_or_ne j i
  · exact h₁
  · exact h₂ ⟨_,h⟩

def combine (x : Chart (Others i)) (p : Patch) : Chart I :=
  ⟨ins i x p⟩

def rest (x : Chart I) : Chart (Others i) := ⟨fun j => x j⟩

@[simp] lemma combine_self (x p) : combine i x p i = p := ins_self ..
@[simp] lemma combine_other (x p) (j : Others i) : combine i x p j = x j := ins_other ..

@[simp] lemma rest_combine (x p) : rest i (combine i x p) = x :=
  ext' (combine_other i x p)

@[simp] lemma combine_rest (x) : combine i (rest i x) (x i) = x := by
  apply ext'
  intro j
  cases j using others_cases i
  · exact combine_self ..
  · exact combine_other ..

def combineEquiv : CellProd (Chart (Others i)) Patch ≃o Chart I where
  toFun x := combine i x.fst x.snd
  invFun x := ⟨rest i x,x i⟩
  left_inv := by intro; dsimp; rw [rest_combine, combine_self]
  right_inv := combine_rest i
  map_rel_iff' := ins_le ..

lemma step_self (x y p q) :
    Step i (combine i x p) (combine i y q) ↔ x = y ∧ Patch.cell.inc p q ≠ 0 := by
  rw [Patch.inc_ne_zero]
  constructor
  · intro h
    exact ⟨ext' fun j => by simpa using h.other j j.property,
      by simpa using h.ne, by simpa using h.eq⟩
  · rintro ⟨rfl,hp,rfl⟩
    refine ⟨by simpa, by simp, fun j hj => ?_⟩
    rw [show j = (⟨j,hj⟩ : Others i).val from rfl,combine_other,combine_other]

lemma step_other (j : Others i) (x y p q) :
    Step j.val (combine i x p) (combine i y q) ↔ p = q ∧ Step j x y := by
  constructor
  · intro h
    refine ⟨by simpa using h.other i j.property.symm, by simpa using h.ne,
      by simpa using h.eq, fun k hk => ?_⟩
    simpa using h.other k (fun e => hk (Subtype.ext e))
  · rintro ⟨rfl,h⟩
    refine ⟨by simpa using h.ne, by simpa using h.eq, ?_⟩
    intro k
    cases k using others_cases i
    · simp
    · rename_i k
      intro hk
      simpa using h.other k (ne_of_apply_ne Subtype.val hk)

def emb : Others i ↪ I := ⟨Subtype.val,Subtype.val_injective⟩

lemma self_notMem (s : Finset (Others i)) : i ∉ s.map (emb i) :=
  fun h => by
    obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
    exact j.property e

lemma other_mem (j : Others i) (s : Finset (Others i)) : j.val ∈ s.map (emb i) ↔ j ∈ s :=
  Finset.mem_map' (emb i)

variable [LinearOrder I] [Finite I]

open Classical in
lemma combine_both (x p) :
    (combine i x p).both = if p = Patch.both then insert i (x.both.map (emb i))
      else x.both.map (emb i) := by
  ext j
  cases j using others_cases i
  · split <;> simp [*,self_notMem,-Finset.mem_map]
  · rename_i j
    split <;> simp [other_mem,j.property,-Finset.mem_map]

lemma combine_deg (x p) :
    (cech I).deg (combine i x p) = (cech _).deg x + Patch.cell.deg p := by
  rw [cech_deg, combine_both, cech_deg]
  split
  next h => rw [Finset.card_insert_of_notMem (self_notMem i _),Finset.card_map,h]; simp
  next h => rw [Finset.card_map, (Patch.deg_zero p).mpr h, add_zero]

variable {i} (last : ∀ j, j ≤ i)
include last

lemma combine_earlier (x : Chart (Others i)) (p j) :
    ((combine i x p).both.filter (· < j)).card =
      (x.both.filter (·.val < j)).card := by
  suffices ((combine i x p).both.filter (· < j)) =
      (x.both.filter (·.val < j)).map (emb i) by rw [this, Finset.card_map]
  ext k
  cases k using others_cases i
  · refine iff_of_false ?_ (self_notMem i _)
    simp [(last j).not_gt]
  · rw [other_mem]
    simp

lemma combine_inc (x y : Chart (Others i)) (p q) :
    (cech I).inc (combine i x p) (combine i y q) =
      ((cech _).prod Patch.cell).inc ⟨x,p⟩ ⟨y,q⟩ := by
  by_cases h : (cech I).inc (combine i x p) (combine i y q) = 0
  · rw [h]
    by_cases hxy : x = y
    · subst y
      have : Patch.cell.inc p q = 0 := by
        by_contra hn
        exact ((step_self i x x p q).mpr ⟨rfl,hn⟩).inc_ne_zero h
      rw [Cell.prod_inc_vert,this,mul_zero]
    by_cases hp : p = q
    · subst q
      rw [Cell.prod_inc_horiz]
      symm
      by_contra hn
      obtain ⟨j,hj⟩ := inc_ne_zero.mp hn
      exact ((step_other i j x y p p).mpr ⟨rfl,hj⟩).inc_ne_zero h
    rw [Cell.prod_inc_ne _ _ hxy hp]
  obtain ⟨j,hj⟩ := inc_ne_zero.mp h
  cases j using others_cases i
  · obtain ⟨rfl,hp⟩ := (step_self ..).mp hj
    obtain ⟨hp',rfl⟩ := (Patch.inc_ne_zero ..).mp hp
    rw [Cell.prod_inc_vert, Patch.inc_weight _ hp', hj.inc, combine_self,
      combine_earlier last, Finset.filter_true_of_mem, cech_deg]
    · rw [mul_comm, Int.coe_negOnePow_natCast]
    · exact fun k _ => (last k).lt_of_ne k.property
  · obtain ⟨rfl,hs⟩ := (step_other ..).mp hj
    rw [Cell.prod_inc_horiz, hs.inc, hj.inc, combine_other,combine_earlier last]
    rfl

def combineChange :
    ((cech (Others i)).prod Patch.cell).Change (cech I) 0 where
  e := combineEquiv i
  deg x := by rw [add_zero]; exact (combine_deg ..).symm
  sign _ := 1
  inc x y := by rw [Units.val_one,mul_one,one_mul]; exact (combine_inc last ..).symm

end Chart

namespace Cech
open Chart

variable {I : Type*} (i : I) {C : Type*} [Category* C]

def combineIndex := (combineEquiv i).monotone.functor

def column (X : Chart I ⥤ C) (x : Chart (Others i)) : Patch ⥤ C :=
  CellProd.col (combineIndex i ⋙ X) x

@[simp] lemma column_obj (X : Chart I ⥤ C) (x p) :
    (column i X x).obj p = X.obj (combine i x p) := rfl

def columnMap (X : Chart I ⥤ C) {x y} (f : x ⟶ y) : column i X x ⟶ column i X y :=
  CellProd.colArrow _ f

variable [Preadditive C] [HasFiniteBiproducts C] (X : ChDiagram (Chart I) C)

/-- Patch totals in axis i. -/
def columns : ChDiagram (Chart (Others i)) C :=
  Patch.cell.colTotal (combineIndex i ⋙ X)

lemma columns_obj (x) :
    (columns i X).obj x = Patch.cell.total (column i X x) := rfl

lemma columns_map {x y} (f : x ⟶ y) :
    (columns i X).map f = Patch.cell.totalMap (columnMap i X f) := rfl

variable {i} [LinearOrder I] [Finite I] (last : ∀ j, j ≤ i) (X : ChDiagram (Chart I) C)

def combineIso :
    (cech _).total (columns i X) ≅ (cech I).total X :=
  (cech _).totalFubini Patch.cell ((combineChange last).pull X) ≪≫
    (combineChange last).totalIso₀ X

@[reassoc]
lemma combineIso_π (n r x p q) (hq : n - (cech _).deg x = q) :
    (combineIso last X).hom.f n ≫ (cech I).totalπ X n r (combine i x p) =
    (cech _).totalπ (columns i X) n q x ≫ Patch.cell.totalπ (column i X x) q r p := by
  change _ ≫ (cech I).totalπ X n r ((combineChange last).e ⟨x,p⟩) = _
  rw [combineIso, Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc,
    Cell.Change.totalIso₀_hom_totalπ,
    show (combineChange last).sign _ = 1 from rfl, Units.val_one, one_smul]
  exact Cell.totalFubini_totalπ _ _ _ _ _ _ _ _ hq

end Cech

namespace Patch

open Classical in
lemma faces_both : cell.faces both = {left,right} := by
  ext p
  rw [Cell.mem_faces, inc_ne_zero]
  rcases Patch.cases p with rfl | rfl | rfl <;>
    simp [left_ne_both, right_ne_both, left_ne_both.symm, right_ne_both.symm]

variable {J : Type*} [Preorder J] {C : Type*} [Category* C]

section
variable [Preadditive C] (X : ChDiagram J C) (k : Patch ⥤ J)
  (a : J) (h : ∀ p, a ≤ k.obj p)

lemma cocycle (p) (hp : cell.deg p = 1) :
    cell.δ (k ⋙ X) (fun b => X.map (homOfLE (h b))) p = 0 := by
  classical
  have : p = both := by
    by_contra g
    rw [(deg_zero p).mpr g] at hp; contradiction
  subst p
  rw [Cell.δ, faces_both, Finset.sum_pair left_ne_right, cell.edge_of_le _ (le_both _),
    cell.edge_of_le _ (le_both _), inc_left, inc_right]
  simp
  erw [← X.map_comp, ← X.map_comp, add_neg_cancel]

variable [HasFiniteBiproducts C]

/-- Augmentation at a lower bound of a patch. -/
def attach : X.obj a ⟶ cell.total (k ⋙ X) :=
  cell.attach _ _ (cocycle X k a h)

@[reassoc]
lemma attach_π (n p) (hp : cell.deg p = 0) :
    (attach X k a h).f n ≫ cell.totalπ _ n n p = (X.map (homOfLE (h p))).f n :=
  Cell.attach_π _ _ _ (cocycle X k a h) n p hp

@[reassoc]
lemma attach_π_zero (n q p) (hne : n ≠ q) :
    (attach X k a h).f n ≫ cell.totalπ _ n q p = 0 :=
  Cell.attach_π_zero _ _ _ (cocycle X k a h) n q p hne

lemma attach_naturality (l : Patch ⥤ J) (b : J) (g : ∀ p, b ≤ l.obj p)
    (f : a ⟶ b) (r : k ⟶ l) :
    X.map f ≫ attach X l b g = attach X k a h ≫ cell.totalMap (Functor.whiskerRight r X) :=
  cell.attach_naturality _ _ (cocycle X k a h) _ (cocycle X l b g) _ _ (fun p _ => by
    change _ = X.map _ ≫ X.map (r.app p)
    erw [← X.map_comp, ← X.map_comp]; rfl)

lemma attach_eq_aug (z : Finset Bool ⥤ J)
    (hz : ∀ p, z.obj ∅ ≤ (diagram ⋙ z).obj p) :
    attach X (diagram ⋙ z) (z.obj ∅) hz = aug (z ⋙ X) := by
  ext n
  apply Cell.totalπ_ext
  intro q p hp
  obtain rfl|hne := eq_or_ne n q
  · have h₀ : cell.deg p = 0 := by omega
    exact (attach_π _ _ _ _ _ _ h₀).trans (aug_π (z ⋙ X) n p ((deg_zero p).mp h₀)).symm
  · exact (attach_π_zero _ _ _ _ _ _ _ hne).trans (aug_π_zero (z ⋙ X) n q p hne).symm

end

lemma quasiIso_attach [Abelian C] [HasFiniteBiproducts C] (X : ChDiagram J C)
    (k : Patch ⥤ J) (a : J) (h : ∀ p, a ≤ k.obj p)
    (z : Finset Bool ⥤ J) (h₀ : a = z.obj ∅)
    (h₁ : ∀ p, k.obj p = z.obj p.toFinset) :
    QuasiIso (attach X k a h) ↔ ((cube Bool).total (z ⋙ X)).Acyclic := by
  have : k = diagram ⋙ z := CategoryTheory.Functor.ext h₁ (by intros; exact Subsingleton.elim ..)
  subst k a
  rw [attach_eq_aug]
  exact quasiIso_iff _

end Patch
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
