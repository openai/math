module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandCat

/-!
# Morphisms of Laurent objects

For `m : X ⟶ Y` a morphism of bands:
* `m.tailMap hk`, where `hk : m.Allows k k'`;
  `m.tailMap_π hk hl` to project
* `m.laurMap`; `m.tailι_map hk`, `m.map_headπ hl`
* `m.headMap hl`; `m.headι_map hk hl`
* `laurFunctor` additive

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P4.Wide.Band

universe v
variable {C : Type*} [Category.{v} C] [Abelian C]
variable (X : Band C)

variable {X} {Y Z : Band C}
variable {i j k l k' l' : ℝ}

namespace Hom

variable (m : X ⟶ Y)

private lemma row_eq (a : m.Allows k k') (b : m.Allows l l') (c : m.Allows j l') :
    X.tailπ k l ≫ IP.const.map (m.app a b) =
    X.tailπ k j ≫ IP.const.map (m.app a c) := by
  rw [← X.tailπ_tr k (le_max_left l j), ← X.tailπ_tr k (le_max_right l j),
      Category.assoc, Category.assoc, ← IP.const.map_comp, ← IP.const.map_comp,
      m.tr_app, m.tr_app]

def tailRow (a : m.Allows k k') (l' : ℝ) : X.tail k ⟶ IP.const.obj (Y.B k' l') :=
  X.tailπ k _ ≫ IP.const.map (m.app a (m.high l').choose_spec)

lemma tailRow_eq (a : m.Allows k k') (b : m.Allows l l') :
    m.tailRow a l' = X.tailπ k l ≫ IP.const.map (m.app a b) :=
  row_eq ..

def tailMap (a : m.Allows k k') : X.tail k ⟶ Y.tail k' :=
  Y.tailLift (m.tailRow a) (by
    intro l' j h
    obtain ⟨l,b⟩ := m.high l'
    rw [m.tailRow_eq a b, Category.assoc, ← IP.const.map_comp, m.app_tr,
        m.tailRow_eq a (b.mono le_rfl h)])

@[reassoc]
lemma tailMap_π (a : m.Allows k k') (b : m.Allows l l') :
    m.tailMap a ≫ Y.tailπ k' l' = X.tailπ k l ≫ IP.const.map (m.app a b) := by
  rw [tailMap, Y.tailLift_π, m.tailRow_eq a b]

@[reassoc (attr := simp)]
lemma tr_tailMap (h : i ≤ k) (a : m.Allows i k') :
    X.tailTr h ≫ m.tailMap a = m.tailMap (a.mono h le_rfl) := by
  apply Y.tail_ext
  intro l'
  obtain ⟨l,b⟩ := m.high l'
  rw [Category.assoc, m.tailMap_π a b, X.tailTr_π_assoc, ← IP.const.map_comp,
      m.tr_app, m.tailMap_π (a.mono h le_rfl) b]

@[reassoc (attr := simp)]
lemma tailMap_tr (a : m.Allows k k') (h : i ≤ k') :
    m.tailMap a ≫ Y.tailTr h = m.tailMap (a.mono le_rfl h) := by
  apply Y.tail_ext
  intro l'
  obtain ⟨l,b⟩ := m.high l'
  rw [Category.assoc, Y.tailTr_π, m.tailMap_π_assoc a b, ← IP.const.map_comp,
      m.app_tr, m.tailMap_π (a.mono le_rfl h) b]

private lemma tailMap_ι_eq (a : m.Allows k i) (b : m.Allows k j) :
    m.tailMap a ≫ Y.tailι i = m.tailMap b ≫ Y.tailι j := by
  rw [← Y.tailTr_ι (min_le_left i j), ← Y.tailTr_ι (min_le_right i j),
      m.tailMap_tr_assoc, m.tailMap_tr_assoc]

def laurRow (k : ℝ) : X.tail k ⟶ Y.laur :=
  m.tailMap (m.low k).choose_spec ≫ Y.tailι _

lemma laurRow_eq (a : m.Allows k k') :
    m.laurRow k = m.tailMap a ≫ Y.tailι k' :=
  tailMap_ι_eq ..

def laurMap : X.laur ⟶ Y.laur :=
  X.laurIPDesc m.laurRow (by
    intro k i h
    obtain ⟨k',a⟩ := m.low i
    rw [m.laurRow_eq a, m.tr_tailMap_assoc, m.laurRow_eq (a.mono h le_rfl)])

@[reassoc]
lemma tailι_map (a : m.Allows k k') :
    X.tailι k ≫ m.laurMap = m.tailMap a ≫ Y.tailι k' := by
  rw [laurMap, X.tailι_desc, m.laurRow_eq a]

def headMap (b : m.Allows l l') : X.head l ⟶ Y.head l' :=
  (X.isSES_laur l).desc (m.laurMap ≫ Y.headπ l') (by
    rw [m.tailι_map_assoc b, (Y.isSES_laur l').zero, comp_zero])

@[reassoc]
lemma map_headπ (b : m.Allows l l') :
    m.laurMap ≫ Y.headπ l' = X.headπ l ≫ m.headMap b := by
  rw [headMap, (X.isSES_laur l).g_desc]

@[reassoc]
lemma headι_map (a : m.Allows k k') (b : m.Allows l l') :
    X.headι k l ≫ m.headMap b = IP.const.map (m.app a b) ≫ Y.headι k' l' := by
  rw [← cancel_epi (X.tailπ k l), ← X.tailι_headπ_assoc, ← m.map_headπ,
      m.tailι_map_assoc a, Y.tailι_headπ, m.tailMap_π_assoc a b]

@[reassoc]
lemma matrix (a : m.Allows k k') (b : m.Allows l l') :
    X.tailι k ≫ m.laurMap ≫ Y.headπ l' =
      X.tailπ k l ≫ IP.const.map (m.app a b) ≫ Y.headι k' l' := by
  rw [m.tailι_map_assoc a, Y.tailι_headπ, m.tailMap_π_assoc a b]

lemma matrix_zero_iff (k l' : ℝ) :
    X.tailι k ≫ m.laurMap ≫ Y.headπ l' = 0 ↔ m.Allows k l' := by
  obtain ⟨k',a⟩ := m.low k
  obtain ⟨l,b⟩ := m.high l'
  rw [m.matrix a b, ← m.app_eq_zero a b, ← IP.const.map_eq_zero_iff (f := m.app a b),
    ← cancel_mono (Y.headι k' l') (g := IP.const.map _),
    ← cancel_epi (X.tailπ k l) (g := IP.const.map _ ≫ _), zero_comp, comp_zero]

@[reassoc (attr := simp)]
lemma tr_headMap (h : j ≤ l) (b : m.Allows j l') :
    X.headTr h ≫ m.headMap b = m.headMap (b.mono h le_rfl) := by
  rw [← cancel_epi (X.headπ l), X.headπ_tr_assoc, ← m.map_headπ, ← m.map_headπ]

@[reassoc (attr := simp)]
lemma headMap_tr (b : m.Allows l l') (h : j ≤ l') :
    m.headMap b ≫ Y.headTr h = m.headMap (b.mono le_rfl h) := by
  rw [← cancel_epi (X.headπ l), ← m.map_headπ_assoc, Y.headπ_tr, ← m.map_headπ]

@[reassoc]
lemma tailMap_id (h : k' ≤ k) :
    tailMap (𝟙 X) (Allows.id X h) = X.tailTr h := by
  apply X.tail_ext
  intro l
  rw [tailMap_π _ (Allows.id X h) (Allows.id X (le_refl l)), app_id X h le_rfl, X.tailTr_π]

@[simp]
lemma laurMap_id (X : Band C) : laurMap (𝟙 X) = 𝟙 X.laur := by
  apply X.laurIP_ext
  intro k
  rw [tailι_map _ (Allows.id X le_rfl), tailMap_id le_rfl, X.tailTr_ι, Category.comp_id]

@[reassoc]
lemma headMap_id (h : l' ≤ l) :
    headMap (𝟙 X) (Allows.id X h) = X.headTr h := by
  rw [← cancel_epi (X.headπ l), ← map_headπ, laurMap_id, X.headπ_tr, Category.id_comp]

variable {m} {n : Y ⟶ Z}

@[reassoc (attr := simp)]
lemma tailMap_tailMap (a : m.Allows k i) (b : n.Allows i k') :
    m.tailMap a ≫ n.tailMap b = tailMap (m ≫ n) (a.comp b) := by
  apply Z.tail_ext
  intro l'
  obtain ⟨j,d⟩ := n.high l'
  obtain ⟨l,c⟩ := m.high j
  rw [Category.assoc, n.tailMap_π b d, m.tailMap_π_assoc a c,
      ← IP.const.map_comp, app_app, tailMap_π _ (a.comp b) (c.comp d)]

@[reassoc]
lemma laurMap_comp (m : X ⟶ Y) (n : Y ⟶ Z) :
    laurMap (m ≫ n) = m.laurMap ≫ n.laurMap := by
  apply X.laurIP_ext
  intro k
  obtain ⟨i,a⟩ := m.low k
  obtain ⟨k',b⟩ := n.low i
  rw [m.tailι_map_assoc a, n.tailι_map b, tailMap_tailMap_assoc, tailι_map _ (a.comp b)]

@[reassoc (attr := simp)]
lemma headMap_headMap (a : m.Allows l j) (b : n.Allows j l') :
    m.headMap a ≫ n.headMap b = headMap (m ≫ n) (a.comp b) := by
  rw [← cancel_epi (X.headπ l), ← m.map_headπ_assoc, ← n.map_headπ,
      ← laurMap_comp_assoc, ← map_headπ]

lemma laurMap_add (m n : X ⟶ Y) : (m+n).laurMap = m.laurMap + n.laurMap := by
  obtain ⟨t,p,q⟩ := m.both n
  apply X.laurIP_ext
  intro k
  apply Y.into_laur_ext
  intro l'
  obtain ⟨l,h⟩ := t.edge_high l'
  rw [Category.assoc, Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
      (m+n).matrix ((p k).add (q k)) ((p.allows h).add (q.allows h)),
      m.matrix (p k) (p.allows h), n.matrix (q k) (q.allows h),
      app_add (p k) (p.allows h) (q k) (q.allows h),
      IP.const.map_add, Preadditive.add_comp, Preadditive.comp_add]

lemma laurMap_injective {m n : X ⟶ Y} (h : m.laurMap = n.laurMap) : m = n := by
  obtain ⟨t,p,q⟩ := m.both n
  apply ext_fits p q
  intro k l
  apply IP.const.map_injective
  rw [← cancel_mono (Y.headι (t.edge k) (t.edge l)), ← cancel_epi (X.tailπ k l),
      ← m.matrix, ← n.matrix, h]

end Hom

variable (C) in
@[simps]
def laurFunctor : Band C ⥤ IP C where
  obj := laur
  map := Hom.laurMap
  map_id := Hom.laurMap_id
  map_comp := Hom.laurMap_comp

instance : (laurFunctor C).Additive where
  map_add := Hom.laurMap_add _ _

instance : (laurFunctor C).Faithful where
  map_injective := Hom.laurMap_injective

namespace Hom

variable {m n : X ⟶ Y}

@[simp]
lemma laurMap_zero : (0 : X ⟶ Y).laurMap = 0 :=
  (laurFunctor C).map_zero X Y

@[simp]
lemma tailMap_zero (k k' : ℝ) :
    (0 : X ⟶ Y).tailMap (Allows.zero _ _ k k') = 0 := by
  rw [← cancel_mono (Y.tailι k'), ← tailι_map, laurMap_zero, comp_zero, zero_comp]

@[simp]
lemma headMap_zero (l l' : ℝ) :
    (0 : X ⟶ Y).headMap (Allows.zero _ _ l l') = 0 := by
  rw [← cancel_epi (X.headπ l), ← map_headπ, laurMap_zero, zero_comp, comp_zero]

lemma tailMap_add (a : m.Allows k k') (b : n.Allows k k') :
    (m+n).tailMap (a.add b) = m.tailMap a + n.tailMap b := by
  rw [← cancel_mono (Y.tailι k'), Preadditive.add_comp, ← tailι_map, ← tailι_map,
    ← tailι_map, laurMap_add, Preadditive.comp_add]

lemma headMap_add (a : m.Allows l l') (b : n.Allows l l') :
    (m+n).headMap (a.add b) = m.headMap a + n.headMap b := by
  rw [← cancel_epi (X.headπ l), Preadditive.comp_add, ← map_headπ, ← map_headπ,
    ← map_headπ, laurMap_add, Preadditive.add_comp]

lemma congr_tailMap (h : m = n) (a : m.Allows k k') :
    m.tailMap a = n.tailMap (h ▸ a) := by subst n; rfl

lemma congr_headMap (h : m = n) (a : m.Allows l l') :
    m.headMap a = n.headMap (h ▸ a) := by subst n; rfl

end Hom

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
