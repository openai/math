module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tunnel

/-!
# Comparing Laurent objects over a change of category

A `Weave` compares finite bands over a tunnel, with endpoints fixed.
It induces comparisons `.tail`, `.laur`, `.head` compatible with all the
arrows and isomorphisms if the finite-band comparisons are.

`Weave.laur_nat` etc. transport band-level squares involving
morphisms with a common fee.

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


variable {D : Type*} [Category.{v} D]

set_option backward.isDefEq.respectTransparency false

def isLimitMapTail (t : Tunnel C D) (k : ℝ) :
    IsLimit (t.ip.mapCone (X.tailCone k)) := by
  exact IsLimit.mapConeEquiv t.proIP.iso.symm
    (isLimitOfPreserves (t.pro ⋙ Ind.yoneda) (limit.isLimit (X.tailDiagram k ⋙ Pro.const)))

def isColimitMapHead (t : Tunnel C D) (l : ℝ) :
    IsColimit (t.ip.mapCocone (X.headCocone l)) :=
  isColimitOfPreserves _ (X.isColimitHead l)

def isColimitMapLaur (t : Tunnel C D) :
    IsColimit (t.ip.mapCocone X.ipLaurCocone) :=
  isColimitOfPreserves _ X.isColimitLaur

lemma mapTail_ext {t : Tunnel C D} {k : ℝ} {Z : IP D}
    {f g : Z ⟶ t.ip.obj (X.tail k)}
    (h : ∀ l, f ≫ t.ip.map (X.tailπ k l) = g ≫ t.ip.map (X.tailπ k l)) :
    f = g :=
  (X.isLimitMapTail t k).hom_ext fun l => h l.unop

lemma mapHead_ext {t : Tunnel C D} {l : ℝ} {Z : IP D}
    {f g : t.ip.obj (X.head l) ⟶ Z}
    (h : ∀ k, t.ip.map (X.headι k l) ≫ f = t.ip.map (X.headι k l) ≫ g) :
    f = g :=
  (X.isColimitMapHead t l).hom_ext fun k => h k.unop

lemma mapLaur_ext {t : Tunnel C D} {Z : IP D}
    {f g : t.ip.obj X.laur ⟶ Z}
    (h : ∀ k, t.ip.map (X.tailι k) ≫ f = t.ip.map (X.tailι k) ≫ g) :
    f = g :=
  (X.isColimitMapLaur t).hom_ext fun k => h k.unop

variable [Abelian D]

structure Weave (t : Tunnel C D) (X : Band C) (Y : Band D) where
  b (k l : ℝ) : t.base.obj (X.B k l) ⟶ Y.B k l
  naturality {k l k' l' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) :
    t.base.map (X.tr hk hl) ≫ b k' l' = b k l ≫ Y.tr hk hl

namespace Weave

attribute [reassoc] naturality

variable {X} {Y : Band D} {t : Tunnel C D} (w : Weave t X Y)

def bIP (k l : ℝ) : t.ip.obj (IP.const.obj (X.B k l)) ⟶ IP.const.obj (Y.B k l) :=
  (t.baseIP.app _).hom ≫ IP.const.map (w.b k l)

variable {k k' l l' : ℝ}

@[reassoc]
lemma bIP_nat (hk : k' ≤ k) (hl : l' ≤ l) :
    t.ip.map (IP.const.map (X.tr hk hl)) ≫ w.bIP k' l' =
    w.bIP k l ≫ IP.const.map (Y.tr hk hl) := by
  unfold bIP
  rw [t.baseIP.naturality_assoc, ← IP.const.map_comp, w.naturality,
      IP.const.map_comp, Category.assoc]

def tailNat (k : ℝ) : (X.tailDiagram k ⋙ IP.const) ⋙ t.ip ⟶
    Y.tailDiagram k ⋙ IP.const where
  app j := w.bIP k j.unop
  naturality _ _ f := w.bIP_nat le_rfl (leOfHom f.unop)

def tail (k : ℝ) : t.ip.obj (X.tail k) ⟶ Y.tail k :=
  (Y.isLimitTail k).map (t.ip.mapCone (X.tailCone k)) (w.tailNat k)

@[reassoc]
lemma tail_π (k l : ℝ) :
    w.tail k ≫ Y.tailπ k l = t.ip.map (X.tailπ k l) ≫ w.bIP k l :=
  (Y.isLimitTail k).map_π (t.ip.mapCone (X.tailCone k)) (w.tailNat k) (.op l)

@[reassoc]
lemma tail_tr (h : k' ≤ k) :
    t.ip.map (X.tailTr h) ≫ w.tail k' = w.tail k ≫ Y.tailTr h := by
  refine Y.tail_ext fun l => ?_
  rw [Category.assoc, Category.assoc, w.tail_π, ← t.ip.map_comp_assoc, X.tailTr_π,
      t.ip.map_comp_assoc, w.bIP_nat, Y.tailTr_π, w.tail_π_assoc]

def tailsNat : X.tails ⋙ t.ip ⟶ Y.tails where
  app j := w.tail j.unop
  naturality _ _ f := w.tail_tr (leOfHom f.unop)

def laur : t.ip.obj X.laur ⟶ Y.laur :=
  (X.isColimitMapLaur t).map Y.ipLaurCocone w.tailsNat

@[reassoc]
lemma tailι_laur (k : ℝ) :
    t.ip.map (X.tailι k) ≫ w.laur = w.tail k ≫ Y.tailι k :=
  (X.isColimitMapLaur t).ι_map Y.ipLaurCocone w.tailsNat (.op k)

def headNat (l : ℝ) : (X.headDiagram l ⋙ IP.const) ⋙ t.ip ⟶
    Y.headDiagram l ⋙ IP.const where
  app j := w.bIP j.unop l
  naturality _ _ f := w.bIP_nat (leOfHom f.unop) le_rfl

def head (l : ℝ) : t.ip.obj (X.head l) ⟶ Y.head l :=
  (X.isColimitMapHead t l).map (Y.headCocone l) (w.headNat l)

@[reassoc]
lemma headι_head (k l : ℝ) :
    t.ip.map (X.headι k l) ≫ w.head l = w.bIP k l ≫ Y.headι k l :=
  (X.isColimitMapHead t l).ι_map (Y.headCocone l) (w.headNat l) (.op k)

@[reassoc]
lemma laur_headπ (l : ℝ) :
    w.laur ≫ Y.headπ l = t.ip.map (X.headπ l) ≫ w.head l := by
  refine X.mapLaur_ext fun k => ?_
  rw [w.tailι_laur_assoc, ← t.ip.map_comp_assoc, X.tailι_headπ, Y.tailι_headπ,
      t.ip.map_comp_assoc, w.headι_head, w.tail_π_assoc]

@[reassoc]
lemma head_tr (h : l' ≤ l) :
    t.ip.map (X.headTr h) ≫ w.head l' = w.head l ≫ Y.headTr h := by
  rw [← cancel_epi (t.ip.map (X.headπ l)), ← t.ip.map_comp_assoc, X.headπ_tr,
      ← w.laur_headπ_assoc, Y.headπ_tr, w.laur_headπ]

private lemma isIso_bIP (h : IsIso (w.b k l)) : IsIso (w.bIP k l) := by
  unfold bIP
  infer_instance

lemma isIso_tail (k : ℝ) (h : ∀ l, IsIso (w.b k l)) : IsIso (w.tail k) := by
  have : IsIso (w.tailNat k) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (fun j => w.isIso_bIP (h j.unop))
  exact Iso.isIso_hom
    ((X.isLimitMapTail t k).conePointsIsoOfNatIso (Y.isLimitTail k) (asIso (w.tailNat k)))

lemma isIso_head (l : ℝ) (h : ∀ k, IsIso (w.b k l)) : IsIso (w.head l) := by
  have : IsIso (w.headNat l) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (fun j => w.isIso_bIP (h j.unop))
  exact Iso.isIso_hom
    ((X.isColimitMapHead t l).coconePointsIsoOfNatIso (Y.isColimitHead l) (asIso (w.headNat l)))

lemma isIso_laur (h : ∀ k l, IsIso (w.b k l)) : IsIso w.laur := by
  have : IsIso w.tailsNat :=
    (NatTrans.isIso_iff_isIso_app _).mpr (fun j => w.isIso_tail _ (h j.unop))
  exact Iso.isIso_hom
    ((X.isColimitMapLaur t).coconePointsIsoOfNatIso Y.isColimitLaur (asIso w.tailsNat))

section Naturality

variable {X' : Band C} {Y' : Band D}
variable (w' : Weave t X' Y') (m : X ⟶ X') (n : Y ⟶ Y')

/-- Laurent naturality: it suffices to show band naturality at some
pair of test endpoints for each required input start and output end. -/
lemma laur_nat (h : ∀ k l', ∃ (k' l : ℝ) (a : m.Allows k k') (b : m.Allows l l')
    (c : n.Allows k k') (d : n.Allows l l'),
      t.base.map (m.app a b) ≫ w'.b k' l' = w.b k l ≫ n.app c d) :
    t.ip.map m.laurMap ≫ w'.laur = w.laur ≫ n.laurMap := by
  refine X.mapLaur_ext fun k => Y'.into_laur_ext (fun l' => ?_)
  obtain ⟨k',l,a,b,c,d,H⟩ := h k l'
  have hb :
      t.ip.map (IP.const.map (m.app a b)) ≫ w'.bIP k' l' =
        w.bIP k l ≫ IP.const.map (n.app c d) := by
    unfold bIP
    rw [t.baseIP.naturality_assoc, ← IP.const.map_comp, H,
        IP.const.map_comp, Category.assoc]
  simp only [Category.assoc]
  rw [w'.laur_headπ, ← t.ip.map_comp_assoc, ← t.ip.map_comp_assoc,
      Category.assoc, m.matrix a b, w.tailι_laur_assoc, n.matrix c d, w.tail_π_assoc,
      t.ip.map_comp_assoc, t.ip.map_comp_assoc, w'.headι_head, reassoc_of% hb]

lemma laur_nat_fits {f : Toll} (p : m.Fits f) (q : n.Fits f)
    (h : ∀ k l, t.base.map (m.app (p k) (p l)) ≫ w'.b _ _ =
      w.b k l ≫ n.app (q k) (q l)) :
    t.ip.map m.laurMap ≫ w'.laur = w.laur ≫ n.laurMap := by
  apply laur_nat
  intro k l'
  obtain ⟨l,hl⟩ := f.edge_high l'
  refine ⟨_,_, p k, p.allows hl, q k, q.allows hl, ?_⟩
  rw [← m.app_tr (p k) (p l) le_rfl hl, t.base.map_comp_assoc,
      w'.naturality, reassoc_of% (h k l), n.app_tr]

lemma tail_nat (h : t.ip.map m.laurMap ≫ w'.laur = w.laur ≫ n.laurMap)
    (a : m.Allows k k') (b : n.Allows k k') :
    t.ip.map (m.tailMap a) ≫ w'.tail k' = w.tail k ≫ n.tailMap b := by
  rw [← cancel_mono (Y'.tailι k'), Category.assoc, ← w'.tailι_laur,
      ← t.ip.map_comp_assoc, ← m.tailι_map, t.ip.map_comp_assoc, h,
      w.tailι_laur_assoc, n.tailι_map b, Category.assoc]

lemma head_nat (h : t.ip.map m.laurMap ≫ w'.laur = w.laur ≫ n.laurMap)
    (a : m.Allows l l') (b : n.Allows l l') :
    t.ip.map (m.headMap a) ≫ w'.head l' = w.head l ≫ n.headMap b := by
  rw [← cancel_epi (t.ip.map (X.headπ l)), ← t.ip.map_comp_assoc,
      ← m.map_headπ, t.ip.map_comp_assoc, ← w'.laur_headπ, reassoc_of% h,
      n.map_headπ b, w.laur_headπ_assoc]

end Naturality
end Weave
end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
