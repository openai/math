module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Flip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CellParts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Prod

/-!
# Cell product and box product

Combine cellwise identifications to a box product identification of
cochain complexes. The incidence signs of the product must match,
in the same order (or in reverse order if using `roll`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Preadditive HomologicalComplex

namespace BSD.SharedCat

variable {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

/-- Projections from a cell index set identified with a product. -/
structure SplitCell (I J K : Type*) [Preorder I] [Preorder J] [Preorder K] where
  i : K → I
  j : K → J
  bij : Function.Bijective (fun x => (i x, j x))
  le {x y : K} : x ≤ y ↔ i x ≤ i y ∧ j x ≤ j y

namespace SplitCell
variable (s : SplitCell I J K)

abbrev un (x : K) : CellProd I J := ⟨s.i x, s.j x⟩

lemma pair (i j) : ∃ x, s.i x = i ∧ s.j x = j := by
  obtain ⟨x,w⟩ := s.bij.2 (i,j)
  exact ⟨x, Prod.mk.inj w⟩

lemma ext {x y} (h : s.i x = s.i y) (k : s.j x = s.j y) : x = y :=
  s.bij.1 (Prod.ext h k)

def iMap {x y} (f : x ⟶ y) : s.i x ⟶ s.i y := homOfLE (s.le.mp f.le).1

def jMap {x y} (f : x ⟶ y) : s.j x ⟶ s.j y := homOfLE (s.le.mp f.le).2


abbrev flip : SplitCell J I K where
  i := s.j
  j := s.i
  bij := (Equiv.prodComm _ _).bijective.comp s.bij
  le := s.le.trans and_comm

structure Joined (c : Cell I) (d : Cell J) (e : Cell K) : Prop where
  deg (x) : e.deg x = c.deg (s.i x) + d.deg (s.j x)
  inc (x y) : e.inc x y = (c.prod d).inc (s.un x) (s.un y)

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Preadditive A] [Preadditive B] [Preadditive C]

/-- External product identification on cells. -/
structure Extern (F : BiAdd A B C) (X : I ⥤ A) (Y : J ⥤ B) (Z : K ⥤ C) where
  app (x) : F.obj (X.obj (s.i x)) (Y.obj (s.j x)) ≅ Z.obj x
  nat {x y} (f : x ⟶ y) :
    F.map (X.map (s.iMap f)) (Y.map (s.jMap f)) ≫ (app y).hom =
      (app x).hom ≫ Z.map f

attribute [reassoc] Extern.nat

namespace Extern
variable {s} {F : BiAdd A B C} {X : I ⥤ A} {Y : J ⥤ B} {Z : K ⥤ C}
  {c : Cell I} {d : Cell J} {e : Cell K}
  (g : s.Extern F X Y Z) (h : s.Joined c d e)

abbrev flip : s.flip.Extern F.flip Y X Z where
  app := g.app
  nat := g.nat

variable [Finite I] [Finite J] [Finite K]
  [HasFiniteBiproducts A] [HasFiniteBiproducts B] [HasFiniteBiproducts C]

variable [CochainLower (c.cochain X)] [CochainLower (d.cochain Y)]

def term (_h : s.Joined c d e) (n) :=
  (F.boxParts (c.cochain X) (d.cochain Y) n).desc (fun _ =>
    e.lift Z n (fun x _ => F.map (c.π X _ (s.i x)) (d.π Y _ (s.j x)) ≫ (g.app x).hom))

@[reassoc]
lemma term_π (p q n : ℤ) (z : p+q=n) (x) :
    F.boxι (c.cochain X) (d.cochain Y) p q n z ≫ g.term h n ≫ e.π Z n x =
      F.map (c.π X p (s.i x)) (d.π Y q (s.j x)) ≫ (g.app x).hom := by
  by_cases w : e.deg x = n
  · change (F.boxParts _ _ n).ι ⟨(p,q),z⟩ ≫ _ = _
    rw [term, Parts.ι_desc_assoc, e.lift_π Z _ _ w]
  rw [e.π_zero Z w, comp_zero, comp_zero]
  rw [h.deg] at w
  by_cases r : c.deg (s.i x) = p
  · rw [d.π_zero Y (by omega), BiAdd.map_zero₂, zero_comp]
  rw [c.π_zero X r, BiAdd.map_zero₁, zero_comp]

variable (F X Y)

def side (h : s.Joined c d e) (n) (x) (w : e.deg x=n) :=
  F.map (c.ι X _ (s.i x)) (d.ι Y _ (s.j x)) ≫
    F.boxι _ _ _ _ _ ((h.deg x).symm.trans w)

variable {F X Y}

omit [Finite K] [HasFiniteBiproducts A] [HasFiniteBiproducts B] [HasFiniteBiproducts C]
    [CochainLower (c.cochain X)] [CochainLower (d.cochain Y)] in
lemma side_ext [Finite K]
    [HasFiniteBiproducts A] [HasFiniteBiproducts B] [HasFiniteBiproducts C]
    [CochainLower (c.cochain X)] [CochainLower (d.cochain Y)]
    {n W} {a b : (F.box (c.cochain X) (d.cochain Y)).X n ⟶ W}
    (r : ∀ x w, side F X Y h n x w ≫ a = side F X Y h n x w ≫ b) : a = b := by
  apply BiAdd.boxι_ext
  intro p q z
  apply ((c.parts X p).map (F.right _)).ι_ext
  rintro ⟨i,rfl⟩
  apply ((d.parts Y q).map (F.left _)).ι_ext
  rintro ⟨j,rfl⟩
  change F.map (𝟙 _) (d.ι Y _ j) ≫ F.map (c.ι X _ i) (𝟙 _) ≫ _ =
    F.map (𝟙 _) (d.ι Y _ j) ≫ F.map (c.ι X _ i) (𝟙 _) ≫ _
  obtain ⟨x,rfl,rfl⟩ := s.pair i j
  simp only [BiAdd.comp_map_assoc, id_comp, comp_id]
  simpa only [side, assoc] using r x ((h.deg x).trans z)

@[reassoc]
lemma side_term (n) (x) (w : e.deg x=n) :
    side F X Y h n x w ≫ g.term h n =
      (g.app x).hom ≫ e.ι Z n x := by
  refine e.π_ext Z (fun y _ => ?_)
  simp only [side, assoc, term_π, BiAdd.comp_map_assoc]
  by_cases xy : x=y
  · subst y
    rw [c.ι_π X rfl, d.ι_π Y rfl, BiAdd.map_id, id_comp, e.ι_π Z w, comp_id]
  rw [e.ι_π_ne _ _ xy, comp_zero]
  by_cases v : s.i x = s.i y
  · rw [d.ι_π_ne _ _ (mt (s.ext v) xy), BiAdd.map_zero₂, zero_comp]
  rw [c.ι_π_ne _ _ v, BiAdd.map_zero₁, zero_comp]

def tIso (n) : (F.box (c.cochain X) (d.cochain Y)).X n ≅ (e.cochain Z).X n where
  hom := g.term h n
  inv := (e.parts Z n).desc (fun x => (g.app x).inv ≫ side F X Y h n x x.prop)
  hom_inv_id := by
    refine side_ext h (fun x w => ?_)
    rw [side_term_assoc, comp_id]
    change _ ≫ (e.parts Z n).ι ⟨x,w⟩ ≫ _ = _
    rw [Parts.ι_desc]
    exact Iso.hom_inv_id_assoc ..
  inv_hom_id := by
    refine (e.parts Z n).ι_ext ?_
    intro x
    rw [Parts.ι_desc_assoc, assoc, side_term, Iso.inv_hom_id_assoc, comp_id]
    rfl

omit [CochainLower (c.cochain X)] in
open Classical in
private lemma diag [CochainLower (c.cochain X)] (i i' : I) (ij : i ≤ i') :
    c.ι X (c.deg i) i ≫ c.π X _ i' =
      (if i=i' then (1:ℤ) else 0) • X.map (homOfLE ij) := by
  split
  · subst i'
    rw [c.ι_π _ rfl, one_smul]
    exact (X.map_id i).symm
  · rw [c.ι_π_ne _ _ (by assumption), zero_smul]

omit [CochainLower (c.cochain X)] in
private lemma off [CochainLower (c.cochain X)] (i i' : I) (ij : ¬i ≤ i') :
    c.ι X (c.deg i) i ≫ c.π X _ i' = 0 :=
  c.ι_π_ne _ _ (mt le_of_eq ij)

private lemma comm (n) :
    g.term h n ≫ (e.cochain Z).d n (n+1) =
      (F.box _ _).d n (n+1) ≫ g.term h _ := by
  refine side_ext h (fun x w => e.π_ext Z (fun y _ => ?_))
  rw [side_term_assoc, assoc, assoc, Cell.ι_d_π _ _ w]
  rw [side, assoc, assoc, assoc, BiAdd.boxι_d_assoc]
  simp only [add_comp, zsmul_comp, assoc, term_π, comp_add, comp_zsmul,
    BiAdd.comp_map_assoc, id_comp]
  rw [c.ι_d_π _ rfl, d.ι_d_π _ rfl]
  by_cases xy : x ≤ y
  · obtain ⟨p,q⟩ := s.le.mp xy
    rw [diag _ _ p, diag _ _ q, c.edge_of_le _ p, d.edge_of_le _ q, e.edge_of_le _ xy]
    have r : F.map (X.map (homOfLE p)) (Y.map (homOfLE q)) ≫ (g.app y).hom =
        (g.app x).hom ≫ Z.map (homOfLE xy) := g.nat _
    simp only [BiAdd.map_zsmul₁, BiAdd.map_zsmul₂, zsmul_comp, comp_zsmul, r,
      smul_smul, ← add_smul, h.inc, Cell.prod_inc, un]
    congr 1
    split_ifs <;> simp
  · rw [e.edge_zero _ (e.inc_eq_zero xy), comp_zero]
    by_cases p : s.i x ≤ s.i y
    · have q : ¬ s.j x ≤ s.j y := fun q => xy (s.le.mpr ⟨p,q⟩)
      rw [off _ _ q, d.edge_zero _ (d.inc_eq_zero q)]
      simp
    rw [off _ _ p, c.edge_zero _ (c.inc_eq_zero p)]
    simp

def box : F.box (c.cochain X) (d.cochain Y) ≅ e.cochain Z :=
  Hom.isoOfComponents (g.tIso h) (by rintro n _ rfl; exact g.comm h n)

@[reassoc]
lemma box_hom (p q n : ℤ) (z : p+q=n) (x) :
    F.boxι _ _ p q n z ≫ (g.box h).hom.f n ≫ e.π Z n x =
      F.map (c.π X p (s.i x)) (d.π Y q (s.j x)) ≫ (g.app x).hom :=
  g.term_π h ..

variable (hr : s.flip.Joined d c e)

/-- Box identification with reversed cell order. -/
def roll : F.box (c.cochain X) (d.cochain Y) ≅ e.cochain Z :=
  F.boxFlip .. ≪≫ g.flip.box hr

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma roll_hom (p q n : ℤ) (z : p+q=n) (x) :
    F.boxι _ _ p q n z ≫ (g.roll hr).hom.f n ≫ e.π Z n x =
      ((p*q).negOnePow : ℤ) •
        (F.map (c.π X p (s.i x)) (d.π Y q (s.j x)) ≫ (g.app x).hom) := by
  rw [roll, Iso.trans_hom, comp_f, assoc, BiAdd.boxι_flip_assoc,
    zsmul_comp, box_hom]
  rfl


@[reassoc]
lemma roll_nat {X' Y' Z'} [CochainLower (c.cochain X')] [CochainLower (d.cochain Y')]
    (g' : s.Extern F X' Y' Z') (a : X ⟶ X') (b : Y ⟶ Y') (f : Z ⟶ Z')
    (w : ∀ x, F.map (a.app (s.i x)) (b.app (s.j x)) ≫ (g'.app x).hom =
      (g.app x).hom ≫ f.app x) :
    F.boxMap (c.cochainMap a) (d.cochainMap b) ≫ (g'.roll hr).hom =
      (g.roll hr).hom ≫ e.cochainMap f := by
  ext n
  refine F.boxι_ext _ _ (fun p q z => e.π_ext _ (fun x _ => ?_))
  simp only [comp_f, assoc, Cell.cochainMap_π, BiAdd.boxι_map_assoc, roll_hom, comp_zsmul,
    BiAdd.comp_map_assoc]
  rw [← assoc _ _ (f.app _), ← assoc, roll_hom]
  rw [BiAdd.map_comp, assoc, w, zsmul_comp, assoc]

end Extern
end SplitCell
end BSD.SharedCat


namespace BSD.SharedCat.SplitCell.Extern

open BiAdd.Assoc

variable {A B C D E N : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* N]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive N]
  [HasFiniteBiproducts A] [HasFiniteBiproducts B] [HasFiniteBiproducts C]
  [HasFiniteBiproducts D] [HasFiniteBiproducts E] [HasFiniteBiproducts N]
  {F : BiAdd A B D} {G : BiAdd B C E} {H : BiAdd D C N} {K : BiAdd A E N}
  (σ : BiAdd.Assoc F G H K)
  {α β γ δ ε ι : Type*} [Preorder α] [Preorder β] [Preorder γ] [Preorder δ] [Preorder ε] [Preorder ι]
  [Finite α] [Finite β] [Finite γ] [Finite δ] [Finite ε] [Finite ι]
  {a : Cell α} {b : Cell β} {c : Cell γ} {d : Cell δ} {e : Cell ε} {t : Cell ι}
  {p : SplitCell α β δ} {q : SplitCell β γ ε} {r : SplitCell δ γ ι} {s : SplitCell α ε ι}
  {X : α ⥤ A} {Y : β ⥤ B} {Z : γ ⥤ C} {U : δ ⥤ D} {V : ε ⥤ E} {W : ι ⥤ N}
  [CochainLower (a.cochain X)] [CochainLower (b.cochain Y)] [CochainLower (c.cochain Z)]
  [CochainLower (d.cochain U)] [CochainLower (e.cochain V)]

lemma roll_assoc (h₁ : p.flip.Joined b a d) (h₂ : q.flip.Joined c b e)
    (h₃ : r.flip.Joined c d t) (h₄ : s.flip.Joined e a t)
    (w : p.Extern F X Y U) (x : q.Extern G Y Z V)
    (y : r.Extern H U Z W) (z : s.Extern K X V W)
    (cell : ∀ l i j k,
      H.map (F.map (a.π X i (p.i (r.i l))) (b.π Y j (p.j (r.i l)))) (c.π Z k (r.j l)) ≫
        H.map (w.app (r.i l)).hom (𝟙 _) ≫ (y.app l).hom =
        (σ.app _ _ _).hom ≫
          K.map (a.π X i (s.i l))
            (G.map (b.π Y j (q.i (s.j l))) (c.π Z k (q.j (s.j l)))) ≫
          K.map (𝟙 _) (x.app (s.j l)).hom ≫ (z.app l).hom) :
    H.boxMap (w.roll h₁).hom (𝟙 _) ≫ (y.roll h₃).hom =
      (σ.box _ _ _).hom ≫ K.boxMap (𝟙 _) (x.roll h₂).hom ≫ (z.roll h₄).hom := by
  ext n
  refine ιL_ext _ _ _ _ _ (fun i j k eq => t.π_ext _ (fun l _ => ?_))
  simp only [comp_f, assoc, ιL_box_assoc]
  rw [ιL_def _ _ _ _ _ i j k n _ eq rfl, ιR_def _ _ _ _ _ i j k n _ eq rfl]
  simp only [assoc, BiAdd.boxι_map_assoc, id_f, roll_hom,
    comp_zsmul, BiAdd.comp_map_assoc, id_comp, BiAdd.map_zsmul₁, BiAdd.map_zsmul₂,
    zsmul_comp, smul_smul]
  simp only [← Units.val_mul, ← Int.negOnePow_add]
  rw [show (i+j)*k+i*j=i*(j+k)+j*k by rw [add_mul,mul_add]; abel]
  congr 1
  simpa only [BiAdd.comp_map_assoc, comp_id] using cell l i j k

end BSD.SharedCat.SplitCell.Extern

end OAI.NumberTheory.BirchSwinnertonDyer
