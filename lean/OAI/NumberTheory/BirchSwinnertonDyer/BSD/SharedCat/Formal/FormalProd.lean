module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalTotal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Interchange

/-!
# Composition of formal complexes of twists

Composition agrees with product of formal complexes. Reorientations of
cells preserving the weights induce natural isomorphisms. Thus operations
commute up to natural isomorphism (using the Koszul rule).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Formal

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {I J : Type*} [Preorder I] [Preorder J]
  (F : Formal I T) (G : Formal J T)
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

structure Change extends Cell.Change F.cell G.cell 0 where
  weight : ∀ i, F.weight i = G.weight (e i)

open HomologicalComplex

namespace Change

variable {F G} (u : F.Change G) (R : ChDiagram T C)

omit [IsOrderedAddMonoid T] in
lemma eq (t i) : t + F.weight i = t + G.weight (u.e i) := by rw [u.weight]

def onCorner (t) :
    (F.corners.obj R).obj t ≅ u.pull ((G.corners.obj R).obj t) :=
  NatIso.ofComponents (fun i => R.mapIso (eqToIso (u.eq t i))) (by
    intro i j f
    change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
    rw [← R.map_comp, ← R.map_comp]
    congr 1)

variable [Finite I] [Finite J]

def isoAt (t) : (F.act.obj R).obj t ≅ (G.act.obj R).obj t :=
  F.cell.totalFunctor.mapIso (u.onCorner R t) ≪≫ u.totalIso₀ _

@[reassoc]
lemma isoAt_π (t n q i) :
    (u.isoAt R t).hom.f n ≫ G.π R t n q (u.e i) =
    (u.sign i : ℤ) • (F.π R t n q i ≫ (R.map (eqToHom (u.eq t i))).f q) := by
  erw [isoAt, Iso.trans_hom, comp_f, Category.assoc, π]
  conv_lhs => rhs; erw [Cell.Change.totalIso₀_hom_totalπ]
  erw [Preadditive.comp_zsmul]
  exact congrArg ((u.sign i : ℤ) • ·)
    (F.cell.totalMap_totalπ (u.onCorner R t).hom n q i)

def onDiagram : F.act.obj R ≅ G.act.obj R :=
  NatIso.ofComponents (u.isoAt R) (by
    intro s t f
    ext n
    rw [comp_f, comp_f]
    apply π_ext; intro q j _
    obtain ⟨i,rfl⟩ := u.e.surjective j
    rw [Category.assoc, isoAt_π, Preadditive.comp_zsmul, map_π_assoc,
      Category.assoc, map_π, isoAt_π_assoc, Preadditive.zsmul_comp, Category.assoc,
      ← comp_f, ← comp_f, ← R.map_comp, ← R.map_comp]
    congr 4)

def iso : F.act (C := C) ≅ G.act :=
  NatIso.ofComponents (fun R => u.onDiagram R) (by
    intro R S a
    ext t n
    rw [NatTrans.comp_app, NatTrans.comp_app, comp_f, comp_f]
    apply π_ext; intro q j _
    obtain ⟨i,rfl⟩ := u.e.surjective j
    simp only [onDiagram, NatIso.ofComponents_hom_app]
    rw [Category.assoc, isoAt_π, Preadditive.comp_zsmul, act_map_π_assoc,
      Category.assoc, act_map_π, isoAt_π_assoc, Preadditive.zsmul_comp, Category.assoc,
      ← comp_f, ← comp_f, a.naturality])

@[reassoc]
lemma iso_π (t n q i) :
    ((u.iso.hom.app R).app t).f n ≫ G.π R t n q (u.e i) =
    (u.sign i : ℤ) • (F.π R t n q i ≫ (R.map (eqToHom (u.eq t i))).f q) :=
  isoAt_π ..

@[reassoc]
lemma incl_iso (p : F.Point) (p' : G.Point)
    (he : u.e p.base = p'.base) (hs : u.sign p.base = 1) :
    p.incl R ≫ u.iso.hom.app R = p'.incl R := by
  ext t n
  rw [NatTrans.comp_app, comp_f]
  apply π_ext; rintro _ j rfl
  obtain ⟨i,rfl⟩ := u.e.surjective j
  rw [Category.assoc, iso_π, Preadditive.comp_zsmul]
  obtain rfl | h := eq_or_ne i p.base
  · rw [hs, Units.val_one, one_smul]
    have hd : G.cell.deg (u.e p.base) = 0 := by rw [he,p'.deg]
    rw [hd, sub_zero, Point.incl_π_assoc, ← comp_f, ← R.map_comp]
    generalize hm : (eqToHom _ ≫ eqToHom _ : t ⟶ t + G.weight (u.e p.base)) = f
    clear hm
    revert f
    rw [he, Point.incl_π]
    intro f
    congr 2
    exact Subsingleton.elim _ _
  · rw [Point.incl_π_ne_assoc _ _ _ _ _ h, Point.incl_π_ne, zero_comp, smul_zero]
    rw [← he]; exact fun e => h (u.e.injective e)

end Change

/-- Product, corresponding to composition: act first by G then F. -/
def prod : Formal (CellProd I J) T where
  cell := F.cell.prod G.cell
  weight x := F.weight x.fst + G.weight x.snd
  mono := fun _ _ h => add_le_add (F.mono h.1) (G.mono h.2)

lemma prod_deg (x) : (F.prod G).cell.deg x = F.cell.deg x.fst + G.cell.deg x.snd := rfl

lemma prod_weight (x) : (F.prod G).weight x = F.weight x.fst + G.weight x.snd := rfl

def swap : (F.prod G).Change (G.prod F) where
  toChange := F.cell.prodSwap G.cell
  weight _ := add_comm _ _

variable {F G} in
def Point.prod (p : F.Point) (p' : G.Point) : (F.prod G).Point where
  base := ⟨p.base,p'.base⟩
  deg := by simp [prod_deg,p.deg,p'.deg]
  weight := by simp [prod_weight,p.weight,p'.weight]
  inc x := by simp [Formal.prod,Cell.prod_inc,p.inc,p'.inc]

lemma prod_eq (t i j) :
    t + F.weight i + G.weight j = t + (F.prod G).weight ⟨i,j⟩ :=
  add_assoc _ _ _

variable (R : ChDiagram T C)

abbrev iterCorner (t : T) : I ⥤ ChDiagram J C :=
  (F.corners.obj (G.corners.obj R)).obj t

def cornerIso (t) :
    F.iterCorner G R t ≅ CellProd.curry (((F.prod G).corners.obj R).obj t) :=
  NatIso.ofComponents
    (fun i => NatIso.ofComponents
      (fun j => R.mapIso (eqToIso (F.prod_eq G t i j))) (by
        intro j j' f
        change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
        rw [← R.map_comp, ← R.map_comp]; congr 1))
    (by
      intro i i' f
      rw [NatTrans.ext_iff]
      funext j
      change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
      rw [← R.map_comp, ← R.map_comp]; congr 1)

variable [Finite I] [Finite J]

abbrev iter := F.act.obj (G.act.obj R)

def iterπ (t n r i j) :
    ((F.iter G R).obj t).X n ⟶ (R.obj (t + F.weight i + G.weight j)).X r :=
  F.π _ t n (n - F.cell.deg i) i ≫ G.π R _ _ r j

lemma iterπ_ext (t) {n} {A : C} {a b : A ⟶ ((F.iter G R).obj t).X n}
    (h : ∀ r i j, n - F.cell.deg i - G.cell.deg j = r →
      a ≫ F.iterπ G R t n r i j = b ≫ F.iterπ G R t n r i j) :
    a = b := by
  apply π_ext; rintro _ i rfl; apply π_ext; intro r j hr
  rw [Category.assoc,Category.assoc]
  exact h r i j hr

@[reassoc]
lemma map_iterπ {s t : T} (f : s ⟶ t) (n r i j) :
    ((F.iter G R).map f).f n ≫ F.iterπ G R t n r i j =
    F.iterπ G R s n r i j ≫
      (R.map (homOfLE (add_le_add_left (add_le_add_left f.le _) _))).f r := by
  rw [iterπ, map_π_assoc, map_π, iterπ, Category.assoc]

variable {R} in
@[reassoc]
lemma act_map_iterπ {S : ChDiagram T C} (a : R ⟶ S) (t n r i j) :
    ((F.act.map (G.act.map a)).app t).f n ≫ F.iterπ G S t n r i j =
    F.iterπ G R t n r i j ≫ (a.app _).f r := by
  rw [iterπ, act_map_π_assoc, act_map_π, iterπ, Category.assoc]

def mulAt (t) : (F.iter G R).obj t ≅ ((F.prod G).act.obj R).obj t :=
  (F.cell.flattenTotal G.cell (F.cornerIso G R t) :)

@[reassoc]
lemma mulAt_π (t n r i j) :
    (F.mulAt G R t).hom.f n ≫ (F.prod G).π R t n r ⟨i,j⟩ =
      F.iterπ G R t n r i j ≫ (R.map (eqToHom (F.prod_eq G t i j))).f r :=
  F.cell.flattenTotal_totalπ G.cell (F.cornerIso G R t) n r i j

def mulIso : F.iter G R ≅ (F.prod G).act.obj R :=
  NatIso.ofComponents (F.mulAt G R) (by
    intro s t f
    ext n
    rw [comp_f, comp_f]
    apply π_ext; rintro r ⟨i,j⟩ _
    rw [Category.assoc, mulAt_π, map_iterπ_assoc,
      Category.assoc ((F.mulAt G R s).hom.f n), map_π,
      mulAt_π_assoc, ← comp_f, ← comp_f,
      ← R.map_comp, ← R.map_comp]
    congr 3)

@[reassoc]
lemma mulIso_π (t n r i j) :
    ((F.mulIso G R).hom.app t).f n ≫ (F.prod G).π R t n r ⟨i,j⟩ =
      F.iterπ G R t n r i j ≫ (R.map (eqToHom (F.prod_eq G t i j))).f r :=
  mulAt_π ..

variable {R} in
@[reassoc]
lemma mulIso_naturality {S : ChDiagram T C} (a : R ⟶ S) :
    F.act.map (G.act.map a) ≫ (F.mulIso G S).hom =
    (F.mulIso G R).hom ≫ (F.prod G).act.map a := by
  ext t n
  rw [NatTrans.comp_app, NatTrans.comp_app, comp_f, comp_f]
  apply π_ext; rintro r ⟨i,j⟩ _
  rw [Category.assoc, Category.assoc, mulIso_π, act_map_iterπ_assoc,
    act_map_π, mulIso_π_assoc, ← comp_f, ← comp_f, a.naturality]

def actProd : G.act (C := C) ⋙ F.act ≅ (F.prod G).act :=
  NatIso.ofComponents (fun R => F.mulIso G R) (fun a => F.mulIso_naturality G a)

namespace Point

variable {F} (p : F.Point)

@[reassoc]
lemma incl_iterπ (t n r j) :
    ((p.incl (G.act.obj R)).app t).f n ≫ F.iterπ G R t n r p.base j =
    G.π R t n r j ≫
      (R.map (eqToHom (congrArg (· + G.weight j) (p.eq t)))).f r := by
  rw [iterπ, p.deg, sub_zero, incl_π_assoc, map_π]
  congr 3

@[reassoc]
lemma incl_iterπ_ne (t n r) {i} (h : i ≠ p.base) (j) :
    ((p.incl (G.act.obj R)).app t).f n ≫ F.iterπ G R t n r i j = 0 := by
  rw [iterπ, incl_π_ne_assoc _ _ _ _ _ h, zero_comp]

variable {G} (p' : G.Point)

@[reassoc]
lemma incl_mulIso :
    p'.incl R ≫ p.incl (G.act.obj R) ≫ (F.mulIso G R).hom = (p.prod p').incl R := by
  ext t n
  rw [NatTrans.comp_app, NatTrans.comp_app, comp_f, comp_f]
  apply π_ext; rintro r ⟨i,j⟩ hr
  rw [Category.assoc, Category.assoc, mulIso_π]
  obtain rfl | h := eq_or_ne i p.base
  · rw [incl_iterπ_assoc]
    obtain rfl | h := eq_or_ne j p'.base
    · have : n = r := by
        rw [prod_deg,p.deg,p'.deg,add_zero,sub_zero] at hr
        exact hr
      clear hr
      subst r
      rw [incl_π_assoc]
      erw [incl_π (p.prod p'), ← comp_f, ← comp_f, ← R.map_comp, ← R.map_comp]
      congr 2
    · rw [incl_π_ne_assoc _ _ _ _ _ h, zero_comp, incl_π_ne]
      exact fun e => h (congrArg CellProd.snd e)
  · rw [incl_iterπ_ne_assoc _ _ _ _ _ _ h, zero_comp, comp_zero, incl_π_ne]
    exact fun e => h (congrArg CellProd.fst e)

end Point

def commuteIso : F.iter G R ≅ G.iter F R :=
  F.mulIso G R ≪≫ (F.swap G).iso.app R ≪≫ (G.mulIso F R).symm

@[reassoc]
lemma commuteIso_mulIso :
    (F.commuteIso G R).hom ≫ (G.mulIso F R).hom =
    (F.mulIso G R).hom ≫ (F.swap G).iso.hom.app R := by
  simp [commuteIso]

@[reassoc]
lemma commuteIso_π (t n r i j) :
    ((F.commuteIso G R).hom.app t).f n ≫ G.iterπ F R t n r j i =
    (F.cell.prodSign G.cell ⟨i,j⟩ : ℤ) • (F.iterπ G R t n r i j ≫
      (R.map (eqToHom (add_right_comm _ _ _))).f r) := by
  let e := R.mapIso (eqToIso (G.prod_eq F t j i))
  erw [← cancel_mono ((eval C _ r).mapIso e).hom]
  change _ ≫ (R.map (eqToHom (G.prod_eq F t j i))).f r =
    _ ≫ (R.map (eqToHom (G.prod_eq F t j i))).f r
  rw [Category.assoc, ← mulIso_π, ← Category.assoc, ← comp_f, ← NatTrans.comp_app,
    commuteIso_mulIso, NatTrans.comp_app, comp_f, Category.assoc]
  erw [Change.iso_π (F.swap G) R t n r ⟨i,j⟩, Preadditive.comp_zsmul,
    mulIso_π_assoc, Preadditive.zsmul_comp, Category.assoc (F.iterπ G R t n r i j), ← comp_f, ← comp_f,
    ← R.map_comp, ← R.map_comp]
  congr 4

/-- The operations commute. -/
def commute : G.act (C := C) ⋙ F.act ≅ F.act ⋙ G.act :=
  F.actProd G ≪≫ (F.swap G).iso ≪≫ (G.actProd F).symm

lemma commute_app : (F.commute G).app R = F.commuteIso G R := rfl

variable {F}
@[reassoc]
lemma Point.incl_commuteIso (p : F.Point) :
    p.incl (G.act.obj R) ≫ (F.commuteIso G R).hom =
    G.act.map (p.incl R) := by
  ext t n
  rw [NatTrans.comp_app,comp_f]
  apply iterπ_ext; intro r j i hr
  rw [Category.assoc,commuteIso_π,Preadditive.comp_zsmul]
  conv_rhs => rw [iterπ, act_map_π_assoc]
  obtain rfl | h := eq_or_ne i p.base
  · rw [p.deg,sub_zero] at hr
    subst r
    rw [Point.incl_iterπ_assoc,Point.incl_π]
    have hs : (F.cell.prodSign G.cell ⟨p.base,j⟩ : ℤ) = 1 := by simp [Cell.prodSign,p.deg]
    rw [hs,one_smul,← comp_f,← R.map_comp]
    congr 3
  · rw [Point.incl_iterπ_ne_assoc _ _ _ _ _ _ h, Point.incl_π_ne _ _ _ _ _ h]
    simp

variable (F)

@[reassoc]
lemma commuteIso_comp :
    (F.commuteIso G R).hom ≫ (G.commuteIso F R).hom = 𝟙 _ := by
  ext t n
  rw [NatTrans.comp_app, NatTrans.id_app, comp_f, id_f]
  apply iterπ_ext; intro r i j _
  rw [Category.assoc, commuteIso_π, Preadditive.comp_zsmul, commuteIso_π_assoc,
    Preadditive.zsmul_comp, Category.assoc, ← comp_f, ← R.map_comp,
    eqToHom_trans, eqToHom_refl, R.map_id, id_f, Category.comp_id, ← mul_smul,
    Cell.prodSign_swap, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul, Category.id_comp]

variable {G} in
@[reassoc]
lemma Point.map_incl_commuteIso (p : G.Point) :
    F.act.map (p.incl R) ≫ (F.commuteIso G R).hom = p.incl (F.act.obj R) := by
  rw [← Point.incl_commuteIso, Category.assoc, commuteIso_comp, Category.comp_id]

end Formal
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
