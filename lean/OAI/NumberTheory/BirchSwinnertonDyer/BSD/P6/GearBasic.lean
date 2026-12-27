module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Frame

/-!
# Positive gear

A gear is a scheme with an explicit complex and frame.
For type efficiency, we take both the scheme and complex as *parameters*.
Thus 'Gear' is simply an alias to `Frame` (in sample grading).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6

variable {I G : Type} [LinearOrder I] [Group G]
  {p q r : Aster I G → Prop}
  {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

/-- A frame for a sample's complex. -/
abbrev Gear (X : Subtype p ⥤ C) (A : Sample p) (K : CochainComplex C ℤ) :=
  (simplex A.block).Frame (A.stars ⋙ X) K

namespace Gear

variable {X : Subtype p ⥤ C}
  {A B Ω : Sample p} {K L M : CochainComplex C ℤ}
  (a : Gear X A K) (b : Gear X B L) (c : Gear X Ω M)


/-- An identification of systems after relaxing the star domain and
changing categories. -/
structure Move (h : p ≤ q) (F : C ⥤ D) (X : Subtype p ⥤ C) (Y : Subtype q ⥤ D) where
  iso : X ⋙ F ≅ (restrict h).obj Y

variable {h : p ≤ q} {h' : q ≤ r}
  {F : C ⥤ D} {U : D ⥤ E}
  {Y : Subtype q ⥤ D} {Z : Subtype r ⥤ E}

namespace Move

variable (f : Move h F X Y) (g : Move h' U Y Z)

def refl (X : Subtype p ⥤ C) : Move le_rfl (𝟭 C) X X := ⟨.refl X⟩

def trans : Move (h.trans h') (F ⋙ U) X Z where
  iso := (Functor.isoWhiskerRight f.iso U) ≪≫ ((restrict h).mapIso g.iso)

def faces (A : Sample p) :
    (A.stars ⋙ X) ⋙ F ≅ (A.relax h).stars ⋙ Y :=
  Functor.isoWhiskerLeft A.stars f.iso

variable [F.Additive] [U.Additive]

/-- Transport gear. -/
def push (a : Gear X A K) :
    Gear Y (A.relax h) ((F.mapHomologicalComplex _).obj K) :=
  (a.map F).change (f.faces A)

lemma push_π (a : Gear X A K) (n i) :
    (f.push a).π n i = F.map (a.π n i) ≫ f.iso.hom.app (A.stars.obj i) := rfl

lemma push_ι (a : Gear X A K) (n i) :
    (f.push a).ι n i = f.iso.inv.app (A.stars.obj i) ≫ F.map (a.ι n i) := rfl

lemma refl_push : (refl X).push a = a := by
  apply Cell.Frame.ext; intro n i _
  exact Category.comp_id _

lemma trans_push (a : Gear X A K) :
    (f.trans g).push a = g.push (f.push a) := by
  apply Cell.Frame.ext; intro n i _
  exact ((U.map_comp (F.map (a.π n i)) (f.iso.hom.app (A.stars.obj i))) =≫
    g.iso.hom.app ((A.relax h).stars.obj i)).trans (Category.assoc ..) |>.symm

end Move

section

variable [HasFiniteBiproducts C]

/-- Comparison to the sample tower complex. -/
abbrev iso : K ≅ (Sample.tower 0 X).obj A := a.comparison

@[reassoc]
lemma iso_hom_π (n i) :
    a.iso.hom.f n ≫ A.π 0 X n i = a.π n i := a.comparison_hom_π ..

@[reassoc]
lemma iso_inv_π (n i) :
    a.iso.inv.f n ≫ a.π n i = A.π 0 X n i := a.comparison_inv_π ..

/-- Gear restriction along samples. -/
def res (s : A ⟶ B) : K ⟶ L :=
  a.iso.hom ≫ (Sample.tower 0 X).map s ≫ b.iso.inv

lemma res_id : a.res a (𝟙 _) = 𝟙 _ := by simp [res]

lemma res_comp (s : A ⟶ B) (t : B ⟶ Ω) :
    a.res c (s ≫ t) = a.res b s ≫ b.res c t := by
  simp [res]

@[reassoc]
lemma res_π (s : A ⟶ B) (n i) :
    (a.res b s).f n ≫ b.π n i =
      a.π n (liftFace (Sample.arrow s.le).sub i) ≫ X.map (homOfLE ((Sample.arrow s.le).le i)) := by
  unfold res
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, iso_inv_π, Sample.tower_map_π, iso_hom_π_assoc]


lemma Move.push_res [HasFiniteBiproducts D] [F.Additive]
    (f : Move h F X Y) (a : Gear X A K) (b : Gear X B L) (s : A ⟶ B) :
    (f.push a).res (f.push b) ((Sample.enlarge h).map s) =
      (F.mapHomologicalComplex _).map (a.res b s) := by
  ext n
  apply (f.push b).π_ext; intro i _
  let j := liftFace (Sample.arrow s.le).sub i
  let t := homOfLE ((Sample.arrow s.le).le i)
  erw [res_π, f.push_π a, f.push_π b]
  change (F.map (a.π n j) ≫ f.iso.hom.app _) ≫ ((restrict h).obj Y).map t =
    F.map ((a.res b s).f n) ≫ F.map (b.π n i) ≫ f.iso.hom.app _
  erw [Category.assoc, ← f.iso.hom.naturality, ← F.map_comp_assoc, ← F.map_comp_assoc, res_π]

/-- A canonical gear, with the tower object itself as complex. -/
def canonical (X : Subtype p ⥤ C) (A : Sample p) :
    Gear X A ((Sample.tower 0 X).obj A) :=
  Cell.Frame.canonical _ _

end

section

variable (a' : Gear X A L)

/-- Two frames on the same sample: unique alignment. -/
def align : K ≅ L := a.routeIso a' (Iso.refl _)

@[reassoc]
lemma align_hom_π (n i) : (a.align a').hom.f n ≫ a'.π n i = a.π n i :=
  (a.route_π a' (𝟙 _) n i).trans (Category.comp_id _)

@[reassoc]
lemma align_inv_π (n i) : (a.align a').inv.f n ≫ a.π n i = a'.π n i := a'.align_hom_π a n i

@[reassoc]
lemma ι_align_hom (n i) : a.ι n i ≫ (a.align a').hom.f n = a'.ι n i :=
  (a.ι_route a' (𝟙 _) n i).trans (Category.id_comp _)

@[reassoc]
lemma ι_align_inv (n i) : a'.ι n i ≫ (a.align a').inv.f n = a.ι n i := a'.ι_align_hom a n i

lemma align_hom_eq (f : K ⟶ L) (hf : ∀ n i, f.f n ≫ a'.π n i = a.π n i) :
    (a.align a').hom = f := by
  ext n; exact a'.π_ext (fun i _ => by rw [align_hom_π,hf])

@[simp] lemma align_refl_hom : (a.align a).hom = 𝟙 _ := a.route_id
@[simp] lemma align_refl_inv : (a.align a).inv = 𝟙 _ := a.align_refl_hom


@[reassoc]
lemma align_trans (a'' : Gear X A M) :
    (a.align a').hom ≫ (a'.align a'').hom = (a.align a'').hom := by
  symm
  apply align_hom_eq
  intro n i
  rw [HomologicalComplex.comp_f, Category.assoc, align_hom_π, align_hom_π]

lemma align_swap : (a.align a').inv = (a'.align a).hom := rfl

lemma res_refl [HasFiniteBiproducts C] :
    a.res a' (𝟙 _) = (a.align a').hom := by
  symm
  apply align_hom_eq
  intro n i
  erw [res_π]
  change a.π n i ≫ X.map (𝟙 _) = _
  erw [X.map_id, Category.comp_id]

lemma Move.push_align [F.Additive] (f : Move h F X Y) (a : Gear X A K) (a' : Gear X A L) :
    ((f.push a).align (f.push a')).hom =
      (F.mapHomologicalComplex _).map (a.align a').hom := by
  apply align_hom_eq
  intro n i
  change F.map _ ≫ F.map _ ≫ _ = F.map _ ≫ _
  erw [← F.map_comp_assoc, align_hom_π]

lemma align_del [FDel C] (ha : a.Quick) (ha' : a'.Quick) (n) :
    Del 0 ((a.align a').hom.f n) :=
  ha'.to_iff.mpr (fun i => by rw [align_hom_π]; exact ha.π ..)

end

namespace Move

section

variable {F' : C ⥤ D}

def Compatible (f : Move h F X Y) (g : Move h F' X Y) (η : F ⟶ F') : Prop :=
  ∀ i, η.app (X.obj i) ≫ g.iso.hom.app i = f.iso.hom.app i

lemma Compatible.align [F.Additive] [F'.Additive] {f : Move h F X Y} {g : Move h F' X Y}
    {η : F ⟶ F'} (e : f.Compatible g η) (a : Gear X A K) :
    ((f.push a).align (g.push a)).hom = (η.mapHomologicalComplex _).app K := by
  apply align_hom_eq
  intro n i
  change η.app _ ≫ F'.map _ ≫ _ = _
  erw [← η.naturality_assoc, e]; rfl

end

variable [FDel D] [FDel E]

structure Quick (f : Move h F X Y) : Prop where
  hom (i) : Del 0 (f.iso.hom.app i)
  inv (i) : Del 0 (f.iso.inv.app i)

omit [LinearOrder I] [Preadditive C] in
lemma Quick.trans [PreservesDel U] {f : Move h F X Y} {g : Move h' U Y Z}
    (hf : f.Quick) (hg : g.Quick) : (f.trans g).Quick :=
  ⟨fun _ => ((hf.hom _).map U).comp_zero (hg.hom _),
    fun _ => (hg.inv _).comp_zero ((hf.inv _).map U)⟩

lemma Quick.push [FDel C] [PreservesDel F] [F.Additive] {f : Move h F X Y}
    (hf : f.Quick) {a : Gear X A K} (ha : a.Quick) : (f.push a).Quick :=
  (ha.map F).change (f.faces A) (fun _ => hf.hom _) (fun _ => hf.inv _)

end Move
end Gear
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
