module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HDefs

/-!
# Cohomology functor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B C : Box X} {i : ℤ} {u : A.raw B} {x : X.Pt}

/-! ## Homotopy -/

theorem cycle_apply (hu : (A.raw B).Cycle u) {a} (ha : (A.stalk x).Cycle a) :
    (B.stalk x).Cycle (u x a) :=
  (germ x).uncurry.cycle hu ha

def kHmap : (A.raw B).H.Hom (A.H.raw B.H) :=
  raw.assemble (fun x ↦ (germ x).uncurry.H.curry) (by
    intro f
    induction f using DG.H_induction with
    | cl u hu =>
      refine H.passes (u := fun x ↦ (germ x).uncurry.H.curry ((A.raw B).cl u hu))
        (B := B.H) ?_
      intro Y f t ht h
      exact ((u.gl ht).cl (fun y ↦ cycle_apply hu (h y))).congr
        (fun _ ↦ ((germ _).uncurry.H_cl ..).symm))

theorem kHmap_cl_cl (hu : (A.raw B).Cycle u) (a) (ha : (A.stalk x).Cycle a) :
    kHmap ((A.raw B).cl u hu) x ((A.stalk x).cl a ha) =
      (B.stalk x).cl (u x a) (cycle_apply hu ha) :=
  (germ x).uncurry.H_cl ..

theorem RawMap.Closed.kHmap_cl (cu : u.Closed i) (x a) :
    kHmap ((A.raw B).cl u cu.cyc) x a = (cu.hom x).H a := by
  obtain ⟨_,_,rfl⟩ := (A.stalk x).exists_cl a
  rw [kHmap_cl_cl,DG.Hom.H_cl]
  rfl

theorem kHmap_kid (A : Box X) : kHmap (kid A) = rid A.H := by
  refine raw.ext' fun x a ↦ ?_
  obtain ⟨_,_,rfl⟩ := (A.stalk x).exists_cl a
  rw [kid,kHmap_cl_cl]
  rfl

theorem kHmap_kcomp (g : (B.raw C).H) (f : (A.raw B).H) :
    kHmap (kcomp g f) = (kHmap g).comp (kHmap f) := by
  refine raw.ext' fun x a ↦ ?_
  obtain ⟨_,_,rfl⟩ := DG.exists_cl _ f
  obtain ⟨_,_,rfl⟩ := DG.exists_cl _ g
  obtain ⟨_,_,rfl⟩ := (A.stalk x).exists_cl a
  rw [raw.comp_apply,DG.iHom.comp_apply,kcomp_cl,kHmap_cl_cl,kHmap_cl_cl,kHmap_cl_cl]
  rfl

def Hloc (X : Land) : Localize X where
  target A B := A.H.raw B.H
  mul := mulPair
  assoc _ _ _ := rfl
  entry := kHmap
  entry_comp := kHmap_kcomp

theorem Hgood (B : Box X) : (Hloc X).Good B := by
  intro A
  have bij : (kHmap B.kembed).Bij := fun x ↦ by
    have e : ⇑(kHmap B.kembed x) = (B.closed_embed.hom x).H :=
      funext (B.closed_embed.kHmap_cl x)
    rw [e]
    exact (B.qi_embed.bij x).bijective
  obtain ⟨v,h,h'⟩ := bij.exists_inv (kHmap.deg₀ (deg_kembed B))
  change Function.Bijective (fun t : A.H.raw B.H ↦ (kHmap B.kembed).comp t)
  refine Function.bijective_iff_has_inverse.mpr ⟨fun t ↦ v.comp t, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact congrArg (fun u ↦ u.comp t) h'
  · exact congrArg (fun u ↦ u.comp t) h

/-! ## Derived -/

def HmapHom : (A.D B).Hom (A.H.raw B.H) := (Hloc X).extend

/-- Map on cohomology. -/
def Hmap : (A ⟶ B) →+ (A.H.raw B.H) := HmapHom.toAddMonoidHom

variable {f : A ⟶ B}

@[simp] theorem HmapHom_apply (f : A ⟶ B) : HmapHom f = Hmap f := rfl

theorem Hmap_toD (f : (A.raw B).H) : Hmap (toD f) = kHmap f :=
  (Hloc X).extend_toD (Hgood _) f

theorem Hmap_dcl_cl (hu : (A.raw B).Cycle u) (a) (ha : (A.stalk x).Cycle a) :
    Hmap (dcl u) x ((A.stalk x).cl a ha) = (B.stalk x).cl (u x a) (cycle_apply hu ha) := by
  rw [← toD_cl hu,Hmap_toD,kHmap_cl_cl]

theorem RawMap.Closed.Hmap_dcl (cu : u.Closed i) (x a) :
    Hmap (dcl u) x a = (cu.hom x).H a := by
  rw [← toD_cl cu.cyc,Hmap_toD,cu.kHmap_cl]

@[simp] theorem Hmap_id (A : Box X) : Hmap (𝟙 A) = rid A.H := by
  rw [← toD_kid,Hmap_toD,kHmap_kid]

@[simp] theorem Hmap_comp (f : A ⟶ B) (g : B ⟶ C) :
    Hmap (f ≫ g) = (Hmap g).comp (Hmap f) :=
  (Hloc X).extend_comp (Hgood _) (Hgood _) f g

theorem Hmap_comp_apply (f : A ⟶ B) (g : B ⟶ C) (x a) :
    Hmap (f ≫ g) x a = Hmap g x (Hmap f x a) := by simp

theorem Deg.deg_Hmap (df : Deg i f) : (A.H.raw B.H).Deg i (Hmap f) :=
  HmapHom.deg₀ df

theorem Deg.closed_Hmap (df : Deg i f) : (Hmap f).Closed i :=
  ⟨df.deg_Hmap, cycle_H_raw _⟩

@[simp] theorem part_Hmap (f : A ⟶ B) (i) :
    (A.H.raw B.H).part i (Hmap f) = Hmap (part i f) :=
  HmapHom.graded.part ..

@[simp] theorem odd_Hmap (f : A ⟶ B) :
    (A.H.raw B.H).odd (Hmap f) = Hmap (odd f) :=
  HmapHom.graded.odd ..

@[simp] theorem par_Hmap (f : A ⟶ B) (i) :
    (A.H.raw B.H).par i (Hmap f) = Hmap (par i f) :=
  HmapHom.graded.par ..

@[reassoc] theorem dcl_reqTo (h : A = B) :
    dcl (reqTo h) = eqToHom h := by
  subst B; simp

@[reassoc] theorem dcl_rebase {f g : Y ⟶ X} (h : f = g) :
    dcl (rebase h A) = reindex h A :=
  dcl_reqTo _

theorem Hmap_eqToHom (h : A = B) :
    Hmap (eqToHom h) = reqTo (congrArg H h) := by
  subst B; simp

theorem Hmap_reindex {f g : Y ⟶ X} (h : f = g) :
    Hmap (reindex h A) = rebase h A.H :=
  Hmap_eqToHom _

@[simp] theorem Hmap_inv_Hmap (f : A ⟶ B) [IsIso f] :
    (Hmap (inv f)).comp (Hmap f) = rid A.H := by
  rw [← Hmap_comp,IsIso.hom_inv_id,Hmap_id]

@[simp] theorem Hmap_Hmap_inv (f : A ⟶ B) [IsIso f] :
    (Hmap f).comp (Hmap (inv f)) = rid B.H := by
  rw [← Hmap_comp,IsIso.inv_hom_id,Hmap_id]

@[simp] theorem Hmap_inv_Hmap_apply (f : A ⟶ B) [IsIso f] (x a) :
    Hmap (inv f) x (Hmap f x a) = a := by
  rw [← Hmap_comp_apply,IsIso.hom_inv_id,Hmap_id]; rfl

@[simp] theorem Hmap_Hmap_inv_apply (f : A ⟶ B) [IsIso f] (x a) :
    Hmap f x (Hmap (inv f) x a) = a := by
  rw [← Hmap_comp_apply,IsIso.inv_hom_id,Hmap_id]; rfl

theorem bij_Hmap (f : A ⟶ B) [IsIso f] : (Hmap f).Bij :=
  RawMap.bij_of_inv _ (Hmap_Hmap_inv f) (Hmap_inv_Hmap f)

theorem RawMap.Closed.qi_of_Hmap (cu : u.Closed i) (h : (Hmap (dcl u)).Bij) : u.QI i :=
  ⟨cu, fun x ↦ by
    rw [DG.Hom.QI,← show _ = _ from funext (cu.Hmap_dcl x)]
    exact h x⟩

theorem RawMap.Closed.qi_iff (cu : u.Closed i) :
    u.QI i ↔ IsIso (dcl u) :=
  ⟨RawMap.QI.iso, fun _ ↦ cu.qi_of_Hmap (bij_Hmap _)⟩

theorem Deg.iso_of_Hmap (df : Deg i f) (h : (Hmap f).Bij) : IsIso f := by
  obtain ⟨u,cu,e⟩ := df.exists_rep
  have := (cu.qi_of_Hmap (by rw [e,Hmap_comp]; exact (bij_Hmap _).comp h)).iso
  rw [(IsIso.eq_comp_inv _).mpr e.symm]
  infer_instance

theorem Deg.iso_iff (df : Deg i f) : IsIso f ↔ (Hmap f).Bij :=
  ⟨fun _ ↦ bij_Hmap _, df.iso_of_Hmap⟩

private theorem Hmap_pb_dcl (p : Y ⟶ X) (hu : (A.raw B).Cycle u) :
    Hmap (pb p (dcl u)) = rp p (Hmap (dcl u)) := by
  refine raw.ext' fun y a ↦ ?_
  obtain ⟨b, hb, rfl⟩ := (A.stalk (p y)).exists_cl a
  rw [pb_dcl _ hu]
  exact (Hmap_dcl_cl (x := y) ((rp p).cycle hu) b hb).trans
    (Hmap_dcl_cl (x := p y) hu b hb).symm

theorem Hmap_pb (p : Y ⟶ X) (f : A ⟶ B) :
    Hmap (pb p f) = rp p (Hmap f) := by
  obtain ⟨u,hu,e⟩ := exists_rep f
  apply (bij_Hmap (pb p (dcl B.embed))).monic.cancel
  rw [← Hmap_comp,← pb_comp,← e,Hmap_pb_dcl p hu,Hmap_pb_dcl p B.closed_embed.cyc,
    e,Hmap_comp]
  rfl

theorem Hmap_pb_apply (p : Y ⟶ X) (f : A ⟶ B) (y) :
    Hmap (pb p f) y = Hmap f (p y) := by
  rw [Hmap_pb]
  exact rp_apply p (Hmap f) y

/-- Homogeneous map on stalk cohomology. -/
def Deg.hAt (df : Deg i f) (x : X.Pt) : (A.stalk x).H.Hom (B.stalk x).H i :=
  df.closed_Hmap.hom x

@[simp] theorem Deg.hAt_apply (df : Deg i f) (x a) :
    df.hAt x a = Hmap f x a := rfl

theorem Deg.bij_hAt (df : Deg i f) [IsIso f] (x) :
    Function.Bijective (df.hAt x) :=
  bij_Hmap f x

theorem RawMap.Closed.hAt_dcl (cu : u.Closed i) (x) :
    cu.deg_dcl.hAt x = (cu.hom x).H :=
  DG.Hom.ext (cu.Hmap_dcl x)

/-- The action on stalk cohomology. -/
def HPair (A B : Box X) (x : X.Pt) : (A.D B).Pair (A.stalk x).H (B.stalk x).H :=
  ((germ x).comp HmapHom).uncurry

@[simp] theorem HPair_apply (f : A ⟶ B) (x a) :
    HPair A B x f a = Hmap f x a := rfl

namespace RawZeroD

theorem Hmap_dcl_classIso (h : A.RawZeroD) (g : B.RawZeroD) (u : A.raw B) :
    (Hmap (dcl u)).comp h.classIso = g.classIso.comp u :=
  raw.ext' fun x a ↦ Hmap_dcl_cl (h.cycle_raw g u) a (h x a)

theorem unclass_Hmap_dcl (h : A.RawZeroD) (g : B.RawZeroD) (u : A.raw B) :
    g.unclass.comp (Hmap (dcl u)) = u.comp h.unclass := by
  apply h.bij_classIso.epic.cancel
  rw [raw.comp_assoc,h.Hmap_dcl_classIso g,← raw.comp_assoc,g.unclass_comp_classIso,
    raw.rid_comp,raw.comp_assoc,h.unclass_comp_classIso,raw.comp_rid]

/-- Raw shadow of derived arrows between zero-differential boxes. -/
def shadowHom (h : A.RawZeroD) (g : B.RawZeroD) : (A.D B).Hom (A.raw B) :=
  g.closed_unclass.post.comp (h.closed_classIso.pre.comp HmapHom)

def shadow (h : A.RawZeroD) (g : B.RawZeroD) : (A ⟶ B) →+ A.raw B :=
  (h.shadowHom g).toAddMonoidHom

variable (h : A.RawZeroD) (g : B.RawZeroD) (k : C.RawZeroD)

@[simp] theorem shadowHom_apply (f : A ⟶ B) :
    h.shadowHom g f = h.shadow g f := rfl

theorem shadow_eq (f : A ⟶ B) :
    h.shadow g f = g.unclass.comp ((Hmap f).comp h.classIso) := rfl

theorem classIso_shadow (f : A ⟶ B) :
    g.classIso.comp (h.shadow g f) = (Hmap f).comp h.classIso := by
  rw [shadow_eq,← raw.comp_assoc,g.classIso_comp_unclass,raw.rid_comp]

@[simp] theorem shadow_dcl (u : A.raw B) :
    h.shadow g (dcl u) = u := by
  apply g.bij_classIso.monic.cancel
  rw [classIso_shadow,h.Hmap_dcl_classIso g]

@[simp] theorem Hmap_dcl_shadow (f : A ⟶ B) :
    Hmap (dcl (h.shadow g f)) = Hmap f := by
  apply h.bij_classIso.epic.cancel
  rw [h.Hmap_dcl_classIso g,classIso_shadow]

theorem injective_dcl (h : A.RawZeroD) (g : B.RawZeroD) :
    Function.Injective (dcl (A:=A) (B:=B)) :=
  Function.LeftInverse.injective (h.shadow_dcl g)

@[simp] theorem shadow_id : h.shadow h (𝟙 A) = rid A := by
  rw [← dcl_rid,shadow_dcl]

theorem shadow_comp (f : A ⟶ B) (f' : B ⟶ C) :
    h.shadow k (f ≫ f') = (g.shadow k f').comp (h.shadow g f) := by
  apply k.bij_classIso.monic.cancel
  rw [classIso_shadow,← raw.comp_assoc,classIso_shadow,raw.comp_assoc,classIso_shadow,Hmap_comp]
  rfl

theorem closed_shadow (df : Deg i f) : (h.shadow g f).Closed i :=
  ⟨(h.shadowHom g).deg₀ df, h.cycle_raw g _⟩

end RawZeroD

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
