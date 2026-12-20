module
public import OAI.NumberTheory.BSD.C10.Stage.Cover

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10

open Function

universe u v

variable {G : Type u} {P : Palette.{u,v}}

/-! ## Heterogeneous direct sums -/


lemma Decomp.sigmaMk {I : Type} {A : I → Type} :
    Decomp (fun i => (Embedding.sigmaMk i : A i ↪ Σ j, A j)) :=
  ⟨fun _ _ _ _ e => congrArg Sigma.fst e, fun x => ⟨x.1, x.2, rfl⟩⟩

namespace Listd

@[implicit_reducible] def sigma (I : Idx) (C : I → Listd G) : Listd G where
  ix := I.sigma (fun i => (C i).ix)
  g := fun x => (C x.1).g x.2

def inc (I : Idx) (C : I → Listd G) (i : I) : (C i).Hom (sigma I C) where
  emb := Embedding.sigmaMk (β := fun j => (C j).ix) i
  g _ := rfl

@[simp] lemma inc_emb (I : Idx) (C : I → Listd G) (i : I) :
    (inc I C i).emb = Embedding.sigmaMk (β := fun j => (C j).ix) i := rfl

end Listd

namespace Pack

@[implicit_reducible] def sigma (I : Idx) (C : I → Pack P) : Pack P where
  aux := Listd.sigma _ (fun i => (C i).aux)
  ord := Listd.sigma _ (fun i => (C i).ord)

def inc (I : Idx) (C : I → Pack P) (i : I) : (C i).Hom (sigma I C) where
  aux := Listd.inc I (fun j => (C j).aux) i
  ord := Listd.inc I (fun j => (C j).ord) i

variable (I : Idx) (C : I → Pack P)

@[simp] lemma inc_aux (i : I) :
    (inc I C i).aux = Listd.inc I (fun j => (C j).aux) i := rfl

@[simp] lemma inc_ord (i : I) :
    (inc I C i).ord = Listd.inc I (fun j => (C j).ord) i := rfl

lemma cover_inc : Cover (inc I C) :=
  ⟨Decomp.sigmaMk, Decomp.sigmaMk⟩

end Pack

namespace Config

@[implicit_reducible] def sigma (I : Idx) (C : I → Config P) : Config P where
  toPack := Pack.sigma I (fun i => (C i).toPack)
  A := I.sigma (fun i => (C i).A)
  auxEmb x := ((C x.1).auxEmb x.2).trans (Embedding.sigmaMk (β := fun j => (C j).A) x.1)
  ordEmb x := ((C x.1).ordEmb x.2).trans (Embedding.sigmaMk (β := fun j => (C j).A) x.1)

def inc (I : Idx) (C : I → Config P) (i : I) : (C i).Hom (sigma I C) where
  pack := Pack.inc I (fun j => (C j).toPack) i
  anc := Embedding.sigmaMk (β := fun j => (C j).A) i
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl

variable (I : Idx) (C : I → Config P)

@[simp] lemma inc_pack (i : I) :
    (inc I C i).pack = Pack.inc I (fun j => (C j).toPack) i := rfl

@[simp] lemma inc_anc (i : I) :
    (inc I C i).anc = Embedding.sigmaMk (β := fun j => (C j).A) i := rfl

lemma cover_inc : Cover (inc I C) :=
  ⟨Pack.cover_inc .., Decomp.sigmaMk⟩

end Config

/-! ## Powers -/

variable {I J K : Idx}

lemma Decomp.sectR {I A : Type} : Decomp (fun i : I => Embedding.sectR i A) :=
  ⟨fun _ _ _ _ e => congrArg Prod.fst e, fun x => ⟨x.1, x.2, rfl⟩⟩

namespace Listd

@[implicit_reducible] def pow (C : Listd G) (I : Idx) : Listd G where
  ix := I.prod C.ix
  g := fun x => C.g x.2

def single (C : Listd G) (I : Idx) (i : I) : C.Hom (C.pow I) where
  emb := Embedding.sectR i _
  g _ := rfl

def inj (C : Listd G) (I J : Idx) (e : I ↪ J) : (C.pow I).Hom (C.pow J) where
  emb := e.prodMap (.refl C.ix)
  g _ := rfl

def Hom.pow {C D : Listd G} (f : C.Hom D) (I : Idx) : (C.pow I).Hom (D.pow I) where
  emb := (Embedding.refl I).prodMap f.emb
  g x := f.g x.2

@[simp] lemma single_emb (C : Listd G) (i : I) :
    (C.single I i).emb = Embedding.sectR i _ := rfl

@[simp] lemma inj_emb (C : Listd G) (e : I ↪ J) :
    (C.inj I J e).emb = e.prodMap (.refl C.ix) := rfl

@[simp] lemma Hom.pow_emb {C D : Listd G} (f : C.Hom D) :
    (f.pow I).emb = (Embedding.refl I).prodMap f.emb := rfl

end Listd

namespace Pack

@[implicit_reducible] def pow (C : Pack P) (I : Idx) : Pack P where
  aux := C.aux.pow I
  ord := C.ord.pow I

def single (C : Pack P) (I : Idx) (i : I) : C.Hom (C.pow I) :=
  ⟨C.aux.single I i, C.ord.single I i⟩

def inj (C : Pack P) (I J : Idx) (e : I ↪ J) : (C.pow I).Hom (C.pow J) :=
  ⟨C.aux.inj I J e, C.ord.inj I J e⟩

def Hom.pow {C D : Pack P} (f : C.Hom D) (I : Idx) : (C.pow I).Hom (D.pow I) :=
  ⟨f.aux.pow I, f.ord.pow I⟩

@[simp] lemma single_aux (C : Pack P) (i : I) :
    (C.single I i).aux = C.aux.single I i := rfl

@[simp] lemma inj_aux (C : Pack P) (e : I ↪ J) :
    (C.inj I J e).aux = C.aux.inj I J e := rfl

@[simp] lemma Hom.pow_aux {C D : Pack P} (f : C.Hom D) :
    (f.pow I).aux = f.aux.pow I := rfl

@[simp] lemma single_ord (C : Pack P) (i : I) :
    (C.single I i).ord = C.ord.single I i := rfl

@[simp] lemma inj_ord (C : Pack P) (e : I ↪ J) :
    (C.inj I J e).ord = C.ord.inj I J e := rfl

@[simp] lemma Hom.pow_ord {C D : Pack P} (f : C.Hom D) :
    (f.pow I).ord = f.ord.pow I := rfl

lemma cover_single (C : Pack P) (I : Idx) : Cover (C.single I) :=
  ⟨Decomp.sectR, Decomp.sectR⟩

@[simp] lemma single_inj (C : Pack P) (e : I ↪ J) (i : I) :
    (C.single I i).trans (C.inj I J e) = C.single J (e i) := rfl

@[simp] lemma inj_trans (C : Pack P) (e : I ↪ J) (f : J ↪ K) :
    (C.inj I J e).trans (C.inj J K f) = C.inj I K (e.trans f) := rfl

@[simp] lemma inj_refl (C : Pack P) :
    C.inj I I (Embedding.refl I) = (C.pow I).id := rfl

variable {C D E : Pack P}

@[simp] lemma single_trans_pow (f : C.Hom D) (i : I) :
    (C.single I i).trans (f.pow I) = f.trans (D.single I i) := rfl

lemma inj_trans_pow (f : C.Hom D) (e : I ↪ J) :
    (C.inj I J e).trans (f.pow J) = (f.pow I).trans (D.inj I J e) := rfl

@[simp] lemma Hom.pow_trans (f : C.Hom D) (g : D.Hom E) :
    (f.pow I).trans (g.pow I) = (f.trans g).pow I := rfl

@[simp] lemma id_pow (C : Pack P) :
    C.id.pow I = (C.pow I).id := rfl

end Pack

namespace Config

@[implicit_reducible] def pow (C : Config P) (I : Idx) : Config P where
  toPack := C.toPack.pow I
  A := I.prod C.A
  auxEmb x := (C.auxEmb x.2).trans (Embedding.sectR x.1 _)
  ordEmb x := (C.ordEmb x.2).trans (Embedding.sectR x.1 _)

def single (C : Config P) (I : Idx) (i : I) : C.Hom (C.pow I) where
  pack := C.toPack.single I i
  anc := Embedding.sectR i _
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl

def inj (C : Config P) (I J : Idx) (e : I ↪ J) : (C.pow I).Hom (C.pow J) where
  pack := C.toPack.inj I J e
  anc := e.prodMap (.refl C.A)
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl

def Hom.pow {C D : Config P} (f : C.Hom D) (I : Idx) : (C.pow I).Hom (D.pow I) where
  pack := f.pack.pow I
  anc := (Embedding.refl I).prodMap f.anc
  auxEmb x :=
    trans_heq_left (by rw [f.aux.g]) (f.auxEmb x.2) (Embedding.sectR x.1 _)
  ordEmb x :=
    trans_heq_left (by rw [f.ord.g]) (f.ordEmb x.2) (Embedding.sectR x.1 _)

@[simp] lemma single_pack (C : Config P) (i : I) :
    (C.single I i).pack = C.toPack.single I i := rfl

@[simp] lemma single_anc (C : Config P) (i : I) :
    (C.single I i).anc = Embedding.sectR i _ := rfl

@[simp] lemma inj_pack (C : Config P) (e : I ↪ J) :
    (C.inj I J e).pack = C.toPack.inj I J e := rfl

@[simp] lemma inj_anc (C : Config P) (e : I ↪ J) :
    (C.inj I J e).anc = e.prodMap (.refl C.A) := rfl

@[simp] lemma Hom.pow_pack {C D : Config P} (f : C.Hom D) :
    (f.pow I).pack = f.pack.pow I := rfl

@[simp] lemma Hom.pow_anc {C D : Config P} (f : C.Hom D) :
    (f.pow I).anc = (Embedding.refl I).prodMap f.anc := rfl

lemma cover_single (C : Config P) (I : Idx) : Cover (C.single I) :=
  ⟨C.toPack.cover_single I, Decomp.sectR⟩

@[simp] lemma single_inj (C : Config P) (e : I ↪ J) (i : I) :
    (C.single I i).trans (C.inj I J e) = C.single J (e i) := rfl

@[simp] lemma inj_trans (C : Config P) (e : I ↪ J) (f : J ↪ K) :
    (C.inj I J e).trans (C.inj J K f) = C.inj I K (e.trans f) := rfl

@[simp] lemma inj_refl (C : Config P) :
    C.inj I I (Embedding.refl I) = (C.pow I).id := rfl

variable {C D E : Config P}

@[simp] lemma single_trans_pow (f : C.Hom D) (i : I) :
    (C.single I i).trans (f.pow I) = f.trans (D.single I i) := rfl

lemma inj_trans_pow (f : C.Hom D) (e : I ↪ J) :
    (C.inj I J e).trans (f.pow J) = (f.pow I).trans (D.inj I J e) := rfl

@[simp] lemma Hom.pow_trans (f : C.Hom D) (g : D.Hom E) :
    (f.pow I).trans (g.pow I) = (f.trans g).pow I := rfl

@[simp] lemma id_pow (C : Config P) :
    C.id.pow I = (C.pow I).id := rfl

lemma single_separated (C : Config P) (i : I) :
    (C.single I i).Separated :=
  (C.cover_single I).separated i

lemma inj_separated (C : Config P) (e : I ↪ J) :
    (C.inj I J e).Separated where
  aux := by
    rintro ⟨i, u⟩ ⟨j, r⟩ k h
    have hi : i = e j := congrArg Prod.fst h
    subst i
    exact ⟨(j, u), rfl⟩
  ord := by
    rintro ⟨i, u⟩ ⟨j, r⟩ k h
    have hi : i = e j := congrArg Prod.fst h
    subst i
    exact ⟨(j, u), rfl⟩

lemma Hom.Separated.pow {f : C.Hom D} (hf : f.Separated) (I : Idx) :
    (f.pow I).Separated where
  aux := by
    rintro ⟨i, u⟩ ⟨j, r⟩ k h
    obtain ⟨x, hx⟩ := hf.aux u r k (congrArg Prod.snd h)
    exact ⟨(i, x), Prod.ext rfl hx⟩
  ord := by
    rintro ⟨i, u⟩ ⟨j, r⟩ k h
    obtain ⟨x, hx⟩ := hf.ord u r k (congrArg Prod.snd h)
    exact ⟨(i, x), Prod.ext rfl hx⟩

end Config

section partitions

variable {X Y Z W : Type}

lemma Partition.prodRight {e : X ↪ Z} {f : Y ↪ Z} (p : Partition e f) (W : Type) :
    Partition (e.prodMap (.refl W)) (f.prodMap (.refl W)) where
  disjoint x y h := p.disjoint x.1 y.1 (congrArg Prod.fst h)
  cover := by
    rintro ⟨z, w⟩
    rcases p.cover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨(x, w), rfl⟩
    · exact Or.inr ⟨(y, w), rfl⟩

lemma Partition.prodLeft {e : X ↪ Z} {f : Y ↪ Z} (p : Partition e f) (W : Type) :
    Partition ((Embedding.refl W).prodMap e) ((Embedding.refl W).prodMap f) where
  disjoint x y h := p.disjoint x.2 y.2 (congrArg Prod.snd h)
  cover := by
    rintro ⟨w, z⟩
    rcases p.cover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨(w, x), rfl⟩
    · exact Or.inr ⟨(w, y), rfl⟩

lemma prodRight_surj {e : X ↪ Y} (h : Surjective e) :
    Surjective (e.prodMap (.refl W)) := by
  rintro ⟨y, w⟩
  obtain ⟨x, rfl⟩ := h y
  exact ⟨(x, w), rfl⟩

lemma prodLeft_surj {e : X ↪ Y} (h : Surjective e) :
    Surjective ((Embedding.refl W).prodMap e) := by
  rintro ⟨w, y⟩
  obtain ⟨x, rfl⟩ := h y
  exact ⟨(w, x), rfl⟩

end partitions

variable {C D F : Config P} {p : Pack P}

def Config.Iso.pow (e : C.Iso D) (I : Idx) : (C.pow I).Iso (D.pow I) where
  toHom := e.toHom.pow I
  anc_surj := prodLeft_surj e.anc_surj
  aux_surj := prodLeft_surj e.aux_surj
  ord_surj := prodLeft_surj e.ord_surj

@[simp] lemma Config.Iso.pow_toHom (e : C.Iso D) : (e.pow I).toHom = e.toHom.pow I := rfl

def Config.powIso (C : Config P) (I J : Idx) (e : I ≃ J) :
    (C.pow I).Iso (C.pow J) where
  toHom := C.inj I J e.toEmbedding
  anc_surj := prodRight_surj e.surjective
  aux_surj := prodRight_surj e.surjective
  ord_surj := prodRight_surj e.surjective

@[simp] lemma Config.powIso_toHom (e : I ≃ J) :
    (C.powIso I J e).toHom = C.inj I J e.toEmbedding := rfl

def Face.pow (f : Face C D p) (I : Idx) : Face (C.pow I) (D.pow I) (p.pow I) where
  toHom := f.toHom.pow I
  surj := prodLeft_surj f.surj
  rest := f.rest.pow I
  auxPartition := f.auxPartition.prodLeft I
  ordPartition := f.ordPartition.prodLeft I

@[simp] lemma Face.pow_toHom (f : Face C D p) : (f.pow I).toHom = f.toHom.pow I := rfl

@[simp] lemma Face.pow_rest (f : Face C D p) : (f.pow I).rest = f.rest.pow I := rfl

def Block.pow (f : Block C D F) (I : Idx) : Block (C.pow I) (D.pow I) (F.pow I) where
  toHom := f.toHom.pow I
  rest := f.rest.pow I
  ancPartition := f.ancPartition.prodLeft I
  auxPartition := f.auxPartition.prodLeft I
  ordPartition := f.ordPartition.prodLeft I

@[simp] lemma Block.pow_toHom (f : Block C D F) : (f.pow I).toHom = f.toHom.pow I := rfl

@[simp] lemma Block.pow_rest (f : Block C D F) : (f.pow I).rest = f.rest.pow I := rfl

def Config.powBlock (C : Config P) (I J K : Idx)
    {a : I ↪ K} {b : J ↪ K} (p : Partition a b) :
    Block (C.pow I) (C.pow K) (C.pow J) where
  toHom := C.inj I K a
  rest := C.inj J K b
  ancPartition := p.prodRight _
  auxPartition := p.prodRight _
  ordPartition := p.prodRight _

@[simp] lemma Config.powBlock_toHom {a : I ↪ K} {b : J ↪ K} (p : Partition a b) :
    (C.powBlock I J K p).toHom = C.inj I K a := rfl

@[simp] lemma Config.powBlock_rest {a : I ↪ K} {b : J ↪ K} (p : Partition a b) :
    (C.powBlock I J K p).rest = C.inj J K b := rfl

end OAI.NumberTheory.BSD.C10
