module
public import OAI.NumberTheory.BSD.C10.DSL.Config

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10

open Function

universe u v

variable {I J K : Type}

/-! ## Index partitions -/

section Index

variable {A B : I → Type} {L R D E : Type}

/-- The images of the embeddings are pairwise disjoint. -/
def ApartFam (f : ∀ i, A i ↪ D) : Prop :=
  ∀ ⦃i j : I⦄ ⦃x y⦄, f i x = f j y → i = j

/-- A family of embeddings exhibiting a disjoint decomposition. -/
structure Decomp (f : ∀ i, A i ↪ D) : Prop where
  apart : ApartFam f
  cover : ∀ x, ∃ i y, f i y = x

variable {f : ∀ i, A i ↪ D}

namespace ApartFam

lemma reindex (h : ApartFam f) (e : J ↪ I) :
    ApartFam (fun j => f (e j)) :=
  fun _ _ _ _ hxy => e.injective (h hxy)

lemma pre (h : ApartFam f) (e : ∀ i, B i ↪ A i) :
    ApartFam (fun i => (e i).trans (f i)) :=
  fun _ _ _ _ hxy => h hxy

lemma post (h : ApartFam f) (e : D ↪ E) :
    ApartFam (fun i => (f i).trans e) :=
  fun _ _ _ _ hxy => h (e.injective hxy)

def fromSigma (h : ApartFam f) : (Σ i, A i) ↪ D :=
  ⟨fun x => f x.1 x.2, by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    change f i x = f j y at e
    cases h e
    cases (f i).injective e
    rfl⟩

@[simp] lemma fromSigma_apply (h : ApartFam f) (x) :
    h.fromSigma x = f x.1 x.2 := rfl

end ApartFam

namespace Decomp

lemma reindex (h : Decomp f) (e : J ≃ I) : Decomp (fun j => f (e j)) :=
  ⟨h.apart.reindex e.toEmbedding, by
    intro x
    obtain ⟨i, y, rfl⟩ := h.cover x
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, y, rfl⟩⟩

lemma pre (h : Decomp f) (e : ∀ i, B i ↪ A i) (he : ∀ i, Surjective (e i)) :
    Decomp (fun i => (e i).trans (f i)) :=
  ⟨h.apart.pre e, by
    intro x
    obtain ⟨i, y, rfl⟩ := h.cover x
    obtain ⟨z, rfl⟩ := he i y
    exact ⟨i, z, rfl⟩⟩

lemma post (h : Decomp f) (e : D ↪ E) (he : Surjective e) :
    Decomp (fun i => (f i).trans e) :=
  ⟨h.apart.post e, by
    intro x
    obtain ⟨y, rfl⟩ := he x
    obtain ⟨i, z, rfl⟩ := h.cover y
    exact ⟨i, z, rfl⟩⟩

lemma hom_ext (h : Decomp f) {a b : D ↪ E}
    (e : ∀ i, (f i).trans a = (f i).trans b) : a = b := by
  ext x
  obtain ⟨i, y, rfl⟩ := h.cover x
  exact DFunLike.congr_fun (e i) y

def equiv (h : Decomp f) : (Σ i, A i) ≃ D :=
  Equiv.ofBijective h.apart.fromSigma
    ⟨h.apart.fromSigma.injective, fun x => by
      obtain ⟨i, y, rfl⟩ := h.cover x
      exact ⟨⟨i, y⟩, rfl⟩⟩

@[simp] lemma equiv_apply (h : Decomp f) (x) : h.equiv x = f x.1 x.2 := rfl

variable {g : ∀ i, A i ↪ E}

def glue (h : Decomp f) (hg : ApartFam g) : D ↪ E :=
  h.equiv.symm.toEmbedding.trans hg.fromSigma

@[simp] lemma glue_apply (h : Decomp f) (hg : ApartFam g) (i x) :
    h.glue hg (f i x) = g i x := by
  change hg.fromSigma (h.equiv.symm (h.equiv ⟨i, x⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] lemma trans_glue (h : Decomp f) (hg : ApartFam g) (i) :
    (f i).trans (h.glue hg) = g i :=
  DFunLike.ext _ _ fun x => h.glue_apply hg i x

lemma glue_surj (h : Decomp f) (hg : Decomp g) : Surjective (h.glue hg.apart) := by
  intro x
  obtain ⟨i, y, rfl⟩ := hg.cover x
  exact ⟨_, h.glue_apply _ _ _⟩

lemma partition (h : Decomp f)
    {a : J ↪ I} {b : K ↪ I} (p : Partition a b)
    {f₁ : ∀ j, A (a j) ↪ L} {f₂ : ∀ k, A (b k) ↪ R}
    (h₁ : Decomp f₁) (h₂ : Decomp f₂)
    {l : L ↪ D} {r : R ↪ D}
    (hl : ∀ j, (f₁ j).trans l = f (a j))
    (hr : ∀ k, (f₂ k).trans r = f (b k)) : Partition l r := by
  constructor
  · intro x y e
    obtain ⟨j, u, rfl⟩ := h₁.cover x
    obtain ⟨k, v, rfl⟩ := h₂.cover y
    change ((f₁ j).trans l) u = ((f₂ k).trans r) v at e
    rw [hl, hr] at e
    exact p.disjoint _ _ (h.apart e)
  · intro x
    obtain ⟨i, y, rfl⟩ := h.cover x
    rcases p.cover i with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨_, DFunLike.congr_fun (hl j) y⟩
    · exact Or.inr ⟨_, DFunLike.congr_fun (hr k) y⟩

lemma surj [Subsingleton I] (h : Decomp f) (i : I) :
    Surjective (f i) := by
  intro x
  obtain ⟨j, y, rfl⟩ := h.cover x
  cases Subsingleton.elim i j
  exact ⟨y, rfl⟩

lemma isEmpty [IsEmpty I] (h : Decomp f) : IsEmpty D :=
  ⟨fun x => (h.cover x).elim fun i => isEmptyElim i⟩

lemma singleton [Subsingleton I] (i : I) (h : Surjective (f i)) : Decomp f :=
  ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun x => ⟨i, h x⟩⟩

end Decomp

end Index

variable {G : Type u} {P : Palette.{u,v}}

/-! ## Partitions of packs -/

namespace Listd

variable {C : I → Listd G} {D E : Listd G}

def glue {f : ∀ i, (C i).Hom D} {g : ∀ i, (C i).Hom E}
    (hf : Decomp (fun i => (f i).emb)) (hg : ApartFam (fun i => (g i).emb)) :
    D.Hom E where
  emb := hf.glue hg
  g x := by
    obtain ⟨i, y, rfl⟩ := hf.cover x
    rw [hf.glue_apply, (g i).g, (f i).g]

end Listd

namespace Pack

variable {C : I → Pack P} {D E : Pack P}

structure Apart (f : ∀ i, (C i).Hom D) : Prop where
  aux : ApartFam (fun i => (f i).aux.emb)
  ord : ApartFam (fun i => (f i).ord.emb)

structure Cover (f : ∀ i, (C i).Hom D) : Prop where
  aux : Decomp (fun i => (f i).aux.emb)
  ord : Decomp (fun i => (f i).ord.emb)

namespace Cover

variable {f : ∀ i, (C i).Hom D} {g : ∀ i, (C i).Hom E}

lemma apart (h : Cover f) : Apart f :=
  ⟨h.aux.apart, h.ord.apart⟩

def glue (h : Cover f) (hg : Apart g) : D.Hom E where
  aux := Listd.glue h.aux hg.aux
  ord := Listd.glue h.ord hg.ord

@[simp] lemma trans_glue (h : Cover f) (hg : Apart g) (i : I) :
    (f i).trans (h.glue hg) = g i :=
  Pack.Hom.ext (Listd.Hom.ext (h.aux.trans_glue hg.aux i))
    (Listd.Hom.ext (h.ord.trans_glue hg.ord i))

lemma hom_ext (h : Cover f) {a b : D.Hom E}
    (e : ∀ i, (f i).trans a = (f i).trans b) : a = b :=
  Pack.Hom.ext
    (Listd.Hom.ext (h.aux.hom_ext fun i => congrArg (fun z => z.aux.emb) (e i)))
    (Listd.Hom.ext (h.ord.hom_ext fun i => congrArg (fun z => z.ord.emb) (e i)))

end Cover
end Pack

/-! ## Partitions of configurations -/

namespace Config

private lemma hom_ext_pack {C D : Config P} {a b : C.Hom D}
    (pack : a.pack = b.pack) (anc : a.anc = b.anc) : a = b :=
  Hom.ext (congrArg _ pack) (congrArg _ pack) anc

variable {C C' : I → Config P} {D E L R : Config P}

structure Apart (f : ∀ i, (C i).Hom D) : Prop
    extends pack : Pack.Apart (fun i => (f i).pack) where
  anc : ApartFam (fun i => (f i).anc)

structure Cover (f : ∀ i, (C i).Hom D) : Prop
    extends pack : Pack.Cover (fun i => (f i).pack) where
  anc : Decomp (fun i => (f i).anc)

variable {f : ∀ i, (C i).Hom D} {g : ∀ i, (C i).Hom E}

lemma Apart.reindex (h : Apart f) (e : J ↪ I) :
    Apart (fun j => f (e j)) :=
  ⟨⟨h.aux.reindex e, h.ord.reindex e⟩, h.anc.reindex e⟩

lemma Apart.pre (h : Apart f) (e : ∀ i, (C' i).Hom (C i)) :
    Apart (fun i => (e i).trans (f i)) :=
  ⟨⟨h.aux.pre _, h.ord.pre _⟩, h.anc.pre _⟩

lemma Apart.post (h : Apart f) (e : D.Hom E) :
    Apart (fun i => (f i).trans e) :=
  ⟨⟨h.aux.post _, h.ord.post _⟩, h.anc.post _⟩

namespace Cover

lemma apart (h : Cover f) : Apart f :=
  ⟨h.pack.apart, h.anc.apart⟩

lemma reindex (h : Cover f) (e : J ≃ I) :
    Cover (fun j => f (e j)) :=
  ⟨⟨h.aux.reindex e, h.ord.reindex e⟩, h.anc.reindex e⟩

lemma pre (h : Cover f) (e : ∀ i, (C' i).Iso (C i)) :
    Cover (fun i => (e i).toHom.trans (f i)) :=
  ⟨⟨h.aux.pre _ (fun i => (e i).aux_surj),
     h.ord.pre _ (fun i => (e i).ord_surj)⟩,
   h.anc.pre _ (fun i => (e i).anc_surj)⟩

lemma post (h : Cover f) (e : D.Iso E) :
    Cover (fun i => (f i).trans e.toHom) :=
  ⟨⟨h.aux.post _ e.aux_surj, h.ord.post _ e.ord_surj⟩,
   h.anc.post _ e.anc_surj⟩

lemma hom_ext (h : Cover f) {a b : D.Hom E}
    (e : ∀ i, (f i).trans a = (f i).trans b) : a = b :=
  hom_ext_pack
    (h.pack.hom_ext fun i => congrArg Config.Hom.pack (e i))
    (h.anc.hom_ext fun i => congrArg Config.Hom.anc (e i))

def glue (h : Cover f) (hg : Apart g) : D.Hom E where
  pack := h.pack.glue hg.pack
  anc := h.anc.glue hg.anc
  auxEmb j := by
    obtain ⟨i, u, rfl⟩ := h.aux.cover j
    have hx : (h.pack.glue hg.pack).aux.emb ((f i).aux.emb u) = (g i).aux.emb u :=
      h.aux.glue_apply hg.aux i u
    rw [hx]
    refine ((g i).auxEmb u).trans <| HEq.symm ?_
    rw [← h.anc.trans_glue hg.anc i]
    exact trans_heq_left (by rw [(f i).aux.g]) ((f i).auxEmb u) _
  ordEmb j := by
    obtain ⟨i, u, rfl⟩ := h.ord.cover j
    have hx : (h.pack.glue hg.pack).ord.emb ((f i).ord.emb u) = (g i).ord.emb u :=
      h.ord.glue_apply hg.ord i u
    rw [hx]
    refine ((g i).ordEmb u).trans <| HEq.symm ?_
    rw [← h.anc.trans_glue hg.anc i]
    exact trans_heq_left (by rw [(f i).ord.g]) ((f i).ordEmb u) _

@[simp] lemma trans_glue (h : Cover f) (hg : Apart g) (i : I) :
    (f i).trans (h.glue hg) = g i :=
  hom_ext_pack (h.pack.trans_glue hg.pack i) (h.anc.trans_glue hg.anc i)

def glueIso (h : Cover f) (hg : Cover g) : D.Iso E where
  toHom := h.glue hg.apart
  anc_surj := h.anc.glue_surj hg.anc
  aux_surj := h.aux.glue_surj hg.aux
  ord_surj := h.ord.glue_surj hg.ord

@[simp] lemma trans_glueIso (h : Cover f) (hg : Cover g) (i : I) :
    (f i).trans (h.glueIso hg).toHom = g i :=
  h.trans_glue hg.apart i

private lemma image_of_heq {A A' B E : Type}
    {f : A ↪ B} {g : A' ↪ E} {a : E ↪ B}
    (h : A = A') (e : HEq f (g.trans a)) (x : A) :
    ∃ y, a y = f x := by
  subst h
  rw [eq_of_heq e]
  exact ⟨g x, rfl⟩

lemma separated (h : Cover f) (i : I) : (f i).Separated where
  aux j r x hxr := by
    obtain ⟨k, u, rfl⟩ := h.aux.cover j
    obtain ⟨y, hy⟩ := image_of_heq (by rw [(f k).aux.g]) ((f k).auxEmb u) x
    cases h.anc.apart (hy.trans hxr)
    exact ⟨u, rfl⟩
  ord j r x hxr := by
    obtain ⟨k, u, rfl⟩ := h.ord.cover j
    obtain ⟨y, hy⟩ := image_of_heq (by rw [(f k).ord.g]) ((f k).ordEmb u) x
    cases h.anc.apart (hy.trans hxr)
    exact ⟨u, rfl⟩

section partition

variable {a : J ↪ I} {b : K ↪ I}
    {f₁ : ∀ j, (C (a j)).Hom L} {f₂ : ∀ k, (C (b k)).Hom R}

/-- Partition the cover into subfamilies. If each subfamily
is identified with its own configuration, we obtain a binary block. -/
def block (h : Cover f) (p : Partition a b)
    (h₁ : Cover f₁) (h₂ : Cover f₂) : Block L D R where
  toHom := h₁.glue (h.apart.reindex a)
  rest := h₂.glue (h.apart.reindex b)
  auxPartition := h.aux.partition p h₁.aux h₂.aux
    (h₁.aux.trans_glue _) (h₂.aux.trans_glue _)
  ordPartition := h.ord.partition p h₁.ord h₂.ord
    (h₁.ord.trans_glue _) (h₂.ord.trans_glue _)
  ancPartition := h.anc.partition p h₁.anc h₂.anc
    (h₁.anc.trans_glue _) (h₂.anc.trans_glue _)

@[simp]
lemma block_left (h : Cover f) (p : Partition a b)
    (h₁ : Cover f₁) (h₂ : Cover f₂) (j : J) :
    (f₁ j).trans (h.block p h₁ h₂).toHom = f (a j) :=
  h₁.trans_glue (h.apart.reindex a) j

@[simp]
lemma block_right (h : Cover f) (p : Partition a b)
    (h₁ : Cover f₁) (h₂ : Cover f₂) (k : K) :
    (f₂ k).trans (h.block p h₁ h₂).rest = f (b k) :=
  h₂.trans_glue (h.apart.reindex b) k

end partition

section small

def oneIso [Subsingleton I] (h : Cover f) (i : I) : (C i).Iso D where
  toHom := f i
  anc_surj := h.anc.surj i
  aux_surj := h.aux.surj i
  ord_surj := h.ord.surj i

lemma singleton [Subsingleton I] (i : I) (e : ∀ k, (C k).Iso D) :
    Cover (fun k => (e k).toHom) :=
  ⟨⟨Decomp.singleton i (e i).aux_surj,
     Decomp.singleton i (e i).ord_surj⟩,
   Decomp.singleton i (e i).anc_surj⟩

lemma id_unit (C : Config P) : Cover (fun _ : Unit => C.id) :=
  ⟨⟨Decomp.singleton () (fun x => ⟨x,rfl⟩),
     Decomp.singleton () (fun x => ⟨x,rfl⟩)⟩,
   Decomp.singleton () (fun x => ⟨x,rfl⟩)⟩

end small
end Cover
end Config
end OAI.NumberTheory.BSD.C10
