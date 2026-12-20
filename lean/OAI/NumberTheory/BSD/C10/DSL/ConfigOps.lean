module
public import OAI.NumberTheory.BSD.C10.DSL.Config

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C10
open Function

variable {α β γ δ ε : Type}

@[implicit_reducible] def elimEmb
    (f : α ↪ γ) (g : β ↪ γ) (h : ∀ i j, f i ≠ g j) : α ⊕ β ↪ γ :=
  ⟨Sum.elim f g, Sum.elim_injective.mpr ⟨f.injective, g.injective, h⟩⟩

namespace Partition
variable {f : α ↪ γ} {g : β ↪ γ}

theorem inl_inr :
    Partition (Embedding.inl : α ↪ α ⊕ β) Embedding.inr where
  disjoint _ _ := Sum.inl_ne_inr
  cover
  | .inl i => .inl ⟨i, rfl⟩
  | .inr j => .inr ⟨j, rfl⟩

theorem of_surjective [IsEmpty β] (hf : Surjective f) : Partition f g where
  disjoint _ j := isEmptyElim j
  cover i := .inl (hf i)

theorem refl_left [IsEmpty β] : Partition (Embedding.refl γ) g :=
  of_surjective fun i => ⟨i, rfl⟩

theorem symm (p : Partition f g) : Partition g f where
  disjoint i j := (p.disjoint j i).symm
  cover k := (p.cover k).symm

theorem elim_surjective (p : Partition f g) :
    Surjective (elimEmb f g p.disjoint) := by
  intro k
  rcases p.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨.inl i, rfl⟩
  · exact ⟨.inr j, rfl⟩

def equiv (p : Partition f g) : α ⊕ β ≃ γ :=
  (elimEmb f g p.disjoint).equivOfSurjective p.elim_surjective

@[simp] theorem equiv_inl (p : Partition f g) (i : α) : p.equiv (.inl i) = f i := rfl
@[simp] theorem equiv_inr (p : Partition f g) (i : β) : p.equiv (.inr i) = g i := rfl

theorem trans (p : Partition f g) (e : γ ↪ δ) (he : Surjective e) :
    Partition (f.trans e) (g.trans e) where
  disjoint i j h := p.disjoint i j (e.injective h)
  cover k := by
    obtain ⟨k, rfl⟩ := he k
    rcases p.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨j, rfl⟩

theorem swap (p : Partition f g)
    {e : γ ↪ δ} {h : ε ↪ δ} (q : Partition e h) :
    Partition (f.trans e)
      (elimEmb (g.trans e) h fun i j => q.disjoint (g i) j) where
  disjoint i j := by
    cases j with
    | inl j => exact fun w => p.disjoint i j (e.injective w)
    | inr j => exact q.disjoint (f i) j
  cover k := by
    rcases q.cover k with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · rcases p.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨.inl j, rfl⟩
    · exact .inr ⟨.inr j, rfl⟩

end Partition

theorem factorEmb (f : α ↪ γ) (g : β ↪ γ)
    (h : ∀ i, ∃ j, g j = f i) :
    ∃ k : α ↪ β, k.trans g = f := by
  choose k w using h
  have hk : Injective k := fun i j e => f.injective (by rw [← w, ← w, e])
  refine ⟨⟨k, hk⟩, ?_⟩
  ext i
  exact w i

theorem heq_of_trans_right {f : α ↪ γ} {g : β ↪ γ}
    (h : α = β) (e : γ ↪ δ) (w : HEq (f.trans e) (g.trans e)) : HEq f g := by
  subst h
  have u := eq_of_heq w
  apply heq_of_eq
  ext i
  exact e.injective (DFunLike.congr_fun u i)

theorem emb_cast_eq {f : α ↪ γ} {g : β ↪ γ}
    (w : HEq f g) (h : α = β) (i : α) : g (cast h i) = f i := by
  subst h; cases w; rfl

variable {G : Type*} {P : Palette}

namespace Listd
variable {S T U V : Listd G}

instance [IsEmpty S.ix] : Subsingleton (S.Hom T) :=
  ⟨by intro f g; ext i; exact isEmptyElim i⟩

def ofEmpty (S T : Listd G) [IsEmpty S.ix] : S.Hom T where
  emb := .ofIsEmpty
  g i := isEmptyElim i

def fromNil (T : Listd G) : (nil G).Hom T :=
  letI : IsEmpty (nil G).ix := inferInstanceAs (IsEmpty Empty)
  ofEmpty _ T

@[implicit_reducible] def inl (S T : Listd G) : S.Hom (S.add T) :=
  ⟨.inl, fun _ => rfl⟩

@[implicit_reducible] def inr (S T : Listd G) : T.Hom (S.add T) :=
  ⟨.inr, fun _ => rfl⟩

namespace Hom

@[implicit_reducible] def elim
    (f : S.Hom U) (g : T.Hom U) (h : ∀ i j, f.emb i ≠ g.emb j) : (S.add T).Hom U where
  emb := elimEmb f.emb g.emb h
  g
  | .inl i => f.g i
  | .inr j => g.g j

@[implicit_reducible] def add (f : S.Hom U) (g : T.Hom V) : (S.add T).Hom (U.add V) where
  emb := f.emb.sumMap g.emb
  g
  | .inl i => f.g i
  | .inr j => g.g j

theorem factor (f : S.Hom U) (g : T.Hom U) (h : ∀ i, ∃ j, g.emb j = f.emb i) :
    ∃ k : S.Hom T, k.trans g = f := by
  obtain ⟨k, hk⟩ := factorEmb _ _ h
  refine ⟨⟨k, fun i => ?_⟩, Hom.ext hk⟩
  rw [← g.g, ← f.g, ← hk]
  rfl

end Hom
end Listd

namespace Pack

def fromNil (T : Pack P) : (nil P).Hom T :=
  ⟨T.aux.fromNil, T.ord.fromNil⟩

@[implicit_reducible] def inl (S T : Pack P) : S.Hom (S.add T) :=
  ⟨S.aux.inl T.aux, S.ord.inl T.ord⟩

@[implicit_reducible] def inr (S T : Pack P) : T.Hom (S.add T) :=
  ⟨S.aux.inr T.aux, S.ord.inr T.ord⟩

namespace Hom
variable {S T U V : Pack P}

@[implicit_reducible] def add (f : S.Hom U) (g : T.Hom V) : (S.add T).Hom (U.add V) :=
  ⟨f.aux.add g.aux, f.ord.add g.ord⟩

structure Apart (f : S.Hom U) (g : T.Hom U) : Prop where
  aux : ∀ i j, f.aux.emb i ≠ g.aux.emb j
  ord : ∀ i j, f.ord.emb i ≠ g.ord.emb j

@[implicit_reducible] def elim (f : S.Hom U) (g : T.Hom U)
    (h : Apart f g) : (S.add T).Hom U :=
  ⟨f.aux.elim g.aux h.aux, f.ord.elim g.ord h.ord⟩

theorem factor (f : S.Hom U) (g : T.Hom U)
    (ha : ∀ i, ∃ j, g.aux.emb j = f.aux.emb i)
    (ho : ∀ i, ∃ j, g.ord.emb j = f.ord.emb i) :
    ∃ k : S.Hom T, k.trans g = f := by
  obtain ⟨a, ha⟩ := f.aux.factor _ ha
  obtain ⟨o, ho⟩ := f.ord.factor _ ho
  exact ⟨⟨a, o⟩, Hom.ext ha ho⟩

end Hom
end Pack

variable {C D E F : Config P} {p q : Pack P}

namespace Config
namespace Hom

theorem ext' {f g : C.Hom D} (hp : f.pack = g.pack) (ha : f.anc = g.anc) : f = g := by
  exact Hom.ext (by rw [hp]) (by rw [hp]) ha

theorem aux_apply (f : C.Hom D) (i : C.aux.ix) (k) :
    D.auxEmb (f.aux.emb i) k =
      f.anc (C.auxEmb i (cast (by rw [f.aux.g]) k)) :=
  (emb_cast_eq (f.auxEmb i) _ k).symm

theorem aux_cast (f : C.Hom D) (i : C.aux.ix) (k) :
    D.auxEmb (f.aux.emb i) (cast (by rw [f.aux.g]) k) =
      f.anc (C.auxEmb i k) :=
  emb_cast_eq (f.auxEmb i).symm _ k

theorem ord_apply (f : C.Hom D) (i : C.ord.ix) (k) :
    D.ordEmb (f.ord.emb i) k =
      f.anc (C.ordEmb i (cast (by rw [f.ord.g]) k)) :=
  (emb_cast_eq (f.ordEmb i) _ k).symm

theorem ord_cast (f : C.Hom D) (i : C.ord.ix) (k) :
    D.ordEmb (f.ord.emb i) (cast (by rw [f.ord.g]) k) =
      f.anc (C.ordEmb i k) :=
  emb_cast_eq (f.ordEmb i).symm _ k


/-- Build a morphism by checking the composite. -/
@[implicit_reducible] def ofTrans
    (f : C.Hom E) (g : D.Hom E)
    (l : C.toPack.Hom D.toPack) (a : C.A ↪ D.A)
    (hl : l.trans g.pack = f.pack) (ha : a.trans g.anc = f.anc) :
    C.Hom D where
  pack := l
  anc := a
  auxEmb i := by
    apply heq_of_trans_right (by rw [l.aux.g]) g.anc
    refine (g.auxEmb (l.aux.emb i)).symm.trans ?_
    change HEq (E.auxEmb ((l.trans g.pack).aux.emb i))
      ((C.auxEmb i).trans (a.trans g.anc))
    rw [hl, ha]
    exact f.auxEmb i
  ordEmb i := by
    apply heq_of_trans_right (by rw [l.ord.g]) g.anc
    refine (g.ordEmb (l.ord.emb i)).symm.trans ?_
    change HEq (E.ordEmb ((l.trans g.pack).ord.emb i))
      ((C.ordEmb i).trans (a.trans g.anc))
    rw [hl, ha]
    exact f.ordEmb i

theorem factor (f : C.Hom E) (g : D.Hom E)
    (ha : ∀ i, ∃ j, g.aux.emb j = f.aux.emb i)
    (ho : ∀ i, ∃ j, g.ord.emb j = f.ord.emb i)
    (h : ∀ i, ∃ j, g.anc j = f.anc i) :
    ∃ k : C.Hom D, k.trans g = f := by
  obtain ⟨l, hl⟩ := f.pack.factor g.pack ha ho
  obtain ⟨a, ha⟩ := factorEmb _ _ h
  exact ⟨f.ofTrans g l a hl ha, Hom.ext' hl ha⟩

theorem pure (f : C.Hom D) (h : D.Pure) : C.Pure :=
  ⟨fun i => h.false (f.ord.emb i)⟩

namespace Separated

@[simp] theorem id (C : Config P) : C.id.Separated where
  aux i _ _ _ := ⟨i, rfl⟩
  ord i _ _ _ := ⟨i, rfl⟩

theorem trans {f : C.Hom D} {g : D.Hom E}
    (hf : f.Separated) (hg : g.Separated) : (f.trans g).Separated where
  aux i j k h := by
    obtain ⟨i, rfl⟩ := hg.aux i (f.anc j) k h
    rw [g.aux_apply] at h
    obtain ⟨i, rfl⟩ := hf.aux i j _ (g.anc.injective h)
    exact ⟨i, rfl⟩
  ord i j k h := by
    obtain ⟨i, rfl⟩ := hg.ord i (f.anc j) k h
    rw [g.ord_apply] at h
    obtain ⟨i, rfl⟩ := hf.ord i j _ (g.anc.injective h)
    exact ⟨i, rfl⟩

theorem of_trans {f : C.Hom D} {g : D.Hom E}
    (h : (f.trans g).Separated) : f.Separated where
  aux i j k w := by
    have z := g.aux_cast i k
    rw [w] at z
    obtain ⟨r, hr⟩ := h.aux _ j _ z
    exact ⟨r, g.aux.emb.injective hr⟩
  ord i j k w := by
    have z := g.ord_cast i k
    rw [w] at z
    obtain ⟨r, hr⟩ := h.ord _ j _ z
    exact ⟨r, g.ord.emb.injective hr⟩

end Separated
end Hom

namespace Iso

theorem ext' {f g : C.Iso D} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; cases h; rfl

theorem separated (f : C.Iso D) : f.toHom.Separated where
  aux i _ _ _ := f.aux_surj i
  ord i _ _ _ := f.ord_surj i

def refl (C : Config P) : C.Iso C where
  toHom := C.id
  anc_surj i := ⟨i, rfl⟩
  aux_surj i := ⟨i, rfl⟩
  ord_surj i := ⟨i, rfl⟩

@[simp] theorem refl_toHom (C : Config P) : (refl C).toHom = C.id := rfl

def trans (f : C.Iso D) (g : D.Iso E) : C.Iso E where
  toHom := f.toHom.trans g.toHom
  anc_surj := g.anc_surj.comp f.anc_surj
  aux_surj := g.aux_surj.comp f.aux_surj
  ord_surj := g.ord_surj.comp f.ord_surj

@[simp] theorem trans_toHom (f : C.Iso D) (g : D.Iso E) :
    (f.trans g).toHom = f.toHom.trans g.toHom := rfl

theorem trans_assoc (f : C.Iso D) (g : D.Iso E) (h : E.Iso F) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

@[simp] theorem refl_trans (f : C.Iso D) : (refl C).trans f = f := rfl
@[simp] theorem trans_refl (f : C.Iso D) : f.trans (refl D) = f := rfl

/-- Upgrade a map with a section. -/
def ofSection (f : C.Hom D) (g : D.Hom C) (h : g.trans f = D.id) : C.Iso D where
  toHom := f
  anc_surj i := ⟨g.anc i, congrArg (fun k => k.anc i) h⟩
  aux_surj i := ⟨g.aux.emb i, congrArg (fun k => k.aux.emb i) h⟩
  ord_surj i := ⟨g.ord.emb i, congrArg (fun k => k.ord.emb i) h⟩

theorem symm_exists (f : C.Iso D) :
    ∃ g : D.Iso C, g.trans f = refl D ∧ f.trans g = refl C := by
  obtain ⟨g, hg⟩ := D.id.factor f.toHom
    (fun _ => f.aux_surj _) (fun _ => f.ord_surj _) (fun _ => f.anc_surj _)
  have hg' : f.toHom.trans g = C.id := by
    apply (Hom.cancel_trans f.toHom ..).mp
    rw [Hom.trans_assoc, hg]; rfl
  exact ⟨ofSection g f.toHom hg', ext' hg, ext' hg'⟩

def symm (f : C.Iso D) : D.Iso C := f.symm_exists.choose

@[simp] theorem symm_trans (f : C.Iso D) : f.symm.trans f = refl D :=
  f.symm_exists.choose_spec.1
@[simp] theorem trans_symm (f : C.Iso D) : f.trans f.symm = refl C :=
  f.symm_exists.choose_spec.2

@[simp] theorem symm_trans_hom (f : C.Iso D) : f.symm.toHom.trans f.toHom = D.id :=
  congrArg toHom f.symm_trans
@[simp] theorem trans_symm_hom (f : C.Iso D) : f.toHom.trans f.symm.toHom = C.id :=
  congrArg toHom f.trans_symm

@[simp] theorem symm_symm (f : C.Iso D) : f.symm.symm = f := by
  calc f.symm.symm = f.symm.symm.trans (f.symm.trans f) := by rw [symm_trans]; rfl
       _ = f := by rw [← trans_assoc, symm_trans]; rfl

end Iso
end Config

namespace Block

@[implicit_reducible] def flip (b : Block C D E) : Block E D C :=
  ⟨b.rest, b.toHom, b.auxPartition.symm, b.ordPartition.symm, b.ancPartition.symm⟩

@[simp] theorem flip_toHom (b : Block C D E) : b.flip.toHom = b.rest := rfl
@[simp] theorem flip_rest (b : Block C D E) : b.flip.rest = b.toHom := rfl

theorem separated (b : Block C D E) : b.toHom.Separated where
  aux i j k w := by
    rcases b.auxPartition.cover i with h|⟨i, rfl⟩
    · exact h
    · rw [b.rest.aux_apply] at w
      exact False.elim (b.ancPartition.disjoint _ _ w.symm)
  ord i j k w := by
    rcases b.ordPartition.cover i with h|⟨i, rfl⟩
    · exact h
    · rw [b.rest.ord_apply] at w
      exact False.elim (b.ancPartition.disjoint _ _ w.symm)

end Block

namespace Config

@[implicit_reducible] def ofBlank (C : Config P) (A : Idx) (i : A ↪ C.A) :
    (blank P A).Hom C where
  pack := C.toPack.fromNil
  anc := i
  auxEmb i := Empty.elim i
  ordEmb i := Empty.elim i

@[implicit_reducible] def allFace (C : Config P) :
    Face (blank P C.A) C C.toPack where
  toHom := C.ofBlank _ (.refl _)
  surj i := ⟨i, rfl⟩
  rest := C.toPack.id
  auxPartition := by exact (@Partition.refl_left Empty _ _ _).symm
  ordPartition := by exact (@Partition.refl_left Empty _ _ _).symm

@[implicit_reducible] def pushHom (C : Config P) (A : Idx) (i : C.A ↪ A) :
    C.Hom (C.push A i) where
  pack := C.toPack.id
  anc := i
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl

theorem pushHom_separated (C : Config P) (A : Idx) (i : C.A ↪ A) :
    (C.pushHom A i).Separated where
  aux i _ _ _ := ⟨i, rfl⟩
  ord i _ _ _ := ⟨i, rfl⟩

@[implicit_reducible] def addFace (C : Config P) (p : Pack P)
    (a : ∀ i, P.auxSupp (p.aux.g i) ↪ C.A)
    (o : ∀ i, P.ordSupp (p.ord.g i) ↪ C.A) :
    Face C (C.add p a o) p where
  pack := C.toPack.inl p
  anc := .refl _
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl
  surj i := ⟨i, rfl⟩
  rest := C.toPack.inr p
  auxPartition := .inl_inr
  ordPartition := .inl_inr

@[implicit_reducible] def addAuxFace (C : Config P) (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ C.A) :
    Face C (C.addAux s a) (.ofAux _ s) where
  aux := C.aux.inl s
  ord := C.ord.id
  anc := .refl _
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl
  surj i := ⟨i, rfl⟩
  rest := ⟨C.aux.inr s, C.ord.fromNil⟩
  auxPartition := .inl_inr
  ordPartition := @Partition.refl_left Empty _ _ _

@[implicit_reducible] def addOrdFace (C : Config P) (s : Listd P.Ord)
    (o : ∀ i, P.ordSupp (s.g i) ↪ C.A) :
    Face C (C.addOrd s o) (.ofOrd _ s) where
  aux := C.aux.id
  ord := C.ord.inl s
  anc := .refl _
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl
  surj i := ⟨i, rfl⟩
  rest := ⟨C.aux.fromNil, C.ord.inr s⟩
  auxPartition := @Partition.refl_left Empty _ _ _
  ordPartition := .inl_inr

@[implicit_reducible] def inl (C D : Config P) : C.Hom (C.sum D) where
  pack := C.toPack.inl D.toPack
  anc := .inl
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl

@[implicit_reducible] def inr (C D : Config P) : D.Hom (C.sum D) where
  pack := C.toPack.inr D.toPack
  anc := .inr
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl

@[implicit_reducible] def sumBlock (C D : Config P) : Block C (C.sum D) D :=
  ⟨C.inl D, C.inr D, .inl_inr, .inl_inr, .inl_inr⟩

@[simp] theorem sumBlock_toHom (C D : Config P) : (C.sumBlock D).toHom = C.inl D := rfl
@[simp] theorem sumBlock_rest (C D : Config P) : (C.sumBlock D).rest = C.inr D := rfl

@[simp] theorem inl_separated (C D : Config P) : (C.inl D).Separated :=
  (C.sumBlock D).separated
@[simp] theorem inr_separated (C D : Config P) : (C.inr D).Separated :=
  (C.sumBlock D).flip.separated

namespace Hom

structure Apart (f : C.Hom E) (g : D.Hom E) : Prop
    extends Pack.Hom.Apart f.pack g.pack where
  anc : ∀ i j, f.anc i ≠ g.anc j

@[implicit_reducible] def elim (f : C.Hom E) (g : D.Hom E)
    (h : f.Apart g) : (C.sum D).Hom E where
  pack := f.pack.elim g.pack h.toApart
  anc := elimEmb f.anc g.anc h.anc
  auxEmb
  | .inl i => f.auxEmb i
  | .inr j => g.auxEmb j
  ordEmb
  | .inl i => f.ordEmb i
  | .inr j => g.ordEmb j

@[simp] theorem inl_trans_elim (f : C.Hom E) (g : D.Hom E) (h : f.Apart g) :
    (C.inl D).trans (f.elim g h) = f := rfl
@[simp] theorem inr_trans_elim (f : C.Hom E) (g : D.Hom E) (h : f.Apart g) :
    (C.inr D).trans (f.elim g h) = g := rfl

theorem Separated.elim {f : C.Hom E} {g : D.Hom E}
    (hf : f.Separated) (hg : g.Separated) (h : f.Apart g) :
    (f.elim g h).Separated where
  aux i
  | .inl j, k, w => (hf.aux i j k w).elim fun r hr => ⟨.inl r, hr⟩
  | .inr j, k, w => (hg.aux i j k w).elim fun r hr => ⟨.inr r, hr⟩
  ord i
  | .inl j, k, w => (hf.ord i j k w).elim fun r hr => ⟨.inl r, hr⟩
  | .inr j, k, w => (hg.ord i j k w).elim fun r hr => ⟨.inr r, hr⟩

@[implicit_reducible] def sum (f : C.Hom E) (g : D.Hom F) : (C.sum D).Hom (E.sum F) :=
  elim (f.trans (E.inl F)) (g.trans (E.inr F))
    { aux := fun _ _ => Sum.inl_ne_inr
      ord := fun _ _ => Sum.inl_ne_inr
      anc := fun _ _ => Sum.inl_ne_inr }

@[simp] theorem sum_pack (f : C.Hom E) (g : D.Hom F) :
    (f.sum g).pack = f.pack.add g.pack := rfl
@[simp] theorem sum_anc (f : C.Hom E) (g : D.Hom F) :
    (f.sum g).anc = f.anc.sumMap g.anc := rfl

@[simp] theorem inl_trans_sum (f : C.Hom E) (g : D.Hom F) :
    (C.inl D).trans (f.sum g) = f.trans (E.inl F) := rfl
@[simp] theorem inr_trans_sum (f : C.Hom E) (g : D.Hom F) :
    (C.inr D).trans (f.sum g) = g.trans (E.inr F) := rfl

theorem Separated.sum {f : C.Hom E} {g : D.Hom F}
    (hf : f.Separated) (hg : g.Separated) :
    (f.sum g).Separated :=
  .elim (hf.trans (inl_separated ..)) (hg.trans (inr_separated ..)) _

theorem sum_ext {f g : (C.sum D).Hom E}
    (hl : (C.inl D).trans f = (C.inl D).trans g)
    (hr : (C.inr D).trans f = (C.inr D).trans g) : f = g := by
  ext (i|i)
  · exact congrArg (fun k => k.aux.emb i) hl
  · exact congrArg (fun k => k.aux.emb i) hr
  · exact congrArg (fun k => k.ord.emb i) hl
  · exact congrArg (fun k => k.ord.emb i) hr
  · exact congrArg (fun k => k.anc i) hl
  · exact congrArg (fun k => k.anc i) hr

theorem sum_trans {E' F' : Config P}
    (f : C.Hom E) (g : D.Hom F) (k : E.Hom E') (l : F.Hom F') :
    (f.sum g).trans (k.sum l) = (f.trans k).sum (g.trans l) :=
  sum_ext rfl rfl

@[simp] theorem sum_id (C D : Config P) :
    C.id.sum D.id = (C.sum D).id := sum_ext rfl rfl

end Hom
end Config

namespace Block

theorem apart (b : Block C D E) : b.toHom.Apart b.rest where
  aux := b.auxPartition.disjoint
  ord := b.ordPartition.disjoint
  anc := b.ancPartition.disjoint

@[implicit_reducible] def iso (b : Block C D E) : (C.sum E).Iso D where
  toHom := b.toHom.elim b.rest b.apart
  anc_surj := b.ancPartition.elim_surjective
  aux_surj := b.auxPartition.elim_surjective
  ord_surj := b.ordPartition.elim_surjective

@[simp] theorem inl_iso (b : Block C D E) :
    (C.inl E).trans b.iso.toHom = b.toHom := rfl
@[simp] theorem inr_iso (b : Block C D E) :
    (C.inr E).trans b.iso.toHom = b.rest := rfl

end Block

namespace Config.Hom

@[implicit_reducible] def addAux (f : C.Hom D) (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ C.A) :
    (C.addAux s a).Hom (D.addAux s fun i => (a i).trans f.anc) where
  aux := f.aux.add s.id
  ord := f.ord
  anc := f.anc
  auxEmb
  | .inl i => f.auxEmb i
  | .inr _ => HEq.rfl
  ordEmb i := f.ordEmb i

@[implicit_reducible] def addOrd (f : C.Hom D) (s : Listd P.Ord)
    (o : ∀ i, P.ordSupp (s.g i) ↪ C.A) :
    (C.addOrd s o).Hom (D.addOrd s fun i => (o i).trans f.anc) where
  aux := f.aux
  ord := f.ord.add s.id
  anc := f.anc
  auxEmb i := f.auxEmb i
  ordEmb
  | .inl i => f.ordEmb i
  | .inr _ => HEq.rfl

@[implicit_reducible] def add (f : C.Hom D) (p : Pack P)
    (a : ∀ i, P.auxSupp (p.aux.g i) ↪ C.A)
    (o : ∀ i, P.ordSupp (p.ord.g i) ↪ C.A) :
    (C.add p a o).Hom
      (D.add p (fun i => (a i).trans f.anc) (fun i => (o i).trans f.anc)) :=
  (f.addAux _ a).addOrd _ o

theorem addAux_sq (f : C.Hom D) (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ C.A) :
    (C.addAuxFace s a).Sq (D.addAuxFace s _) f (f.addAux s a) where
  comm := rfl
  rest := by
    refine Pack.Hom.ext rfl ?_
    ext i; exact Empty.elim i

theorem addOrd_sq (f : C.Hom D) (s : Listd P.Ord)
    (o : ∀ i, P.ordSupp (s.g i) ↪ C.A) :
    (C.addOrdFace s o).Sq (D.addOrdFace s _) f (f.addOrd s o) where
  comm := rfl
  rest := by
    refine Pack.Hom.ext ?_ rfl
    ext i; exact Empty.elim i

theorem add_sq (f : C.Hom D) (p : Pack P)
    (a : ∀ i, P.auxSupp (p.aux.g i) ↪ C.A)
    (o : ∀ i, P.ordSupp (p.ord.g i) ↪ C.A) :
    (C.addFace p a o).Sq (D.addFace p _ _) f (f.add p a o) where
  comm := rfl
  rest := rfl

end Config.Hom

namespace Face

variable {C' D' : Config P}

namespace Sq

theorem id (f : Face C D p) : f.Sq f C.id D.id := ⟨rfl, rfl⟩

variable {f : Face C D p} {f' : Face C' D' p}
  {g : C.Hom C'} {h k : D.Hom D'}

theorem trans {f'' : Face E F p} {g' : C'.Hom E} {h' : D'.Hom F}
    (s : f.Sq f' g h) (t : f'.Sq f'' g' h') :
    f.Sq f'' (g.trans g') (h.trans h') where
  comm := by
    rw [← Config.Hom.trans_assoc, s.comm, Config.Hom.trans_assoc, t.comm]
    rfl
  rest := by
    rw [Config.Hom.trans_pack, ← Pack.Hom.trans_assoc, s.rest, t.rest]

theorem unique (s : f.Sq f' g h) (t : f.Sq f' g k) : h = k := by
  ext i
  · rcases f.auxPartition.cover i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact congrArg (fun z => z.aux.emb i) (s.comm.trans t.comm.symm)
    · exact congrArg (fun z => z.aux.emb i) (s.rest.trans t.rest.symm)
  · rcases f.ordPartition.cover i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact congrArg (fun z => z.ord.emb i) (s.comm.trans t.comm.symm)
    · exact congrArg (fun z => z.ord.emb i) (s.rest.trans t.rest.symm)
  · obtain ⟨i, rfl⟩ := f.surj i
    exact congrArg (fun z => z.anc i) (s.comm.trans t.comm.symm)

theorem anc (s : f.Sq f' g h) (i) :
    h.anc (f.anc i) = f'.anc (g.anc i) :=
  congrArg (fun z => z.anc i) s.comm

theorem aux (s : f.Sq f' g h) (i) :
    h.aux.emb (f.aux.emb i) = f'.aux.emb (g.aux.emb i) :=
  congrArg (fun z => z.aux.emb i) s.comm

theorem aux_rest (s : f.Sq f' g h) (i) :
    h.aux.emb (f.rest.aux.emb i) = f'.rest.aux.emb i :=
  congrArg (fun z => z.aux.emb i) s.rest

theorem ord (s : f.Sq f' g h) (i) :
    h.ord.emb (f.ord.emb i) = f'.ord.emb (g.ord.emb i) :=
  congrArg (fun z => z.ord.emb i) s.comm

theorem ord_rest (s : f.Sq f' g h) (i) :
    h.ord.emb (f.rest.ord.emb i) = f'.rest.ord.emb i :=
  congrArg (fun z => z.ord.emb i) s.rest

theorem separated (s : f.Sq f' g h) (sep : g.Separated) : h.Separated where
  aux i j k w := by
    rcases f'.auxPartition.cover i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨j, rfl⟩ := f.surj j
      rw [s.anc, f'.toHom.aux_apply] at w
      obtain ⟨i, rfl⟩ := sep.aux _ _ _ (f'.anc.injective w)
      exact ⟨_, s.aux i⟩
    · exact ⟨_, s.aux_rest i⟩
  ord i j k w := by
    rcases f'.ordPartition.cover i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨j, rfl⟩ := f.surj j
      rw [s.anc, f'.toHom.ord_apply] at w
      obtain ⟨i, rfl⟩ := sep.ord _ _ _ (f'.anc.injective w)
      exact ⟨_, s.ord i⟩
    · exact ⟨_, s.ord_rest i⟩

end Sq

/-- Successive deletion (delete q, then p). -/
@[implicit_reducible] def trans (f : Face C D p) (g : Face D E q) :
    Face C E (p.add q) where
  toHom := f.toHom.trans g.toHom
  surj := g.surj.comp f.surj
  rest := (f.rest.trans g.pack).elim g.rest
    { aux := fun _ _ => g.auxPartition.disjoint _ _
      ord := fun _ _ => g.ordPartition.disjoint _ _ }
  auxPartition := f.auxPartition.swap g.auxPartition
  ordPartition := f.ordPartition.swap g.ordPartition

@[implicit_reducible] def post (f : Face C D p) (e : D.Iso E) : Face C E p where
  toHom := f.toHom.trans e.toHom
  surj := e.anc_surj.comp f.surj
  rest := f.rest.trans e.pack
  auxPartition := f.auxPartition.trans _ e.aux_surj
  ordPartition := f.ordPartition.trans _ e.ord_surj

theorem post_sq (f : Face C D p) (e : D.Iso E) :
    f.Sq (f.post e) C.id e.toHom := ⟨rfl, rfl⟩

end Face

theorem Partition.pre {f : α ↪ γ} {g : β ↪ γ} (p : Partition f g)
    (e : δ ↪ α) (he : Surjective e) : Partition (e.trans f) g where
  disjoint i j := p.disjoint (e i) j
  cover k := by
    rcases p.cover k with ⟨i, rfl⟩ | h
    · obtain ⟨i, rfl⟩ := he i
      exact .inl ⟨i, rfl⟩
    · exact .inr h

namespace Face

@[implicit_reducible] def pre (f : Face C D p) (e : E.Iso C) : Face E D p where
  toHom := e.toHom.trans f.toHom
  surj := f.surj.comp e.anc_surj
  rest := f.rest
  auxPartition := f.auxPartition.pre _ e.aux_surj
  ordPartition := f.ordPartition.pre _ e.ord_surj

theorem pre_sq (f : Face C D p) (e : E.Iso C) :
    (f.pre e).Sq f e.toHom D.id := ⟨rfl, rfl⟩

end Face

namespace Config.Hom

theorem addAux_trans (f : C.Hom D) (g : D.Hom E) (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ C.A) :
    (f.trans g).addAux s a = (f.addAux s a).trans (g.addAux s _) :=
  ((f.trans g).addAux_sq s a).unique ((f.addAux_sq s a).trans (g.addAux_sq s _))

@[simp] theorem addAux_id (C : Config P) (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ C.A) :
    C.id.addAux s a = (C.addAux s a).id :=
  (C.id.addAux_sq s a).unique (.id _)

theorem addOrd_trans (f : C.Hom D) (g : D.Hom E) (s : Listd P.Ord)
    (a : ∀ i, P.ordSupp (s.g i) ↪ C.A) :
    (f.trans g).addOrd s a = (f.addOrd s a).trans (g.addOrd s _) :=
  ((f.trans g).addOrd_sq s a).unique ((f.addOrd_sq s a).trans (g.addOrd_sq s _))

@[simp] theorem addOrd_id (C : Config P) (s : Listd P.Ord)
    (a : ∀ i, P.ordSupp (s.g i) ↪ C.A) :
    C.id.addOrd s a = (C.addOrd s a).id :=
  (C.id.addOrd_sq s a).unique (.id _)

end Config.Hom
end OAI.NumberTheory.BSD.C10
