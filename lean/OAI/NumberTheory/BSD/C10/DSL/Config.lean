module
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open Function

universe u v w

structure Idx where
  carrier : Type
  [ft : Fintype carrier]
  [dec : DecidableEq carrier]

instance : CoeSort Idx Type := ⟨Idx.carrier⟩
attribute [instance] Idx.ft Idx.dec

namespace Idx

abbrev of (ι : Type) [Fintype ι] [DecidableEq ι] : Idx := ⟨ι⟩
abbrev empty := of Empty
abbrev unit := of Unit
abbrev sum (ι κ : Idx) := of (ι ⊕ κ)
abbrev prod (ι κ : Idx) := of (ι × κ)
abbrev sigma (ι : Idx) (κ : ι → Idx) := of (Σ i : ι, κ i)

end Idx

/-- Joint partition certificate on row embeddings. -/
structure Partition {α : Type u} {β : Type v} {γ : Type w}
    (f : α ↪ γ) (g : β ↪ γ) : Prop where
  disjoint : ∀ i j, f i ≠ g j
  cover : ∀ k, (∃ i, f i = k) ∨ ∃ j, g j = k

structure Listd (G : Type u) where
  ix : Idx
  g : ix → G

set_option linter.checkUnivs false in
structure Palette where
  Aux : Type u
  Ord : Type v
  auxSupp : Aux → Idx
  ordSupp : Ord → Idx

structure Pack (P : Palette) where
  aux : Listd P.Aux
  ord : Listd P.Ord

structure Config (P : Palette) extends Pack P where
  A : Idx
  auxEmb : ∀ i : aux.ix, P.auxSupp (aux.g i) ↪ A
  ordEmb : ∀ i : ord.ix, P.ordSupp (ord.g i) ↪ A

variable {G : Type u} {P : Palette}

@[ext]
structure Listd.Hom (S T : Listd G) where
  emb : S.ix ↪ T.ix
  g : ∀ i, T.g (emb i) = S.g i

@[ext]
structure Pack.Hom (S T : Pack P) where
  aux : S.aux.Hom T.aux
  ord : S.ord.Hom T.ord

@[ext]
structure Config.Hom (C D : Config P) extends pack : Pack.Hom C.toPack D.toPack where
  anc : C.A ↪ D.A
  auxEmb : ∀ i, HEq (D.auxEmb (aux.emb i)) ((C.auxEmb i).trans anc)
  ordEmb : ∀ i, HEq (D.ordEmb (ord.emb i)) ((C.ordEmb i).trans anc)

@[ext]
structure Face (C D : Config P) (p : Pack P) extends C.Hom D where
  surj : Surjective anc
  rest : p.Hom D.toPack
  auxPartition : Partition aux.emb rest.aux.emb
  ordPartition : Partition ord.emb rest.ord.emb

@[ext]
structure Block (C D : Config P) (p : Config P) extends C.Hom D where
  rest : p.Hom D
  auxPartition : Partition aux.emb rest.aux.emb
  ordPartition : Partition ord.emb rest.ord.emb
  ancPartition : Partition anc rest.anc

attribute [simp] Listd.Hom.g

namespace Listd

def id (S : Listd G) : S.Hom S where
  emb := Embedding.refl _
  g _ := rfl

@[simp]
theorem id_emb (S : Listd G) : S.id.emb = Embedding.refl S.ix := rfl

namespace Hom

variable {S T U V : Listd G}

def trans (f : S.Hom T) (g' : T.Hom U) : S.Hom U where
  emb := f.emb.trans g'.emb
  g i := (g'.g _).trans (f.g i)

@[simp]
theorem trans_emb (f : S.Hom T) (g : T.Hom U) :
    (f.trans g).emb = f.emb.trans g.emb := rfl

@[simp]
theorem id_trans (f : S.Hom T) : S.id.trans f = f := rfl

@[simp]
theorem trans_id (f : S.Hom T) : f.trans T.id = f := rfl

theorem trans_assoc (f : S.Hom T) (g : T.Hom U) (h : U.Hom V) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

@[simp]
theorem cancel_trans (h : T.Hom U) (f g : S.Hom T) :
    f.trans h = g.trans h ↔ f = g := by
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  ext i
  exact h.emb.injective (congrArg (fun x : S.Hom U => x.emb i) e)

end Hom
end Listd

namespace Pack

def id (S : Pack P) : S.Hom S := ⟨S.aux.id, S.ord.id⟩

@[simp]
theorem id_aux (S : Pack P) : S.id.aux = S.aux.id := rfl

@[simp]
theorem id_ord (S : Pack P) : S.id.ord = S.ord.id := rfl

namespace Hom

variable {S T U V : Pack P}

def trans (f : S.Hom T) (g : T.Hom U) : S.Hom U :=
  ⟨f.aux.trans g.aux, f.ord.trans g.ord⟩

@[simp]
theorem trans_aux (f : S.Hom T) (g : T.Hom U) : (f.trans g).aux = f.aux.trans g.aux := rfl

@[simp]
theorem trans_ord (f : S.Hom T) (g : T.Hom U) : (f.trans g).ord = f.ord.trans g.ord := rfl

@[simp]
theorem id_trans (f : S.Hom T) : S.id.trans f = f := rfl

@[simp]
theorem trans_id (f : S.Hom T) : f.trans T.id = f := rfl

theorem trans_assoc (f : S.Hom T) (g : T.Hom U) (h : U.Hom V) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

@[simp]
theorem cancel_trans (h : T.Hom U) (f g : S.Hom T) :
    f.trans h = g.trans h ↔ f = g := by
  simp only [Hom.ext_iff, trans_aux, trans_ord, Listd.Hom.cancel_trans]

end Hom
end Pack

theorem trans_heq_left {α α' β γ : Type}
    {f : α ↪ β} {f' : α' ↪ β} (hα : α = α') (hf : HEq f f') (g : β ↪ γ) :
    HEq (f.trans g) (f'.trans g) := by
  subst hα
  cases hf
  rfl

namespace Config

def id (S : Config P) : S.Hom S where
  pack := S.toPack.id
  anc := Embedding.refl _
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl

@[simp]
theorem id_pack (S : Config P) : S.id.pack = S.toPack.id := rfl

@[simp]
theorem id_anc (S : Config P) : S.id.anc = Embedding.refl S.A := rfl

namespace Hom

variable {S T U V : Config P}

def trans (f : S.Hom T) (g : T.Hom U) : S.Hom U where
  pack := f.pack.trans g.pack
  anc := f.anc.trans g.anc
  auxEmb i := (g.auxEmb (f.aux.emb i)).trans <|
    trans_heq_left (by rw [f.aux.g]) (f.auxEmb i) g.anc
  ordEmb i := (g.ordEmb (f.ord.emb i)).trans <|
    trans_heq_left (by rw [f.ord.g]) (f.ordEmb i) g.anc

@[simp]
theorem trans_pack (f : S.Hom T) (g : T.Hom U) : (f.trans g).pack = f.pack.trans g.pack := rfl

@[simp]
theorem trans_anc (f : S.Hom T) (g : T.Hom U) : (f.trans g).anc = f.anc.trans g.anc := rfl

@[simp]
theorem id_trans (f : S.Hom T) : S.id.trans f = f := rfl

@[simp]
theorem trans_id (f : S.Hom T) : f.trans T.id = f := rfl

theorem trans_assoc (f : S.Hom T) (g : T.Hom U) (h : U.Hom V) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

@[simp]
theorem cancel_trans (h : T.Hom U) (f g : S.Hom T) :
    f.trans h = g.trans h ↔ f = g := by
  have ha : f.anc.trans h.anc = g.anc.trans h.anc ↔ f.anc = g.anc := by
    constructor
    · intro e
      ext i
      exact h.anc.injective (DFunLike.congr_fun e i)
    · exact fun e => by rw [e]
  simp only [Hom.ext_iff, trans_pack, trans_anc,
    Pack.Hom.trans_aux, Pack.Hom.trans_ord, Listd.Hom.cancel_trans, ha]

end Hom
end Config

/-- A configuration isomorphism as a surjective homomorphism. -/
@[ext]
structure Config.Iso (C D : Config P) extends C.Hom D where
  anc_surj : Surjective anc
  aux_surj : Surjective aux.emb
  ord_surj : Surjective ord.emb

namespace Face

variable {C D C' D' : Config P} {p q : Pack P} {E : Config P}

/-- Commutes, preserving also complementary-pack labels. -/
structure Sq (f : Face C D p) (f' : Face C' D' p) (g : C.Hom C') (h : D.Hom D') : Prop where
  comm : f.toHom.trans h = g.trans f'.toHom
  rest : f.rest.trans h.pack = f'.rest

structure Square (f : Face C D p) (f' : Face C' D' p)
    (g : Face C C' q) (h : Face D D' q) : Prop extends f.Sq f' g.toHom h.toHom where
  cross : g.rest.trans f'.pack = h.rest

theorem Square.flip {f : Face C D p} {f' : Face C' D' p}
    {g : Face C C' q} {h : Face D D' q} (s : f.Square f' g h) :
    g.Square h f f' := ⟨⟨s.comm.symm, s.cross⟩, s.rest⟩

structure BlockSquare (f : Face C D p) (f' : Face C' D' p)
    (g : Block C C' E) (h : Block D D' E) : Prop extends f.Sq f' g.toHom h.toHom where
  cross : g.rest.trans f'.toHom = h.rest

end Face


/-- New groups are supported away from the old anchors. -/
structure Config.Hom.Separated {C D : Config P} (f : C.Hom D) : Prop where
  aux : ∀ i j k, D.auxEmb i k = f.anc j → ∃ r, f.aux.emb r = i
  ord : ∀ i j k, D.ordEmb i k = f.anc j → ∃ r, f.ord.emb r = i

/-- All groups auxiliary. -/
abbrev Config.Pure (C : Config P) := IsEmpty C.ord.ix

namespace Listd

@[implicit_reducible] def nil (G : Type u) : Listd G := ⟨.empty, Empty.elim⟩

@[implicit_reducible] def sing (g : G) : Listd G := ⟨.unit, fun _ => g⟩

@[implicit_reducible] def add (S T : Listd G) : Listd G :=
  ⟨S.ix.sum T.ix, Sum.elim S.g T.g⟩

end Listd

namespace Pack

@[implicit_reducible] def nil (P : Palette) : Pack P := ⟨.nil _, .nil _⟩

@[implicit_reducible] def ofAux (P : Palette) (s : Listd P.Aux) : Pack P := ⟨s, .nil _⟩

@[implicit_reducible] def ofOrd (P : Palette) (s : Listd P.Ord) : Pack P := ⟨.nil _, s⟩

@[implicit_reducible] def add (S T : Pack P) : Pack P :=
  ⟨S.aux.add T.aux, S.ord.add T.ord⟩

end Pack


namespace Config

@[instance_reducible] def blank (P : Palette) (A : Idx) : Config P :=
  ⟨.nil _, A, (fun i => Empty.elim i), (fun i => Empty.elim i)⟩

@[implicit_reducible] def ofAux (P : Palette) (A : Idx) (s : Listd P.Aux)
    (e : ∀ i, P.auxSupp (s.g i) ↪ A) : Config P :=
  ⟨.ofAux _ s, A, e, (fun i => Empty.elim i)⟩

/-- Change anchors. -/
@[instance_reducible] def push (C : Config P) (B : Idx) (e : C.A ↪ B) : Config P :=
  ⟨C.toPack, B, fun i => (C.auxEmb i).trans e, fun i => (C.ordEmb i).trans e⟩

/-- Add a list of auxiliary groups. -/
@[implicit_reducible] def addAux (C : Config P) (s : Listd P.Aux)
    (e : ∀ i, P.auxSupp (s.g i) ↪ C.A) : Config P :=
  ⟨⟨C.aux.add s, C.ord⟩, C.A,
    Sum.rec C.auxEmb e, C.ordEmb⟩

/-- Add a list of ordinary groups. -/
@[implicit_reducible] def addOrd (C : Config P) (s : Listd P.Ord)
    (e : ∀ i, P.ordSupp (s.g i) ↪ C.A) : Config P :=
  ⟨⟨C.aux, C.ord.add s⟩, C.A, C.auxEmb,
    Sum.rec C.ordEmb e⟩

/-- Add arbitrary groups from a pack. -/
@[implicit_reducible] def add (C : Config P) (s : Pack P)
    (a : ∀ i, P.auxSupp (s.aux.g i) ↪ C.A)
    (o : ∀ i, P.ordSupp (s.ord.g i) ↪ C.A) : Config P :=
  (C.addAux s.aux a).addOrd s.ord o

/-- Disjoint sum. -/
@[instance_reducible] def sum (C D : Config P) : Config P :=
  (C.push (C.A.sum D.A) Embedding.inl).add D.toPack
    (fun i => (D.auxEmb i).trans Embedding.inr)
    (fun i => (D.ordEmb i).trans Embedding.inr)

end Config

end OAI.NumberTheory.BSD.C10
