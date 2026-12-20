module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Atom
public import OAI.NumberTheory.BSD.RADCOM.HMat.Block

/-!
# Concatenation operations on pins/atoms

No hidden retags: exact tag preservation holds under the indicated
separation hypotheses only.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09
open scoped Classical

/-! ## Embedding pairs, colors -/

section

variable {ι κ σ : Type}

/-- Two functions have disjoint ranges. -/
def Sep (f : ι → σ) (g : κ → σ) : Prop := ∀ i j, f i ≠ g j

lemma Sep.symm {f : ι → σ} {g : κ → σ} (h : Sep f g) : Sep g f := fun _ _ => (h _ _).symm

/-- Stitch two embeddings on disjoint colors. -/
def stitch (f : ι ↪ σ) (g : κ ↪ σ) (h : Sep f g) : ι ⊕ κ ↪ σ :=
  ⟨Sum.elim f g, by
    rintro (i | j) (k | l) eq
    · exact congrArg _ (f.injective eq)
    · exact False.elim (h i l eq)
    · exact False.elim (h k j eq.symm)
    · exact congrArg _ (g.injective eq)⟩

@[simp] lemma stitch_inl (f : ι ↪ σ) (g : κ ↪ σ) (h : Sep f g) (i) :
    stitch f g h (.inl i) = f i := rfl
@[simp] lemma stitch_inr (f : ι ↪ σ) (g : κ ↪ σ) (h : Sep f g) (i) :
    stitch f g h (.inr i) = g i := rfl

/-- Pick fresh colors vs a finite set. -/
lemma freshColors [Infinite σ] {s : Set σ} (hs : s.Finite) (κ : Type) [Countable κ] :
    ∃ f : κ ↪ σ, ∀ j, f j ∉ s := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat κ
  let e : κ ↪ ↥(sᶜ) := (⟨g, hg⟩ : κ ↪ ℕ).trans (hs.infinite_compl.natEmbedding _)
  exact ⟨e.trans (.subtype _), fun j => (e j).property⟩

variable [Finite ι] [Finite κ] [Infinite σ]

lemma exists_sep (f : ι → σ) : ∃ g : κ ↪ σ, Sep f g := by
  obtain ⟨g, hg⟩ := freshColors (Set.finite_range f) κ
  exact ⟨g, fun i j h => hg j ⟨i, h⟩⟩

/-- Stitch with fresh right colors in case of conflict. -/
def stitch' (f : ι ↪ σ) (g : κ ↪ σ) : ι ⊕ κ ↪ σ :=
  if h : Sep f g then stitch f g h
  else stitch f (exists_sep f).choose (exists_sep f).choose_spec

@[simp] lemma stitch'_inl (f : ι ↪ σ) (g : κ ↪ σ) (i) :
    stitch' f g (.inl i) = f i := by rw [stitch']; split <;> rfl

lemma stitch'_inr {f : ι ↪ σ} {g : κ ↪ σ} (h : Sep f g) (i) :
    stitch' f g (.inr i) = g i := by rw [stitch', dite_eq_left h]; rfl

end

/-! ## Pins concatenation -/

variable {I I' : Type}

namespace Pins

/-- Concatenate pin lists at the same anchors, left first. -/
@[instance_reducible]
def cat (P R : Pins I) : Pins I := ⟨P.J ⊕ R.J, P.mat.hcat R.mat⟩

theorem cat_mat (P R : Pins I) : (P.cat R).mat = P.mat.hcat R.mat := rfl

@[simp] theorem cat_mat_inl (P R : Pins I) (i j) :
    (P.cat R).mat i (.inl j) = P.mat i j := rfl

@[simp] theorem cat_mat_inr (P R : Pins I) (i j) :
    (P.cat R).mat i (.inr j) = R.mat i j := rfl

variable [Finite I]

def inl (P R : Pins I) : PinEmb P (P.cat R) :=
  ⟨.refl _, .inl, by
    rw [select_emb_refl, QMat.adj_one, QMat.one_mul]
    ext i j : 1
    rw [QMat.mul_adj_select_apply]
    rfl⟩

def inr (P R : Pins I) : PinEmb R (P.cat R) :=
  ⟨.refl _, .inr, by
    rw [select_emb_refl, QMat.adj_one, QMat.one_mul]
    ext i j : 1
    rw [QMat.mul_adj_select_apply]
    rfl⟩

@[simp] theorem inl_anc (P R : Pins I) : (P.inl R).anc = .refl _ := rfl
@[simp] theorem inr_anc (P R : Pins I) : (P.inr R).anc = .refl _ := rfl
@[simp] theorem inl_pin_apply (P R : Pins I) (j) : (P.inl R).pin j = .inl j := rfl
@[simp] theorem inr_pin_apply (P R : Pins I) (j) : (P.inr R).pin j = .inr j := rfl

end Pins

namespace PinEmb

variable [Finite I]

theorem push_at {J : Type} (A : QMat I J) (f : I ↪ I') (i j) :
    ((QMat.select f).adj * A) (f i) j = A i j := by
  rw [← QMat.select_mul_apply, ← QMat.mul_assoc, QMat.select_mul_adj f.injective, QMat.one_mul]

theorem push_off {J : Type} (A : QMat I J) (f : I ↪ I') (i j) (h : i ∉ Set.range f) :
    ((QMat.select f).adj * A) i j = 0 := by
  have ne (i') : f i' ≠ i := fun p => h ⟨_, p⟩
  simp [QMat.mul_apply, QMat.adj_apply, QMat.select_apply, ne]

theorem compat_iff {J J' : Type} [Finite J] {f : I ↪ I'} {g : J → J'}
    {A : QMat I J} {B : QMat I' J'} :
    B * (QMat.select g).adj = (QMat.select f).adj * A ↔
    (∀ i j, B (f i) (g j) = A i j) ∧ (∀ i ∉ Set.range f, ∀ j, B i (g j) = 0) := by
  constructor
  · intro h
    exact ⟨fun i j => by rw [← QMat.mul_adj_select_apply, h, push_at],
      fun i hi j => by rw [← QMat.mul_adj_select_apply, h, push_off _ _ _ _ hi]⟩
  · rintro ⟨hp, hq⟩
    ext i j : 1
    rw [QMat.mul_adj_select_apply]
    by_cases hi : i ∈ Set.range f
    · obtain ⟨i', rfl⟩ := hi; rw [hp, push_at]
    · rw [hq _ hi, push_off _ _ _ _ hi]

variable {P R : Pins I} {Q : Pins I'}

theorem mat_at (e : PinEmb P Q) (i j) : Q.mat (e.anc i) (e.pin j) = P.mat i j :=
  (compat_iff.mp e.compat).1 i j

theorem mat_off (e : PinEmb P Q) {i} (hi : i ∉ Set.range e.anc) (j) :
    Q.mat i (e.pin j) = 0 :=
  (compat_iff.mp e.compat).2 i hi j

/-- Combine pin embeddings on the same anchor embedding. -/
def sum (e : PinEmb P Q) (g : PinEmb R Q) (ha : e.anc = g.anc) (hs : Sep e.pin g.pin) :
    PinEmb (P.cat R) Q where
  anc := e.anc
  pin := stitch _ _ hs
  compat := by
    apply compat_iff.mpr
    constructor
    · rintro i (j | j)
      · exact e.mat_at ..
      · rw [ha]; exact g.mat_at ..
    · rintro i h (j | j)
      · exact e.mat_off h j
      · exact g.mat_off (ha ▸ h) j

end PinEmb

/-! ## Atom concatenation -/

namespace Atom

/-- Joint query system: `A` then `B`. Keeps tags if separate (left priority). -/
@[instance_reducible]
def cat (A B : Atom I) : Atom I where
  spr := A.spr.cat B.spr
  tint := stitch' A.tint B.tint
  K := A.K ⊕ B.K
  ind := Sum.elim A.ind B.ind
  ink := stitch' A.ink B.ink
  bg := A.bg.block B.bg 0

/-- Prepend pins to atom. Keeps tags if separate (pins priority). -/
@[instance_reducible]
def withPins (A : Atom I) (P : Pins I) (t : P.J ↪ Shade) : Atom I :=
  { A with spr := P.cat A.spr, tint := stitch' t A.tint }

/-- Append individual to atom. Keeps tags if separate (atom priority). -/
@[instance_reducible]
def withInd (A : Atom I) (v : Ind I) (k : ℕ) : Atom I :=
  { A with
    K := A.K ⊕ Unit
    fin := inferInstance
    ind := Sum.elim A.ind (fun _ => v)
    ink := stitch' A.ink (v.atom k).ink
    bg := A.bg.block 0 0 }

end Atom


namespace Ind

lemma ask_map (v : Ind I) (f : I ↪ I') (i) :
    (v.map f).ask (f i) = v.ask i := f.injective.extend_apply ..

lemma ask_off (v : Ind I) (f : I ↪ I') {i} (h : i ∉ Set.range f) :
    (v.map f).ask i = 0 := Function.extend_apply' _ _ _ h

@[simp] lemma b_map (v : Ind I) (f : I ↪ I') : (v.map f).b = v.b := rfl
@[simp] lemma h_map (v : Ind I) (f : I ↪ I') : (v.map f).h = v.h := rfl

@[simp] lemma map_refl (v : Ind I) : v.map (.refl _) = v :=
  Ind.ext (funext fun i => ask_map v (.refl _) i) rfl rfl

lemma map_trans (v : Ind I) (f : I ↪ I') {I'' : Type} (g : I' ↪ I'') :
    v.map (f.trans g) = (v.map f).map g := by
  refine Ind.ext ?_ rfl rfl
  funext i
  by_cases hi : i ∈ Set.range (f.trans g)
  · obtain ⟨j,rfl⟩ := hi
    rw [ask_map]
    change _ = ((v.map f).map g).ask (g (f j))
    rw [ask_map, ask_map]
  rw [ask_off _ _ hi]
  by_cases hi' : i ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hi'
    rw [ask_map, ask_off]
    rintro ⟨k,rfl⟩
    exact hi ⟨k,rfl⟩
  rw [ask_off _ _ hi']

end Ind

namespace Atom

variable [Finite I]

/-- Either side embeds in concatenation. -/
def inl (A B : Atom I) : AtomEmb (.refl _) A (A.cat B) where
  spr := .inl
  ind := .inl
  cols := (A.spr.inl B.spr).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

def inr (A B : Atom I) : AtomEmb (.refl _) B (A.cat B) where
  spr := .inr
  ind := .inr
  cols := (A.spr.inr B.spr).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

theorem preserving_inl (A B : Atom I) : (A.inl B).Preserving :=
  ⟨stitch'_inl A.tint B.tint, stitch'_inl A.ink B.ink⟩

theorem preserving_inr {A B : Atom I} (ht : Sep A.tint B.tint) (hi : Sep A.ink B.ink) :
    (A.inr B).Preserving :=
  ⟨stitch'_inr ht, stitch'_inr hi⟩

def inclPins (A : Atom I) (P : Pins I) (t : P.J ↪ Shade) :
    AtomEmb (.refl _) (P.atom t) (A.withPins P t) where
  spr := .inl
  ind := show Empty ↪ _ from Function.Embedding.ofIsEmpty
  cols := (P.inl A.spr).compat
  verts k := Empty.elim k
  edges k := Empty.elim k

def toWithPins (A : Atom I) (P : Pins I) (t : P.J ↪ Shade) :
    AtomEmb (.refl _) A (A.withPins P t) where
  spr := .inr
  ind := .refl _
  cols := (P.inr A.spr).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

theorem preserving_inclPins (A : Atom I) (P : Pins I) (t : P.J ↪ Shade) :
    (A.inclPins P t).Preserving :=
  ⟨stitch'_inl t A.tint, fun k => Empty.elim k⟩

theorem preserving_toWithPins {A : Atom I} {P : Pins I} {t : P.J ↪ Shade} (h : Sep t A.tint) :
    (A.toWithPins P t).Preserving :=
  ⟨stitch'_inr h, fun _ => rfl⟩

def toWithInd (A : Atom I) (v : Ind I) (k : ℕ) :
    AtomEmb (.refl _) A (A.withInd v k) where
  spr := .refl _
  ind := .inl
  cols := (PinEmb.refl A.spr).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

theorem preserving_toWithInd (A : Atom I) (v : Ind I) (k : ℕ) :
    (A.toWithInd v k).Preserving :=
  ⟨fun _ => rfl, stitch'_inl A.ink (v.atom k).ink⟩

def inclInd (A : Atom I) (v : Ind I) (k : ℕ) :
    AtomEmb (.refl _) (v.atom k) (A.withInd v k) where
  spr := show Empty ↪ _ from Function.Embedding.ofIsEmpty
  ind := .inr
  cols := QMat.ext fun _ j => Empty.elim j
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

theorem preserving_inclInd {A : Atom I} (v : Ind I) {k : ℕ} (hk : k ∉ Set.range A.ink) :
    (A.inclInd v k).Preserving := by
  have hs : Sep A.ink (v.atom k).ink := fun _ _ he => hk ⟨_, he⟩
  exact ⟨fun j => Empty.elim j, stitch'_inr hs⟩

/-- Lift with no other changes. -/
def mapEmb (A : Atom I) (f : I ↪ I') : AtomEmb f A (A.map f) where
  spr := .refl _
  ind := .refl _
  cols := (A.spr.mapEmb f).compat
  verts _ := rfl
  edges _ _ := rfl

theorem preserving_mapEmb (A : Atom I) (f : I ↪ I') : (A.mapEmb f).Preserving :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem full_mapEmb (A : Atom I) (f : I ↪ I') : (A.mapEmb f).Full :=
  ⟨Function.surjective_id, Function.surjective_id⟩

end Atom

namespace AtomEmb

variable [Finite I] {A : Atom I} {B : Atom I'} {f : I ↪ I'}

/-- Forget individuals, colors. -/
def pins (e : AtomEmb f A B) : PinEmb A.spr B.spr := ⟨f, e.spr, e.cols⟩

def refl (A : Atom I) : AtomEmb (.refl _) A A where
  spr := .refl _
  ind := .refl _
  cols := (PinEmb.refl A.spr).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

theorem preserving_refl (A : Atom I) : (refl A).Preserving :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem full_refl (A : Atom I) : (refl A).Full :=
  ⟨Function.surjective_id, Function.surjective_id⟩

section

variable [Finite I'] {I'' : Type} {C : Atom I''} {g : I' ↪ I''}

def trans (e : AtomEmb f A B) (b : AtomEmb g B C) : AtomEmb (f.trans g) A C where
  spr := e.spr.trans b.spr
  ind := e.ind.trans b.ind
  cols := (e.pins.trans b.pins).compat
  verts k := by change C.ind (b.ind (e.ind k)) = _; rw [b.verts, e.verts, Ind.map_trans]
  edges k l := (b.edges (e.ind k) (e.ind l)).trans (e.edges ..)

variable {e : AtomEmb f A B} {b : AtomEmb g B C}

theorem Preserving.trans (he : e.Preserving) (hb : b.Preserving) :
    (e.trans b).Preserving :=
  ⟨fun _ => (hb.tint _).trans (he.tint _), fun _ => (hb.ink _).trans (he.ink _)⟩

theorem Full.trans (he : e.Full) (hb : b.Full) : (e.trans b).Full :=
  ⟨hb.spr.comp he.spr, hb.ind.comp he.ind⟩

end

/-- Embeddings witnessing two independent atom chunks within the same larger atom. -/
structure Apart {A' : Atom I} (e : AtomEmb f A B) (e' : AtomEmb f A' B) : Prop where
  spread : Sep e.spr e'.spr
  individuals : Sep e.ind e'.ind
  cross : ∀ k l, B.bg (e.ind k) (e'.ind l) = 0

variable {A' : Atom I} {e : AtomEmb f A B} {e' : AtomEmb f A' B}

/-- Combine two embeddings into their concatenation. -/
def sum (e : AtomEmb f A B) (e' : AtomEmb f A' B) (h : Apart e e') :
    AtomEmb f (A.cat A') B where
  spr := stitch _ _ h.spread
  ind := stitch _ _ h.individuals
  cols := (e.pins.sum e'.pins rfl h.spread).compat
  verts := by rintro (k|k); exact e.verts k; exact e'.verts k
  edges := by
    rintro (k|k) (l|l)
    · exact e.edges k l
    · exact h.cross ..
    · rw [← B.bg.flip]
      exact congrArg star (h.cross ..)
    · exact e'.edges k l

theorem Preserving.sum (he : e.Preserving) (he' : e'.Preserving) (h : Apart e e') :
    (e.sum e' h).Preserving := by
  have hs : Sep A.tint A'.tint := by
    intro j j'
    rw [← he.tint, ← he'.tint]
    exact B.tint.injective.ne (h.spread j j')
  have hk : Sep A.ink A'.ink := by
    intro j j'
    rw [← he.ink, ← he'.ink]
    exact B.ink.injective.ne (h.individuals j j')
  constructor
  · rintro (j|j)
    · exact (he.tint j).trans (stitch'_inl _ _ _).symm
    · exact (he'.tint j).trans (stitch'_inr hs _).symm
  · rintro (j|j)
    · exact (he.ink j).trans (stitch'_inl _ _ _).symm
    · exact (he'.ink j).trans (stitch'_inr hk _).symm

end AtomEmb

end OAI.NumberTheory.BSD.RADCOM.C10
