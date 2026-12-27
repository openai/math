module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Token.TokenMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Reindex

/-!
# Transport of tokens

To show that a family of morphisms represents a morphism, one can test
on tokens. This gives a convenient strategy for coherence morphisms:
`transport_ext`, then introduce token parameters, simplify by token rules,
finish via constructors (`transport_tok`).

-/

@[expose] public section
noncomputable section

universe w v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport

open _root_.CategoryTheory CategoryTheory Category Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {I : Type w} {C : I → Type u} {D : Type u'}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable [∀ i, MonoidalCategory (C i)] [MonoidalCategory D]
variable {R : Transport C D}

namespace Rep

open Token

variable [R.P.IsMonoidal] [R.F.Monoidal]
variable {X Y : ∀ i, C i} {A B : D}
variable {x : R.Rep X A} {y : R.Rep Y B}
variable {a : ∀ i, Token (X i)} {b : Token A}

/-- Relation between tokens: coming from a common token. -/
def Tok (x : R.Rep X A) (a : ∀ i, Token (X i)) (b : Token A) : Prop :=
  ∃ t : Token x.family, (∀ i, t.map (R.P.ι ⋙ Pi.eval C i) = a i) ∧
    ap x.iso.hom (t.map R.F) = b

lemma Tok.blank (x : R.Rep X A) : x.Tok (fun _ => .blank) .blank :=
  ⟨.blank, fun _ => rfl, rfl⟩

lemma Tok.ap {f : ∀ i, X i ⟶ Y i} {g : A ⟶ B}
    (h : x.Tok a b) (k : x.Hom y f g) :
    y.Tok (fun i => Token.ap (f i) (a i)) (Token.ap g b) := by
  obtain ⟨t, h, rfl⟩ := h
  refine ⟨Token.ap (x.liftHom y f) t, fun i => ?_, ?_⟩
  · exact (ap_map (R.P.ι ⋙ Pi.eval C i) (x.liftHom y f) _).symm.trans
      (congrArg (Token.ap (f i)) (h i))
  · rw [← ap_map, ← ap_comp, ← ap_comp, k.comm]

lemma Tok.unit : R.unit.Tok (fun _ => .unit) .unit := by
  refine ⟨.unit, fun i => ?_, ap_η R.F⟩
  refine (ap_ε (R.P.ι ⋙ Pi.eval C i)).symm.trans ?_
  change Token.ap (𝟙 (𝟙_ _) ≫ 𝟙 _) _ = _
  simp

section Unique

variable [Nonempty I]

omit [MonoidalCategory D] [∀ i, MonoidalCategory (C i)] [R.P.IsMonoidal] [R.F.Monoidal] in
private lemma list_unique {s t : Src R.P.FullSubcategory}
    (h : ∀ i, s.fmap (R.P.ι ⋙ Pi.eval C i).obj = t.fmap (R.P.ι ⋙ Pi.eval C i).obj) :
    s = t := by
  obtain ⟨i⟩ := ‹Nonempty I›
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons => cases h i
  | cons x s ih =>
    cases t with
    | nil => cases h i
    | cons y t =>
      rw [ih (fun i => (List.cons.inj (h i)).2)]
      have h1 := congrArg Prod.fst (List.cons.inj (h i)).1
      rw [show x = y from Prod.ext h1 ?_]
      ext j
      exact congrArg Prod.snd (List.cons.inj (h j)).1

omit [MonoidalCategory D] [R.F.Monoidal] in
private lemma token_unique {t s : Token x.family}
    (h : ∀ i, t.map (R.P.ι ⋙ Pi.eval C i) = s.map (R.P.ι ⋙ Pi.eval C i)) :
    t = s := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rcases t with _ | ⟨t, f⟩ <;> rcases s with _ | ⟨s, g⟩
  · rfl
  · cases h i
  · cases h i
  obtain rfl := list_unique (fun j => (Token.mk.inj (h j)).1)
  rw [show f = g from ?_]
  ext j
  have e := (cancel_epi _).mp (eq_of_heq (Token.mk.inj (h j)).2)
  exact e

lemma Tok.unique {b' : Token A} (h : x.Tok a b) (k : x.Tok a b') :
    b = b' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := k
  rw [token_unique fun i => (ht i).trans (hs i).symm]

end Unique

/-- A generating system of represented tokens. -/
structure Samples (x : R.Rep X A) {P : Type*}
    (a : P → ∀ i, Token (X i)) (b : P → Token A) : Prop where
  gen : Generates b
  related : ∀ p, x.Tok (a p) (b p)

lemma Samples.ext {P : Type*} {a : P → ∀ i, Token (X i)} {b : P → Token A}
    (s : x.Samples a b) {f : ∀ i, X i ⟶ Y i} {g : A ⟶ B}
    (h : ∀ p, y.Tok (fun i => ap (f i) (a p i)) (ap g (b p))) :
    x.Hom y f g := by
  cases isEmpty_or_nonempty I
  · have e : 𝟙 A = 0 := x.id.eq_of (x.zero x) (fun i => isEmptyElim i)
    constructor
    simpa only [id_comp] using show 𝟙 A ≫ x.map y f = 𝟙 A ≫ g by rw [e, zero_comp, zero_comp]
  · exact ⟨s.gen.ext fun p => ((s.related p).ap (x.hom_map y f)).unique (h p)⟩

/-- An arbitrary sample token. -/
structure Pebble (x : R.Rep X A) where
  src : ∀ i, Token (X i)
  dst : Token A
  related : x.Tok src dst

lemma Samples.atom : x.Samples (fun p : x.Pebble => p.src) (fun p => p.dst) where
  gen := by
    intro lo
    obtain ⟨hi, hle, t, s, hs, e, he⟩ := Generates.map_atom R.F (X := x.family) lo
    exact ⟨hi, hle, ⟨_, _, t, fun _ => rfl, rfl⟩, s, hs, e ≪≫ x.iso,
      (congrArg (ap x.iso.hom) he).trans (ap_mk ..)⟩
  related := Pebble.related

lemma Samples.unit : R.unit.Samples (fun _ : Unit => fun _ => .unit) (fun _ => .unit) where
  gen := Generates.unit
  related _ := Tok.unit

end Rep

namespace Rep

open Token

variable [∀ i, SymmetricCategory (C i)] [SymmetricCategory D]
variable [R.P.IsMonoidal] [R.F.Braided]
variable {X Y : ∀ i, C i} {A B : D}
variable {x : R.Rep X A} {y : R.Rep Y B}

protected lemma Tok.tensor {a : ∀ i, Token (X i)} {b : Token A}
    {c : ∀ i, Token (Y i)} {d : Token B} (h : x.Tok a b) (k : y.Tok c d) :
    (x.tensor y).Tok (fun i => (a i).tensor (c i)) (b.tensor d) := by
  obtain ⟨t, h, rfl⟩ := h
  obtain ⟨s, k, rfl⟩ := k
  refine ⟨t.tensor s, fun i => ?_, ?_⟩
  · refine (ap_μ (R.P.ι ⋙ Pi.eval C i) t s).symm.trans ?_
    change Token.ap (𝟙 _ ≫ 𝟙 _) _ = _
    erw [h i, k i, comp_id, ap_id]
  · erw [tensor_iso_hom, ap_comp, ap_δ, ap_tensorHom]

protected lemma Samples.tensor {P Q : Type*}
    {a : P → ∀ i, Token (X i)} {b : P → Token A}
    {c : Q → ∀ i, Token (Y i)} {d : Q → Token B}
    (h : x.Samples a b) (k : y.Samples c d) :
    (x.tensor y).Samples (fun p : P × Q => fun i => (a p.1 i).tensor (c p.2 i))
      (fun p => (b p.1).tensor (d p.2)) where
  gen := h.gen.tensor k.gen
  related p := (h.related p.1).tensor (k.related p.2)

lemma Tok.list {J : Type*} {X : J → ∀ i, C i} {A : J → D} {x : ∀ j, R.Rep (X j) (A j)}
    {a : ∀ j i, Token (X j i)} {b : ∀ j, Token (A j)}
    (h : ∀ j, (x j).Tok (a j) (b j)) (s : List J) :
    (tlist x s).Tok (fun i => list (fun j => a j i) s) (list b s) := by
  induction s with
  | nil => exact Tok.unit
  | cons j s ih => exact (h j).tensor ih

lemma Tok.pi {J : Type*} [Finite J] {X : J → ∀ i, C i} {A : J → D} {x : ∀ j, R.Rep (X j) (A j)}
    {a : ∀ j i, Token (X j i)} {b : ∀ j, Token (A j)}
    (h : ∀ j, (x j).Tok (a j) (b j)) :
    (tpi x).Tok (fun i => pi (fun j => a j i)) (pi b) := by
  rw [tpi_def]
  exact Tok.list h _

lemma Samples.pi {J : Type*} [Finite J] {X : J → ∀ i, C i} {A : J → D}
    {x : ∀ j, R.Rep (X j) (A j)}
    {P : J → Type*} {a : ∀ j, P j → ∀ i, Token (X j i)} {b : ∀ j, P j → Token (A j)}
    (h : ∀ j, (x j).Samples (a j) (b j)) :
    (tpi x).Samples (fun p => fun i => pi (fun j => a j (p j) i))
      (fun p : ∀ j, P j => pi (fun j => b j (p j))) where
  gen := Generates.pi (fun j => (h j).gen)
  related p := Tok.pi (fun j => (h j).related (p j))

/-- Build a system of samples decomposed on tensor expressions. -/
macro "transport_samples" : tactic => `(tactic|
  focus with_reducible
    repeat'
      first
      | apply Samples.unit
      | apply Samples.tensor
      | (apply Samples.pi; intro)
      | apply Samples.atom)

/-- To show that a family of morphisms represents a morphism, show that it
maps pure tensors of related tokens to related tokens. This tactic finds a
system of samples by decomposing the source along `R.unit`, `x.tensor y` and
`Rep.tpi` at reducible transparency. Leaves a goal universally quantified
over parameter(s) in `x.Pebble` at leaves. Similar to `token_ext`. -/
macro "transport_ext" : tactic => `(tactic|
  (apply Samples.ext
   · transport_samples
   token_curry))

/-- Prove tokens related by applying constructors recursively. -/
macro "transport_tok" : tactic => `(tactic|
  focus with_reducible
    repeat'
      first
      | apply Pebble.related
      | apply Tok.unit
      | apply Tok.tensor
      | (apply Tok.pi; intro))

end Rep

/-! ### Reindexing isomorphisms -/

namespace Rep

omit [∀ i, MonoidalCategory (C i)] [MonoidalCategory D] in
lemma Hom.of_inv {X Y} {A B} {x : R.Rep X A} {y : R.Rep Y B}
    {f : ∀ i, X i ≅ Y i} {g : A ≅ B}
    (h : y.Hom x (fun i => (f i).inv) g.inv) :
    x.Hom y (fun i => (f i).hom) g.hom :=
  Hom.iso_inv (f := fun i => (f i).symm) (a := g.symm) h

variable [∀ i, SymmetricCategory (C i)] [SymmetricCategory D]
variable [R.P.IsMonoidal] [R.F.Braided]
variable {J K : Type*} [Finite J] [Finite K]
variable {X Y : J → ∀ i, C i} {A B : J → D}

lemma reindex_hom (e : K ≃ J) (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi (fun k => x (e k))).Hom (tpi x)
      (fun i => (tensorPi.reindex e (fun j => X j i)).hom) (tensorPi.reindex e A).hom := by
  apply Hom.of_inv
  transport_ext
  intros
  simp
  transport_tok

lemma unitIso_hom :
    (tpi (fun _ : J => R.unit)).Hom R.unit
      (fun _ => (tensorPi.unitIso _ _).hom) (tensorPi.unitIso _ _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma empty_hom [IsEmpty J] (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi x).Hom R.unit
      (fun _ => (tensorPi.empty _).hom) (tensorPi.empty _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma singleton_hom [Subsingleton J] (j : J) (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi x).Hom (x j)
      (fun _ => (tensorPi.singleton j _).hom) (tensorPi.singleton j _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma split_hom (p : J → Prop) (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi x).Hom
      ((tpi (fun j : {j // p j} => x j)).tensor (tpi (fun j : {j // ¬ p j} => x j)))
      (fun _ => (tensorPi.split p _).hom) (tensorPi.split p _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma extract_hom (j : J) (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi x).Hom ((x j).tensor (tpi (fun k : {k // k ≠ j} => x k)))
      (fun _ => (tensorPi.extract j _).hom) (tensorPi.extract j _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma sum_hom {X : J ⊕ K → ∀ i, C i} {A : J ⊕ K → D}
    (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi x).Hom ((tpi (fun j => x (.inl j))).tensor (tpi (fun k => x (.inr k))))
      (fun _ => (tensorPi.sum _).hom) (tensorPi.sum _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma prod_hom {X : J × K → ∀ i, C i} {A : J × K → D}
    (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi x).Hom (tpi (fun j => tpi (fun k => x (j, k))))
      (fun _ => (tensorPi.prod _).hom) (tensorPi.prod _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma sigma_hom {L : J → Type*} [∀ j, Finite (L j)]
    {X : (Σ j, L j) → ∀ i, C i} {A : (Σ j, L j) → D}
    (x : ∀ j, R.Rep (X j) (A j)) :
    (tpi x).Hom (tpi (fun j => tpi (fun k => x ⟨j, k⟩)))
      (fun _ => (tensorPi.sigma _).hom) (tensorPi.sigma _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma distribute_hom (x : ∀ j, R.Rep (X j) (A j)) (y : ∀ j, R.Rep (Y j) (B j)) :
    (tpi (fun j => (x j).tensor (y j))).Hom ((tpi x).tensor (tpi y))
      (fun _ => (tensorPi.distribute _ _).hom) (tensorPi.distribute _ _).hom := by
  transport_ext
  intros
  simp
  transport_tok

lemma toList_hom (x : ∀ j, R.Rep (X j) (A j)) (s : List J) (hd : s.Nodup) (hs : ∀ j, j ∈ s) :
    (tpi x).Hom (tlist x s)
      (fun _ => (tensorPi.toList _ s hd hs).hom) (tensorPi.toList _ s hd hs).hom := by
  transport_ext
  intros
  simp
  apply Tok.list
  intro
  transport_tok

lemma congr_hom {Y : K → ∀ i, C i} {B : K → D}
    {x : ∀ j, R.Rep (X j) (A j)} {y : ∀ k, R.Rep (Y k) (B k)}
    (e : J ≃ K) {f : ∀ j i, X j i ≅ Y (e j) i} {g : ∀ j, A j ≅ B (e j)}
    (h : ∀ j, (x j).Hom (y (e j)) (fun i => (f j i).hom) (g j).hom) :
    (tpi x).Hom (tpi y)
      (fun i => (tensorPi.congr e (Y := fun k => Y k i) (fun j => f j i)).hom)
      (tensorPi.congr e (Y := B) g).hom := by
  apply Hom.of_inv
  transport_ext
  intro p
  simp
  apply Tok.pi
  intro j
  exact (p (e j)).related.ap (h j).iso_inv

end Rep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport
