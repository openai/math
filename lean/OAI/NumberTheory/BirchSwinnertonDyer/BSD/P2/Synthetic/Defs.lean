module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Interpret
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.LocalLenOf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Reindex


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {I : Type*}

/-- A divisor consists of a pole on each axis and a seam on each pair of axes. -/
abbrev Divisor (I : Type*) := Twist I Pole Seam

/-- Put poles on the axes. -/
def rectangle (I : Type*) : (I → Pole) ⥤ Divisor I :=
  (show Monotone (Twist.rectangle : (I → Pole) → Divisor I) from
    fun _ _ h => ⟨h, le_rfl⟩).functor

/-- Placing two poles by an enumeration of the two axes. -/
def pairP (e : Bool ≃ I) (p : Pole × Pole) (i : I) : Pole :=
  cond (e.symm i) p.2 p.1

lemma monotone_pairP (e : Bool ≃ I) : Monotone (pairP e) := by
  intro p q h i
  unfold pairP
  cases e.symm i
  · exact h.1
  · exact h.2

/-- Put poles on a pair of axes in some order. -/
def pairRect (e : Bool ≃ I) : Pole × Pole ⥤ Divisor I :=
  (monotone_pairP e).functor ⋙ rectangle I

@[simp] lemma pairP_fst (e : Bool ≃ I) (p) : pairP e p (e false) = p.1 := by simp [pairP]
@[simp] lemma pairP_snd (e : Bool ≃ I) (p) : pairP e p (e true) = p.2 := by simp [pairP]

@[simp] lemma rectangle_obj (p : I → Pole) : (rectangle I).obj p = .rectangle p := rfl

@[simp] lemma pairRect_obj (e : Bool ≃ I) (p) :
    (pairRect e).obj p = .rectangle (pairP e p) := rfl

lemma pairRect_mono (e : Bool ≃ I) : Monotone (pairRect e).obj :=
  fun _ _ h => leOfHom ((pairRect e).map (homOfLE h))

/-- Place the effective seam cut `s` on the ordered pair of axes `e`. -/
abbrev pairCut (e : Bool ≃ I) (s : Cut Seam) : Cut (Divisor I) :=
  seamCut (e false) (e true) s

variable {C : Type*} [Category* C] [Abelian C]

/-- Finite models: on each finite subdiagram the complexes can be replaced,
up to a zig-zag of natural quasi-isomorphisms, by bounded complexes in
the original category. -/
def FiniteModels (R : ChDiagram (Divisor I) (Ind C)) : Prop :=
  ∀ s : Finset (Divisor I),
    ∃ M : ChDiagram ↥s C, (∀ d, CochainComplex.StrictlyBounded (M.obj d)) ∧
      DQRel (includePred (· ∈ s) ⋙ R) (M ⋙ Ind.yoneda.mapHomologicalComplex _)

section
variable [Length C]

variable (C) in
/-- Original length on the essential image of Yoneda. -/
abbrev indLen : LocalLen (Ind C) :=
  LocalLen.essential Ind.yoneda (Length.std C)

lemma faithful_indLen : (indLen C).Faithful :=
  LocalLen.faithful_essential _ _ Length.faithful

/-- Properties of divisor complexes in normalization `c`. -/
structure Stat [Fintype I] (R : ChDiagram (Divisor I) (Ind C)) (c : ℝ) : Prop where
  frame : IsFrame 0 0 FrameRule R
  worksOn : (indLen C).WorksOn R
  agrees : ((indLen C).slotStat R).Agrees Finset.univ [] c
  models : FiniteModels R

/-- Divisor complexes extending one unary wire, on a finite set of axes. -/
structure System [MonoidalCategory C] [TensorExact C] (W : Wire C) (f : ℝ)
    (I : Type*) [Fintype I] where
  R : ChDiagram (Divisor I) (Ind C)
  stat : Stat R (f ^ Fintype.card I)
  rect : (W.rect I).toFunctor ⋙ Ind.yoneda ≅ rectangle I ⋙ H0 R

end

/-- Identification of rectangle sections on two axes. -/
structure PairChart (W : PairSheet C) (R : ChDiagram (Divisor I) (Ind C))
    (e : Bool ≃ I) where
  iso : W.toFunctor ⋙ Ind.yoneda ≅ pairRect e ⋙ H0 R

namespace PairChart

variable {W : PairSheet C} {R : ChDiagram (Divisor I) (Ind C)} {e : Bool ≃ I}
variable (K : PairChart W R e)

def atPair (p) : Ind.yoneda.obj (W.obj p) ≅ (H0 R).obj ((pairRect e).obj p) :=
  K.iso.app p

def arrow (p) (b : Cut (Divisor I)) :
    (H0 R).obj ((pairRect e).obj p - b.val) ⟶ Ind.yoneda.obj (W.obj p) :=
  (H0 R).map (homOfLE (sub_le_self _ b.2)) ≫ (K.atPair p).inv

/-- Sections after imposing an effective compact seam are exactly the joint kernel. -/
structure Realizes [Length C] [Length.Complete C] : Prop where
  mono (p s) : Mono (K.arrow p (pairCut e s))
  image (p) (s : Cut Seam) (hc : s.val.Compact) :
    imageSubobject (K.arrow p (pairCut e s)) =
      imageSubobject (Ind.yoneda.map (W.vanish p s.val).arrow)

@[reassoc]
lemma atPair_naturality {p q} (h : p ≤ q) :
    Ind.yoneda.map (W.incl h) ≫ (K.atPair q).hom =
      (K.atPair p).hom ≫ (H0 R).map (homOfLE (pairRect_mono e h)) :=
  K.iso.hom.naturality (homOfLE h)

@[reassoc]
lemma atPair_inv_naturality {p q} (h : p ≤ q) :
    (H0 R).map (homOfLE (pairRect_mono e h)) ≫ (K.atPair q).inv =
      (K.atPair p).inv ≫ Ind.yoneda.map (W.incl h) :=
  K.iso.inv.naturality (homOfLE h)

@[reassoc]
lemma arrow_naturality {p q} (h : p ≤ q) {b c : Cut (Divisor I)}
    (k : (pairRect e).obj p - b.val ≤ (pairRect e).obj q - c.val) :
    K.arrow p b ≫ Ind.yoneda.map (W.incl h) =
      (H0 R).map (homOfLE k) ≫ K.arrow q c := by
  unfold arrow
  rw [Category.assoc, ← atPair_inv_naturality, ← (H0 R).map_comp_assoc,
    ← (H0 R).map_comp_assoc]
  congr 2

end PairChart

end Synthetic

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

open MonoidalCategory

/-! ## Two-factor tensor -/

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

def trueRest : {b : Bool // b ≠ false} := ⟨true, by decide⟩

local instance : Subsingleton {b : Bool // b ≠ false} := by
  constructor
  rintro ⟨_|_, hx⟩ ⟨_|_, hy⟩ <;> simp_all

def twoFactor (X : Bool → C) : tensorPi X ≅ X false ⊗ X true :=
  tensorPi.extract false X ≪≫ (Iso.refl _ ⊗ᵢ tensorPi.singleton trueRest _)

open Token

lemma ap_twoFactor (X : Bool → C) (x : ∀ b, Token (X b)) :
    ap (twoFactor X).hom (Token.pi x) = (x false).tensor (x true) := by
  simp [twoFactor, trueRest]

lemma twoFactor_natural {X Y : Bool → C} (f : ∀ b, X b ⟶ Y b) :
    tensorPi.map f ≫ (twoFactor Y).hom = (twoFactor X).hom ≫ (f false ⊗ₘ f true) := by
  token_ext
  intros
  simp [ap_twoFactor]

end

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
variable [SymmetricCategory C] [TensorExact C] {I : Type*}

/-- Rectangle identification with tensor square. -/
def rectSquare [Finite I] (W : Wire C) (e : Bool ≃ I) :
    (monotone_pairP e).functor ⋙ (W.rect I).toFunctor ≅ W.square.toFunctor := by
  let P := pairP (.refl Bool)
  let X p := fun b => W.obj (P p b)
  refine NatIso.ofComponents
      (fun p => tensorPi.reindex e.symm (X p) ≪≫ twoFactor (X p)) ?_
  intro p q g
  let f : ∀ b, X p b ⟶ X q b := fun b => W.incl (monotone_pairP (.refl Bool) (leOfHom g) b)
  change tensorPi.map (fun i => f (e.symm i)) ≫
    ((tensorPi.reindex e.symm (X q)).hom ≫ (twoFactor (X q)).hom) =
      ((tensorPi.reindex e.symm (X p)).hom ≫ (twoFactor (X p)).hom) ≫ (f false ⊗ₘ f true)
  rw [← Category.assoc, tensorPi.reindex_naturality e.symm f, Category.assoc, twoFactor_natural,
    Category.assoc]

variable [Length C] {W : Wire C} {f : ℝ}

/-- The rectangle identification for two axes. -/
def System.square [Fintype I] (S : System W f I) (e : Bool ≃ I) :
    PairChart W.square S.R e where
  iso := (Functor.isoWhiskerRight (rectSquare W e).symm _) ≪≫
    Functor.associator .. ≪≫ Functor.isoWhiskerLeft _ S.rect ≪≫ (Functor.associator ..).symm

end Synthetic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
