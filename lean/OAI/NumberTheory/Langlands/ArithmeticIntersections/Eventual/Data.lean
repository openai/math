module

public import OAI.NumberTheory.Langlands.TensorCoherence
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Eventual systems in a tensor category

We index finite sets by tensor shapes with all labels trivial: the underlying
set is the type of leaves, with *all bijections* (label compatibility automatic).
Sum of shapes is disjoint union. Thus a concrete presentation of the groupoid of
finite sets, with chosen tensor powers and their structural arrows over bijections.

`Stage n` is the part with at least `n` leaves. `System W n` is the data in
`uni:v-pad`; `underline W n D` is the system with constant factor `D`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual

open CategoryTheory.Langlands

open scoped Ac

abbrev Block := Ctx Unit

structure Stage (n : ℕ) where
  val : Block
  card : n ≤ Fintype.card val.pos

variable {C : Ac} [Tensor C] {n : ℕ}

instance : CoeOut (Stage n) Block where
  coe := Stage.val

abbrev Stage.append (i : Stage n) (j : Block) : Stage n where
  val := Ctx.pair i j
  card := by
    change n ≤ Fintype.card (i.val.pos ⊕ j.pos)
    rw [Fintype.card_sum]
    exact i.card.trans (Nat.le_add_right _ _)

abbrev power (W : C) (i : Block) : C := i.eval (fun _ => W)

structure System (W : C) (n : ℕ) where
  obj : Stage n → C
  perm (i j : Stage n) (e : Ctx.Iso i.val j.val) : Mor (obj i) (obj j)
  pad (i : Stage n) (j : Block) : IsoA (obj i ⊗ₒ power W j) (obj (i.append j))

  refl (i : Stage n) : perm i i (.refl i.val) = aid _
  trans (i j k : Stage n) (e : Ctx.Iso i.val j.val) (d : Ctx.Iso j.val k.val) :
    perm i j e ≫ₐ perm j k d = perm i k (e.trans d)
  natural (i i' : Stage n) (j j' : Block) (e : Ctx.Iso i.val i'.val) (d : Ctx.Iso j j') :
    perm i i' e ⊗ₐ (d.coh (fun _ => W)).hom ≫ₐ (pad i' j').hom =
      (pad i j).hom ≫ₐ perm (i.append j) (i'.append j') (e.pair d)
  unit (i : Stage n) :
    (pad i .one).hom ≫ₐ perm (i.append .one) i (.runit i.val) =
      (tRUnit (obj i)).hom
  assoc (i : Stage n) (j k : Block) :
    (pad i j).hom ▷ₐ power W k ≫ₐ (pad (i.append j) k).hom ≫ₐ
        perm ((i.append j).append k) (i.append (j.pair k)) (.assoc i.val j k) =
      (tAssoc (obj i) (power W j) (power W k)).hom ≫ₐ (pad i (j.pair k)).hom

variable {W : C}

abbrev Components (P Q : System W n) := ∀ i, Mor (P.obj i) (Q.obj i)

structure Compatible (P Q : System W n) (f : Components P Q) : Prop where
  perm (i j : Stage n) (e : Ctx.Iso i.val j.val) :
    f i ≫ₐ Q.perm i j e = P.perm i j e ≫ₐ f j
  pad (i : Stage n) (j : Block) :
    f i ▷ₐ power W j ≫ₐ (Q.pad i j).hom =
      (P.pad i j).hom ≫ₐ f (i.append j)

def Isomorphic (P Q : System W n) : Prop :=
  ∃ e : ∀ i, IsoA (P.obj i) (Q.obj i),
    Compatible P Q (fun i => (e i).hom)

def underline (W : C) (n : ℕ) (D : C) : System W n where
  obj i := D ⊗ₒ power W i
  perm i j e := D ◁ₐ (e.coh (fun _ => W)).hom
  pad i j := tAssoc D (power W i) (power W j)
  refl i := by rw [Ctx.Iso.coh_refl]; strings
  trans i j k e d := by rw [Ctx.Iso.coh_trans]; strings
  natural i i' j j' e d := by rw [Ctx.Iso.coh_pair]; strings
  unit i := by rw [Ctx.Iso.coh_runit]; strings
  assoc i j k := by rw [Ctx.Iso.coh_assoc]; strings

def inflate (W : C) (n : ℕ) {D D' : C} (f : Mor D D') :
    Components (underline W n D) (underline W n D') := fun i =>
  f ▷ₐ power W i

lemma inflate_compatible (W : C) (n : ℕ) {D D' : C} (f : Mor D D') :
    Compatible _ _ (inflate W n f) where
  perm i j e := by dsimp [inflate, underline]; strings
  pad i j := by dsimp [inflate, underline]; strings

def MapsDescend (W : C) : Prop :=
  ∀ n D D' (f : Components (underline W n D) (underline W n D')),
    Compatible _ _ f → ∃! g, inflate W n g = f

/-- The property in the manuscript's involution example. -/
def InvolutionEffective (U : C) : Prop :=
  ∀ (P : C) (σ : Mor (P ⊗ₒ U) (P ⊗ₒ U)),
    σ ≫ₐ σ = aid _ →
    σ ▷ₐ U ≫ₐ (tSwapRight P U U).hom ≫ₐ σ ▷ₐ U =
      (tSwapRight P U U).hom ≫ₐ σ ▷ₐ U ≫ₐ (tSwapRight P U U).hom →
    ∃ (D : C) (e : IsoA (D ⊗ₒ U) P),
      e.hom ▷ₐ U ≫ₐ σ = (tSwapRight D U U).hom ≫ₐ e.hom ▷ₐ U

structure Slides (U : C) : Prop where
  cancel : ∀ {A B : C} {f g : Mor A B}, f ▷ₐ U = g ▷ₐ U → f = g
  descend : ∀ {A B : C} (f : Mor (A ⊗ₒ U) (B ⊗ₒ U)),
    f ▷ₐ U ≫ₐ (tSwapRight B U U).hom = (tSwapRight A U U).hom ≫ₐ f ▷ₐ U →
    ∃ g : Mor A B, g ▷ₐ U = f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual
