module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Products
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG
open CategoryTheory Space

/-- Higher cohomology: base change, concentration from geometric fibers,
Künneth and products. -/
class Cohigher : Prop where
  /-- Flat base change for admissible spaces. -/
  flat {A B : Type} [CommRing A] [CommRing B] {X : Space A} [X.Admissible]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) (n : ℕ)
      [Algebra A B] [Module.Flat A B] :
      IsBC (V.Hbase (algebraMap A B) n)
  /-- Projective over a field implies finite-dimensional cohomology
  (and arbitrary base change). -/
  field {F : Type} [Field F] {X : Space F} [X.Projective]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) :
      V.GoodBaseChange
  /-- Concentration on fibers implies concentration with good base change. -/
  of_fibers {A : Type} [CommRing A] {X : Space A} [X.Projective]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) (q : ℕ)
      (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
        (V.base φ).Concentrated q) :
      V.Concentrated q ∧ V.GoodBaseChange
  /-- Vanishing in one degree from fibers. -/
  subsingleton_of_fibers {A : Type} [CommRing A] {X : Space A} [X.Projective]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) (n : ℕ)
      (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
        Subsingleton ((V.base φ).H n)) :
      Subsingleton (V.H n)
  polarized_external {A : Type} [CommRing A] {X Y : Space A}
      {L : Line X} {M : Line Y} (h : L.Polar) (k : M.Polar) :
      (L.pull (fst X Y) + M.pull (snd X Y)).Polar
  polarized_pi {A : Type} [CommRing A] {ι : Type} [Fintype ι]
      {X : ι → Space A} (L : ∀ i, Line (X i))
      (h : ∀ i, (L i).Polar) :
      (∑ i, (L i).pull (proj X i)).Polar
  /-- Künneth concentration over a field. -/
  concentrated_external {F : Type} [Field F] {X Y : Space F}
      [X.Projective] [Y.Projective] {L : Line X} {M : Line Y}
      {i j : ℕ} (h : L.Concentrated i) (k : M.Concentrated j) :
      (L.pull (fst X Y) + M.pull (snd X Y)).Concentrated (i+j)
  concentrated_pi {F : Type} [Field F] {ι : Type} [Fintype ι]
      {X : ι → Space F} [∀ i, (X i).Projective]
      (L : ∀ i, Line (X i)) (q : ι → ℕ)
      (h : ∀ i, (L i).Concentrated (q i)) :
      (∑ i, (L i).pull (proj X i)).Concentrated (∑ i, q i)
  vanishes_external {F : Type} [Field F] {X Y : Space F}
      [X.Projective] [Y.Projective] (L : Line X) (M : Line Y)
      (h : L.Vanishes ∨ M.Vanishes) :
      (L.pull (fst X Y) + M.pull (snd X Y)).Vanishes
  vanishes_pi {F : Type} [Field F] {ι : Type} [Fintype ι]
      {X : ι → Space F} [∀ i, (X i).Projective]
      (L : ∀ i, Line (X i)) (j : ι)
      (h : (L j).Vanishes) :
      (∑ i, (L i).pull (proj X i)).Vanishes

variable [Cohigher]
variable {A : Type} [CommRing A]

instance Space.Projective.prod (X Y : Space A) [h : X.Projective] [k : Y.Projective] :
    (X.prod Y).Projective := by
  obtain ⟨L,hl⟩ := h.exists_polar
  obtain ⟨M,hm⟩ := k.exists_polar
  exact (Cohigher.polarized_external hl hm).projective

instance Space.Projective.pi {ι : Type} [Finite ι]
    (F : ι → Space A) [h : ∀ i, (F i).Projective] :
    (Space.pi F).Projective := by
  cases nonempty_fintype ι
  choose L hl using fun i => (h i).exists_polar
  exact (Cohigher.polarized_pi L hl).projective

end OAI.NumberTheory.BSD.RADCOM.AG
