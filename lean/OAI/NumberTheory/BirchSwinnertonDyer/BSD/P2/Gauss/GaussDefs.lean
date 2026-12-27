module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Climate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import Mathlib.CategoryTheory.Linear.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open CategoryTheory BSD.SharedCat
open scoped MonoidalCategory Classical

universe u v

variable {d : Type}

/-- One test. Spectator coordinates (`F` with tuples `I`) may
include legs at the endpoints too. `s` is a matrix per tuple;
`n` indexes columns (at `e`), `m` rows (at 0). -/
structure Test (d : Type) where
  I : Type
  [finI : Fintype I]
  F : Format (Point d) I
  n : Type
  [finN : Fintype n]
  m : Type
  [finM : Fintype m]
  s : (I × n × m) → ℚ
  t : I → ℚ

attribute [instance] Test.finI Test.finN Test.finM

namespace Test

abbrev budget (T : Test d) (p : SVal d) := p (T.F.prod (ends T.n T.m)) T.s
abbrev price (T : Test d) (p : SVal d) := p T.F T.t

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C]

/-- The arrow restriction witnessing this test factorization. -/
def Factors (T : Test d) (X : C) {Y Z : C} (g : Y ⟶ Z) : Prop :=
  ∃ (a : T.n → (Y ⟶ X)) (b : T.m → (X ⟶ Z)),
    ∀ i, T.t i • g = ∑ z : T.n × T.m, T.s (i,z) • (a z.1 ≫ b z.2)

end Test

section
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C]

def Safe (p : SVal d) (X : C) : Prop :=
  ∀ (T : Test d) {Y Z : C} (g : Y ⟶ Z), T.Factors X g →
    T.price p * rk g ≤ T.budget p * len X

/-- Category invariant. -/
def Gaussian (C : Type u) [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] : Prop :=
  ∀ (d : Type) [Fintype d] [Nonempty d], ∃ p : SVal d,
    Geometric p ∧ Geometric (reversed p) ∧ ∀ X : C, Safe p X

end

/-! ## Arrow functional -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]

abbrev AVal (d : Type) (C : Type u) [Category.{v} C] :=
  ⦃I : Type⦄ → Format (Point d) I → ⦃Y Z : C⦄ → (I → (Y ⟶ Z)) → ℝ

/-- Arrow restriction. We write the separated rational
kernel between formats first, then let its two endpoint
factors be additionally weighted by arrows (depending
only on the indicated coordinates). -/
def Gets {I J : Type} [Fintype I] (F : Format (Point d) I) {Y Z : C} (A : I → (Y ⟶ Z))
    (G : Format (Point d) J) {Y' Z' : C} (B : J → (Y' ⟶ Z')) : Prop :=
  ∃ (K : J × I → ℚ) (a : J × I → (Y' ⟶ Y)) (b : J × I → (Z ⟶ Z')),

    (G.prod F).Sep K ∧ (G.prod F).Local e a ∧ (G.prod F).Local 0 b ∧
    ∀ j, B j = ∑ i, K (j,i) • (a (j,i) ≫ A i ≫ b (j,i))

structure ArrayFun (d : Type) [Fintype d]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℚ C]
    [MonoidalCategory C] where
  p : SVal d
  climate : Climate p
  size {Y Z : C} : (Y ⟶ Z) → ℝ
  val : AVal d C
  scalar {I} (F : Format (Point d) I) {Y Z : C} (g : Y ⟶ Z) (a : I → ℚ) :
    val F (fun i => a i • g) = p F a * size g
  restrict {I J} [Fintype I] {F : Format (Point d) I} {G : Format (Point d) J}
      {Y Z Y' Z' : C} {A : I → (Y ⟶ Z)} {B : J → (Y' ⟶ Z')} :
    Gets F A G B → val G B ≤ val F A
  add (s : Finset (Point d)) : ∃ k : ℝ, 1 ≤ k ∧
    ∀ {I} (F : Format (Point d) I), F.On s →
    ∀ {Y Z : C} (A B : I → (Y ⟶ Z)),
      val F (A + B) ≤ k * max (val F A) (val F B)

  mul {I J} (F : Format (Point d) I) (G : Format (Point d) J)
      {Y Z Y' Z' : C} (A : I → (Y ⟶ Z)) (B : J → (Y' ⟶ Z')) :
    val (F.prod G) (fun ij => A ij.1 ⊗ₘ B ij.2) = val F A * val G B

/-- Arrow functional with full geometric scalar law and rank normalization. -/
structure TensorFun (d : Type) [Fintype d]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C]
    [MonoidalCategory C] extends ArrayFun d C where
  geom : Geometric p
  size_eq {Y Z : C} (g : Y ⟶ Z) : size g = rk g

/-! ## Basic API -/

namespace Gets

variable {I J : Type} [Fintype I] {F : Format (Point d) I} {G : Format (Point d) J}
variable {Y Z Y' Z' : C}

theorem of_sep (A : I → (Y ⟶ Z))
    {K : J × I → ℚ} (hK : (G.prod F).Sep K) :
    Gets F A G (fun j => ∑ i, K (j,i) • A i) := by
  refine ⟨K, fun _ => 𝟙 _, fun _ => 𝟙 _, hK, fun _ => rfl, fun _ => rfl, ?_⟩
  simp

/-- Local arrow action after reindexing. -/
theorem morph_arrow (A : I → (Y ⟶ Z)) (f : J → I) (hf : G.Morph F f)
    (a : J → (Y' ⟶ Y)) (b : J → (Z ⟶ Z'))
    (ha : G.Local e a) (hb : G.Local 0 b) :
    Gets F A G (fun j => a j ≫ A (f j) ≫ b j) := by
  refine ⟨fun ji => if f ji.1 = ji.2 then 1 else 0,
    fun ji => a ji.1, fun ji => b ji.1,
    Format.Sep.eq_test (G := F) _ _ (fun h => hf h.1) (fun h => h.2),
    fun h => ha h.1, fun h => hb h.1, ?_⟩
  simp

theorem morph (A : I → (Y ⟶ Z)) (f : J → I) (hf : G.Morph F f) :
    Gets F A G (fun j => A (f j)) := by
  simpa using morph_arrow A f hf (fun _ => 𝟙 _) (fun _ => 𝟙 _)
    (fun _ => rfl) (fun _ => rfl)

theorem arrows (F : Format (Point d) I) (A : I → (Y ⟶ Z))
    (a : Y' ⟶ Y) (b : Z ⟶ Z') :
    Gets F A F (fun i => a ≫ A i ≫ b) :=
  morph_arrow A id (fun h => h) (fun _ => a) (fun _ => b) (fun _ => rfl) (fun _ => rfl)

theorem entry (F : Format (Point d) I) (A : I → (Y ⟶ Z)) (i : I)
    (G : Format (Point d) J) :
    Gets F A G (fun _ => A i) :=
  morph A (fun _ => i) (fun _ => F.refl _ _)

theorem zero (F : Format (Point d) I) (A : I → (Y ⟶ Z)) :
    Gets F A F (0 : I → (Y ⟶ Z)) := by
  simpa using! arrows F A (𝟙 _) (0 : Z ⟶ Z)

end Gets

namespace ArrayFun

variable [Fintype d] [MonoidalCategory C] (ω : ArrayFun d C)
variable {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J} {Y Z Y' Z' : C}

theorem zero (F : Format (Point d) I) :
    ω.val F (0 : I → (Y ⟶ Z)) = 0 := by
  simpa [ω.climate.zero] using! ω.scalar F (0 : Y ⟶ Z) 0

theorem const [Nonempty I] (F : Format (Point d) I) (a : Y ⟶ Z) :
    ω.val F (fun _ => a) = ω.size a := by
  simpa [ω.climate.toScalar.one] using ω.scalar F a (fun _ => 1)

theorem nonneg (F : Format (Point d) I) (A : I → (Y ⟶ Z)) : 0 ≤ ω.val F A := by
  have := F.finite
  let := Fintype.ofFinite I
  exact (ω.zero F).symm.trans_le (ω.restrict (Gets.zero F A))

theorem size_le (F : Format (Point d) I) (A : I → (Y ⟶ Z)) (i : I) :
    ω.size (A i) ≤ ω.val F A := by
  have := F.finite
  let := Fintype.ofFinite I
  have : Nonempty I := ⟨i⟩
  exact (ω.const F (A i)).symm.trans_le (ω.restrict (Gets.entry _ A i F))

theorem arrows_le (F : Format (Point d) I) (A : I → (Y ⟶ Z))
    (a : Y' ⟶ Y) (b : Z ⟶ Z') :
    ω.val F (fun i => a ≫ A i ≫ b) ≤ ω.val F A := by
  have := F.finite
  let := Fintype.ofFinite I
  exact ω.restrict (Gets.arrows F A a b)

theorem iso (F : Format (Point d) I) (A : I → (Y ⟶ Z))
    (a : Y' ≅ Y) (b : Z ≅ Z') :
    ω.val F (fun i => a.hom ≫ A i ≫ b.hom) = ω.val F A := by
  apply le_antisymm
  · exact ω.arrows_le F A _ _
  · simpa using ω.arrows_le F (fun i => a.hom ≫ A i ≫ b.hom) a.inv b.inv

theorem morph_le (A : I → (Y ⟶ Z)) (f : J → I) (hf : G.Morph F f) :
    ω.val G (fun j => A (f j)) ≤ ω.val F A := by
  have := F.finite
  let := Fintype.ofFinite I
  exact ω.restrict (Gets.morph A f hf)

theorem reindex (A : J → (Y ⟶ Z)) (f : I ≃ J)
    (hf : ∀ {x i i'}, F.agrees x i i' ↔ G.agrees x (f i) (f i')) :
    ω.val F (fun i => A (f i)) = ω.val G A := by
  apply le_antisymm
  · exact ω.morph_le A f (fun h => hf.mp h)
  · have h : G.Morph F f.symm := by
      intro x j j' e
      apply hf.mpr
      simpa using e
    simpa using ω.morph_le (fun i => A (f i)) f.symm h

theorem reindex_of_eq {A : I → (Y ⟶ Z)} {B : J → (Y ⟶ Z)} (f : I ≃ J)
    (hf : ∀ {x i i'}, F.agrees x i i' ↔ G.agrees x (f i) (f i'))
    (h : ∀ i, A i = B (f i)) :
    ω.val F A = ω.val G B := by
  rw [funext h]
  exact ω.reindex B f hf

end ArrayFun
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
