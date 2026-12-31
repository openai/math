module

public import OAI.NumberTheory.Langlands.AG.SpacePoint

/-!
# Quasi-coherent ideals

Pointwise ideals, with base change by **image**, not tensor product.
Equivalent to quasi-coherent ideal sheaves on schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

/-- Quasi-coherent ideal. -/
structure QIdeal (X : Space k) where
  val : ∀ {A}, X A → Ideal A
  naturality : ∀ {A B} (φ : A ⟶ B) (x : X A),
    val (X.map φ x) = Ideal.map φ.hom (val x)

namespace QIdeal

variable {I J : QIdeal X}

@[ext (iff := false)] lemma ext (h : ∀ {A} (x : X A), I.val x = J.val x) : I = J := by
  cases I; cases J; congr; exact funext fun _ => funext h

lemma mem_map {x : X A} {a : A} (φ : A ⟶ B) (ha : a ∈ I.val x) :
    φ a ∈ I.val (X.map φ x) := by
  rw [I.naturality]
  exact Ideal.mem_map_of_mem _ ha

variable (I)

/-- Pullback (ideal extension). -/
def pull (f : Y ⟶ X) : QIdeal Y where
  val y := I.val (f.app y)
  naturality φ y := by rw [Hom.naturality, I.naturality]

@[simp] lemma val_pull (f : Y ⟶ X) (y : Y A) : (I.pull f).val y = I.val (f.app y) := rfl

lemma pull_id : I.pull (𝟙 _) = I := rfl
lemma pull_comp (f : Z ⟶ Y) (g : Y ⟶ X) :
    I.pull (f ≫ g) = (I.pull g).pull f := rfl

def FG : Prop := ∀ ⦃A⦄ (x : X A), (I.val x).FG

/-- Locally principal as tested on local rings. Use with FG assumption. -/
def Principal : Prop := ∀ ⦃A : CommAlgCat.{0} k⦄ [IsLocalRing A] (x : X A), (I.val x).IsPrincipal

variable {I} in
lemma FG.pull (h : I.FG) (f : Y ⟶ X) : (I.pull f).FG := fun {_} x => h (f.app x)

variable {I} in
lemma Principal.pull (h : I.Principal) (f : Y ⟶ X) : (I.pull f).Principal :=
  fun {_} _ x => h (f.app x)

def vanishing : Set X.Pt :=
  Pt.lift (fun x p => I.val x ≤ p.asIdeal) (by
    intro _ _ φ x p
    rw [I.naturality, Ideal.map_le_iff_le_comap]
    rfl)

def good : Set X.Pt := I.vanishingᶜ

lemma mem_vanishing (x : X A) (p) : point x p ∈ I.vanishing ↔ I.val x ≤ p.asIdeal := Iff.rfl
lemma mem_good (x : X A) (p) : point x p ∈ I.good ↔ ¬ I.val x ≤ p.asIdeal := Iff.rfl

lemma isClosed_vanishing : IsClosed I.vanishing := (pt_isClosed _).mpr fun A x =>
  PrimeSpectrum.isClosed_zeroLocus (I.val x : Set A)

lemma isOpen_good : IsOpen I.good := I.isClosed_vanishing.isOpen_compl

@[simp] lemma vanishing_pull (f : Y ⟶ X) :
    (I.pull f).vanishing = ptMap f ⁻¹' I.vanishing := by ext x; cases x; rfl

@[simp] lemma good_pull (f : Y ⟶ X) : (I.pull f).good = ptMap f ⁻¹' I.good := by
  unfold good
  rw [vanishing_pull]
  rfl

lemma val_eq_top (x : X A) : I.val x = ⊤ ↔ ∀ p, point x p ∈ I.good := by
  refine ⟨fun h p hp => p.2.ne_top ?_, fun h => ?_⟩
  · exact top_unique (h ▸ (I.mem_vanishing x p).mp hp)
  · by_contra hn
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hn
    exact h ⟨m, inferInstance⟩ hle

variable {I}

instance : PartialOrder (QIdeal X) where
  le I J := ∀ ⦃A⦄ (x : X A), I.val x ≤ J.val x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ _ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x => (h₁ x).antisymm (h₂ x)

lemma le_def : I ≤ J ↔ ∀ {A} (x : X A), I.val x ≤ J.val x := Iff.rfl
lemma pull_mono (f : Y ⟶ X) : Monotone (fun I : QIdeal X => I.pull f) :=
  fun _ _ h _ x => h (f.app x)
lemma good_mono (h : I ≤ J) : I.good ⊆ J.good := by
  intro x
  cases x
  exact fun hi hj => hi ((h _).trans hj)

instance : OrderTop (QIdeal X) where
  top := ⟨fun _ => ⊤, fun _ _ => (Ideal.map_top _).symm⟩
  le_top _ _ _ := le_top

instance : OrderBot (QIdeal X) where
  bot := ⟨fun _ => ⊥, fun _ _ => Ideal.map_bot.symm⟩
  bot_le _ _ _ := bot_le

@[simp] lemma val_top (x : X A) : (⊤ : QIdeal X).val x = ⊤ := rfl
@[simp] lemma val_bot (x : X A) : (⊥ : QIdeal X).val x = ⊥ := rfl
@[simp] lemma pull_top (f : Y ⟶ X) : (⊤ : QIdeal X).pull f = ⊤ := rfl
@[simp] lemma pull_bot (f : Y ⟶ X) : (⊥ : QIdeal X).pull f = ⊥ := rfl

lemma eq_top : I = ⊤ ↔ I.good = Set.univ := by
  refine ⟨fun h => Set.eq_univ_of_forall fun x => ?_, fun h => ext fun x => ?_⟩
  · cases x with | point A y _ => exact (I.val_eq_top y).mp (by rw [h, val_top]) _
  · exact (I.val_eq_top x).mpr (by simp [h])

@[simp] lemma good_top : (⊤ : QIdeal X).good = Set.univ := eq_top.mp rfl

lemma pull_eq_top (f : Y ⟶ X) : I.pull f = ⊤ ↔ Set.range (ptMap f) ⊆ I.good := by
  rw [eq_top, good_pull, Set.preimage_eq_univ_iff]

lemma principal_top : (⊤ : QIdeal X).Principal := by
  intro A _ x
  rw [val_top]
  infer_instance

lemma fg_top : (⊤ : QIdeal X).FG := by
  intro A x
  rw [val_top]
  exact Module.Finite.fg_top

end QIdeal
end OAI.NumberTheory.Langlands.AG
