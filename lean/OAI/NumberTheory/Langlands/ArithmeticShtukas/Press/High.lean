module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Time
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Reading squares

Reduction of the square lifting step to a positive lifting criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {W : Stock K S}
  {L : Type} [Preorder L] {D : Type} [SmallCategory D] [Preadditive D]
  {C : Canvas W L D}
  {tick : L → L → Type} {τ : C.Time tick}

namespace Canvas.Time

/-- A high natural family of arrows. We allow junk below the threshold. -/
def Natural (τ : C.Time tick) {X Y : D}
    (g : ∀ i, (C.see i).obj X ⟶ (C.see i).obj Y) : Prop :=
  ∀ᶠ ij : L × L in atTop, ∀ r : tick ij.1 ij.2,
    (τ.line r).app X ≫ g ij.2 = g ij.1 ≫ (τ.line r).app Y

def Full (τ : C.Time tick) (X Y : D) : Prop :=
  ∀ g : ∀ i, (C.see i).obj X ⟶ (C.see i).obj Y, τ.Natural g →
    ∃ f : X ⟶ Y, ∀ᶠ i in atTop, (C.see i).map f = g i

theorem Full.lift {X Y : D} (full : τ.Full X Y) {u v} {a : C.Tag X u} {b : C.Tag Y v}
    {t : Track W tick u} {q : Track W tick v}
    (ha : a.Ticks τ t) (hb : b.Ticks τ q)
    {s} (hs : t.Square q s) : ∃ f, a.Spells b f s := by
  classical
  let g (i) := if h : IsIso (a.ink i) then inv (a.ink i) ≫ C.dye (s i) ≫ b.ink i else 0
  have e : ∀ᶠ i in atTop, a.ink i ≫ g i = C.dye (s i) ≫ b.ink i := by
    filter_upwards [a.high] with i hi
    simp only [g, dite_eq_left hi, IsIso.hom_inv_id_assoc]
  have nat : τ.Natural g := by
    filter_upwards [ha, hb, hs, high_left a.high, high_left e, high_right e]
      with ij ha hb hs _ ei ej r
    rw [← cancel_epi (a.ink ij.1), ← Category.assoc, ← ha, Category.assoc, ej,
      ← Category.assoc (a.ink ij.1), ei, Category.assoc,
      ← hb, ← Category.assoc, ← C.dye_seq, hs, C.dye_seq, Category.assoc]
  obtain ⟨f, hf⟩ := full g nat
  refine ⟨f, ?_⟩
  filter_upwards [hf, e] with i hi ei
  rw [hi, ei]

end Canvas.Time

theorem high_box {L : Type} [SemilatticeSup L] [Nonempty L] {P : L × L → Prop}
    (h : ∀ᶠ ij in atTop, P ij) :
    ∃ z : L, ∀ i j, z ≤ i → z ≤ j → P (i, j) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  obtain ⟨z, hz, hz'⟩ := exists_ge_ge a.1 a.2
  exact ⟨z, fun i j hi hj => ha _ ⟨hz.trans hi, hz'.trans hj⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
