module

public import OAI.NumberTheory.Langlands.Fock.Lane
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Footprints on coefficient generators

Algebraic seam for width. Lane-graded exterior product is specified with
a set of labels, so in particular pair-operation stationarity is available
without assuming literal dependence only on the shuffle.

An action on generator vertices has labels of the same kind. For compatibility
with exterior products it suffices to supply comparators and lifts *on
footprints*, i.e., on evaluation of generators high up the positive line
graph. This file does not depend on the probe or DG formalism.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac
open Filter

lemma Lane.pcut (i j : ℕ) : PCut (left i) (right j) (both (i,j)) :=
  ⟨both_cut i j, Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩

structure Labels (Λ : Type) where
  tag : ∀ {a b c : Grade}, PCut a b c → Λ
  pair : Λ
  pair_eq (i j) : tag (Lane.pcut i j) = pair

variable {Λ : Type} {E : Ac.{0}}

abbrev Labels.mul (L : Labels Λ) (m : Λ → BiAF E E E) :
    GrMul (fun _ : Grade => E) :=
  fun p => m (L.tag p)

variable {V X : Type}

structure Wallpaper (E : Ac.{0}) (wire : V → V → Type) (tick : X → X → Type) where
  row : V → X → E
  here : ∀ {s t}, wire s t → ∀ x, Mor (row s x) (row t x)
  line : ∀ s {x y}, tick x y → Mor (row s x) (row s y)

namespace Wallpaper

variable {wire : V → V → Type} {tick : X → X → Type}
  (w : Wallpaper E wire tick)

structure Move (m : BiAF E E E) where
  dest : E → V → V
  send : ∀ {e f s t}, Mor e f → wire s t → wire (dest e s) (dest f t)
  cmp (e : E) (s : V) (x : X) : Mor (m e (w.row s x)) (w.row (dest e s) x)

variable [Preorder X] {w}

structure Move.Valid {m} (f : w.Move m) : Prop where
  isIso (e s) : ∀ᶠ x in atTop, (f.cmp e s x).IsIso
  line (e s) : ∃ z : X, ∀ ⦃x y : X⦄, z ≤ x → z ≤ y → ∀ a : tick x y,
    m.map (aid e) (w.line s a) ≫ₐ f.cmp e s y =
      f.cmp e s x ≫ₐ w.line (f.dest e s) a
  send {e e' s t} (g : Mor e e') (h : wire s t) :
    ∀ᶠ x in atTop,
      m.map g (w.here h x) ≫ₐ f.cmp e' t x =
        f.cmp e s x ≫ₐ w.here (f.send g h) x

def Assoc {m₁ m₂ m₃ m₄ : BiAF E E E}
    (f₂ : w.Move m₂) (f₃ : w.Move m₃) (f₄ : w.Move m₄)
    (α : ∀ u v r : E, IsoA (m₂ (m₁ u v) r) (m₄ u (m₃ v r))) : Prop :=
  ∀ u v s, ∃ h : wire (f₂.dest (m₁ u v) s) (f₄.dest u (f₃.dest v s)),
    ∀ᶠ x in atTop,
      f₂.cmp (m₁ u v) s x ≫ₐ w.here h x =
        (α u v (w.row s x)).hom ≫ₐ
          m₄.map (aid u) (f₃.cmp v s x) ≫ₐ f₄.cmp u (f₃.dest v s) x

variable {L : Labels Λ} {m : Λ → BiAF E E E}

/-- Move data valid and associators lift. -/
structure Compatible (T : GrSym (L.mul m)) (f : ∀ l, w.Move (m l)) : Prop where
  valid (l) : (f l).Valid
  assoc {a b c ab bc abc} (p : PCut a b ab) (q : PCut ab c abc)
      (r : PCut b c bc) (s : PCut a bc abc) :
    Assoc (m₁ := m (L.tag p)) (f (L.tag q)) (f (L.tag r)) (f (L.tag s)) (T.assoc p q r s)

end Wallpaper
end OAI.NumberTheory.Langlands.Fock
