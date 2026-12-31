module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Continuing a diagram of seeds

For named cuts in a wire system we single out some relations between
them. Think of a diagram which is to be preserved in a new system;
we call that *continuing* the diagram. Only quite particular shape
constraints are included; clients may want to add names to their diagram.
For instance, preservation of a meet is not automatic, but if we also
name the corresponding join, then we have a lasting diamond.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

variable {C : Ac} [Tensor C]

/-- An interpretation of seed names `I` as cuts. -/
abbrev Seeds (I : C → Type) (W : WireSys C) := ∀ {A : C}, I A → W.pred A

variable {I : C → Type} {U W V : WireSys C}

/-- Continue a diagram of seeds, from interpretation `s` to `t`. -/
structure Continues (s : Seeds I W) (t : Seeds I V) : Prop where
  /-- Same ranks. -/
  rank {A} (i : I A) : rk (t i) = rk (s i)
  /-- Preserve incidence (including order). -/
  sends {A B} (f : Mor A B) (i : I A) (j : I B) :
    W.map f (s i) ≤ s j → V.map f (t i) ≤ t j
  /-- Preserve meet-and-join diamonds. -/
  diamond {A} (i j m n : I A) :
    s i ⊓ s j = s m → s i ⊔ s j = s n →
    t i ⊓ t j = t m ∧ t i ⊔ t j = t n
  /-- Preserve cylinder equations. -/
  cyl {A} (B : C) (i : I A) (j : I (A ⊗ₒ B)) :
    W.ten.cyl B (s i) = s j → V.ten.cyl B (t i) = t j
  /-- Preserve cylinder equations. -/
  lcyl {B} (A : C) (j : I B) (k : I (A ⊗ₒ B)) :
    W.ten.lcyl A (s j) = s k → V.ten.lcyl A (t j) = t k

namespace Continues

variable {s : Seeds I W} {t : Seeds I V} {A B : C}

theorem refl (s : Seeds I W) : Continues s s where
  rank _ := rfl
  sends _ _ _ := id
  diamond _ _ _ _ := And.intro
  cyl _ _ _ := id
  lcyl _ _ _ := id

theorem trans {r : Seeds I U} (h : Continues r s) (k : Continues s t) :
    Continues r t where
  rank i := (k.rank i).trans (h.rank i)
  sends _ _ _ a := k.sends _ _ _ (h.sends _ _ _ a)
  diamond _ _ _ _ a b := (h.diamond _ _ _ _ a b).elim (k.diamond _ _ _ _)
  cyl _ _ _ a := k.cyl _ _ _ (h.cyl _ _ _ a)
  lcyl _ _ _ a := k.lcyl _ _ _ (h.lcyl _ _ _ a)

theorem le (h : Continues s t) (i j : I A) (hij : s i ≤ s j) : t i ≤ t j := by
  simpa using h.sends (aid A) i j (by simpa)

theorem eq (h : Continues s t) (i j : I A) (hij : s i = s j) : t i = t j :=
  (h.le i j hij.le).antisymm (h.le j i hij.ge)

theorem map_iso (h : Continues s t) (e : IsoA A B)
    (i : I A) (j : I B) (he : W.map e.hom (s i) = s j) :
    V.map e.hom (t i) = t j := by
  have hi : W.map e.inv (s j) = s i := by rw [← he, W.toPP.map_inv_hom]
  refine (h.sends _ i j he.le).antisymm ?_
  have hu := V.toPP.map_mono e.hom (h.sends _ j i hi.le)
  rwa [V.toPP.map_hom_inv] at hu

end Continues

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
