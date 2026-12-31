module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Gap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Coarse.Add

/-!
Splitting central and noncentral cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']


open Assembly Model _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls}
variable {z ℓ q : Plane} {c b d R : ℝ}
variable {C : Cell Plane}

variable [Engine] [Nontrivial N] [Good M]
variable [Bose.SlabAPI]

omit [Bose.SlabAPI] in
lemma Clear.coarse (h : Clear M a w X z b) (hx : w.Compact X)
    (k : ↑b ≤ level a (M.val w 0 X) 0) : Coarse w (a.site z) X b :=
  coarse_posted (M := M) hx fun q =>
    if e : q = 0 then by simpa [e,eval] using k else h q e

/-- MS criterion. -/
lemma coarse_iff_clear (hx : w.Compact X) (z : Plane)
    (k : Grade (M.val w 0 X) b ∨
      ∃ C : Cell Plane, ¬C.IsCentral ∧ (M.cuts w 0 a).On C (M.val w 0 X)) :
    Coarse w (a.site z) X b ↔ Clear M a w X z b := by
  refine ⟨fun h => h.clear hx,fun h => h.coarse hx ?_⟩
  rcases k with g|⟨C,c,e⟩
  · exact level_base g ..
  · rw [(field_iff.mp (on_iff.mp e)).2 c]; exact le_top

omit [Bose.SlabAPI] in
lemma Clear.rem (h : Clear M a w X z b) (k : Cut M a w C X Y) (hc : C.IsCentral) :
    Coarse w (a.site z) (X-Y) b := by
  have g : Clear M a w (X-Y) z b := fun q n => (h q n).trans (k.le_rem _)
  exact g.coarse (k.hx.sub k.hy) (by rw [k.rem_inside hc]; exact le_top)

lemma Coarse.cut (h : Coarse w (a.site z) X b) (k : Cut M a w C X Y) :
    Coarse w (a.site z) Y b := by
  by_cases hc : C.IsCentral
  · have i := h.sub ((h.clear k.hx).rem k hc) k.hx (k.hx.sub k.hy)
    rwa [sub_sub_cancel] at i
  · refine (coarse_iff_clear k.hy z (.inr ⟨_,hc,k.on⟩)).mpr fun q n =>
      ((h.clear (M := M) k.hx) _ n).trans (k.le_level _)

lemma Cut.factor (k : Cut M a w C X Y) (hc : C.IsCentral) :
    Coarse w (a.site z) X b ↔ Clear M a w X z b ∧ Coarse w (a.site z) Y b :=
  ⟨fun h => ⟨h.clear k.hx,h.cut k⟩,fun ⟨g,h⟩ => by
    simpa using (g.rem k hc).add h (k.hx.sub k.hy) k.hy⟩

lemma Coarse.transport (h : Coarse w (a.site z) X b)
    (hx : w.Compact X) (hy : w.Compact Y) (e : M.val w 0 X = M.val w 0 Y) :
    Coarse w (a.site z) Y b :=
  h.cut (M := M) (C := ⊤) ⟨hx,hy,by simpa using e.symm⟩

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
