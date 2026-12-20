module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Line
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-!
# Lex defect estimates

If S is the kernel of a chain map between two three-term complexes
P, Q, then defect(S) ≤ defect(P) + defect(Q). This immediately yields
an estimate for pullbacks.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {C : Sheet}

namespace Line
open Arr

/-- A map of three-term diagrams. -/
structure Hom (P Q : Line C) (x y z : C.Arr) : Prop where
  left : x :ₒ P.f.src ⟶ Q.f.src
  mid : y :ₒ P.f.tgt ⟶ Q.f.tgt
  mid' : y :ₒ P.g.src ⟶ Q.g.src
  right : z :ₒ P.g.tgt ⟶ Q.g.tgt
  cf : y ⊚ P.f = Q.f ⊚ x
  cg : z ⊚ P.g = Q.g ⊚ y

attribute [local wt_fwd] Hom.left Hom.mid Hom.mid' Hom.right

variable {P Q R : Line C} {x y z x' y' z' : C.Arr}

/-- Typed constructors. -/
theorem Hom.path {X Y Z X' Y' Z' : C.Ob} {f g f' g' : C.Arr}
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Y ⟶ Z)
    (hf' : f' :ₒ X' ⟶ Y') (hg' : g' :ₒ Y' ⟶ Z')
    (hx : x :ₒ X ⟶ X') (hy : y :ₒ Y ⟶ Y') (hz : z :ₒ Z ⟶ Z')
    (cf : y ⊚ f = f' ⊚ x) (cg : z ⊚ g = g' ⊚ y) :
    Hom ⟨f, g⟩ ⟨f', g'⟩ x y z := by
  refine ⟨?_, ?_, ?_, ?_, cf, cg⟩ <;> dsimp only <;> wt

theorem Hom.fork {X Y W Z X' Y' W' Z' : C.Ob} {i j k l i' j' k' l' w : C.Arr}
    (hi : i :ₒ X ⟶ Y) (hj : j :ₒ X ⟶ W) (hk : k :ₒ Y ⟶ Z) (hl : l :ₒ W ⟶ Z)
    (hi' : i' :ₒ X' ⟶ Y') (hj' : j' :ₒ X' ⟶ W')
    (hk' : k' :ₒ Y' ⟶ Z') (hl' : l' :ₒ W' ⟶ Z')
    (hx : x :ₒ X ⟶ X') (hy : y :ₒ Y ⟶ Y') (hw : w :ₒ W ⟶ W') (hz : z :ₒ Z ⟶ Z')
    (ci : y ⊚ i = i' ⊚ x) (cj : w ⊚ j = j' ⊚ x)
    (ck : z ⊚ k = k' ⊚ y) (cl : z ⊚ l = l' ⊚ w) :
    Hom (.fork i j k l) (.fork i' j' k' l') x (y ⊞ w) z := by
  refine path (Y := Y ⊞ W) (Y' := Y' ⊞ W')
    (by wt) (by wt) (by wt) (by wt) hx (by wt) hz ?_ ?_
  · rwₒ [plus_pair, ci, cj, pair_comp]
  · rwₒ [comp_copair, copair_plus, cl, comp_neg, neg_comp, ck]

/-- The subobject of a complex (at each term) is a complex. Only
monicity at right needed. -/
theorem Hom.complex (h : Hom P Q x y z) (q : Q.Complex) (m : z.Mono) :
    P.Complex := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  obtain ⟨_, _⟩ := q
  exact ⟨by wt, by chase⟩

def plus (P Q : Line C) : Line C := ⟨P.f ⊞ Q.f, P.g ⊞ Q.g⟩

theorem Hom.pair (h : Hom P Q x y z) (h' : Hom P R x' y' z') :
    Hom P (Q.plus R) (x.pair x') (y.pair y') (z.pair z') := by
  constructor <;> dsimp only [plus]
  · wt
  · wt
  · wt
  · wt
  · rwₒ [pair_comp, plus_pair, h.cf, h'.cf]
  · rwₒ [pair_comp, plus_pair, h.cg, h'.cg]

theorem Hom.copair_neg (h : Hom P R x y z) (h' : Hom Q R x' y' z') :
    Hom (P.plus Q) R ((-x).copair x') ((-y).copair y') ((-z).copair z') := by
  constructor <;> dsimp only [plus]
  · wt
  · wt
  · wt
  · wt
  · rwₒ [copair_plus, comp_copair, neg_comp, comp_neg, h.cf, h'.cf]
  · rwₒ [copair_plus, comp_copair, neg_comp, comp_neg, h.cg, h'.cg]

theorem Complex.plus (p : P.Complex) (q : Q.Complex) : (P.plus Q).Complex := by
  apply Complex.of_comp
  · dsimp only [Line.plus]
    rw [tgt_plus, src_plus, p.mid, q.mid]
  · dsimp only [Line.plus]
    rw [plus_comp_plus p.mid q.mid, p.comp, q.comp, zero_plus_zero, src_plus, tgt_plus]

variable [C.Length]

theorem defect_plus (P Q : Line C) : (P.plus Q).defect = P.defect + Q.defect := by
  unfold defect
  dsimp only [plus]
  rwₒ [ker_plus, ker_plus, im_plus, Ob.len_box, Ob.len_box, Ob.len_box]
  ring

theorem defect_eq (P : Line C) :
    P.defect = 2 * len P.f.ker + len P.g.ker - P.f.src.rk := by
  rw [defect, ← len_add_ker, len_im]
  ring

theorem Hom.left_le (h : Hom P Q x y z) (m : x.Mono) : len P.f.ker ≤ len Q.f.ker := by
  rw [← m.len_map (U := P.f.ker) (by wt)]
  obtain ⟨_, _, _, _, _, _⟩ := h
  exact len_mono (by chase)

/-- For a map Q → R between complexes, the loss of length passing to
the kernel complex at left is at most the loss at middle-kernel plus
the left-kernel length in R: here computed via images. -/
theorem Hom.len_im_le (h : Hom Q R x y z) (q : Q.Complex) :
    len x.im ≤ len (y.map Q.g.ker) + len R.f.ker := by
  rw [← len_map_add R.f (U := x.im) (by wt)]
  obtain ⟨_, _, _, _, _, _⟩ := h
  obtain ⟨_, _⟩ := q
  exact add_le_add (len_mono (by chase)) (len_mono inf_le_right)

theorem defect_ker_le (h : Hom P Q x y z) (h' : Hom Q R x' y' z')
    (q : Q.Complex) (r : R.Complex)
    (mx : x.Mono) (my : y.Mono)
    (ex : Sheet.Exact x x') (ey : Sheet.Exact y y') :
    P.defect ≤ Q.defect + R.defect := by
  have left : len x'.im + P.f.src.rk = Q.f.src.rk := by
    rw [← h.left.src, ← mx.len_eq, ← h'.left.src, ← len_im x, ex.eq, len_im, len_add_ker]
  have mid : len (y'.map Q.g.ker) + len P.g.ker ≤ len Q.g.ker := by
    refine (add_le_add le_rfl ?_).trans (y'.len_map_add (U := Q.g.ker) (by wt)).le
    rw [← my.len_map (U := P.g.ker) (by wt)]
    obtain ⟨_, _, _, _, _, _⟩ := h
    exact len_mono (by chase)
  rw [defect_eq P, defect_eq Q, defect]
  linarith only [h.left_le mx, h'.len_im_le q, left, mid, len_mono r.le]

variable {S : Line C} {i j k i' j' k' : C.Arr}

/-- Pullback through complexes yields a complex of controlled defect. -/
theorem pullback (p : P.Complex) (q : Q.Complex) (r : R.Complex)
    (h : Hom S P x y z) (h' : Hom S Q x' y' z')
    (g : Hom P R i j k) (g' : Hom Q R i' j' k')
    (px : IsPullback x x' i i') (py : IsPullback y y' j j') (pz : IsPullback z z' k k') :
    S.Complex ∧ S.defect ≤ P.defect + Q.defect + R.defect := by
  refine ⟨(h.pair h').complex (p.plus q) pz.mono, ?_⟩
  rw [← defect_plus]
  exact defect_ker_le (h.pair h') (g.copair_neg g') (p.plus q) r
    px.mono py.mono px.exact py.exact

theorem pullback_lex [C.Ranked] (p : P.Lex) (q : Q.Lex) (r : R.Lex)
    (h : Hom S P x y z) (h' : Hom S Q x' y' z')
    (g : Hom P R i j k) (g' : Hom Q R i' j' k')
    (px : IsPullback x x' i i') (py : IsPullback y y' j j') (pz : IsPullback z z' k k') :
    S.Lex := by
  obtain ⟨s, hS⟩ := pullback p.complex q.complex r.complex h h' g g' px py pz
  rw [p.defect, q.defect, r.defect, add_zero, add_zero] at hS
  exact s.lex (hS.antisymm s.nonneg)

end Line
end OAI.NumberTheory.BSD.RADCOM.C05.Sat
