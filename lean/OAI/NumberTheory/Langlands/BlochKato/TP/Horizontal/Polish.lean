module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Defect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Seeing

/-!
# Seeing at a patch

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Fabric Scale

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {b : Dust F} {E : Set D} {r p q t : D} {J : Type} [Fintype J]

omit [IsOrderedAddMonoid D] in
lemma cut_eq_guard {a c}
    (g : F.Guard (insert a E) c) {x y}
    (h : (F.cut E c t).f x = (F.cut E c t).f y) :
    (F.cut E a t).f x = (F.cut E a t).f y := by
  rw [← sub_eq_zero, ← map_sub] at *
  exact guard_cut g h

lemma cut_test_up {c u : D} (h : t ≤ u)
    {ht : 0 ≤ t} {x : F.slot E 0}
    {hp : 0 ≤ p} {z : F.slot E p}
    (e : (F.cut E c p).f ((F.up E hp).f x) = (F.cut E c p).f z)
    (k : p ≤ u) :
    (F.cut E c u).f ((F.up E h).f ((F.up E ht).f x)) =
    (F.cut E c u).f ((F.up E k).f z) := by
  rw [F.up_up,← F.up_up _ hp k,cut_after, e, ← cut_after]

lemma cut_test_op {c u : D} (h : t ≤ u)
    {ht : 0+r ≤ t} (m : Op F F E r) {y : F.slot E 0}
    {hq : 0 ≤ q} {z : F.slot E q}
    (e : (F.cut E c q).f ((F.up E hq).f y) = (F.cut E c q).f z)
    (k : q+r ≤ u) :
    (F.cut E c u).f ((F.up E h).f ((m.map ht).f y)) =
    (F.cut E c u).f ((m.map k).f z) := by
  unfold cut at *
  rw [m.post_apply, ← m.pre_apply hq k, ← m.cut_res_apply, e, m.cut_res_apply]


lemma Patch.see {ok : b.Good E} {M : J → Op b.X b.X E r}
    {d g} {u c : D} {x : b.X.W p} {y : J → b.X.W q}
    (patch : Patch ok M d (g : F.W t) u c x y)
    (h : t ≤ u) (hc : 0 ≤ c) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (hp : p ≤ u) (hq : q+r ≤ u)
    {z : b.X.slot E 0} {w : J → b.X.slot E 0}
    (pivot_x :
      (b.X.cut E c p).f ((b.X.up E p0).f z) =
      (b.X.cut E c p).f (b.X.castZ E _ x).val)
    (pivot_y : ∀ j,
      (b.X.cut E c q).f ((b.X.up E q0).f (w j)) =
      (b.X.cut E c q).f (b.X.castZ E _ (y j)).val)
    (t0 : 0 ≤ t) (tr : 0+r ≤ t) :
    ∃ v z',
      (F.cut E c u).f ((F.up E h).f (F.castZ E _ g).val) = (F.cut E c u).f v ∧
      (b.X.cut E c u).f ((b.X.up E h).f
        ((b.X.up E t0).f z - ∑ j, ((M j).map tr).f (w j))) = (b.X.cut E c u).f z' ∧
      (ok.win u).Rep d v z' := by
  obtain ⟨e,r⟩ := patch
  refine ⟨_,_, ?_, ?_, r h (sub_le_self u hc) hp hq⟩
  · rw [map_add, (F.exact_cut E hc u).apply_apply_eq_zero, add_zero]
  · simp only [map_sub,map_sum]

    exact congrArg₂ (· - ·) (cut_test_up h (ht:=t0) pivot_x hp)
      (Finset.sum_congr rfl fun j _ => cut_test_op h (ht:=tr) (M j) (pivot_y j) hq)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
