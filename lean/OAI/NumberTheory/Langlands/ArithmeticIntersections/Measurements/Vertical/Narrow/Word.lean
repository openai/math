module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Model notation for live representatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

open Assembly Model
variable {d : Data p N L} {U : Model d}
variable {u v w : d.W} {t b c : ℝ} {X Y Z : d.Z} {x y : U.A w t}

structure Word (X : d.Z) (x : U.A w t) : Prop where
  live : d.Live w t X
  eq : U.val w t X = x

variable [Law d] [Good U]

lemma Word.extend (h : Word X x) (g : w ≤ v) :
    Word X (U.map g x) :=
  ⟨h.live.extend g, by rw [← h.eq, Good.map_val g h.live]⟩

lemma Word.sc (z : Cp p) : Word (d.sc z) (algebraMap _ (U.A w t) z) :=
  ⟨BaseLaw.live_sc, Good.val_sc ..⟩

lemma Word.bit {e} (h : d.Holds w (0, t) e) (g : d.Live w t (d.bit e)) :
    Word (d.bit e) (U.bit w t e) :=
  ⟨g, Good.val_bit h g⟩

lemma Word.grade (h : Word X x) :
    Grade x b ↔ d.Val w t X b := by
  rw [← h.eq, Good.grade_val h.live, Data.Val, and_iff_right h.live]

lemma Word.zero : Word 0 (0 : U.A w t) := by
  simpa [BaseLaw.sc_zero] using Word.sc (w := w) (t := t) (U := U) 0

lemma Word.add (h : Word X x) (k : Word Y y) :
    Word (X+Y) (x+y) :=
  ⟨h.live.add k.live, by rw [Good.val_add h.live k.live, h.eq, k.eq]⟩

lemma Word.mul (h : Word X x) (k : Word Y y) :
    Word (X*Y) (x*y) :=
  ⟨h.live.mul k.live, by rw [Good.val_mul h.live k.live, h.eq, k.eq]⟩

lemma Word.sub (h : Word X x) (k : Word Y y) :
    Word (X-Y) (x-y) :=
  ⟨h.live.sub k.live, by
    rw [eq_sub_iff_add_eq, ← k.eq, ← Good.val_add (h.live.sub k.live) k.live,
      sub_add_cancel, h.eq]⟩

lemma Word.eq_iff (h : Word X x) (k : Word Y y) :
    x = y ↔ d.Null w t (X-Y) := by
  rw [← sub_eq_zero]
  exact ⟨fun e b => (h.sub k).grade.mp (by simp [e]),
    fun g => eq_zero_of_grade (fun b => (h.sub k).grade.mpr (g b))⟩

lemma Word.change (h : Word X x) (k : d.Null w t (Y-X)) : Word Y x := by
  have l : d.Live w t Y := by simpa using k.live.add h.live
  exact ⟨l, (Word.eq_iff ⟨l, rfl⟩ h).mpr k⟩

lemma Word.sum {ι : Type*} {S : Finset ι} {f : ι → d.Z} {g : ι → U.A w t}
    (h : ∀ i ∈ S, Word (f i) (g i)) : Word (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma Word.half (h : Word X x) (r : d.Right w t Y b c) (l : d.Left w t (X-Y) b c)
    (a : Apt N) (hc : c ≠ 0) :
    Word Y ((U.cuts w t a).proj (below hc) x) ∧
      Word (X-Y) ((U.cuts w t a).proj (above hc) x) := by
  have m := Good.on_right (M := U) r a hc
  have n := Good.on_left (M := U) l a hc
  have dj := disjoint_below_above (hc := hc) (hd := hc) le_rfl
  have e := Good.val_add (M := U) l.val.1 r.val.1
  rw [sub_add_cancel, h.eq] at e
  rw [e, map_add, map_add]
  exact ⟨⟨r.val.1, by rw [n.disjoint dj.symm, zero_add]; exact m.proj_eq.symm⟩,
    ⟨l.val.1, by rw [m.disjoint dj, add_zero]; exact n.proj_eq.symm⟩⟩

lemma Word.band {n : ℕ} (h : Word X x)
    (r : d.Right w t Y b (-radius n)) (l : d.Left w t (X-Y) b (-radius n))
    (r' : d.Right w t Z b (radius n)) (l' : d.Left w t (X-Y-Z) b (radius n))
    (a : Apt N) :
    Word Z ((U.cuts w t a).proj (Model.band n) x) ∧ d.Compact w Z := by
  let p := (radius_pos n).ne'
  let k := neg_ne_zero.mpr p
  have e : Model.band n = below p ⊓ above k := by
    ext; simp [Model.band]; intro; constructor <;> intro <;> linarith
  rw [e, ← CellCuts.proj_proj]

  refine ⟨((h.half r l a k).2.half r' l' a p).1, _, _, -radius n, _, ?_, r'⟩
  simpa using l.sub (l'.mono le_rfl (by linarith [radius_pos n]))

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
