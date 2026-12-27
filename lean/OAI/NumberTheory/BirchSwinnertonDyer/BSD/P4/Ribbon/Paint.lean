module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Color

/-!
# Unnormalized matrix coordinates

Sometimes it is easier to give the literal matrix in PMat coordinates
than to give the signal. We still use the same canonical arrows `send`.

* `normalize X Y`: pass from unnormalized to normalized profile.
* `color X Y f`: normalization of a constant integral profile.
* `paint C X Y f`: send this normalized profile.
* `Paints C X Y f`: this works and is free (Fits fee 1).

If `f` respects the coefficient action and roots coincide, `color` agrees
with `signal`, hence `paint` with `arrow`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2 _root_.CategoryTheory CategoryTheory


/-- Send an unnormalized matrix profile. -/
def paint (C : Context) (X Y : Ribbon) (f : Msg X Y) : X.wide C ⟶ Y.wide C :=
  send C X Y (color X Y f)

/-- Sending the matrix works and is free (fits the identity fee). -/
structure Paints (C : Context) (X Y : Ribbon) (f : Msg X Y) : Prop where
  writes : Writes (paint C X Y f) (color X Y f)
  fits : (paint C X Y f).Fits 1

variable {C : Context} {X Y Z U : Ribbon} {m : X.wide C ⟶ Y.wide C}
variable {f g : Msg X Y} {k : Msg Y Z} {ι : Type*}

lemma Writes.eq_paint (h : Writes m (color X Y f)) : m = paint C X Y f := h.eq_send

lemma Writes.paints (h : Writes m (color X Y f)) (hm : m.Fits 1) :
    Paints C X Y f :=
  ⟨h.on_send,h.eq_paint ▸ hm⟩

lemma paint_eq_arrow (r : X.star.root = Y.star.root)
    (h : X.system.IsEquivariant Y.system f) :
    paint C X Y f = arrow C X Y f := by
  rw [paint,color_eq_signal r h,arrow]

@[simp] lemma paint_zero (C X Y) : paint C X Y 0 = 0 := by simp [paint]

lemma paint_one (h : X.Valid C) : paint C X X 1 = 𝟙 _ := by
  rw [paint,color_one,← (Writes.id h).eq_send]

namespace Paints

lemma src (h : Paints C X Y f) : X.Valid C := h.writes.src

lemma tgt (h : Paints C X Y f) : Y.Valid C := h.writes.tgt

lemma le (h : Paints C X Y f) : X.star ≤ Y.star := h.writes.le

lemma has (h : Paints C X Y f) (r : X.star.root = Y.star.root)
    (e : X.system.IsEquivariant Y.system f) : Has C X Y f := by
  have w := h.writes
  rw [color_eq_signal r e] at w
  exact w.has

lemma arrow_fits (h : Paints C X Y f) (r : X.star.root = Y.star.root)
    (e : X.system.IsEquivariant Y.system f) : (arrow C X Y f).Fits 1 := by
  rw [← paint_eq_arrow r e]; exact h.fits

lemma id (h : X.Valid C) : Paints C X X 1 := by
  constructor
  · rw [paint_one h,color_one]; exact .id h
  · rw [paint_one h]; exact .id _

lemma zero (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star) : Paints C X Y 0 := by
  constructor
  · rw [paint_zero,map_zero]; exact .zero hx hy le
  · simp

lemma trans (h : Paints C X Y f) (j : Paints C Y Z k) : Paints C X Z (k*f) := by
  refine Writes.paints (m := _ ≫ _) ?_ (by simpa using h.fits.comp j.fits)
  rw [color_mul X Y Z]
  exact h.writes.comp j.writes

lemma comp (h : Paints C X Y f) (j : Paints C Y Z k) :
    paint C X Y f ≫ paint C Y Z k = paint C X Z (k*f) := by
  apply Writes.eq_paint
  rw [color_mul X Y Z]
  exact h.writes.comp j.writes

lemma add (h : Paints C X Y f) (j : Paints C X Y g) : Paints C X Y (f + g) := by
  refine Writes.paints ?_ (h.fits.add j.fits)
  rw [map_add]
  exact h.writes.add j.writes

lemma paint_add (h : Paints C X Y f) (j : Paints C X Y g) :
    paint C X Y (f + g) = paint C X Y f + paint C X Y g := by
  symm; apply Writes.eq_paint
  rw [map_add]
  exact h.writes.add j.writes

lemma neg (h : Paints C X Y f) : Paints C X Y (-f) := by
  refine Writes.paints ?_ h.fits.neg
  rw [map_neg]
  exact h.writes.neg

lemma paint_neg (h : Paints C X Y f) :
    paint C X Y (-f) = -paint C X Y f := by
  symm; apply Writes.eq_paint
  rw [map_neg]
  exact h.writes.neg

lemma sub (h : Paints C X Y f) (j : Paints C X Y g) : Paints C X Y (f - g) := by
  refine Writes.paints ?_ (h.fits.sub j.fits)
  rw [map_sub]
  exact h.writes.sub j.writes

lemma paint_sub (h : Paints C X Y f) (j : Paints C X Y g) :
    paint C X Y (f - g) = paint C X Y f - paint C X Y g := by
  symm; apply Writes.eq_paint
  rw [map_sub]
  exact h.writes.sub j.writes

lemma sum (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star)
    {s : Finset ι} {f : ι → Msg X Y} (h : ∀ i ∈ s, Paints C X Y (f i)) :
    Paints C X Y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hx hy le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma paint_sum {s : Finset ι} {f : ι → Msg X Y} (h : ∀ i ∈ s, Paints C X Y (f i)) :
    paint C X Y (∑ i ∈ s, f i) = ∑ i ∈ s, paint C X Y (f i) := by
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  have a := h i hi
  symm; apply Writes.eq_paint; rw [map_sum]
  exact Writes.sum a.src a.tgt a.le fun i hi => (h i hi).writes

lemma comm {a : Msg X U} {b : Msg U Z} (h : Paints C X Y f) (j : Paints C Y Z k)
    (h' : Paints C X U a) (j' : Paints C U Z b) (e : k*f = b*a) :
    paint C X Y f ≫ paint C Y Z k = paint C X U a ≫ paint C U Z b := by
  rw [h.comp j,h'.comp j',e]

lemma cancel {k : Msg Y X} (h : Paints C X Y f) (j : Paints C Y X k) (e : k*f = 1) :
    paint C X Y f ≫ paint C Y X k = 𝟙 _ := by rw [h.comp j,e,paint_one h.src]

end Paints
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
