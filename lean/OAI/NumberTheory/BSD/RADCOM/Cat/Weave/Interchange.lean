module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Middle-four interchange API

`Ob.interchange a b c d` transposes the two-by-two with rows
`(a,b)`, `(c,d)`. We give identities involving stacking to three
rows, three columns, swapping the rows or columns, naturality, and
action on rectangles.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr
variable {C : Sheet} [C.Tensor] (a b c d : C.Ob)

theorem interchange_on :
    interchange a b c d :ₒ (a*b)*(c*d) ⟶ (a*c)*(b*d) := by
  unfold interchange
  wt

@[simp, wt] theorem src_interchange :
    (interchange a b c d).src = (a*b)*(c*d) :=
  (interchange_on ..).src

@[simp, wt] theorem tgt_interchange :
    (interchange a b c d).tgt = (a*c)*(b*d) :=
  (interchange_on ..).tgt

@[simp, wt] theorem iso_interchange : (interchange a b c d).Iso := by
  unfold interchange
  wt

@[simp] theorem interchange_interchange :
    interchange a b c d ⊚ interchange a c b d = ((a*c)*(b*d)).id := by
  unfold interchange
  rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, id_comp, swap_swap, ← id_mul, ← id_mul]
  simp only [mul_assoc]

@[simp] theorem inv_interchange :
    (interchange a b c d).inv = interchange a c b d :=
  (iso_interchange ..).inv_eq_of_right (by wt) (by rw [interchange_interchange, tgt_interchange])

@[simp] theorem interchange_one_left :
    interchange a 1 c d = (a*(c*d)).id := by
  rw [interchange, swap_one_left, ← id_mul, ← id_mul, mul_assoc]

@[simp] theorem interchange_one_right :
    interchange a b 1 d = ((a*b)*d).id := by
  rw [interchange, swap_one_right, ← id_mul, ← id_mul]

theorem interchange_nat (f g h k : C.Arr) :
    interchange f.tgt g.tgt h.tgt k.tgt ⊚ f*g*(h*k) =
      f*h*(g*k) ⊚ interchange f.src g.src h.src k.src := by
  unfold interchange
  rwₒ [← mul_assoc (f*g), mul_assoc f g, ← comp_mul_comp, ← comp_mul_comp, id_comp, id_comp,
    swap_nat, ← mul_assoc (f*h), mul_assoc f h]
  symm
  rwₒ [← comp_mul_comp, ← comp_mul_comp, comp_id, comp_id]

theorem interchange_nat_on {a b c d a' b' c' d' : C.Ob} {f g h k : C.Arr}
    (hf : f :ₒ a ⟶ a') (hg : g :ₒ b ⟶ b') (hh : h :ₒ c ⟶ c') (hk : k :ₒ d ⟶ d') :
    interchange a' b' c' d' ⊚ f*g*(h*k) =
      f*h*(g*k) ⊚ interchange a b c d := by
  rw [← hf.tgt, ← hg.tgt, ← hh.tgt, ← hk.tgt, interchange_nat, hf.src, hg.src, hh.src, hk.src]

theorem interchange_swap_rows :
    interchange c d a b ⊚ (a*b).swap (c*d) =
      a.swap c * b.swap d ⊚ interchange a b c d := by
  -- Compute the block swap as four crossings.
  have block : (a*b).swap (c*d) =
      interchange c a d b ⊚ a.swap c * b.swap d ⊚ interchange a b c d := by
    rw [swap_mul_left, swap_mul_right, swap_mul_right]
    rwₒ [comp_mul_id, id_mul_comp, comp_assoc]
    unfold interchange
    rw [mul_assoc a.id (b.swap c), ← comp_assoc (a.swap c * d.id * b.id)]
    rw [mul_assoc (a.swap c), ← id_mul, ← mul_assoc a.id c.id, ← id_mul]
    rwₒ [← comp_mul_comp, id_comp, comp_id]
  rwₒ [block, ← comp_assoc, interchange_interchange, id_comp]

theorem interchange_swap_cols :
    (a*c).swap (b*d) ⊚ interchange a b c d =
      interchange b a d c ⊚ a.swap b * c.swap d := by
  apply (iso_interchange b d a c).mono.cancel (by wt) (by wt)
  rwₒ [← comp_assoc, interchange_swap_rows, comp_assoc, interchange_interchange, comp_id,
    ← comp_assoc, interchange_interchange, id_comp]

theorem interchange_three_rows (e f : C.Ob) :
    interchange (a*c) (b*d) e f ⊚ interchange a b c d * (e*f).id =
    interchange a b (c*e) (d*f) ⊚ (a*b).id * interchange c d e f := by
  -- After simultaneous b,c and d,e swaps, the common final b,e swap.
  let k := interchange (a*c) b e (d*f)
  have l : interchange (a*c) (b*d) e f =
      k ⊚ (a*(c*b)).id * (d.swap e * f.id) := by
    rw [interchange, swap_mul_left]
    rwₒ [id_mul_comp, comp_mul_id]
    unfold k interchange
    simp only [id_mul, mul_assoc]
  have r : interchange a b (c*e) (d*f) =
      k ⊚ (a.id * b.swap c) * (e*(d*f)).id := by
    rw [interchange, swap_mul_right]
    rwₒ [id_mul_comp, comp_mul_id]
    unfold k interchange
    simp only [id_mul, mul_assoc]
  rw [l, r, interchange, interchange]
  rw [mul_assoc (a.id * b.swap c), ← id_mul, mul_assoc c.id,
    ← mul_assoc (a*b).id, ← id_mul]
  rwₒ [comp_assoc, ← comp_mul_comp, id_comp, comp_id, comp_assoc, ← comp_mul_comp, id_comp,
    comp_id]

theorem interchange_three_cols (e f : C.Ob) :
    interchange a b d e * (c*f).id ⊚ interchange (a*b) c (d*e) f =
    (a*d).id * interchange b c e f ⊚ interchange a (b*c) d (e*f) := by
  have h := congrArg Arr.inv (interchange_three_rows a d b e c f)
  have iid (x : C.Ob) : x.id.inv = x.id :=
    (iso_id x).inv_eq_of_right (by wt) (by rwₒ [id_comp]; rfl)
  rwₒ [inv_comp_eq, inv_comp_eq, Iso.inv_mul, Iso.inv_mul] at h
  simp only [inv_interchange, iid] at h
  exact h

section
variable [C.Rectangle]
variable {a b c d : C.Ob} {U V W Z : C.Cut}

theorem map_interchange
    (hu : U ≤ a.full) (hv : V ≤ b.full) (hw : W ≤ c.full) (hz : Z ≤ d.full) :
    (interchange a b c d).map (U*V*(W*Z)) = U*W*(V*Z) := by
  rwₒ [interchange, ← mul_assoc (U*V), mul_assoc U, map_mul_id, map_id_mul,
    map_swap_mul hv hw]
  simp only [mul_assoc]

theorem comap_interchange
    (hu : U ≤ a.full) (hv : V ≤ b.full) (hw : W ≤ c.full) (hz : Z ≤ d.full) :
    (interchange a b c d).comap (U*W*(V*Z)) = U*V*(W*Z) := by
  rw [← (iso_interchange ..).map_inv, inv_interchange, map_interchange hu hw hv hz]

end
end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
