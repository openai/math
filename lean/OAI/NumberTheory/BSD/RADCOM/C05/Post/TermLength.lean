module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.PP
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Term lengths

* Difference of kernel lengths.
* Split multiplicativity for any PP term.
* Rank formulas for lanes.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t r : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}
variable {l : Lane C} {c d q : Carrier C} {f g : Ev C.Arr}
variable {u v : Ev C.Cut}

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

open OAI.NumberTheory.HeckeWeil.AR Arr
open scoped Typing

/-- Uniform kernel-difference presentation of length. -/
theorem Term.len_eq_sub (hu : Term W s c u) :
    ∃ q x y, Kernel W s q x ∧ Kernel W s q y ∧ ∀ ⦃t F A⦄, W.Test s t F A →
      len (u t F A) = len (x t F A) - len (y t F A) := by
  obtain ⟨d, x, hd, hx, e⟩ := hu.presentation
  refine ⟨_, _, _, hx, hx.inf (Mat.fst hu.valid hd).kernel, ?_⟩
  intro t F A h
  rwₒ [e h, Arr.len_map, gap_eq]
  rfl

variable [C.Rectangle]

theorem Mat.comap_split_im (hf : Mat W s c d f)
    (h : W.Test s t F A) (k : W.At r G B) (hd : Disjoint t r) :
    (d.mul W t r F G A B).comap (f (t ∪ r) (F ∪ G) (A + B)).im =
    (f t F A).im * (W.X r G B).full := by
  have a := hf.src.mul_on h k hd
  have b := hf.tgt.mul_on h k hd
  have g := h.split k hd
  rwₒ [← (hf.src.mul_iso h k hd).epi.im_comp, hf.comm_mul h k hd, im_comp,
    (hf.tgt.mul_iso h k hd).mono.comap_map, im_mul, Ob.im_id]


namespace Term

section split

variable [C.FlatRects]

theorem comap_split (hu : Term W s c u)
    (h : W.Test s t F A) (k : W.At r G B) (hd : Disjoint t r) :
    (c.mul W t r F G A B).comap (u (t ∪ r) (F ∪ G) (A + B)) =
    u t F A * (W.X r G B).full := by
  obtain ⟨_, _, _, _, hf, hg, e⟩ := hu
  have a := hf.src.mul_on h k hd
  have b := hf.tgt.mul_on h k hd
  have x := h.split k hd
  rwₒ [e h, e x, ← comap_comp, hf.comm_mul h k hd, comap_comp,
    hg.comap_split_im h k hd, comap_mul_id]

/-- Exact splitting. -/
theorem split (hu : Term W s c u)
    (h : W.Test s t F A) (k : W.At r G B) (hd : Disjoint t r) :
    u (t ∪ r) (F ∪ G) (A + B) =
    (c.mul W t r F G A B).map (u t F A * (W.X r G B).full) := by
  have a := hu.valid.mul_on h k hd
  have x := h.split k hd
  rwₒ [← hu.comap_split h k hd, (hu.valid.mul_iso h k hd).epi.map_comap]

end split


variable [C.ProductLength] [C.Ranked]

theorem len_split (hu : Term W s c u)
    (h : W.Test s t F A) (k : W.At r G B) (hd : Disjoint t r) :
    len (u (t ∪ r) (F ∪ G) (A + B)) =
    len (u t F A) * (HMat.diagId r).capacity G.cost B := by
  have : C.FlatRects := ProductLength.flatRects
  have a := hu.valid.mul_on h k hd
  rwₒ [hu.split h k hd, (hu.valid.mul_iso h k hd).mono.len_map,
    Cut.len_mul (hu.le h) le_rfl, Ob.len_full, W.rk k]

end Term


variable [C.ProductLength]

theorem Lane.Valid.rk (hl : l.Valid W s) (h : W.Test s t F A) :
    (l.X W t F A).rk =
    l.coeff.rk * (HMat.diagId t).capacity (l.face ∪ F).cost (l.offset + A) := by
  rw [X_eq, Ob.rk_mul, W.rk (hl.eval h)]

theorem Lane.Valid.rk_base (hl : l.Valid W s) (h : W.Valid s A) :
    (l.X W s ∅ A).rk =
    l.coeff.rk * (HMat.diagId s).capacity l.face.cost (l.offset + A) := by
  rw [hl.rk (.base hl.has h), Finset.union_empty]

end OAI.NumberTheory.BSD.RADCOM.C05.Post
