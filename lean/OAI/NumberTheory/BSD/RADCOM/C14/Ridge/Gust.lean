module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Basic

/-! Pushing stable cuts along external register arrows. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum.Gust
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

theorem exchange {C : Sheet} [C.Tensor] {f g : C.Arr} {A B X Y : C.Ob}
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ X ⟶ Y) (U) :
    (f * Y.id).map ((A.id * g).map U) = (B.id * g).map ((f * X.id).map U) := by
  rw [← hf.src, ← hf.tgt, ← hg.src, ← hg.tgt, ← Arr.map_comp,
      ← Arr.mul_eq_comp, ← Arr.map_comp, ← Arr.mul_eq_comp']

variable {W : Coh} (D : Drum W)

def layer (X : W.C.Ob) (f : W.C.Back.Arr) : W.G.Back.Arr :=
  (W.H X).id * W.Harr f

def gust (f : W.C.Back.Arr) (U : Thread W) : Thread W :=
  fun B w => (layer (D.S B w) f).map (U B w)

variable [W.Here] [BackAPI]
variable {A C : W.C.Ob} {f : W.C.Back.Arr} (hf : f :ₒ A.back ⟶ C.back)

theorem layer_eq (X : W.C.Ob) (f : W.C.Back.Arr) :
    layer X f = W.Harr (X.back.id * f) := by rw [layer, W.Harr_mul, W.Harr_id]

include hf

variable {X : W.C.Ob} {U : W.G.Back.Cut}

theorem regular (x : W.Bundle X) (c : W.Bundle C) (r : W.Regular (X*A) U) :
    W.Regular (X*C) ((layer X f).map U) := by
  rw [layer_eq]
  exact r.map (x.mul c) (by wt)

theorem cost (i : f.Iso) (r : W.Regular (X*A) U) :
    W.cost (X*C) ((layer X f).map U) = W.cost (X*A) U := by
  rw [layer_eq]
  exact r.cost_map_of_mono (by wt) (show (X.back.id * f).Iso by wt).mono

theorem length (i : f.Iso) (le : U ≤ (W.H (X*A)).full) :
    len ((layer X f).map U) = len U := by
  rw [layer]
  exact (show ((W.H X).id * W.Harr f).Iso by wt).mono.len_map (by wt)

variable {D} (h : D.Good) {B : Box}
include h

theorem del (r B w u U) :
    ((D.extend C).del r B w u).map ((layer (D.S B w) f).map U)
      = (layer (D.S B u) f).map (((D.extend A).del r B w u).map U) := by
  rw [del_extend, del_extend]
  exact exchange (h.del_on ..) (W.Harr_on hf) U

theorem stable (c : W.Bundle C) {V} (s : (D.extend A).Stable B V) :
    (D.extend C).Stable B (fun w => (layer (D.S B w) f).map (V w)) where
  regular w := regular hf (h.bundle_S ..) c (s.regular w)
  q le := by rw [del hf h, q_extend, ← q_extend D A, s.q le]
  p le := by rw [del hf h, p_extend, ← p_extend D A, s.p le]

theorem up (B B' w U) :
    ((D.extend C).up B B' w).map ((layer (D.S B w) f).map U)
      = (layer (D.S B' w) f).map (((D.extend A).up B B' w).map U) := by
  rw [up_extend, up_extend]
  exact exchange (h.up_on ..) (W.Harr_on hf) U

theorem splits (c : W.Bundle C) {V} (s : (D.extend A).Splits B V) :
    (D.extend C).Splits B (gust D f V) where
  stable l := stable hf h c (s.stable l)
  split sp w := by simp_rw [gust, up hf h, ← Arr.map_finset_sup, s.split sp]

end OAI.NumberTheory.BSD.RADCOM.C14.Drum.Gust
