module

public import OAI.NumberTheory.BSD.C15.Correction.Correction
public import OAI.NumberTheory.BSD.Cat.Sq

/-!
# Preservation of multiplier images
-/

public section
namespace OAI.NumberTheory.BSD.Mixed.Bank
open ShaFiniteness Stage Obj Horiz

variable {X : Case} {S : ArithSys} {F : Bank X S} {s t r : Shape}

lemma Preserves.comp {f : (F.obj s).fiber ⟶ₒ (F.obj t).fiber}
    {g : (F.obj t).fiber ⟶ₒ (F.obj r).fiber}
    (hg : F.Preserves t r g) (hf : F.Preserves s t f) :
    F.Preserves s r (g ∘ₒ f) where
  left := hf.left
  right := hg.right
  same := hf.same.trans hg.same
  map_range hd h := by
    rw [Hom.comp_map]
    exact (g.map_mono (hf.map_range hd h)).trans (hg.map_range (hf.same.1 ▸ hd) h)

variable [MulAPI] (F) {d e : Width}

lemma sq_mul_act_dec (h : s.Diff t d)
    {x : MarkVal} (hx : x ∈ marks X.E d)
    (he : GoodWidthIn s.z e)
    {g b} (hg : OK X.E e g b) :
    Sq (F.mul (s.dec e) s g) (F.mul (t.dec e) t g)
      (F.act (s.dec e) (t.dec e) x).fiber (F.act s t x).fiber :=
  ⟨(F.mulLaw.act (.dec h.left he) (.dec h.right (h.same.1 ▸ he))
    (h.unshift (he.mono s.sub_z)) hg hx).symm⟩

lemma preserves_act (h : s.Diff t d)
    {x : MarkVal} (hx : x ∈ marks X.E d) :
    F.Preserves s t (F.act s t x).fiber where
  left := h.left
  right := h.right
  same := h.same
  map_range he hg := (F.sq_mul_act_dec h hx he hg).map_range_le

lemma sq_mul_mul_dec (h : s.Step t d)
    {f c} (hf : OK X.E d f c)
    (he : GoodWidthIn s.z e)
    {g b} (hg : OK X.E e g b) :
    Sq (F.mul (s.dec e) s g) (F.mul (t.dec e) t g)
      (F.mul (s.dec e) (t.dec e) f) (F.mul s t f) :=
  ⟨F.mul_commute (h.unshift (he.mono s.sub_z)) h (.dec h.left he)
    (.dec h.right (h.same.1 ▸ he)) hf hg⟩

lemma preserves_mul (h : s.Step t d) {f c} (hf : OK X.E d f c) :
    F.Preserves s t (F.mul s t f) where
  left := h.left
  right := h.right
  same := h.same
  map_range he hg := (F.sq_mul_mul_dec h hf he hg).map_range_le

end OAI.NumberTheory.BSD.Mixed.Bank
