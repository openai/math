module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Prefix
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.PrefixGlobal
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.ClampLaw
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.CellLocal
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet

namespace PrefixCompat

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
variable {V₁ V₂ V : C.Ob} {d₁ d₂ d : Deg C.Cut ℝ} {f : C.Arr}
variable (h : PrefixCompat V₁ V₂ V f d₁ d₂ d)
variable {a b x y : C.Cut} (l : d₁.Segment a b)

noncomputable def edge (h : PrefixCompat V₁ V₂ V f d₁ d₂ d)
    (a b x : C.Cut) :=
  h.cyl₁ a ⊔ (h.cyl₁ b ⊓ h.cyl₂ x)

include h l

variable [C.PureRects] [C.ProductLength] [C.Complete] [Clamp]

lemma edge_reg (hx : d₂.Reg x) : d.Reg (h.edge a b x) :=
  h.full.sup (h.left l.left) (h.full.inf (h.left l.right) (h.right hx))

lemma outer : d.Segment (h.cyl₁ a) (h.cyl₁ b) :=
  h.full.segment (h.left l.left) (h.left l.right) (h.mono₁ l.le)

lemma nest (r : d₂.Segment x y) :
    Nest d V.full (h.cyl₁ a) (h.cyl₁ b) (h.edge a b x) (h.edge a b y) where
  full := h.full
  outer := h.outer l
  inner := h.full.segment (h.edge_reg l r.left) (h.edge_reg l r.right)
    (sup_le_sup le_rfl (inf_le_inf le_rfl (h.mono₂ r.le)))
  la := le_sup_left
  br := sup_le (h.mono₁ l.le) inf_le_left

omit [C.ProductLength] [C.Complete] [Clamp] in
lemma edge_eq (hx : d₂.Reg x) :
    h.edge a b x = f.map (a * V₂.full ⊔ b * x) := by
  have hb := h.full₁.le l.right
  have hx := h.full₂.le hx
  unfold edge cyl₁ cyl₂
  rw [← h.iso.mono.map_inf, Cut.mul_inf_mul_cut hb le_rfl le_rfl hx,
    inf_of_le_left hb, inf_of_le_right hx, Arr.map_sup]

variable (r : d₂.Segment x y)
include r

lemma left_clamp {j} (hj : 0 ≤ j) :
    (d.penalizeSeg (h.cyl₂ x) (h.cyl₂ y) j).seg (h.cyl₁ a) (h.cyl₁ b) =
      (d₂.penalizeSeg x y j).slope * d₁.seg a b := by
  have g := Clamp.penalizeSeg h.full (h.cyl₂ x) (h.cyl₂ y) hj
  have k := h.outer l
  refine (Nest.whole h.full₁ l).mul
    (Nest.whole g (g.segment k.left k.right k.le)) _ ?_
  intro i hi
  rw [(Clamp.penalizeSeg g _ _ hi).seg, (Clamp.penalizeSeg h.full₁ _ _ hi).seg, mul_comm]
  exact h.slope_pen (h.full₁.le l.left) (h.full₁.le l.right)
    (h.full₂.le r.left) (h.full₂.le r.right) hi hj

lemma product :
    d.seg (h.edge a b x) (h.edge a b y) =
      d₁.seg a b * d₂.seg x y := by
  refine (Nest.whole h.full₂ r).mul (h.nest l r) _ ?_
  intro j hj
  unfold edge
  rw [← Deg.seg_penalizeSeg_project, h.left_clamp l r hj,
    (Clamp.penalizeSeg h.full₂ _ _ hj).seg, mul_comm]

end PrefixCompat

public theorem prefixCell [Clamp] : PrefixCell where
  convolution h _ _ _ _ le le' ha hb ha' hb' := by
    have l := h.full₁.segment ha hb le
    rw [← h.edge_eq l ha', ← h.edge_eq l hb']
    exact ⟨h.edge_reg l ha', h.edge_reg l hb', h.product l (h.full₂.segment ha' hb' le')⟩

end OAI.NumberTheory.BSD.RADCOM.C11
