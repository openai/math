module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! Neutral tensor category. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable (W : Coh)

instance [W.Strict] : WideTag W.Neutral where
  tag h r := h.of_iso (Tag.enter_on _ r) (Tag.enter_iso _ r)

variable [W.Metric] [W.TensorCompat]

instance : WideTensor W.Neutral where
  one := W.neutral_one
  mul := Neutral.mul

noncomputable instance : W.νη.Sym :=
  inferInstanceAs (W.η.comp W.NIncl).Sym

variable [W.Strict]

instance : W.νη.Strict :=
  inferInstanceAs (W.η.comp W.NIncl).Strict

instance : W.N.ProductLength where
  len_one := by
    rw [← W.νη.len_cut (W.νη.dom_all 1) (by rw [Ob.full_one]), W.νη.cut_one]
    exact ProductLength.len_one
  len_mul {X Y} {U V} hu hv := by
    have p : U * V ≤ (X * Y).full := by rw [Ob.full_mul]; exact mul_le_mul' hu hv
    rw [← W.νη.len_cut (W.νη.dom_all _) hu,
      ← W.νη.len_cut (W.νη.dom_all _) hv,
      ← W.νη.len_cut (W.νη.dom_all _) p, W.νη.cut_mul]
    exact ProductLength.len_mul (W.νη.cut_le_fullT hu) (W.νη.cut_le_fullT hv)

instance : W.N.Biexact := ProductLength.biexact

end OAI.NumberTheory.BSD.RADCOM.Coh
