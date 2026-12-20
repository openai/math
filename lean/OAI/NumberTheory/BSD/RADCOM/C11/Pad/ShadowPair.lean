module
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Shadow
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit

/-!
# Unbundling shadowing at one cut and one interval
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

structure ShadowCut (D : Coh) (S : D.G.Ob) (A B : D.C.Ob)
    (x : D.G.Cut) : Prop where
  left : D.Reg A x
  right : D.Reg B (S.full * x)
  deg : D.deg B (S.full * x) = D.deg A x

structure ShadowPair (D : Coh) (S : D.G.Ob) (A B : D.C.Ob)
    (x y : D.G.Cut) : Prop where
  seg : (D.D B).seg (S.full * x) (S.full * y) = (D.D A).seg x y
  opt (t) : ∃ z, ((D.D A).onSeg x y).Opt t z ∧
    ((D.D B).onSeg (S.full * x) (S.full * y)).Opt t (S.full * z)

namespace Shadowing
variable {D : Coh} {S : D.G.Ob} {A B : D.C.Ob} {R : D.G.Cut → Prop} {x y : D.G.Cut}

theorem cut (h : D.Shadowing S A B R) (hx : R x) :
    D.ShadowCut S A B x :=
  ⟨h.left hx, h.right hx, h.deg hx⟩

variable [D.Metric]

theorem pair (h : D.Shadowing S A B R) (hx : R x) (hy : R y) (le : x ≤ y) :
    D.ShadowPair S A B x y where
  seg := h.slope hx hy le
  opt t := by
    obtain ⟨z,z',hz,hz',e⟩ := h.opt hx hy le t
    exact ⟨z, (((h.left hx).segment (h.left hy) le).opt_interval z).mp hz,
      e ▸ (((h.right hx).segment (h.right hy) (mul_le_mul' le_rfl le)).opt_interval z').mp hz'⟩

theorem build (hc : ∀ {x}, R x → D.ShadowCut S A B x)
    (hp : ∀ {x y}, R x → R y → x ≤ y → D.ShadowPair S A B x y) :
    D.Shadowing S A B R where
  left hx := (hc hx).left
  right hx := (hc hx).right
  deg hx := (hc hx).deg
  slope hx hy le := (hp hx hy le).seg
  opt hx hy le t := by
    obtain ⟨z,hz,hz'⟩ := (hp hx hy le).opt t
    exact ⟨⟨z,hz.1.2⟩, ⟨_,hz'.1.2⟩,
      (((hc hx).left.segment (hc hy).left le).opt_interval _).mpr hz,
      (((hc hx).right.segment (hc hy).right (mul_le_mul' le_rfl le)).opt_interval _).mpr hz',
      rfl⟩

end Shadowing
end OAI.NumberTheory.BSD.RADCOM.Coh
