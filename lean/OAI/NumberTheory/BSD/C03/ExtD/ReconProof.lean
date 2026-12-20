module

public import OAI.NumberTheory.BSD.C03.ExtD.Recon
import OAI.NumberTheory.BSD.Cat.Gen.Sliver
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C03.ExtD.Reverse
import OAI.NumberTheory.BSD.C03.Slope.GridLower

/-!
# Reverse criterion after reconstruction
-/

namespace OAI.NumberTheory.BSD.C03.ExtD
open HeckeWeil.AR ShaFiniteness Stage Cat
open scoped ShaFiniteness.AddSeed

namespace Costs

variable {S : AddSeed} [S.Tensor] {G : Stage} [G.Tensor] {m : S.Model G} [m.Monoidal]
         {A : Ambient m} {ret : ∀ x, (A.obj x).Cut → Prop}
         (c : Costs A.model) (B : A.Reconstruction ret)

private theorem cut_left (x y : S.Obj) (U) :
    (B.link _).cut (((m.post B.J).rect x y).left U) = A.right y ((B.link x).cut U) := by
  rw [(m.post B.J).rect_left]
  exact B.right y U

private theorem cut_right (x y : S.Obj) (V) :
    (B.link _).cut (((m.post B.J).rect x y).right V) = A.left x ((B.link y).cut V) := by
  rw [(m.post B.J).rect_right]
  exact B.left x V

private theorem tiltedUpper (mx : c.MaxKept ret) (upper : c.CallUpper ret) (x y : S.Obj) :
    ((m.post B.J).rect x y).TiltedUpper ((c.reconstruct B).d x)
      ((c.reconstruct B).d y) ((c.reconstruct B).d (x ⊗ₚ y)) := by
  intro p q t
  rw [c.reconstruct_call B mx, c.reconstruct_law B mx, c.reconstruct_law B mx]
  simpa only [Rect.penalty, Penalty.add_push, Penalty.push_push,
    cut_left, cut_right] using
      upper x y _ _ (retained_push B x p) (retained_push B y q) t

private theorem fromLeft [G.Full] [G.TensorFlat] [G.TensorVol] (d : Costs m)
    (h : ∀ x y U, (d.d x).reg U →
      (d.d _).reg ((m.rect x y).left U) ∧
      (d.d x).d U * total (m.obj y).Cut + len U * (d.d y).d ⊤ ≤
        (d.d _).d ((m.rect x y).left U))
    (x y : S.Obj) :
    (m.rect x y).CylLower (d.d x) (d.d y) (d.d (x ⊗ₚ y)) where
  left := h x y _
  right {V} hv := by
    rw [m.rect_right, ← m.map_rightCut_braid, ← m.rect_left, ← m.mapIso_hom,
      d.iso_reg, d.iso_d, add_comm, mul_comm (total _), mul_comm _ (len _)]
    exact h y x V hv

private theorem cylLower (lower : c.RightLower ret) (x y : S.Obj) :
    ((m.post B.J).rect x y).CylLower ((c.reconstruct B).d x)
      ((c.reconstruct B).d y) ((c.reconstruct B).d (x ⊗ₚ y)) := by
  refine fromLeft (c.reconstruct B) ?_ x y
  intro a b U h
  have vol : total ((m.post B.J).obj b).Cut = (m.obj b).vol := B.J.vol_obj _
  rw [c.reconstruct_reg, c.reconstruct_d, c.reconstruct_d, c.reconstruct_d,
    cut_left, (B.link b).cut_top, ← (B.link a).len_cut, vol]
  exact lower a b _ (B.retained U) h

end Costs

public theorem reconstruction_theorem : ReconstructionTheorem where
  reconstruct_grid_tilted c B mx lower upper := by
    have u := c.tiltedUpper B mx upper
    have closed := (c.reconstruct B).closed
    have g : (c.reconstruct B).Grid := fun x y =>
      (u x y).grid (closed x) (closed y) (c.cylLower B lower x y)
    exact ⟨g, fun x y =>
      (u x y).tilted_of_grid (closed x) (closed y) (closed _) (g x y)⟩

end OAI.NumberTheory.BSD.C03.ExtD
