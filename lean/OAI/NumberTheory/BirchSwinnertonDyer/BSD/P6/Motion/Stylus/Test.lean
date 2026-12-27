module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Ibis.Ink

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory P3.Vol

namespace Stylus
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {J : Type} {O : Stylus J} {W : C}
variable (x : ℂ) (bend : Bool) (n : ℕ)

theorem twine_const (a : W ⟶ W) :
    twine x bend n (Formal.const a) = Matrix.diagonal (fun _ => a) := by
  exact Ibis.quill_const _ _

variable [CostLinear ℝ C] {a b : End (Formal.of W)}

theorem twine_add (ha : IsEntire a) (hb : IsEntire b) :
    twine x bend n (a+b) = twine x bend n a + twine x bend n b := by
  exact Ibis.quill_add (Ibis.hol_traj ..) ha hb

theorem twine_mul (ha : IsEntire a) (hb : IsEntire b) :
    twine x bend n (a*b) = twine x bend n a * twine x bend n b := by
  exact Ibis.quill_comp (Ibis.hol_traj ..) hb ha

theorem twine_mem (ha : IsEntire a) (S : Submodule ℝ (End W)) (hc : IsClosed (S : Set (End W)))
    (h : ∀ k, (show End W from a k) ∈ S) (s t) : twine x bend n a s t ∈ S := by
  exact Ibis.mem x ha S hc h s t

theorem Tame.weight {u lo hi w : J → ℝ} (h : O.Tame u)
    (hl : Poly u lo) (hh : Poly u hi) (hb : O.bend = true → ∀ j, 0 ≤ lo j)
    {F : J → Series W W} (ha : PMWeight u lo hi w F) (s t : ∀ j, O.Ix j) :
    Weight u w (fun j => O.block j (F j) (s j) (t j)) := by
  exact Ibis.weight h hl hh hb ha s t

end Stylus

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
