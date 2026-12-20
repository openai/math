module

public import OAI.NumberTheory.BSD.C04.Diagonal.Increment

/-!
# Category toolkit specification

Isolates the diagonal argument from several more substantial category
dependencies (waiting on those to fill this interface).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Diagonal

/-- Length of excess intersection locally; here written via gaps. -/
def excess {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (B : A.Bundle) (x y : B.DCut) : ℝ :=
  max t 0 * gap x y - gap (v.dspec t B x) (v.dspec t B y)

structure ToolKit (S : ArithSys) : Prop where
  /-- Summed gains must be paid for in the submodularity inequality. -/
  collect {E : Geo} (C : Climate E) (B : S.A.Bundle) {x y : B.DCut}
    (gx : B.DGood x) (gy : B.DGood y) {f : C.Site → ℝ} {r : ℝ}
    (hs : HasSum (fun v : C.Site => v.2.weight * f v) r)
    (he : ∀ v : C.Site, ∃ t, f v ≤ excess (v.place S) t B x y) :
    r + B.fee (x ⊓ y) + B.fee (x ⊔ y) ≤ B.fee x + B.fee y
  /-- Tensor specialization with one fixed left cut. -/
  tensor_span (v : S.A.Place) {t s} (h : s ≤ t) (B D : S.A.Bundle) {ι : Type} [Finite ι]
    {x : B.DCut} {y : D.DCut} {u : ι → B.DCut} {w : ι → D.DCut}
    (l : ∀ i, v.dspec t B x ≤ v.dspec t B (u i))
    (r : v.dspec t D y ⊓ (v.shorterL h D.obj).drange ≤ ⨆ i, v.dspec t D (w i)) :
    v.dspec t (B ⊗ᵦ D) (x ⊗ᵈ y) ⊓ (v.shorterL h (B ⊗ᵦ D).obj).drange ≤
      ⨆ i, v.dspec t (B ⊗ᵦ D) (u i ⊗ᵈ w i)
  good_tensor (B D : S.A.Bundle) {x y} (gx : B.DGood x) (gy : D.DGood y) :
    (B ⊗ᵦ D).DGood (x ⊗ᵈ y)
  tensor_call (B D : S.A.Bundle) {x y} (gx : B.DGood x) (gy : D.DGood y) (s t : ℝ) :
    (B ⊗ᵦ D).qFee (x ⊗ᵈ y) (s+t) ≤ len y * B.qFee x s + len x * D.qFee y t
  image_call {B D : S.A.Bundle} (f : B ⟶ᵦ D) {y} (gy : D.DGood y) (t : ℝ) :
    B.qFee (f.fiber.dmap y) t ≤ D.qFee y t

class Foundations : Prop where
  tools (S : ArithSys) : ToolKit S

end OAI.NumberTheory.BSD.Diagonal
