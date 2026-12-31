module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
# Visibility is preserved by PP operations
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac RankMetric

variable {R : Arith} {A B : R.Bundle} {X Y : A.Cut}

theorem isClosed_visible (A : R.Bundle) : IsClosed {Z | A.Visible Z} :=
  isClosed_closure

namespace Visible

open CategoryTheory.Langlands Topology.Langlands

theorem bot (A : R.Bundle) : A.Visible ⊥ := A.rational_bot.visible

theorem top (A : R.Bundle) : A.Visible ⊤ := A.rational_top.visible

theorem induction (hx : A.Visible X) {P : A.Cut → Prop} (h : IsClosed {X | P X})
    (hp : ∀ X, A.Rational X → P X) : P X :=
  closure_minimal (fun x => hp x) h hx

theorem map (hx : A.Visible X) {f : A.Cut → B.Cut} (h : Continuous f)
    (hf : ∀ X, A.Rational X → B.Visible (f X)) : B.Visible (f X) :=
  hx.induction (B.isClosed_visible.preimage h) hf

theorem sup (hx : A.Visible X) (hy : A.Visible Y) : A.Visible (X ⊔ Y) :=
  hx.map (continuous_id.sup continuous_const) fun _ hx' =>
    hy.map (continuous_const.sup continuous_id) fun _ hy' => (hx'.sup hy').visible

theorem inf (hx : A.Visible X) (hy : A.Visible Y) : A.Visible (X ⊓ Y) :=
  hx.map (continuous_id.inf continuous_const) fun _ hx' =>
    hy.map (continuous_const.inf continuous_id) fun _ hy' => (hx'.inf hy').visible

theorem iSup [LengthComplete R.G] {ι : Sort*} {f : ι → A.Cut} (hf : ∀ i, A.Visible (f i)) :
    A.Visible (⨆ i, f i) :=
  closed_iSup A.isClosed_visible (bot _) (fun hx hy => hx.sup hy) hf

theorem iInf [LengthComplete R.G] {ι : Sort*} {f : ι → A.Cut} (hf : ∀ i, A.Visible (f i)) :
    A.Visible (⨅ i, f i) :=
  closed_iInf A.isClosed_visible (top _) (fun hx hy => hx.inf hy) hf

theorem push (hx : A.Visible X) (B : R.Bundle) (f : Mor A.obj B.obj) :
    B.Visible ((A.map B f).push X) :=
  hx.map (Mor.continuous_push _) fun _ h => (h.push B f).visible

theorem pull (hx : A.Visible X) (B : R.Bundle) (f : Mor B.obj A.obj) :
    B.Visible ((B.map A f).pull X) :=
  hx.map (Mor.continuous_pull _) fun _ h => (h.pull B f).visible

private theorem cont {F : AF R.G R.G} {r : ℝ} (h : F.Scales r) (X : R.G) :
    Continuous (F.sub (X := X)) :=
  (show LipschitzWith ⟨r, h.nonneg⟩ (F.sub (X := X)) from
    LipschitzWith.of_dist_le_mul fun _ _ => by
      rw [Sb.dist_eq, Sb.dist_eq]
      exact (h.sbDist_mul ..).le).continuous

theorem right (hx : A.Visible X) (B : R.Bundle) :
    (A.tensor B).Visible ((tRight B.gen).sub X) :=
  hx.map (cont (tRight_scales B.gen) _) fun _ h => by
    rw [← Sb.tensor_top]
    exact (h.tensor B.rational_top).visible

theorem left (hx : A.Visible X) (B : R.Bundle) :
    (B.tensor A).Visible ((tLeft B.gen).sub X) :=
  hx.map (cont (tLeft_scales B.gen) _) fun _ h => by
    rw [← Sb.top_tensor]
    exact (B.rational_top.tensor h).visible

theorem tensor (hx : A.Visible X) {Y : B.Cut} (hy : B.Visible Y) :
    (A.tensor B).Visible (X.tensor Y) := by
  rw [Sb.tensor_eq_inf]
  exact (hx.right B).inf (hy.left A)

end Visible
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
