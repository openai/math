module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Soak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.TestNet

/-!
# Loom: mesh for any locally constant entries
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes} {s : ℕ}
variable {X Y K J : Type} [Finite X] [Finite Y]
open PF PF.Charts

lemma wash_eyelet [VerticalSystem] [TestNet] {y : c.space p s → Measurements.Reading p (Option X)}
    (ok : ∀ u, (y u).Valid)
    (lc : ∀ u, ∀ᶠ v in 𝓝 u, y v = y u) {w} (hw : IsDepth w) : (eyelet y w).Wash := by
  intro I _ f
  apply net_of_local
  intro u
  refine ⟨_,TestNet.test (c.S s) c.ap 0 ((ok u).pull f) hw,?_⟩
  filter_upwards [lc u] with v hv
  simp only [eyelet,stamp,hv]
  rfl

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
