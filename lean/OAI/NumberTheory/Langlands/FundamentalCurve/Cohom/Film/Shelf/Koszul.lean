module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Complex
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Upper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Grid
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Loom.Firm.FirmShort

/-!
# Koszul complexes and Čech cohomology estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d)

private abbrev node (w : ℝ) (r : Page) : k.Node d :=
  ⟨r,w,s.c w r⟩

private def rail (p : Nat.Primes) (r) {u v} (h : u ≤ v) : Strut (s.node u r) (s.node v r) :=
  ⟨p,r.mono h,s.rad p r h,s.passes_rad p r h⟩

private def link (w b) : Strut (s.node w (side b)) (s.node w both) :=
  ⟨_,toBoth b w,s.res w b,s.passes_res w b⟩

private def bridge (w : ℝ) : k.Loom d :=
  ⟨_,_,_,s.link w false, s.link w true,d.ne.symm⟩

private theorem start (w n) : (s.bridge w).start n = w := by
  change w + n + (w + n) - (w + 2*n) = w
  ring

variable [R.Coherent] [k.Ready]

theorem koszul {p q} (hpq : p ≠ q) : s.cohom.Koszul p q := by
  apply s.koszul_of_grid
  intro r u v w z h g e X
  have h₁ : v ≤ z := by linarith
  have h₂ : w ≤ z := by linarith
  let L : k.Loom d := ⟨_,_,_,s.rail q r h₁, s.rail p r h₂,hpq.symm⟩
  let f : L.Firm := ⟨_,s.rail p r h,s.rail q r g,rfl,rfl,r.grid e⟩
  exact f.short X


theorem upper : s.cohom.Upper where
  h0 w X := (s.bridge w).kernel_bound X (by simpa only [start] using tendsto_const_nhds)
  h1 w X := (s.bridge w).cokernel_bound X (by simpa only [start] using tendsto_const_nhds)
end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
