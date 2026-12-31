module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Relief
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Piecewise

/-!
# Strip upgrade prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Filter MeasureTheory

variable {I J W : Type} {r : Config I J W}
/-- Piecewise price integrable on this wing. -/
structure Tariff (r : Config I J W) (s : Bool) (H : Plane → ℝ) : Prop where
  int : IntegrableOn H (r.band s) (Λ Plane)
  pw : PiecewisePrice H

variable {H K : Plane → ℝ} {s : Bool}

namespace Tariff

lemma min (h : r.Tariff s H) (k : r.Tariff s K) :
    r.Tariff s (fun q => min (H q) (K q)) :=
  ⟨h.int.inf k.int,h.pw.min k.pw⟩

lemma max (h : r.Tariff s H) (k : r.Tariff s K) :
    r.Tariff s (fun q => max (H q) (K q)) :=
  ⟨h.int.sup k.int,h.pw.max k.pw⟩

lemma add (h : r.Tariff s H) (k : r.Tariff s K) :
    r.Tariff s (fun q => H q + K q) :=
  ⟨h.int.add k.int,h.pw.add k.pw⟩

lemma sub (h : r.Tariff s H) (k : r.Tariff s K) :
    r.Tariff s (fun q => H q - K q) :=
  ⟨h.int.sub k.int,h.pw.sub k.pw⟩

lemma iInf {ι : Type*} [Fintype ι] [Nonempty ι] {H : ι → Plane → ℝ}
    (h : ∀ i, r.Tariff s (H i)) : r.Tariff s (fun q => ⨅ i, H i q) :=
  of_min_iInf (r.Tariff s) (fun _ _ => min) h

end Tariff

namespace Valid

variable (hr : r.Valid)
include hr

lemma tConst (b : ℝ) : r.Tariff s (fun _ => b) := ⟨hr.int_const .., .const _⟩
lemma tHead (i) : r.Tariff s (r.head i) := ⟨hr.int_head .., .affine (r.point,r.h i)⟩

open scoped RealInnerProductSpace
variable [Fintype W]

lemma tF (i s j) : r.Tariff s (r.F i s j) := by
  let := hr.nonempty
  have hg : PiecewisePrice r.g := .iSup (f := fun w q => ⟪r.w w,q⟫) fun w => by
    rw [show (fun q => ⟪r.w w,q⟫) = Assembly.eval (r.w w,0) by ext; simp [Assembly.eval]]
    exact .affine _
  have hc : PiecewisePrice (r.clause i s j) :=
    .iSup (f := r.term i s j) fun w => .affine (r.side i s j w)
  exact ⟨hr.int_F ..,hc.max (hg.add (.const _))⟩

lemma tLow [Fintype J] [Nonempty J] (i s) : r.Tariff s (r.low i s) :=
  (hr.tHead i).min (.iInf (hr.tF i s))

end Valid

/-- Upgrade cost on one wing. -/
def jump (r : Config I J W) (s : Bool) (H K : Plane → ℝ) : ℝ :=
  ∫ q in r.band s, (H q - K q)⁺ ∂(Λ Plane)

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
