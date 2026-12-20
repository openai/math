module

public import OAI.NumberTheory.BSD.C06.Match.Integral
public import OAI.NumberTheory.BSD.C03.Strict
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Prob.Label.Proj
public import OAI.NumberTheory.BSD.Prob.Degree.Splits
import OAI.NumberTheory.BSD.C03.Form.Maps

/-!
# Integral cells: closure and projector criterion
-/

public section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage AC

variable {A : AC} {B D : A.Bundle}

namespace Cell

variable {p : Cell B.Cut} {q : Cell D.Cut}


theorem integral_iff_splits : p.Integral B ↔ B.D.Splits p := .rfl

theorem closed_integral (B : A.Bundle) : Closed (Integral B) :=
  B.closed_D.closed_splits

theorem deg_add_le (B : A.Bundle) (p : Cell B.Cut) :
    B.deg p.yes + B.deg p.no ≤ B.deg ⊤ := by
  simpa only [p.inf_eq_bot, p.sup_eq_top, B.deg_bot, add_zero] using B.deg_super p.yes p.no

theorem integral_of_ge (h : B.deg ⊤ ≤ B.deg p.yes + B.deg p.no) :
    p.Integral B :=
  (deg_add_le B p).antisymm h

namespace Integral

theorem splits (h : p.Integral B) : B.D.Splits p := h

theorem good_yes (h : p.Integral B) : B.Good p.yes := h.splits.yes

theorem good_no (h : p.Integral B) : B.Good p.no := h.splits.no

theorem price_add (h : p.Integral B) :
    B.price p.yes + B.price p.no = B.mass :=
  h.splits.d_add.trans B.price_top

theorem deg_eq (h : p.Integral B) {U} (hU : p.Preserves U) :
    B.deg U = B.deg (U ⊓ p.yes) + B.deg (U ⊓ p.no) :=
  h.splits.extd_eq hU

theorem isCompl_sat (h : p.Integral B) : IsCompl (B.sat p.yes) (B.sat p.no) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← B.sat_inf h.good_yes h.good_no, p.inf_eq_bot,
    B.sat_bot]
  refine ⟨rfl, ?_⟩
  have t := B.sup_sat_eq_iff h.good_yes h.good_no
  rw [p.sup_eq_top, p.inf_eq_bot, B.sat_top, B.price_top, B.price_bot, add_zero] at t
  exact t.mpr h.price_add

open Obj

/-- Integral splitting means the projector lifts to a bundle map. -/
theorem proj (h : p.Integral B) : B.Integral B p.proj := by
  let f := (B.sat p.yes).project (B.sat p.no) h.isCompl_sat
  have hf : f.IsProj (B.sat p.yes) := Cut.isProj_project ..
  refine ⟨f, Eq.symm (Cell.proj_eq ⟨?_, ?_⟩ ?_)⟩
  · exact (B.gen_comp B B f f).symm.trans (congrArg _ hf.sq)
  · change (B.ofObj B f).fiber.range = _
    rw [← Bundle.Hom.generic_range]
    change B.generic f.range = _
    rw [hf.range, h.good_yes.generic_sat]
  · change (B.ofObj B f).fiber.ker = _
    rw [← Bundle.Hom.generic_ker]
    change B.generic f.ker = _
    rw [Cut.ker_project, h.good_no.generic_sat]

end Integral

theorem integral_iff_proj : p.Integral B ↔ B.Integral B p.proj := by
  refine ⟨Integral.proj, fun h => integral_of_ge ?_⟩
  rw [B.deg_top, add_comm]
  simpa only [Bundle.Integral.lift_fiber, ker_proj, range_proj] using h.lift.mass_le_deg

theorem Integral.of_mono (hq : q.Integral D) (f : B ⟶ᵦ D) (hf : Function.Injective f.obj)
    (strict : f.IsStrict) (h : p.Intertwines f.fiber q) : p.Integral B := by
  have hh : f.fiber.map p.no = f.fiber.range ⊓ q.no := h.compl.map_yes
  rw [Integral, ← f.deg_map strict hf p.yes, ← f.deg_map strict hf p.no,
    ← f.deg_map strict hf ⊤, h.map_yes, hh, Obj.Hom.map_top]
  exact (hq.deg_eq h.preserves_range).symm

theorem Integral.of_epi (hp : p.Integral B) (f : B ⟶ᵦ D) (hf : Function.Surjective f.obj)
    (h : p.Intertwines f.fiber q) : q.Integral D := by
  apply integral_iff_proj.mpr
  apply f.integral_desc hf
  rw [← h.square]
  exact f.integral.comp hp.proj

end Cell

namespace Label

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {x : Label B.Cut α} {y : Label D.Cut α}

theorem integral_of_meas (h : ∀ s, MeasurableSet s → (x.cell s).Integral B) :
    x.Integral B := all_of_meas h

theorem integral_of_generateFrom {C : Set (Set α)}
    (hC : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (h : ∀ s ∈ C, (x.cell s).Integral B) :
    x.Integral B := all_of_generateFrom hC (Cell.closed_integral B) h

namespace Integral

theorem good (h : x.Integral B) (s : Set α) : B.Good (x.ev s) :=
  (h.cell s).good_yes

theorem proj (h : x.Integral B) (s : Set α) : B.Integral B (x.proj s) :=
  (h.cell s).proj

theorem map' (h : x.Integral B) {g : α → β} (hg : AEMeasurable g x.mass) :
    (x.map g).Integral B := All.map' h hg

theorem map (h : x.Integral B) {g : α → β} (hg : Measurable g) :
    (x.map g).Integral B := All.map h hg

theorem of_mono (hy : y.Integral D) (f : B ⟶ᵦ D) (hf : Function.Injective f.obj)
    (strict : f.IsStrict) (h : x.Intertwines f.fiber y) : x.Integral B :=
  fun s => (hy.cell s).of_mono f hf strict (h.cell s)

theorem of_epi (hx : x.Integral B) (f : B ⟶ᵦ D) (hf : Function.Surjective f.obj)
    (h : x.Intertwines f.fiber y) : y.Integral D :=
  fun s => (hx.cell s).of_epi f hf (h.cell s)

end Integral
end Label

end OAI.NumberTheory.BSD
