module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Arc expansions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped PowerSeries

namespace BSD.Common

variable {K F : Type} [Field K] [Field F]

namespace Sch
variable (X : Sch K) (i : K →+* F)

/-- Map a rational point into the base change. -/
abbrev bcPoint (x : X.pts K) : (X.bc i).pts F := X.map i rfl x

theorem power_triangle : (PowerSeries.map i).comp (algebraMap K K⟦X⟧) =
    (algebraMap F F⟦X⟧).comp i := by ext; simp

/-- Map an arc into the base change. -/
abbrev bcArc (c : X.Arc) : (X.bc i).Arc :=
  X.map (PowerSeries.map i) (power_triangle i) c

@[simp] theorem bcArc_constArc (x : X.pts K) :
    X.bcArc i (X.constArc x) = (X.bc i).constArc (X.bcPoint i x) := by
  change X.map _ _ (X.map (algebraMap K K⟦X⟧) _ _) =
    X.map (algebraMap F F⟦X⟧) _ (X.map _ _ _)
  rw [X.map_map, X.map_map]
  exact X.map_congr (power_triangle i) _

@[simp] theorem center_constArc (x : X.pts K) : X.center (X.constArc x) = x := by
  change X.map _ _ (X.map (algebraMap K K⟦X⟧) _ _) = _
  exact (X.map_map_eq (ij := RingHom.id _) (by ext; simp) _).trans (X.map_id _)

@[simp] theorem center_bcArc (c : X.Arc) :
    (X.bc i).center (X.bcArc i c) = X.bcPoint i (X.center c) := by
  change X.map _ _ (X.map _ _ c) = X.map _ _ (X.map _ _ c)
  rw [X.map_map, X.map_map]
  apply X.map_congr
  ext a; simpa only [RingHom.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff] using PowerSeries.coeff_map i 0 a

end Sch

variable {X : Sch K}
namespace LineBundle
variable {L M : LineBundle X}

def bcFrame (i : K →+* F) {c : X.Arc} (e : (L.fiber c).Frame) :
    ((L.bc i).fiber (X.bcArc i c)).Frame :=
  (L.map _ (Sch.power_triangle i) rfl).frame e

theorem taylor_bc (i : K →+* F) (c : X.Arc) (e : (L.fiber c).Frame) (s : L.Section) :
    (L.bc i).taylor (X.bcArc i c) (bcFrame i e) (s.bc i) = PowerSeries.map i (L.taylor c e s) :=
  L.mapTotal_coord ⟨c,e⟩ _ (Sch.power_triangle i) _

theorem bcFrame_pow (i : K →+* F) (c : X.Arc) (e : (L.fiber c).Frame) (n : ℕ) :
    bcFrame (L := L^n) i (e.pow n) = (bcFrame i e).pow n :=
  (L.map _ (Sch.power_triangle i) rfl).frame_pow ..

private theorem center_triangle :
    PowerSeries.constantCoeff.comp (algebraMap K K⟦X⟧) = algebraMap K K := by ext; simp



theorem one_le_order_taylor_iff (c : X.Arc) (e : (L.fiber c).Frame) (s : L.Section) :
    1 ≤ (L.taylor c e s).order ↔ s.app (X.center c) = 0 := by
  rw [PowerSeries.one_le_order_iff_constCoeff_eq_zero]
  change PowerSeries.constantCoeff ((show L.Total _ from ⟨c,e⟩).coord s) = 0 ↔ _
  rw [← mapTotal_coord _ _ center_triangle, Total.coord, EmbeddingLike.map_eq_zero_iff]
  rfl

theorem order_taylor_eq (c : X.Arc) (e d : (L.fiber c).Frame) (s : L.Section) :
    (L.taylor c e s).order = (L.taylor c d s).order := by
  change PowerSeries.order (e.coord _) = PowerSeries.order (d.coord _)
  rw [← e.ratio_smul d, LineMod.Frame.coord_smul, PowerSeries.order_mul,
      _root_.PowerSeries.order_zero_of_isUnit (Units.isUnit _), zero_add]

namespace Section
variable {s : L.Section} {x : X.pts K}

theorem le_order {m : ℕ∞}
    (h : ∀ (c : X.Arc), X.center c = x →
      ∀ e, m ≤ (L.taylor c e s).order) :
    m ≤ s.order x :=
  le_iInf fun c => le_iInf fun hc => le_iInf (h c hc)

@[simp] theorem order_zero : (0 : L.Section).order x = ⊤ :=
  top_unique (le_order fun _ _ _ => by simp)

theorem one_le_order_iff : 1 ≤ s.order x ↔ s.app x = 0 := by
  constructor
  · intro h
    let c := X.constArc x
    have hc : X.center c = x := X.center_constArc x
    have q := (one_le_order_taylor_iff ..).mp
      (h.trans (s.order_le c hc Classical.ofNonempty))
    rwa [hc] at q
  · intro h; apply le_order; intro c hc e; rwa [one_le_order_taylor_iff, hc]

theorem order_eq_zero : s.order x = 0 ↔ s.app x ≠ 0 := by
  rw [Ne, ← one_le_order_iff, Order.one_le_iff_ne_zero, not_ne_iff]

theorem min_order_le_order_add (s t : L.Section) (x : X.pts K) :
    min (s.order x) (t.order x) ≤ (s+t).order x :=
  le_order fun c hc e => by
    rw [map_add]
    exact (min_le_min (s.order_le c hc e) (t.order_le c hc e)).trans
      (PowerSeries.min_order_le_order_add ..)

end Section

theorem Iso.taylor_sections (f : Iso L M) (c : X.Arc) (e : (L.fiber c).Frame) (s : L.Section) :
    M.taylor c (e.map (f.app c)) (f.sections s) = L.taylor c e s :=
  f.total_coord ⟨c,e⟩ _

theorem Iso.order_sections (f : Iso L M) (s : L.Section) (x : X.pts K) :
    (f.sections s).order x = s.order x := by
  apply le_antisymm
  · exact Section.le_order fun c hc e => by rw [← f.taylor_sections]; exact Section.order_le _ _ hc _
  · exact Section.le_order fun c hc e => by
      rw [← f.symm.taylor_sections, Iso.symm_sections, LinearEquiv.symm_apply_apply]
      exact s.order_le _ hc _

theorem Section.order_regrade {m n : ℕ} (s : (L^m).Section) (h : m = n) (x : X.pts K) :
    (s.regrade h).order x = s.order x :=
  (Iso.regrade ..).order_sections _ _

theorem Section.order_one (x : X.pts K) :
    Section.one.order x = 0 := Section.order_eq_zero.mpr (one_ne_zero (α := K))

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
