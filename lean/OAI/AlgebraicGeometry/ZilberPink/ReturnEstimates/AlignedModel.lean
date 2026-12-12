module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ConnectedChart
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Projection
import OAI.AlgebraicGeometry.ZilberPink.Period.Place

/-!
# An aligned model

The data we use from an affine model and sector-aligned pass. Based on
the *Arithmetic estimates* (MarkedSystems) API;
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems

open Set Period

structure RootModel (ι : Type) {i : FI} (X : AffineSystem i) where
  Y : Hall
  cc : ι → Y.A
  f : Pass Y X.H

namespace RootModel

variable {ι : Type} {i : FI} {X : AffineSystem i} (D : RootModel ι X)

def place (m : D.Y.Mark) : ι → ℂ := D.Y.loc m ∘ D.cc

/-- Continuity as in Period.Retract. -/
theorem continuous_place : Continuous D.place :=
  continuous_pi fun _ =>
    ((continuous_apply _).comp Sol.isEmbedding.continuous).comp D.Y.loc.continuous

variable [Fintype ι] (π : i → ι) (j : X.patch) (r : Root ι) (x : ι → ℂ)

def region : Set D.Y.Mark :=
  {m | D.place m ∈ area X π j r x ∧ D.f.lift m = X.lift j (D.place m ∘ π)}

structure Aligned : Prop where
  coords : D.f.ψ ∘ X.coord = D.cc ∘ π
  lands (m) : D.place m ∈ r.hull x
  isOpen : IsOpen (D.region π j r x)
  surj : SurjOn D.place (D.region π j r x) (area X π j r x)

/-- Coarse supply within the region and with norm bound. -/
def Coarse (C : ℝ) : Prop :=
  Supply D.Y D.cc (D.region π j r x ∩ {m | ‖D.place m‖ ≤ Real.exp C})
    (coarsePrice C)

variable {π j r x}

theorem here (good : X.Good) {m} (hm : m ∈ D.region π j r x) : X.Here (D.f.lift m) :=
  hm.2 ▸ good.here_lift (area_sector hm.1)

namespace Aligned

variable {D} (h : D.Aligned π j r x)
include h

theorem place_lift (m) : X.place (D.f.lift m) = D.place m ∘ π := by
  rw [AffineSystem.place, D.f.loc_lift]
  change D.Y.loc m ∘ (D.f.ψ ∘ X.coord) = _
  rw [h.coords]
  rfl

theorem dense {S : Set D.Y.Mark} (hd : Dense S) :
    area X π j r x ⊆ closure (D.place '' (D.region π j r x ∩ S)) := by
  refine h.surj.trans (Subset.trans (image_mono ?_)
    (image_closure_subset_closure_image D.continuous_place))
  exact hd.open_subset_closure_inter h.isOpen

theorem supply {C} (hs : D.Coarse π j r x C) :
    Supply D.Y (D.f.ψ ∘ X.coord)
      (D.region π j r x ∩ {m | ‖X.place (D.f.lift m)‖ ≤ Real.exp C})
      (coarsePrice C) := by
  rw [h.coords]
  refine (hs.comp_coarse π).mono (inter_subset_inter_right _ ?_) (fun _ _ _ => id)
  intro m hm
  rw [mem_ofPred, h.place_lift]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    fun a => (norm_le_pi_norm (D.place m) (π a)).trans hm

end Aligned

end RootModel
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
