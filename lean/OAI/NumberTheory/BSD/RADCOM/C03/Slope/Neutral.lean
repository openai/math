module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic

/-! Neutral bundles form a sheet with length. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable (W : Coh)

/-- Sheet of neutral bundles. Use generic functor `W.νη`. -/
abbrev N : Sheet := W.C.narrow W.Neutral

abbrev NIncl : W.N.Map W.C := W.C.narrowIncl W.Neutral

def νη : W.N.Map W.G := W.η.comp W.NIncl

instance : W.νη.Total := inferInstanceAs (W.η.comp W.NIncl).Total
instance : W.νη.PP := inferInstanceAs (W.η.comp W.NIncl).PP

theorem νη_ob (A : W.N.Ob) : W.νη.ob A = W.η.ob A.widen := rfl
theorem νη_arr (f : W.N.Arr) : W.νη.arr f = W.η.arr f.widen := rfl
theorem νη_cut (U : W.N.Cut) : W.νη.cut U = W.η.cut U.widen := rfl

instance : W.N.Length := W.νη.pullLength

instance : W.νη.LengthPreserving := W.νη.pullLength_lengthPreserving

@[simp] theorem r_widen (A : W.N.Ob) : W.r A.widen = A.rk :=
  W.νη.rk_ob (W.νη.dom_all A)

theorem neutral_widen (A : W.N.Ob) : W.Neutral A.widen := A.widen_property
theorem bundle_widen (A : W.N.Ob) : W.Bundle A.widen := A.widen_property.bundle

instance : W.N.Ranked := Ranked.ofPos fun A h => by
  rw [← W.r_widen A]
  exact (W.bundle_widen A).r_pos' fun e => h (Cut.widen_inj.mp e)

instance : W.νη.Reflects := W.νη.reflects_of_length

theorem saturated_widen {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.Saturated A.widen U.widen :=
  ⟨hu, W.bundle_widen (A.quot U)⟩

theorem sat_νη {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.sat A.widen (W.νη.cut U) = U.widen :=
  (W.saturated_widen hu).sat_eq rfl

theorem charge_widen {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.charge U.widen = 0 :=
  ((W.neutral_widen A).sub_iff hu).mp (W.neutral_widen (A.sub U))

theorem clear_νη {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.Clear A.widen (W.νη.cut U) :=
  ⟨⟨⟨W.bundle_widen A, W.νη.cut_le_fullT hu⟩, U.widen, hu, rfl⟩, W.neutral_widen A,
    ((W.saturated_widen hu).deg_eq rfl).trans (W.charge_widen hu)⟩

variable {W} {A : W.C.Ob} {X : W.G.Cut}

theorem Clear.narrow_sat (h : W.Clear A X) : (W.sat A X).Narrow W.Neutral :=
  (Cut.narrow_iff h.neutral h.reg.sat_le).mpr h.neutral_pre

open Classical in
/-- Lift a clear cut to a cut in the neutral category. -/
def nCut (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : W.N.Cut :=
  if h : (W.sat A X).Narrow W.Neutral then (W.sat A X).narrow h else ⊥

theorem Clear.widen_nCut (h : W.Clear A X) : (W.nCut A X).widen = W.sat A X := by
  rw [nCut, dite_eq_left h.narrow_sat, Cut.widen_narrow]

theorem Clear.νη_nCut (h : W.Clear A X) : W.νη.cut (W.nCut A X) = X := by
  rw [νη_cut, h.widen_nCut, h.reg.eta_sat]

theorem Clear.nCut_le (h : W.Clear A X) :
    W.nCut A X ≤ (A.narrow h.neutral).full := by
  rw [← Cut.widen_le_widen, h.widen_nCut]
  exact h.reg.sat_le

variable (W)

theorem nCut_νη {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.nCut A.widen (W.νη.cut U) = U := by
  rw [← Cut.widen_inj, (W.clear_νη hu).widen_nCut, W.sat_νη hu]

theorem clear_iff_νη (A : W.N.Ob) (X) :
    W.Clear A.widen X ↔ ∃ U ≤ A.full, W.νη.cut U = X :=
  ⟨fun h => ⟨_, h.nCut_le, h.νη_nCut⟩, by rintro ⟨U,hu,rfl⟩; exact W.clear_νη hu⟩

instance [W.Metric] : W.N.Complete := by
  refine Complete.ofFiber fun A => ?_
  let f : Set.Iic A.full → W.G.Cut := fun U => W.νη.cut U
  have hf : Isometry f := Isometry.of_dist_eq fun U V =>
    W.νη.dist_cut (W.νη.dom_all A) U.property V.property
  have ran : Set.range f = {X | W.Clear A.widen X} := by
    ext X
    simp only [Set.mem_range, Set.mem_ofPred_eq, clear_iff_νη, f,
      Subtype.exists, Set.mem_Iic, exists_prop]
  rw [← completeSpace_coe_iff_isComplete, completeSpace_iff_isComplete_range hf.isUniformInducing,
    ran]
  exact Cut.isComplete ⟨_, fun _ h => h.le⟩ (W.isClosed_clear A.widen)

end OAI.NumberTheory.BSD.RADCOM.Coh
