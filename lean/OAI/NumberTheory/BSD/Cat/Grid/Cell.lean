module
public import OAI.NumberTheory.BSD.Cat.Grid.IntervalTens
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function

variable {C : Stage} {X : C.Obj}

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace Cut

variable {w x y z : X.Cut}
  (hw : w = x ⊓ y) (hz : z = x ⊔ y)

/-- Isomorphism of intervals in a diamond. -/
def diamondIso (hw : w = x ⊓ y) (hz : z = x ⊔ y) :
    w.interval x ≅ₒ y.interval z where
  hom := X.id.intervalMap w x y z (by simp [hw]) (by simp [hz])
  bijective := by
    constructor
    · rw [← Hom.ker_eq_bot]
      apply w.pre_injective
      rw [Hom.pre_ker, pre_bot]
      simp [hw]
    · rw [← Hom.range_eq_top]
      apply y.pre_injective
      rw [Hom.pre_range, pre_top]
      simp [hz, sup_comm]

theorem diamondIso_hom :
    (diamondIso hw hz).hom = X.id.intervalMap w x y z (by simp [hw]) (by simp [hz]) := rfl

@[simp] theorem pre_diamondIso_map (U) :
    y.pre z ((diamondIso hw hz).hom.map U) = w.pre x U ⊔ y := by
  rw [diamondIso_hom, Hom.pre_map, inf_eq_right.mpr (show y ≤ z by simp [hz])]
  simp [sup_comm]

@[simp] theorem pre_diamondIso_comap (V) :
    w.pre x ((diamondIso hw hz).hom.comap V) = x ⊓ y.pre z V := by
  rw [diamondIso_hom, Hom.pre_comap]
  simp

@[simp] theorem diamondIso_cls (a) :
    diamondIso hw hz (w.cls x a) =
      y.cls z ⟨x.incl a, (show x ≤ z by simp [hz]) a.2⟩ := rfl

theorem toInterval_diamondIso :
    ToInterval x.incl (w.cls x) (diamondIso hw hz).hom :=
  ⟨by simp [hz], rfl⟩

end Cut

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage

theorem ToInterval.diamondIso {P A : C.Obj} {i : P ⟶ₒ X} {p : P ⟶ₒ A}
    {w x y z : X.Cut} {f : A ⟶ₒ w.interval x} (h : ToInterval i p f)
    (hw : w = x ⊓ y) (hz : z = x ⊔ y) :
    ToInterval i p ((Cut.diamondIso hw hz).hom ∘ₒ f) :=
  h.intervalMap (a := X.id) (by simp [hw]) (by simp [hz])
  -- The identity composition is definitional.

end OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.Net
variable {ι : Type*} [PartialOrder ι] (N : Net ι X.Cut)

/-- Object at a cell. -/
abbrev cellObj (i : ι) := (N.lo i).interval (N.hi i)

theorem vol_cellObj (i : ι) : (N.cellObj i).vol = N.wt i := by
  rw [cellObj, Cut.vol_interval, HeckeWeil.AR.gap_of_ge (N.lo_le_hi _)]
  rfl


variable {i : ι} {s t : LowerSet ι} (hst : LowerSet.Single i s t)

/-- Canonical isomorphism from a cell to a step. -/
def cellStepIso (hst : LowerSet.Single i s t) :
    N.cellObj i ≅ₒ (N s).interval (N t) :=
  Cut.diamondIso (by rw [inf_comm, N.inf_hi hst]) (by rw [sup_comm, N.sup_hi hst])

theorem cellStepIso_hom :
    (N.cellStepIso hst).hom = X.id.intervalMap (N.lo i) (N.hi i) (N s) (N t)
      (by simpa [lo] using N.mono hst.Iio_le)
      (by simpa [hi] using N.mono hst.Iic_le) := rfl

theorem toInterval_cellStepIso :
    ToInterval (N.hi i).incl ((N.lo i).cls _) (N.cellStepIso hst).hom :=
  Cut.toInterval_diamondIso _ _

variable [C.Tensor] [C.TensorFlat] {Y : C.Obj}
  {κ : Type*} [PartialOrder κ] [Finite ι] [Finite κ]
  (M : Net κ Y.Cut) (p : ι × κ)

/-- Canonical cell isomorphism. -/
def cellTensIso : N.cellObj p.1 ⊗ₒ M.cellObj p.2 ≅ₒ (N.tens M).cellObj p :=
  Cut.intervalTensIso _ _ _ _ (N.tens_lo M p) (N.tens_hi M p)

theorem cellTensIso_hom :
    (N.cellTensIso M p).hom =
      Cut.intervalTens _ _ _ _ (N.tens_lo M p) (N.tens_hi M p) := rfl


theorem toInterval_cellTensIso :
    ToInterval ((N.hi p.1).incl ⊗ₕ (M.hi p.2).incl)
      ((N.lo p.1).cls _ ⊗ₕ (M.lo p.2).cls _) (N.cellTensIso M p).hom :=
  ToInterval.intervalTens _ _ _ _ (N.tens_lo M p) (N.tens_hi M p)

theorem toInterval_tens_step {s t : LowerSet (ι × κ)} (hst : LowerSet.Single p s t) :
    ToInterval ((N.hi p.1).incl ⊗ₕ (M.hi p.2).incl)
      ((N.lo p.1).cls _ ⊗ₕ (M.lo p.2).cls _)
      (((N.tens M).cellStepIso hst).hom ∘ₒ (N.cellTensIso M p).hom) :=
  (N.toInterval_cellTensIso M p).diamondIso _ _

end OAI.NumberTheory.BSD.Net

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {C' : Stage} {F : AddFun C C'} [F.LExact] [F.RExact]
variable {X' : C'.Obj} {l : F.Link X X'} {w x y z : X.Cut} {w' x' y' z' : X'.Cut}

@[xfer] theorem rel_diamondIso
    (rw' : l.relCut w w') (rx : l.relCut x x')
    (ry : l.relCut y y') (rz : l.relCut z z')
    (hw : w = x ⊓ y) (hz : z = x ⊔ y) :
    (l.interval rw' rx).relIso (l.interval ry rz) (Cut.diamondIso hw hz)
      (Cut.diamondIso (rw'.congr_eq (rx.inf ry) hw) (rz.congr_eq (rx.sup ry) hz)) :=
  l.rel_id.intervalMap rw' rx ry rz (by simp [hw]) (by simp [hz])

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
