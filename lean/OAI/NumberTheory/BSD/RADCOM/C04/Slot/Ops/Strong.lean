module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Map
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpMap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places

/-!
# Restriction families under strong extensions
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Arr Coh Table

variable {W V : Coh} [W.Here] [V.Here] (F : W.Strong V)
    {P : GoodSet} {X : W.C.Radial} {Y : W.C.RF}
    {p : Nat.Primes} {d K : ℝ} {A B : Box}

namespace Coh.Strong

theorem mult_table (X : W.C.Radial) : (F.c.table X).mult = X.mult :=
  F.r _

theorem rho_table (Y : W.C.RF) : (F.c.table Y).ρ = Y.ρ :=
  F.r _

theorem bound_table_iff : (F.c.table Y).Bound K ↔ Y.Bound K := by
  simp only [Bound, S_table, F.d, F.rho_table]

theorem preservesRF [F.Here] : PreservesRF F.c 1 where
  nonneg := zero_le_one
  bundle := F.bundle
  neutral := F.neutral
  r A := by rw [F.r, mul_one]
  d A := by rw [F.d, mul_one]
  degKer f s a := by
    rw [F.eta_arr, ← F.g.cut_kerT, F.deg (a.reg_ker s), mul_one]
  red p := (F.place p).red
  redArr p := (F.place p).redArr
  sharp {p} := (F.place p).sharp

end Coh.Strong

namespace Sheet.Table

theorem Bound.map (h : Y.Bound K) : (F.c.table Y).Bound K :=
  F.bound_table_iff.mpr h

theorem Bound.of_map (h : (F.c.table Y).Bound K) : Y.Bound K :=
  F.bound_table_iff.mp h

variable [F.Here]

theorem IsTape.map (h : X.IsTape P) : (F.c.table X).IsTape P :=
  F.preservesRF.isTape h

theorem BaseRF.map (h : Y.BaseRF P) : (F.c.table Y).BaseRF P :=
  F.preservesRF.baseRF h

theorem PeriodRF.map (h : Y.PeriodRF P) : (F.c.table Y).PeriodRF P :=
  F.preservesRF.periodRF h

theorem SharpRF.map (h : Y.SharpRF P) : (F.c.table Y).SharpRF P :=
  F.preservesRF.sharpRF h

theorem WeakRF.map (h : Y.WeakRF P) : (F.c.table Y).WeakRF P :=
  F.preservesRF.weakRF h

theorem IsRF.map (h : Y.IsRF P) : (F.c.table Y).IsRF P :=
  F.preservesRF.isRF h

theorem WeakRF.cross_map (h : Y.WeakRF P)
    (hp : p ∈ P) (hd : 0 ≤ d) (x : Box.Cross p d B A) (w : ℝ) :
    (F.c.table Y).cross p d B A w = F.c.arr (Y.cross p d B A w) :=
  F.preservesRF.cross h hp hd x w

theorem BaseRF.defect_map (h : Y.BaseRF P) (B : Box) (w : ℝ) :
    (F.c.table Y).defect B w = Y.defect B w := by
  rw [F.preservesRF.defect h, mul_one]

omit [F.Here] in
theorem IsTape.of_map (hv : X.Valid) (h : (F.c.table X).IsTape P) : X.IsTape P where
  toRadialLaws := .of_map F.c hv h.toRadialLaws
  neutral w := F.neutral_of (h.neutral w)
  rank w := by rw [← F.r, ← F.mult_table]; exact h.rank w
  two hp hq ne _ _ hu hv := by
    rwₒ [← F.c.iso_arr_iffT, F.c.arr_copairT]
    exact h.two hp hq ne hu hv

theorem Valid.joint_map {C D : Sheet} {Y : C.RF} (F : C.Map D) [F.Total] [F.StrictAdd]
    (h : Y.Valid) {ι : Type*} [Finite ι] (A : ι → Box) (w : ℝ) :
    (F.table Y).joint A w = F.arr (Y.joint A w) := by
  unfold joint slots
  rw [F.arr_liftT, F.map_stack]
  · rfl
  · exact fun i ↦ h.eval _ _

theorem BaseRF.of_map (hv : Y.Valid) (h : (F.c.table Y).BaseRF P) : Y.BaseRF P where
  toRFLaws := .of_map F.c hv h.toRFLaws
  tape := .of_map F hv.tape h.tape
  bundle_S B w := F.bundle_iff.mp (h.bundle_S B w)
  rank_S B w := by rw [← F.r, ← F.rho_table]; exact h.rank_S B w
  period := by
    intro p hp t ι _ A part
    rw [← (F.place p).localIso_iff, ← hv.joint_map F.c]
    exact h.period hp part

theorem PeriodRF.of_map (hv : Y.Valid) (h : (F.c.table Y).PeriodRF P) : Y.PeriodRF P where
  toBaseRF := .of_map F hv h.toBaseRF
  other B p _ hp hq ne _ _ hu := ((F.place p).localIso_iff _).mp (h.other B hp hq ne hu)

theorem SharpRF.of_map (hv : Y.Valid) (h : (F.c.table Y).SharpRF P) : Y.SharpRF P where
  toPeriodRF := .of_map F hv h.toPeriodRF
  sharp B p hp _ _ hu := ((F.place p).sharp_iff (by wt)).mp (h.sharp B hp hu)

theorem WeakRF.of_map (hv : Y.Valid) (h : (F.c.table Y).WeakRF P) : Y.WeakRF P where
  toSharpRF := .of_map F hv h.toSharpRF
  bound := h.bound.imp fun _ ↦ Bound.of_map F
  crossing := by
    intro p hp d hd B A align
    refine (h.crossing hp hd align).mono fun w hw ↦ ?_
    rwₒ [← F.c.cut_le_cutT (X := (W.place p).red d (Y.T w)), F.c.cut_kerT,
      F.c.cut_kerT, (F.place p).redArr, (F.place p).redArr]
    exact hw

theorem IsRF.of_map (hv : Y.Valid) (h : (F.c.table Y).IsRF P) : Y.IsRF P where
  toWeakRF := .of_map F hv h.toWeakRF
  full B := by
    have b := BaseRF.of_map F hv h.toBaseRF
    rw [← funext (b.defect_map F B)]
    exact h.full B

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
