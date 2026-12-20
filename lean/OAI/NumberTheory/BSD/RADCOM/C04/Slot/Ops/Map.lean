module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Local
import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Arr Table

variable {W V : Coh} [W.Here] [V.Here]

structure PreservesRF (F : W.C.Map V.C) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  bundle {A} : W.Bundle A → V.Bundle (F.ob A)
  neutral {A} : W.Neutral A → V.Neutral (F.ob A)
  r (A) : V.r (F.ob A) = W.r A * z
  d (A) : V.d (F.ob A) = W.d A * z
  degKer {A} (f : W.C.Arr) (s : f.src = A) (a : W.Bundle A) :
    V.deg (F.ob A) (V.η.arr (F.arr f)).ker = W.deg A (W.η.arr f).ker * z
  red (p : Nat.Primes) (d) (A) :
    F.ob ((W.place p).red d A) = (V.place p).red d (F.ob A)
  redArr (p : Nat.Primes) (d) (f) :
    F.arr ((W.place p).redArr d f) = (V.place p).redArr d (F.arr f)
  sharp {p : Nat.Primes} {A B f lo hi} :
    (W.place p).Sharp A B f lo hi →
      (V.place p).Sharp (F.ob A) (F.ob B) (F.arr f) lo hi

namespace PreservesRF

variable {F : W.C.Map V.C} {z : ℝ} (H : PreservesRF F z)
  {P : GoodSet} {X : W.C.Radial} {Y : W.C.RF}
  {p : Nat.Primes} {d K : ℝ} {A B : Box}

include H

theorem mult (X : W.C.Radial) : (F.table X).mult = X.mult * z :=
  H.r _

theorem rho (Y : W.C.RF) : (F.table Y).ρ = Y.ρ * z :=
  H.r _

theorem bound (h : Y.Bound K) : (F.table Y).Bound K := by
  intro B w
  rw [S_table, H.d, H.rho, mul_right_comm Y.ρ, mul_right_comm _ z]
  exact mul_le_mul_of_nonneg_right (h B w) H.nonneg

theorem defect (h : Y.BaseRF P) (B : Box) (w : ℝ) :
    (F.table Y).defect B w = Y.defect B w * z := by
  unfold Table.defect evalKer
  rw [S_table, T_table, eval_table, H.d, H.degKer _ (h.valid.eval B w).src (h.bundle_T w),
    add_mul]

variable [F.Total]

theorem localIso {f} (h : (W.place p).LocalIso f) :
    (V.place p).LocalIso (F.arr f) := by
  intro d hd
  rw [← H.redArr]
  exact F.iso_arrT (h d hd)

theorem isTape (h : X.IsTape P) : (F.table X).IsTape P where
  toRadialLaws := h.map F
  neutral w := H.neutral (h.neutral w)
  rank w := by
    change V.r (F.ob (X.obj w)) = _
    rw [H.r, H.mult, h.rank, mul_right_comm]
  two hp hq ne _ _ hu hv := by
    rwₒ [rad_table, rad_table,
      ← (F.iso_addatorT ..).iso_comp_iff_left, F.copair_addatorT]
    exact F.iso_arrT (h.two hp hq ne hu hv)

theorem baseRF (h : Y.BaseRF P) : (F.table Y).BaseRF P where
  toRFLaws := h.map F
  tape := H.isTape h.tape
  bundle_S B w := H.bundle (h.bundle_S B w)
  rank_S B w := by rw [S_table, H.r, H.rho, h.rank_S, mul_right_comm]
  period := by
    intro p hp t ι _ A part
    generalize hw : t * logPrime p = w
    have m := h.valid.map F
    let s := (Y.slots A w).map F
    let s' := (F.table Y).slots A w
    have j : F.arr (Y.joint A w) :ₒ (F.table Y).T w ⟶ s.total := F.arr_on (Y.joint_on ..)
    have k := s.compare_on s'
    have eq : (F.table Y).joint A w = s.compare s' ⊚ F.arr (Y.joint A w) := by
      apply s'.pr_ext (X := (F.table Y).T w) (by wt) (by wt)
      intro i
      rw [← comp_assoc, s.pr_compare s' rfl]
      unfold s s'
      rwₒ [m.pr_joint, eval_table, Stack.map_pr, ← F.arr_compT, h.valid.pr_joint]
    rw [eq]
    have hpw := h.period hp part
    rw [hw] at hpw
    exact Place.LocalIso.comp (.of_iso _ (s.iso_compare s' rfl)) (H.localIso hpw) (by wt)

theorem periodRF (h : Y.PeriodRF P) : (F.table Y).PeriodRF P where
  toBaseRF := H.baseRF h.toBaseRF
  other B _ _ hp hq ne _ _ hu := H.localIso (h.other B hp hq ne hu)

theorem sharpRF (h : Y.SharpRF P) : (F.table Y).SharpRF P where
  toPeriodRF := H.periodRF h.toPeriodRF
  sharp B _ hp _ _ hu := H.sharp (h.sharp B hp hu)

theorem isCross {m} (hy : Y.Valid) (h : Y.IsCross p d B A m) :
    (F.table Y).IsCross p d B A (fun w ↦ F.arr (m w)) where
  on w := by rw [S_table, S_table, ← H.red, ← H.red]; exact F.arr_on (h.on w)
  eval w := by
    have := h.on w
    rwₒ [eval_table, eval_table, ← H.redArr, ← H.redArr, ← F.arr_compT, h.eval]
  rad q u v := by
    have := h.on u
    have := h.on v
    rwₒ [slot_table, rad_table, slot_table, rad_table, ← H.redArr, ← H.redArr,
      ← F.arr_compT, ← F.arr_compT, h.rad]

theorem weakRF (h : Y.WeakRF P) : (F.table Y).WeakRF P where
  toSharpRF := H.sharpRF h.toSharpRF
  bound := h.bound.imp fun _ ↦ H.bound
  crossing hp _ hd _ _ align :=
    Filter.Eventually.of_forall (H.isCross h.valid (h.isCross hp hd align.cross)).ker

theorem cross (h : Y.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d) (x : Box.Cross p d B A) (w : ℝ) :
    (F.table Y).cross p d B A w = F.arr (Y.cross p d B A w) :=
  congrFun ((H.weakRF h).cross_unique hp hd (H.isCross h.valid (h.isCross hp hd x))) w

theorem isRF (h : Y.IsRF P) : (F.table Y).IsRF P where
  toWeakRF := H.weakRF h.toWeakRF
  full B := by
    rw [funext (H.defect h.toBaseRF B)]
    simpa only [zero_mul] using (h.full B).mul_const z

end PreservesRF
end OAI.NumberTheory.BSD.RADCOM.Coh
