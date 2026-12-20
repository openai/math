module
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Mix.EnergyAlgebra
import OAI.NumberTheory.BSD.RADCOM.Mix.Width
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.CohAffine
import OAI.NumberTheory.BSD.RADCOM.C13.MixedDet
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cover
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

namespace OAI.NumberTheory.BSD.RADCOM.Mix.EnergySlope

open Sheet
open scoped RealInnerProductSpace

variable {W : Coh}

private lemma semi_cols {X : W.C.Ob} {t : ℝ} (h : W.Semi X t) (ι : Type) [Finite ι] :
    W.Semi (X.cols ι) t := by
  let : AdditiveDomain (fun Y => W.Semi Y t) :=
    ⟨W.semi_zero _, Coh.Semi.plus, fun i k => k.of_iso ⟨rfl,rfl⟩ i⟩
  exact AdditiveDomain.total (fun Y => W.Semi Y t) (X.colsStack ι) (fun _ => h)

variable {T : Tower}

private lemma lower_up [T.Laws] [Pen.Steps] [W.Metric]
    {F : Pen T W.C} {u v : HMat ℕ} {t : ℝ}
    (h : F.Ex) (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    (hs : W.Semi (F.obj u) t) (hb : W.Bundle (F.obj v)) :
    (W.slope (F.obj v)).Lower t := by
  obtain ⟨ι,hi,c,-,he⟩ := h.exists_spanRow hu hv hle
  have ha := semi_cols hs ι
  have hf : F.spanRow u v c :ₒ (F.obj u).cols ι ⟶ F.obj v := ⟨rfl,rfl⟩
  exact (W.integral ha.bundle hb hf rfl).lower (W.η.epi_arrT he) ha.lower

section

variable {a : ℕ} {M : Mix T W a} [W.Strict] [M.Laws]
  (hm : M.MarkerEnergy) (hu : M.AuxEnergy)
  {b : Frame a} {Q A B : HMat ℕ}

include hm hu

variable [W.Metric] [W.TensorCompat]

private lemma semi_split (hb : b.Valid)
    (hA : (Frame.mk (a := a) b.mark ∅).OK A) (hB : (Frame.mk ∅ b.slots).OK B) :
    W.Semi (M.obj b (A+B)) ⟪B,b.gram⟫ := by
  have := (hm.neutral hA rfl).semi.mul (hu.semi hB rfl)
  rw [← M.obj_add hb.split hA hB, Frame.split, zero_add] at this
  exact this

variable [T.Laws] [Pen.Steps]

private lemma lower (hq : b.OK Q) :
    (W.slope (M.obj b Q)).Lower (b.energy Q) := by
  apply hq.energy_induction
  · simp only [SLaw.lower_iff]
    exact isClosed_eq (SLaw.put_continuous _) continuous_const
  · intro A B hA hB hle
    have hu' := hA.add hB hq.valid.split
    rw [Frame.split] at hu'
    exact lower_up (M.ex hq.valid) (hu'.mem M) (hq.mem M) hle
      (semi_split hm hu hq.valid hA hB) (M.bundle hq)

private lemma nonneg (hq : b.OK Q) :
    0 ≤ W.d (M.obj b Q) - W.r (M.obj b Q) * b.energy Q := by
  rw [← (M.bundle hq).slope_moment, ← (M.bundle hq).slope_mass]
  exact sub_nonneg.mpr (lower hm hu hq).moment

private lemma semi (hq : b.OK Q)
    (he : W.d (M.obj b Q) - W.r (M.obj b Q) * b.energy Q = 0) :
    W.Semi (M.obj b Q) (b.energy Q) := by
  have h := lower hm hu hq
  rw [← (M.bundle hq).slope_moment, ← (M.bundle hq).slope_mass, sub_eq_zero] at he
  exact (M.bundle hq).semi_iff.mpr ⟨h,h.upper he⟩

omit [W.Metric] [W.TensorCompat] in
private lemma rank (hq : b.OK Q) :
    W.r (M.obj b Q) = (Q.restr b.mark).det := by
  have hc : SqConcave (b.mark ∪ b.aux) (mixedDom b.mark b.aux 0) (fun R => W.r (M.obj b R)) := by
    constructor
    · intro R _
      exact W.r_nonneg _
    · intro R d hr hon hd
      have hR : b.OK R := Frame.ok_iff.mpr ⟨hq.valid,hr⟩
      exact ((M.ex hq.valid).r_affine (hR.mem M)
        (by rw [M.supp hq.valid]; exact hon) hd).le
  have hB : (Frame.mk ∅ b.slots).OK 0 := Frame.ok_mk_aux.mpr .zero
  have e := M.obj_add hq.valid.split hq.mark hB
  rw [Frame.split, add_zero] at e
  rw [← hc.onSet hq.dom, e, W.r_mul, hm.rank hq.mark rfl, hu.rank hB rfl, mul_one]
  exact congrArg _ (HMat.restr_onSet_self ..)

private lemma slack_concave (hb : b.Valid) :
    SqConcave (b.mark ∪ b.aux) (mixedDom b.mark b.aux 0)
      (fun R => W.d (M.obj b R) - (R.restr b.mark).det * b.energy R) := by
  constructor
  · intro R hr
    have hR : b.OK R := Frame.ok_iff.mpr ⟨hb,hr⟩
    rw [← rank hm hu hR]
    exact nonneg hm hu hR
  · intro R d hr hon hd
    have hR : b.OK R := Frame.ok_iff.mpr ⟨hb,hr⟩
    have e := (M.ex hb).d_affine (hR.mem M)
      (by rw [M.supp hb]; exact hon) hd
    rw [sub_add_sub_comm, hR.midpoint_det_energy hd, mul_sub]
    exact (congrArg (· - _) e).le

private lemma energy : M.Energy := by
  refine ⟨rank hm hu, fun {b Q} hq => semi hm hu hq ?_⟩
  have hB : (Frame.mk ∅ b.slots).OK 0 := Frame.ok_mk_aux.mpr .zero
  have hs := semi_split hm hu hq.valid hq.mark hB
  rw [add_zero, inner_zero_left] at hs
  have hm' := hq.mark.add hB hq.valid.split
  rw [Frame.split, add_zero] at hm'
  rw [rank hm hu hq, ← (slack_concave hm hu hq.valid).onSet hq.dom, hs.eq,
    hm'.energy_mark hq.width_mark.on, zero_mul, mul_zero, sub_zero]

end

public theorem energyService [Pen.Steps] : EnergyService := by
  constructor
  intros
  apply energy <;> assumption

end OAI.NumberTheory.BSD.RADCOM.Mix.EnergySlope
