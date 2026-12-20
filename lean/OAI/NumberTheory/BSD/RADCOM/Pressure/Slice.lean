module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic

/-!
# Bundle pressure on saturated intervals
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {W : Coh} {s : W.C.Slice} {A : W.C.Ob} {x y : W.G.Cut}
variable {ι : Type*} [Fintype ι]

namespace Sat
variable (h : W.Sat s)
include h

lemma sliced : (W.D s.host).Sliced (W.η.slice s) (W.D s.obj) where
  valid := h.eta
  lo := h.reg_lo
  hi := h.reg_hi
  reg _ := ⟨fun hx => ⟨(show W.Reg _ _ from hx).le,h.reg_pull hx⟩,
    fun ⟨l,r⟩ => (h.reg_pull_iff l).mp r⟩
  deg hx := (eq_sub_iff_add_eq).mpr (h.deg_pull hx).symm

variable [W.Metric]

lemma H (t : ℝ) :
    (W.D s.obj).H t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).H t -
        (W.D s.host).score t (W.η.slice s).lo :=
  h.sliced.H h.host.good.feasible t

lemma P (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D s.obj).P (p.map (W.η.slice s).push) t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).P p t -
        (W.D s.host).pObj p t (W.η.slice s).lo :=
  h.sliced.P h.host.good.feasible p t

lemma P_pull (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D s.obj).P p t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).P (p.map (W.η.slice s).pull) t -
        (W.D s.host).score (-t) (W.η.slice s).lo :=
  h.sliced.P_pull h.host.good.feasible p t

lemma pull_hi (t : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).hi t) =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).hi t :=
  h.sliced.pull_hi h.host.good.closedLaw t

lemma pull_lo (t : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).lo t) =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).lo t :=
  h.sliced.pull_lo h.host.good.closedLaw t

end Sat

namespace Reg
variable (hx : W.Reg A x)
include hx

lemma eta_lo_preSlice : (W.η.slice (W.preSlice A x)).lo = ⊥ := by
  rw [← hx.preSlice.eta_lo, lo_preSlice, W.η.cut_bot]

lemma eta_hi_preSlice : (W.η.slice (W.preSlice A x)).hi = x := by
  rw [← hx.preSlice.eta_hi, hx.hi_preSlice, hx.eta_sat]

lemma eta_lo_postSlice : (W.η.slice (W.postSlice A x)).lo = x := by
  rw [← hx.postSlice.eta_lo, hx.lo_postSlice, hx.eta_sat]

lemma eta_hi_postSlice :
    (W.η.slice (W.postSlice A x)).hi = (W.η.ob A).full := by
  rw [← hx.postSlice.eta_hi, hi_postSlice, W.η.cut_full (by wt)]

lemma eta_pull_preSlice :
    (W.η.slice (W.preSlice A x)).pull = (W.η.arr (W.inc A x)).map := by
  funext z
  have e : (W.η.arr (W.inc A x)).src = W.η.ob (W.pre A x) := hx.preSlice.eta.i.src
  change (W.η.arr (W.inc A x)).map ((W.η.arr (W.pre A x).id).comap z) = _
  rw [W.η.arr_id (by wt), Ob.comap_id, ← e, Arr.map_inf_src]

lemma eta_push_preSlice :
    (W.η.slice (W.preSlice A x)).push = (W.η.arr (W.inc A x)).comap := by
  funext z
  have e : (W.η.arr (W.inc A x)).src = W.η.ob (W.pre A x) := hx.preSlice.eta.i.src
  change (W.η.arr (W.pre A x).id).map ((W.η.arr (W.inc A x)).comap z) = _
  rw [W.η.arr_id (by wt), Ob.map_id, ← e]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

lemma eta_pull_postSlice :
    (W.η.slice (W.postSlice A x)).pull = (W.η.arr (W.proj A x)).comap := by
  funext z
  have e : (W.η.arr (W.proj A x)).src = W.η.ob A := hx.postSlice.eta.p.src
  change (W.η.arr A.id).map ((W.η.arr (W.proj A x)).comap z) = _
  rw [W.η.arr_id (by wt), Ob.map_id, ← e]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

lemma eta_push_postSlice :
    (W.η.slice (W.postSlice A x)).push = (W.η.arr (W.proj A x)).map := by
  funext z
  have e : (W.η.arr (W.proj A x)).src = W.η.ob A := hx.postSlice.eta.p.src
  change (W.η.arr (W.proj A x)).map ((W.η.arr A.id).comap z) = _
  rw [W.η.arr_id (by wt), Ob.comap_id, ← e, Arr.map_inf_src]

end Reg

lemma restrict_Icc_full (x : W.G.Cut) :
    (W.D A).restrict (· ∈ Icc x (W.η.ob A).full) =
    (W.D A).restrict (x ≤ ·) :=
  Deg.ext (fun _ => ⟨fun ⟨h,l,_⟩ => ⟨h,l⟩, fun ⟨h,l⟩ =>
    ⟨h,l,(show W.Reg _ _ from h).le⟩⟩) (fun _ => rfl)

lemma Bundle.score_bot (hA : W.Bundle A) (t : ℝ) : (W.D A).score t ⊥ = 0 := by
  simp [Deg.score,hA.deg_bot]

namespace Reg
variable [W.Metric] (hx : W.Reg A x)
include hx

lemma H_pre (t : ℝ) :
    (W.D (W.pre A x)).H t =
      ((W.D A).restrict (· ≤ x)).H t := by
  have e := hx.preSlice.H t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.bundle.score_bot, sub_zero] at e
  simpa using e

lemma P_pre (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.pre A x)).P (p.map (W.η.arr (W.inc A x)).comap) t =
      ((W.D A).restrict (· ≤ x)).P p t := by
  have e := hx.preSlice.P p t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_push_preSlice, hx.bundle.law.pObj_bot, sub_zero] at e
  simpa using e

lemma P_pull_pre (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.pre A x)).P p t =
      ((W.D A).restrict (· ≤ x)).P (p.map (W.η.arr (W.inc A x)).map) t := by
  have e := hx.preSlice.P_pull p t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice, hx.bundle.score_bot, sub_zero] at e
  simpa using e

lemma pull_hi_pre (t : ℝ) :
    (W.η.arr (W.inc A x)).map ((W.D (W.pre A x)).hi t) =
      ((W.D A).restrict (· ≤ x)).hi t := by
  have e := hx.preSlice.pull_hi t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice] at e
  simpa using e

lemma pull_lo_pre (t : ℝ) :
    (W.η.arr (W.inc A x)).map ((W.D (W.pre A x)).lo t) =
      ((W.D A).restrict (· ≤ x)).lo t := by
  have e := hx.preSlice.pull_lo t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice] at e
  simpa using e

lemma H_post (t : ℝ) :
    (W.D (W.post A x)).H t =
      ((W.D A).restrict (x ≤ ·)).H t -
        (W.D A).score t x := by
  have e := hx.postSlice.H t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    restrict_Icc_full] at e
  exact e

lemma P_post (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.post A x)).P (p.map (W.η.arr (W.proj A x)).map) t =
      ((W.D A).restrict (x ≤ ·)).P p t -
        (W.D A).pObj p t x := by
  have e := hx.postSlice.P p t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_push_postSlice, restrict_Icc_full] at e
  exact e

lemma P_pull_post (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.post A x)).P p t =
      ((W.D A).restrict (x ≤ ·)).P (p.map (W.η.arr (W.proj A x)).comap) t -
        (W.D A).score (-t) x := by
  have e := hx.postSlice.P_pull p t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

lemma pull_hi_post (t : ℝ) :
    (W.η.arr (W.proj A x)).comap ((W.D (W.post A x)).hi t) =
      ((W.D A).restrict (x ≤ ·)).hi t := by
  have e := hx.postSlice.pull_hi t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

lemma pull_lo_post (t : ℝ) :
    (W.η.arr (W.proj A x)).comap ((W.D (W.post A x)).lo t) =
      ((W.D A).restrict (x ≤ ·)).lo t := by
  have e := hx.postSlice.pull_lo t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

section
variable (hy : W.Reg A y) (l : x ≤ y)
include hy l

lemma H_cell (t : ℝ) :
    (W.D (W.cell A x y)).H t =
      ((W.D A).restrict (· ∈ Icc x y)).H t -
        (W.D A).score t x := by
  have e := (hx.slice hy l).H t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma P_cell (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.cell A x y)).P (p.map (W.η.slice (W.slice A x y)).push) t =
      ((W.D A).restrict (· ∈ Icc x y)).P p t -
        (W.D A).pObj p t x := by
  have e := (hx.slice hy l).P p t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma P_pull_cell (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.cell A x y)).P p t =
      ((W.D A).restrict (· ∈ Icc x y)).P (p.map (W.η.slice (W.slice A x y)).pull) t -
        (W.D A).score (-t) x := by
  have e := (hx.slice hy l).P_pull p t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma pull_hi_cell (t : ℝ) :
    (W.η.slice (W.slice A x y)).pull ((W.D (W.cell A x y)).hi t) =
      ((W.D A).restrict (· ∈ Icc x y)).hi t := by
  have e := (hx.slice hy l).pull_hi t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma pull_lo_cell (t : ℝ) :
    (W.η.slice (W.slice A x y)).pull ((W.D (W.cell A x y)).lo t) =
      ((W.D A).restrict (· ∈ Icc x y)).lo t := by
  have e := (hx.slice hy l).pull_lo t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

end

lemma cap_eq (t : ℝ) : W.cap A x t = (W.D (W.pre A x)).H (-t) :=
  (hx.H_pre _).symm

lemma cap_pre (y : W.G.Cut) (t : ℝ) :
    W.cap (W.pre A x) y t = W.cap A ((W.η.arr (W.inc A x)).map y) t := by
  have e := hx.preSlice.sliced.H_le hx.bundle.good.feasible y (-t)
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_pull_preSlice,
    hx.bundle.score_bot, sub_zero] at e
  simpa [cap, Deg.cap] using e

lemma cap_post (y : W.G.Cut) (t : ℝ) :
    W.cap (W.post A x) y t =
      ((W.D A).restrict (· ∈ Icc x ((W.η.arr (W.proj A x)).comap y))).H (-t) -
        (W.D A).score (-t) x := by
  have e := hx.postSlice.sliced.H_le hx.bundle.good.feasible y (-t)
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_pull_postSlice] at e
  exact e

lemma cap_post_proj (hy : W.Reg A y) (l : x ≤ y) (t : ℝ) :
    W.cap (W.post A x) ((W.η.arr (W.proj A x)).map y) t =
      (W.D (W.cell A x y)).H (-t) := by
  have e := hx.postSlice.eta.pull_push (U := y) (by rwa [hx.eta_lo_postSlice])
    (by rw [hx.eta_hi_postSlice]; exact hy.le)
  rw [hx.eta_pull_postSlice, hx.eta_push_postSlice] at e
  rw [hx.cap_post, hx.H_cell hy l, e]

end Reg
end OAI.NumberTheory.BSD.RADCOM.Coh
