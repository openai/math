module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Shortfall
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Arr Coh

variable {W : Coh} [W.Here] {P : GoodSet} {p : Nat.Primes} {F : W.C.RF}

@[expose] def LowerDepth (F : W.C.RF) (p : Nat.Primes) : Prop :=
  ∀ (B : Box) (u v : ℝ), u ≤ v →
    ((F.slot B).rad p u v).im ≤ (W.place p).power (B.lowDepth p (v-u)) (F.S B v)

theorem LowerDepth.red_zero (l : F.LowerDepth p) (h : F.Valid)
    {B : Box} {u v d : ℝ} (hu : u ≤ v) (hd : 0 ≤ d) (le : d ≤ B.lowDepth p (v-u)) :
    (W.place p).redArr d ((F.slot B).rad p u v) =
    ((W.place p).red d (F.S B u)).zero ((W.place p).red d (F.S B v)) :=
  ((W.place p).redArr_zero_iff _ ((h.slot B).rad ..)).mpr
    ((l B _ _ hu).trans ((W.place p).power_anti hd le _))

namespace PeriodRF
variable (h : F.PeriodRF P) (hp : p ∈ P)
  {d u v : ℝ} (hd : 0 ≤ d)
include h hp hd

private theorem sf_slide {x y : ℝ} (ux : u ≤ x) (eq : v-u = y-x) (A : Box) :
    (W.place p).shortfall d ((F.slot A).rad p u v) =
      (W.place p).shortfall d ((F.slot A).rad p x y) := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  have vy : v ≤ y := by linarith
  have k := (h.valid.slot A).rad
  exact ((W.place p).shortfall_eq_of_square
    (k ..) (k ..) (k ..) (k ..) ((h.slot_laws A).rad_comm p q eq)
    (h.other A hp hq ne.symm ux d hd).epi (h.other A hp hq ne.symm vy d hd)).symm

private theorem sf_tape (hu : 0 ≤ u) (hv : u ≤ v) :
    (W.place p).shortfall d (F.tape.rad p u v) = F.ρ * (v-u) * d := by
  have t : F.tape.rad p u v :ₒ F.T u ⟶ F.T v := by wt
  have m : ((W.place p).redArr d (F.tape.rad p u v)).Mono :=
    h.tape.mono_arr_rad (((W.place p).tape d).tensorLeft) hp hv
  rw [(W.place p).shortfall_eq t.tgt]
  change _ - W.charge.arr _ = _
  rw [W.charge.arr_mono m, ((W.place p).redArr_on d t).src, W.charge_obj,
    (W.place p).d_red hd (h.bundle_T _), (W.place p).d_red hd (h.bundle_T _),
    W.place_weight, h.rank_T, h.rank_T, max_eq_left hu, max_eq_left (hu.trans hv)]
  ring

theorem sum_shortfall_le (hv : u ≤ v)
    {ι : Type} [Fintype ι] {H : ℝ} {A : ι → Box} (part : Box.Period p H A) :
    ∑ i, (W.place p).shortfall d ((F.slot (A i)).rad p u v) ≤ F.ρ * (v-u) * d := by
  obtain ⟨x,ux,hx,gx⟩ : ∃ x, u ≤ x ∧ 0 ≤ x ∧ H * logPrime p ≤ x :=
    ⟨max u (max 0 _), le_max_left .., (le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  let y := v-u+x
  have eq : v-u = y-x := (add_sub_cancel_right ..).symm
  have xy : x ≤ y := by linarith
  have t := h.joint_hom A
  have le := (W.place p).shortfall_le hd (h.valid.tape.rad ..)
    ((F.valid_slotsRadial A).rad ..) (t.on x) (t.on y) (t.rad p x y)
    (h.localEpi_joint hp part (gx.trans xy) _ hd)
  rw [rad_slotsRadial, (W.place p).shortfall_diag _ _ (fun i ↦ (h.valid.slot _).rad ..),
    h.sf_tape hp hd hx xy] at le
  simpa only [← h.sf_slide hp hd ux eq, ← eq] using le

theorem shortfall_ge (hv : u ≤ v) (l : F.LowerDepth p) (B : Box)
    {t : ℝ} (ht : t ≤ B.h) (dur : d ≤ (v-u-t*logPrime p) * B.nuLo) :
    F.ρ * B.ell * t * d ≤ (W.place p).shortfall d ((F.slot B).rad p u v) := by
  rcases le_total t 0 with t0|t0
  · rw [(W.place p).shortfall_eq ((h.valid.slot B).rad ..).tgt]
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg F.ρ_nonneg B.band.ell_pos.le) t0) hd)
    apply sub_nonneg.mpr
    rw [← W.charge_full]
    exact ((W.place p).tor_red hd _).strict.mono_le le_rfl (by wt)
  let A := B.band.box t
  have th : A.h = t := max_eq_left t0
  have le : A ≤ B := ⟨le_rfl,th.le.trans ht⟩
  have depth : d ≤ A.lowDepth p (v-u) := by
    rw [Box.lowDepth, th]
    exact dur.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  apply le_trans _ ((W.place p).shortfall_le hd
    ((h.valid.slot B).rad ..) ((h.valid.slot A).rad ..)
    (h.valid.res ..) (h.valid.res ..) ((h.res_hom B A).rad ..)
    (h.localEpi_res hp le v _ hd))
  have ty : (F.slot A).rad p u v :ₒ F.S A u ⟶ F.S A v := by wt
  rw [(W.place p).shortfall_eq ty.tgt, l.red_zero h.valid hv hd depth, Ob.im_zero, W.charge.zero,
    (W.place p).d_red hd (h.bundle_S ..), W.place_weight, h.rank_S, Box.mass,
    th, show A.band = B.band from rfl]
  exact le_of_eq (by ring)

open Filter Topology

theorem shortfall_thin (hv : u ≤ v) (l : F.LowerDepth p) (B : Box)
    {s : ℝ} (step : v-u = s * logPrime p) :
    (W.place p).shortfall d ((F.slot B).rad p u v) ≤ F.ρ * B.ell * s * d := by
  rcases le_total B.h s with hs|hs
  · have ty : (F.slot B).rad p u v :ₒ F.S B u ⟶ F.S B v := by wt
    apply ((W.place p).shortfall_bound hd ty.tgt (h.bundle_S ..)).trans
    rw [W.place_weight, h.rank_S, Box.mass]
    apply le_trans (b := F.ρ * B.ell * B.h * d) (le_of_eq (by ring))
    have := F.ρ_nonneg
    gcongr
  have limit : Tendsto (fun t ↦ (F.ρ * B.ell * t + F.ρ * logPrime p * (s-t)) * d)
      (𝓝[<] s) (𝓝 (F.ρ * B.ell * s * d)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have c : Continuous (fun t ↦ (F.ρ * B.ell * t + F.ρ * logPrime p * (s-t)) * d) := by
      fun_prop
    simpa using c.tendsto s
  refine ge_of_tendsto limit ?_
  obtain ⟨ι,inst,A,part,⟨i,rfl⟩,start⟩ := B.exists_period_start p
  filter_upwards [self_mem_nhdsWithin] with t ht
  have gap : 0 < v-u-t*logPrime p := by
    rw [step, ← sub_mul]
    exact mul_pos (sub_pos.mpr ht) (logPrime_pos _)
  apply (W.place p).shortfall_le_of_small ((h.valid.slot (A i)).rad ..) (h.bundle_S ..)
    (mul_pos gap (A i).band.nuLo_pos) _ hd
  intro e he le
  have bound := h.sum_shortfall_le hp he hv part
  have nn (j) : 0 ≤ (W.place p).shortfall e ((F.slot (A j)).rad p u v) -
      F.ρ * (A j).ell * t * e :=
    sub_nonneg.mpr (h.shortfall_ge hp he hv l (A j)
      ((show t < s from ht).le.trans (hs.trans (part.thick j).ge))
      (le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (start j)) gap.le)))
  have term := Finset.single_le_sum (fun j _ ↦ nn j) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    part.sum_ell] at term
  rw [step] at bound
  linarith only [term, bound]

end PeriodRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
