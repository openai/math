module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImage
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowSpec
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Send
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetGeneric
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Transfer

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame
open AG Space Filter Sheet LitMult

variable (W : Coh) [W.Coords] (E : Curve) (i : ℕ)

private lemma hv : (QMat.unitRow i).Integral True (fun _ => color i) color := QMat.Graded.unitRow _

private lemma rz (P : ((color i).curve E).Point KB) :
    (E.axisInsert i).comap (param E (color i) (QMat.unitRow i) P) = ((color i).curve E).zAt P.toProj := by
  rw [show param E (color i) (QMat.unitRow i) P =
      (E.row kbI (color i) color (QMat.unitRow i)).comap (((color i).curve E).zAt P.toProj) from rfl,
    E.row_unitRow, ← comp_comap, E.axisInsert_axis, id_comap]

private lemma band (n x) :
    (E.axisInsert i).comap ((E.axisFrame i n).synth x) = ((color i).curve E).bandSec KB n x := by
  rw [E.axisFrame_synth, ← comp_comap, E.axisInsert_axis, id_comap]

private lemma zero_of_band [BandBasis] {n x} (h : ((color i).curve E).bandSec KB n x = 0) : x = 0 := by
  have e := (E.axisFrame i n).proj_mulVec x
  rwa [E.axisFrame_proj, Matrix.one_mulVec, E.axisFrame_synth, h, map_zero, map_zero] at e

variable {E i} {P : ((color i).curve E).Point KB} {w r : ℚ}
variable [FrameAPI] [Kit] [Arithmetic]
variable (hp : IsOfFinAddOrder P) (hr : 0 ≤ r) (hw : r < w)
include hp hr hw

local notation "p" => ((w-r) : ℚ)
local notation "m" => wall E (color i) (QMat.unitRow i) P r
local notation "M" => axMat E i i p w (HFrame.mul m)

private lemma goodWall : Valid E (axis i p) (axis i w) (HFrame.mul m) := by
  apply valid_mul (pd_axis _ (sub_pos.mpr hw)) (pd_axis _ (hr.trans_lt hw))
  rw [axis, axis, ← sub_smul, sub_sub_cancel, ← QMat.sq_unitRow]
  exact adm_wall E (hv i) hp hr

variable [BandBasis]

private lemma eval_wall :
    ∀ᶠ D in divFilter, ∀ x, Associated
      (((color i).curve E).bandSec KB (usize w D) ((M D).mulVec x))
      (((color i).curve E).zAt P.toProj ^ usize r D * ((color i).curve E).bandSec KB (usize p D) x) := by
  filter_upwards [(goodWall hp hr hw).run, wall_associated E (hv i) hp hr,
    axisFrame_for E i (sub_pos.mpr hw), axisFrame_for E i (hr.trans_lt hw)] with D run e a b x
  erw [← band E i, axMat, Frame.mat_mulVec, b.synth_coord (run _ (a.synth_mem x)),
    HFrame.mul, LinearMap.mulLeft_apply, map_mul, band]
  have z := e.map (E.axisInsert i).comap
  rw [map_pow, rz] at z
  exact z.mul_right _

private lemma global : (M).Global ⊤ :=
  (goodWall hp hr hw).axMat (sub_pos.mpr hw) (hr.trans_lt hw)

local notation "T" => Color.curve (color i) E

private lemma mono [JetDivision] : (W.lit.map M).Mono := by
  apply W.lit.mono_map (global hp hr hw)
  filter_upwards [eval_wall hp hr hw] with D h x hx
  have e := (h x).dvd
  rw [hx, map_zero, zero_dvd_iff] at e
  have z := ((Curve.monic_zAt P.toProj).pow _).eq_zero ((T).bandSec_mem ..) e
  rw [zero_of_band E i z, Matrix.mulVec_zero]

open Mold
variable [JetRowThm] [JetDivision]

private lemma jet_zero {F : NF} (hf : P ∈ (T).rational F) :
    ((T).jetMat F ∅ w P r).comp M ≈ₘ 0 := by
  filter_upwards [eval_wall hp hr hw, JetProof.size_lt (b := r) (w := w)
    (by exact_mod_cast hw) (by exact_mod_cast hr.trans_lt hw)] with D h hd
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Mold.Mat.comp_apply, ← Matrix.mulVec_mulVec]
  have hi := h (Pi.single j 1)
  have hz := ((T).jetRows_van ∅ (usize w D) hf hd _).mpr
    ((Curve.van_iff_dvd ((T).bandSec_mem ..)).mpr
      ((dvd_mul_right _ _).trans hi.symm.dvd))
  exact hz.trans (Matrix.zero_mulVec _).symm

private lemma im_le {F : NF} (hf : P ∈ (T).rational F) :
    (W.lit.map M).im ≤ (W.lit.map ((T).jetMat F ∅ w P r)).ker := by
  have a := JetProof.global_mat hf ∅ w r
  have b := global hp hr hw
  apply (Arr.comp_eq_zero_iff (by simp)).mp
  rw [← W.lit.map_comp a b,
    W.lit.map_eq_zero_of_same (a.comp b) (jet_zero hp hr hw hf)]
  simp

open OAI.NumberTheory.HeckeWeil.AR

private lemma result [Curve.WidthRank] :
    (W.act E (axis i p) (axis i w) m).im = W.jet T i w P r := by
  change (W.hsend E (axis i p) (axis i w) (HFrame.mul m)).im = _
  have hw₀ := hr.trans_lt hw
  have hp₀ := sub_pos.mpr hw
  have c := conj_axis W E i i hp₀ hw₀ (HFrame.mul m)
  have hf := (T).rational_pointField P
  have hwr : (r : ℝ) ≤ w := by exact_mod_cast hw.le
  apply eq_of_len_eq
  · rw [← c.im, JetProof.jet_eq W i ∅ hf hwr]
    exact Arr.map_mono _ (im_le W hp hr hw hf)
  · rw [Arr.len_im, (c.mono_iff.mp (mono W hp hr hw)).len_eq,
      W.src_hsend, horiz_axis W E i hp₀, W.rk_eta, W.r_unary,
      JetProof.length_simple W i P hwr, max_eq_left, max_eq_left, max_eq_left]
    · exact Rat.cast_sub ..
    · exact_mod_cast hr
    · exact_mod_cast hw₀.le
    · exact_mod_cast hp₀.le

end OAI.NumberTheory.BSD.RADCOM.HFrame

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

public theorem axisImageAPI [FrameAPI] [BandBasis] [Kit] [Curve.WidthRank]
    [LitMult.Arithmetic] [JetDivision] [JetRowThm] :
    Coh.AxisImageAPI where
  act_wall_singleton := by
    intro W _ E a i w r P e hp hr hw
    cases e
    exact result W hp hr hw

end OAI.NumberTheory.BSD.RADCOM.HFrame
