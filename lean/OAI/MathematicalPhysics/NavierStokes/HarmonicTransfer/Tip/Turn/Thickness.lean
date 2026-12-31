module

public import OAI.Analysis.AsymptoticField.TimeDuringRest
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Design
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Theory

/-!
# Vertical scales

We track the product of distances to the two guides as the axis is
stretched, and also the width multiplier. A black input is one where
a distance at the **final** stage will be infinitesimal; this is
where caps can occur. The focus estimates allow exact computation of
(all sharp norms of) vertical scales from the input distance alone.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Turn
open scoped FastCol
open Analysis.AsymptoticField ScalarLine Set Filter Topology Stretch
variable [Scale]

/-- Guide-disk scale. -/
def rim (v : Bool) (E : 𝓡) := if v then csqrt E⁻¹ else 1

lemma rim_false (E) : rim false E = 1 := rfl
lemma rim_one (v) : rim v 1 = 1 := by simp [rim]

lemma rim_pos {E} (he : 1 ≤ E) (v) : 0 < rim v E := by
  cases v
  · exact zero_lt_one
  · exact csqrt_pos.mpr (inv_pos.mpr (zero_lt_one.trans_le he))

lemma rim_sq {E} (he : 1 ≤ E) : rim true E ^ 2 = E⁻¹ :=
  sq_csqrt (inv_pos.mpr (zero_lt_one.trans_le he)).le

lemma rim_ratio {E F} (he : 1 ≤ E) (hf : 1 ≤ F) : (rim true E / rim true F) ^ 2 = F / E := by
  rw [div_pow, rim_sq he, rim_sq hf, inv_div_inv]

lemma rim_anti {E F} (he : 1 ≤ E) (hf : E ≤ F) (v) : rim v F ≤ rim v E := by
  cases v
  · exact le_rfl
  · exact csqrt_le_csqrt (inv_anti₀ (zero_lt_one.trans_le he) hf)

lemma rim_le {E} (he : 1 ≤ E) (v) : rim v E ≤ 1 :=
  (rim_anti le_rfl he v).trans_eq (rim_one v)

lemma rim_ge [Params] [FarApart] {E} (he : 1 ≤ E) (hm : E ≤ maxExp) (v) :
    de (-60) ≤ ‖rim v E‖ := by
  cases v
  · rw [rim_false]; trop
  · ctrop (mode := fine) [rim_sq he, he, hm]

/-- A positive symbol of relative unit cost. -/
structure Relative (f : 𝓡 → 𝓡) : Prop where
  pos (x) : 0 < f x
  reg : Regular f
  jet (x) : JetBound (dirs 1) f x ‖f x‖

namespace Relative

variable {f : 𝓡 → 𝓡} (h : Relative f)
include h

lemma stable {x y} (l : ‖y - x‖ < 1) : ‖f y‖ = ‖f x‖ :=
  h.reg.norm_eq_of_cjet h.jet l

lemma stable_between {x y z} (l : ‖y - x‖ < 1) (hz : z ∈ uIcc x y) : ‖f z‖ = ‖f x‖ :=
  h.stable ((norm_le_norm_of_abs_le_abs (abs_sub_left_of_mem_uIcc hz)).trans_lt l)

lemma close {x y} (l : ‖y - x‖ < 1) : ‖f y - f x‖ < ‖f x‖ := by
  have d := mk_line h.reg
  obtain ⟨z, hz, e⟩ := d.mvt' x y
  rw [e]
  trop [(d.jetNorm_d (h.jet z) zero_lt_one).norm, h.stable_between l hz,
    norm_pos_iff.mpr (h.pos x).ne', l]

lemma close_smul {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] {x y} (l : ‖y - x‖ < 1) {a b c : X}
    (e : f x • a = c) (m : ‖b - a‖ < ‖a‖) : ‖f y • b - c‖ < ‖c‖ := by
  rw [← e, ← sub_add_sub_cancel (f y • b) (f y • a), ← smul_sub, ← sub_smul]
  trop [m, h.close l]

lemma twice {x y} (l : ‖y - x‖ < 1) : f y < 2 * f x := by
  rw [two_mul, ← sub_lt_iff_lt_add]
  ctrop (mode := fine) [h.close l, h.pos x]

lemma change_var {g} (hg : Line g f) {x y} (l : ‖y - x‖ < 1) :
    ‖g y - g x‖ = ‖f x‖ * ‖y - x‖ := by
  obtain ⟨z, hz, e⟩ := hg.mvt' x y
  rw [e, norm_mul, h.stable_between l hz]

lemma inv : Relative (fun x => (f x)⁻¹) where
  pos x := inv_pos.mpr (h.pos x)
  reg := h.reg.inv fun x _ => (h.pos x).ne'
  jet x := by simpa only [norm_inv] using (h.jet x).inv (h.pos x).ne' le_rfl

lemma root : Relative (fun x => csqrt (f x)) where
  pos x := csqrt_pos.mpr (h.pos x)
  reg := h.reg.csqrt fun x _ => h.pos x
  jet x := (h.jet x).csqrt (h.pos x) le_rfl

end Relative

lemma rate_rel {p : Duet} (hp : p.Good) {E F} (he : 1 ≤ E) (hf : E ≤ F) :
    Relative (p.rate E F) :=
  let d := hp.back_road he (he.trans hf)
  ⟨d.pos, d.regular_d, hp.jet_rate he hf⟩

section
variable [Params]

/-- Input where final height will be infinitesimally close to a guide. -/
def black (T : Turn) (z : 𝓡) := ∃ b, gap b (T.rise maxExp z) ≺ₐ 1

/-- Horizontal multiplier in going forward through a vertical range,
written at the output height. -/
def squeeze (T : Turn) (E F z : 𝓡) := csqrt (T.V.p.rate E F z)

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h
section
variable {E : 𝓡} (he : 1 ≤ E)
include he

lemma side_rise (b z) : side b (T.rise E z) ↔ side b z := by
  rw [side_iff, side_iff]
  nth_rw 1 2 [← h.rise_zero he]
  simp only [(h.v_road he).strict.le_iff_le]

lemma rise_unit (z) : ‖T.rise E z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  have d : ‖T.rise E z - z‖ ≤ 1 := h.vert.duet.disp he z
  constructor <;> intro l <;> trop [d, l]

/-- Incoming gap scale determines the dilation's norm. -/
lemma ratio_n {z} (hz : ‖z‖ ≤ 1) :
    ‖T.ratio E z‖ = (max ‖gapScale z‖ ‖E‖⁻¹)⁻¹ := by
  obtain ⟨b, s⟩ := choose_side z
  rw [h.ratio_eq (T.uses_side s), h.vert.duet.toGood.d_n he, focus, ← side_thick s hz]
  ctrop (mode := fine) [he, (gapScale_unit _).mpr hz]

/-- The same dilation accounts for the increase in thickness. -/
lemma thick_rise {z} (hz : ‖z‖ ≤ 1) :
    ‖gapScale (T.rise E z)‖ = ‖gapScale z‖ * ‖T.ratio E z‖ := by
  obtain ⟨b, s⟩ := choose_side z
  rw [side_thick ((h.side_rise he _ _).mpr s) ((h.rise_unit he z).mpr hz),
    h.gap_rise he (T.uses_side s), h.vert.duet.toGood.f_n he,
    h.ratio_eq (T.uses_side s), side_thick s hz]

lemma rise_lip (x y) :
    ‖T.rise E y - T.rise E x‖ ≤ ‖E‖ * ‖y - x‖ := by
  obtain ⟨z, _, e⟩ := (h.v_road he).mvt' x y
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right (h.vert.duet.ρ_hi he z) (norm_nonneg _)

variable {F : 𝓡} (hf : E ≤ F)
include hf

lemma rel_squeeze : Relative (T.squeeze E F) :=
  (rate_rel h.vert.duet he hf).root

lemma squeeze_sq (z) : T.squeeze E F z ^ 2 = T.V.p.rate E F z :=
  sq_csqrt ((rate_rel h.vert.duet he hf).pos z).le

lemma squeeze_rise (z) :
    T.squeeze E F (T.rise F z) ^ 2 = T.ratio E z / T.ratio F z :=
  (h.squeeze_sq he hf _).trans (h.vert.duet.rate_φ (he.trans hf) E z)

lemma squeeze_le (z) : T.squeeze E F z < 2 := by
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_two
  rw [h.squeeze_sq he hf]
  exact (h.vert.duet.rate_le he hf z).trans_lt (by
    change 1 + 9 / 10 / 2 < (2 : 𝓡) ^ 2
    norm_num)

lemma squeeze_hi (z) : ‖T.squeeze E F z‖ ≤ 1 := by
  ctrop (mode := fine) [h.squeeze_sq he hf z, h.vert.duet.rate_hi he hf z]

/-- The earlier gap length is the later one scaled down by the square
of the squeeze. -/
lemma thick_ratio {z} (hz : ‖z‖ ≤ 1) :
    ‖gapScale (T.rise E z)‖ = ‖gapScale (T.rise F z)‖ * ‖T.squeeze E F (T.rise F z)‖ ^ 2 := by
  rw [h.thick_rise he hz, h.thick_rise (he.trans hf) hz,
    ← norm_pow, h.squeeze_rise he hf, norm_div, mul_assoc,
    mul_div_cancel₀ _ (norm_ne_zero_iff.mpr ((h.v_road (he.trans hf)).pos _).ne')]

lemma squeeze_trans {G} (hg : F ≤ G) (z) :
    T.squeeze E G (T.rise G z) = T.squeeze E F (T.rise F z) * T.squeeze F G (T.rise G z) := by
  have k := he.trans hf
  apply (sq_eq_sq₀ ((h.rel_squeeze he (hf.trans hg)).pos _).le
    (mul_nonneg ((h.rel_squeeze he hf).pos _).le ((h.rel_squeeze k hg).pos _).le)).mp
  rw [mul_pow, h.squeeze_rise he (hf.trans hg), h.squeeze_rise he hf, h.squeeze_rise k hg,
    div_mul_div_cancel₀ ((h.v_road k).pos z).ne']

omit hf

lemma squeeze_guide (b) : T.squeeze 1 E (guideZ b) = rim true E := by
  apply (sq_eq_sq₀ ((h.rel_squeeze le_rfl he).pos _).le (rim_pos he true).le).mp
  rw [← h.rise_guide he b, h.squeeze_rise le_rfl he,
    h.ratio_guide he, h.ratio_guide le_rfl, rim_sq he, one_div]

lemma squeeze_near {z} (l : ‖gapScale z‖ < 1) :
    T.squeeze 1 E z < 2 * rim true E ∧ ‖T.squeeze 1 E z‖ = ‖rim true E‖ := by
  obtain ⟨b, s⟩ := choose_side z
  have hz : ‖z‖ ≤ 1 := (gapScale_unit z).mp l.le
  have r := h.rel_squeeze le_rfl he
  rw [side_dist s hz] at l
  rw [← h.squeeze_guide he b]
  exact ⟨r.twice l, r.stable l⟩

lemma squeeze_n_sq {z} (hz : ‖z‖ ≤ 1) :
    ‖T.squeeze 1 E (T.rise E z)‖ ^ 2 = max ‖gapScale z‖ ‖E‖⁻¹ := by
  have e : T.ratio 1 z = 1 := h.vert.duet.ρ_one _
  rw [← norm_pow, h.squeeze_rise le_rfl he, e, one_div, norm_inv, h.ratio_n he hz, inv_inv]

lemma squeeze_lo (z) : ‖rim true E‖ ≤ ‖T.squeeze 1 E z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_pow, ← norm_pow, rim_sq he, h.squeeze_sq le_rfl he, ← one_div]
  exact h.vert.duet.rate_lo le_rfl he z

end

omit h [Params] [FarApart] in
lemma side_gap {b z} (hg : |gap b z| ≤ 9 / 50) : side b z :=
  (le_abs_self _).trans (hg.trans (by norm_num [topZ]))

/-- Input scale required to reach inside a final tip. -/
lemma tiny_input {b z} (hz : ‖z‖ ≤ 1) (hg : |gap b (T.rise maxExp z)| ≤ 9 / 50) :
    ‖gapScale z‖ ≤ ‖maxExp‖⁻¹ := by
  have s := (h.side_rise maxExp_big _ _).mp (side_gap hg)
  have g := h.vert.duet.toGood
  rw [h.gap_rise maxExp_big (T.uses_side s), ← g.f_abs maxExp_big] at hg
  have l : |gap b z| ≤ (16 / maxExp) + (16 / maxExp) :=
    (g.strict maxExp_big).le_iff_le.mp (hg.trans g.f_jump_end)
  rw [side_thick s hz]
  ctrop (mode := fine) [l]

lemma black_len {z} (hz : ‖z‖ ≤ 1) (d : T.black z) :
    ‖gapScale z‖ ≤ ‖maxExp‖⁻¹ := by
  obtain ⟨b, hb⟩ := d
  exact h.tiny_input (b := b) hz (by ctrop [hb])

omit h [FarApart] in
lemma bright {z} (l : |T.rise maxExp z| ≤ 0.95) : ¬T.black z := by
  rintro ⟨b, hb⟩
  have k : gap b (T.rise maxExp z) < 1 / 100 := by ctrop [hb]
  have s : side b (T.rise maxExp z) := k.le.trans (by norm_num [topZ])
  rw [side_eq s, sub_lt_comm] at k
  exact (k.trans_le l).not_ge (by norm_num [topZ])

/-- A narrower input band will certainly reach the black region
(before the final jump). -/
lemma black_of_gap {b z} (l : |gap b z| ≤ 16 / maxExp) : T.black z := by
  have s : side b z := side_gap (l.trans (by ctrop (mode := fine) [maxExp_large]))
  refine ⟨b, ?_⟩
  have g := h.vert.duet.toGood
  have m : |gap b (T.rise maxExp z)| ≤ T.V.p.r.f maxExp T.V.p.r.jL := by
    rw [h.gap_rise maxExp_big (T.uses_side s), ← g.f_abs maxExp_big]
    exact (g.strict maxExp_big).monotone l
  have k : T.V.p.r.f maxExp T.V.p.r.jL ≺ₐ 1 := g.f_jump_start
  ctrop [m, k]

lemma black_near {z w} (hz : ‖z‖ ≤ 1) (d : T.black z) (l : ‖w - z‖ < ‖gapScale z‖) :
    T.black w := by
  have s : ‖T.rise maxExp w - T.rise maxExp z‖ < 1 :=
    (h.rise_lip maxExp_big z w).trans_lt (by trop [l, h.black_len hz d])
  obtain ⟨b, hb⟩ := d
  refine ⟨b, ?_⟩
  rw [show gap b (T.rise maxExp w) = inward b * (T.rise maxExp w - T.rise maxExp z) +
      gap b (T.rise maxExp z) by unfold gap; ring]
  have u : inward b * (T.rise maxExp w - T.rise maxExp z) ≺ₐ 1 := by
    ctrop (mode := fine) [s, norm_inward b]
  ctrop [u, hb]

end Good
end

/-!
## Terminal width

A smooth relative profile on the entire axis, agreeing (up to a
fixed factor) with the horizontal squeeze on the marked region.
For extending beyond either guide we just smoothly clamp height.
From height ±.8 outwards, the profile is as small as in the tips,
due to the jump mass.
-/

def clip : 𝓡 → 𝓡 := cclip (-1) (-topZ) topZ 1

private lemma slack : topZ < 1 := by norm_num [topZ]
private lemma slab : ‖1 - topZ‖ = 1 := by norm_num [topZ]

variable [Params]

/-- Global profile for the `Geometry` interface. -/
def profile (T : Turn) (z : 𝓡) := T.squeeze 1 maxExp (clip z) * (1 / 2)

lemma profile_inner (T : Turn) {z} (hz : |z| ≤ topZ) :
    T.profile z = T.squeeze 1 maxExp z / 2 := by
  rw [profile, clip, cclip.fix (neg_lt_neg slack) slack (abs_le.mp hz), mul_one_div]

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h

lemma squeeze_tiny {w} (hw : 0.8 ≤ |w|) (l : |w| ≤ 1) :
    ‖T.squeeze 1 maxExp w‖ = de (-60) := by
  have nw : ‖w‖ ≤ 1 := by ctrop (mode := fine) [l]
  obtain ⟨b, s⟩ := choose_side w
  have g : |gap b w| ≤ 9 / 50 := by
    rw [side_eq s, topZ, abs_le]
    exact ⟨le_sub_comm.mpr (l.trans (by norm_num)), sub_le_comm.mpr (le_trans (by norm_num) hw)⟩
  obtain ⟨z, rfl⟩ := (h.v_road maxExp_big).bij.2 w
  have nz := (h.rise_unit maxExp_big _).mp nw
  have e := h.squeeze_n_sq maxExp_big nz
  rw [max_eq_right (h.tiny_input nz g)] at e
  trop [e]

omit h [FarApart] in
lemma profile_n (T : Turn) (z) : ‖T.profile z‖ = ‖T.squeeze 1 maxExp (clip z)‖ := by
  rw [profile]; trop

lemma width : Width T.profile where
  pos z := mul_pos ((h.rel_squeeze le_rfl maxExp_big).pos _) (by norm_num)
  le_one z := by unfold profile; linarith only [h.squeeze_le le_rfl maxExp_big (clip z)]
  lower z := by
    rw [profile_n]
    exact (rim_ge maxExp_big le_rfl true).trans (h.squeeze_lo maxExp_big _)
  tiny {z} l := by
    rw [profile_n]
    apply h.squeeze_tiny
    · by_contra! a
      have e : clip z = z :=
        cclip.pull (neg_lt_neg slack) slack (abs_le.mp (a.le.trans (by norm_num [topZ])))
      exact a.not_ge (by rwa [e])
    · exact abs_le.mpr (cclip.mem (neg_lt_neg slack) slack (by norm_num) _)
  reg := ((h.rel_squeeze le_rfl maxExp_big).reg.after (cclip.reg _ _ _ _)).mul (.const _)
  jet z := by
    rw [profile_n]
    have m : PositiveOrderJetBound (dirs 1) clip z (dirs 1) :=
      (cclip.offset (neg_lt_neg slack) slack zero_lt_one (by rw [neg_sub_neg, slab]) slab.ge).toMap
    exact ((((h.rel_squeeze le_rfl maxExp_big).jet _).comp m).mul
      (.const (1 / 2))).mono (by trop)

end Good
end HarmonicTransfer.Tip.Turn

end

end OAI.MathematicalPhysics.NavierStokes
