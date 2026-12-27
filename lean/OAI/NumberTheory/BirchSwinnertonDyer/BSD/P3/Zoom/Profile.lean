module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Lens
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LeftRightLim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology ENNReal

namespace BSD.P3.Zoom

open Probe Probe.RAb Vol

variable {P : Probe.{0}} {L : P.RAb}

lemma tendsto_transfer (A B : ℕ → L.Part) :
    Tendsto (fun i => h (A i) (B i)) F (𝓝 (h (transfer A) (transfer B))) := by
  rw [transfer, transfer, h_star]
  simpa using Up.tendsto_scale F (fun _ => 1) (fun i => h (A i) (B i))

namespace Net

lemma h_slice (N : Net L) (r s) :
    h (N.slice r) (N.slice s) = h (N.cut r) (N.cut s) := by
  rw [← h_image_of_mono _ _ N.inc, N.image_slice, N.image_slice]

def b (N : Net L) (r : ℝ) : ℝ := (h (N.cut r) 0).toReal

lemma b_nonneg (N : Net L) (r) : 0 ≤ N.b r := ENNReal.toReal_nonneg

/-- The hypotheses of the growth criterion. -/
structure Profile (N : Net L) where
  d : ℝ
  c : ℝ
  nonneg : 0 ≤ d
  homog : N.Homog
  finite (r : ℝ) : h (N.cut r) 0 ≠ ⊤
  asymptotic : Tendsto (fun r => N.b r - d * Real.log r) atTop (𝓝 c)

namespace Profile

variable {N : Net L} (g : N.Profile) {a : Scale} {r s : ℝ}

include g

lemma b_mono : Monotone N.b :=
  fun _ _ hr => ENNReal.toReal_mono (g.finite _) (h_mono_left (N.mono hr) _)

lemma cost (r) : h (N.cut r) 0 = ENNReal.ofReal (N.b r) :=
  (ENNReal.ofReal_toReal (g.finite _)).symm

lemma lower (r s : ℝ) :
    ENNReal.ofReal (N.b r - N.b s) ≤ h (N.cut r) (N.cut s) := by
  rw [ENNReal.ofReal_sub _ (N.b_nonneg _), ← g.cost, ← g.cost]
  exact tsub_le_iff_right.mpr (h_triangle ..)

lemma upper (hr : 0 ≤ r) (hs : 0 ≤ s) :
    h (N.cut r) (N.cut s) ≤ ENNReal.ofReal (N.b (r+s) - N.b s) := by
  rw [ENNReal.ofReal_sub _ (N.b_nonneg _), ← g.cost, ← g.cost]
  apply ENNReal.le_sub_of_add_le_right (g.finite _)
  refine (h_add_le_sub ..).trans (h_mono_left ?_ _)
  rw [sub_eq_add_neg, N.neg]
  exact N.add hr hs

open Real (log)

lemma gap (ha : a.Large) (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun i => N.b (r * a i) - N.b (s * a i)) F (𝓝 (g.d * (log r - log s))) := by
  unfold Scale.Large at ha
  have br := g.asymptotic.comp (ha.const_mul_atTop hr)
  have bs := g.asymptotic.comp (ha.const_mul_atTop hs)
  nth_rw 1 [← zero_add (g.d * _), ← sub_self g.c]
  refine ((br.sub bs).add_const _).congr fun i => ?_
  simp only [Function.comp_apply, Real.log_mul hr.ne' (a.cast_pos i).ne',
    Real.log_mul hs.ne' (a.cast_pos i).ne']
  ring

lemma ball_lower (ha : a.Large) (hr : 0 < r) (hs : 0 < s) :
    ENNReal.ofReal (g.d * (log r - log s)) ≤
      h ((N.zoom a).balls.ball r) ((N.zoom a).balls.ball s) := by
  have t := (show Tendsto id (𝓝[>] s) (𝓝 s) from tendsto_id.mono_left nhdsWithin_le_nhds).log hs.ne'
  refine le_of_tendsto (ENNReal.tendsto_ofReal ((t.const_sub _).const_mul _)) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
  rw [← h_preimage_of_epi _ _ (N.zoom a).π]
  refine le_trans ?_ (h_mono ((N.zoom a).le_pre r) ((N.zoom a).pre_le hs.le hu))
  rw [Net.h_slice, cut_zoom, cut_zoom]
  exact le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal (g.gap ha hr (hs.trans hu)))
    (tendsto_transfer ..) (fun i => g.lower ..)

lemma ball_upper (ha : a.Large) (hr : 0 < r) (hs : 0 < s) :
    h ((N.zoom a).balls.ball r) ((N.zoom a).balls.ball s) ≤
      ENNReal.ofReal (g.d * (log (r+s) - log s)) := by
  have t : Tendsto id (𝓝[>] r) (𝓝 r) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (ENNReal.tendsto_ofReal
    ((((t.add_const s).log (add_pos hr hs).ne').sub_const _).const_mul _)) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : r < u)
  rw [← h_preimage_of_epi _ _ (N.zoom a).π]
  refine (h_mono ((N.zoom a).pre_le hr.le hu) ((N.zoom a).le_pre s)).trans ?_
  rw [Net.h_slice, cut_zoom, cut_zoom]
  refine le_of_tendsto_of_tendsto' (tendsto_transfer ..)
    (ENNReal.tendsto_ofReal (g.gap ha (add_pos (hr.trans hu) hs) hs)) fun i => ?_
  rw [add_mul]
  exact g.upper (mul_pos (hr.trans hu) (a.cast_pos i)).le (mul_pos hs (a.cast_pos i)).le

lemma sublinear :
    Tendsto (fun t => N.b t / t) atTop (𝓝 0) := by
  have h := (g.asymptotic.div_atTop tendsto_id).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul g.d)
  simp only [mul_zero, add_zero, id_eq] at h
  refine h.congr fun t => ?_
  rw [sub_div, mul_div_assoc, sub_add_cancel]

lemma right_asymptotic :
    Tendsto (fun t => Function.rightLim N.b t - g.d * log t) atTop (𝓝 g.c) := by
  have hs : Tendsto (fun t : ℝ => t+1) atTop atTop :=
    tendsto_atTop_mono (fun t => (lt_add_one t).le) tendsto_id
  have ha := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1).log (by simp)
  have h : Tendsto (fun t => N.b (t+1) - g.d * log t) atTop (𝓝 g.c) := by
    replace ha := (g.asymptotic.comp hs).add (ha.const_mul g.d)
    simp only [add_zero, Real.log_one, mul_zero] at ha
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    dsimp
    rw [show 1 + t⁻¹ = (t+1)/t by field, Real.log_div (by positivity) ht.ne']
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le g.asymptotic h
    (fun _ => sub_le_sub_right (g.b_mono.le_rightLim le_rfl) _)
    (fun t => sub_le_sub_right (g.b_mono.rightLim_le (lt_add_one t)) _)

lemma right_nonneg (r) : 0 ≤ Function.rightLim N.b r :=
  (N.b_nonneg r).trans (g.b_mono.le_rightLim le_rfl)

lemma integral_slice (s) :
    h ((N.zoom 1).slice s) 0 = ENNReal.ofReal (N.b s) := by
  have t := tendsto_transfer (fun _ => N.cut s) (fun _ => 0)
  simp only [transfer, Part.star_zero] at t
  rw [← h_image_of_mono _ _ (N.zoom 1).inc, image_slice, Part.image_zero, cut_one, ← g.cost]
  exact tendsto_nhds_unique t tendsto_const_nhds

/-- Log count on the integral group. The lower bound uses a radius just above r. -/
lemma count (a : Scale) (hr : 0 ≤ r) :
    h (((N.zoom a).balls.ball r).preimage (N.iota a)) 0 =
      ENNReal.ofReal (Function.rightLim N.b r) := by
  rw [g.homog.pre_iota _ hr]
  have hlim := g.b_mono.tendsto_rightLim r
  apply le_antisymm
  · refine ge_of_tendsto (ENNReal.tendsto_ofReal hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : r < s)
    exact (h_mono_left (iInf₂_le s hs) _).trans_eq (g.integral_slice s)
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[>] r)
  let A := transfer fun i => N.cut (t i)
  have hA (s : ℝ) (hs : r < s) : A ≤ (N.zoom 1).cut s := by
    rw [cut_one]
    have lim : Tendsto t F (𝓝 r) := (ht.mono_left cofinal).mono_right nhdsWithin_le_nhds
    exact Part.star_mono_eventually
      ((lim.eventually (gt_mem_nhds hs)).mono fun _ h => N.mono h.le)
  have hin : A ≤ Part.image ⊤ (N.zoom 1).inc :=
    (hA _ (lt_add_one r)).trans ((N.zoom 1).cut_le _)
  refine le_trans ?_ (h_mono_left (le_iInf₂ fun s hs =>
    Part.preimage_mono (N.zoom 1).inc (hA s hs)) _)
  rw [← h_image_of_mono _ _ (N.zoom 1).inc, Part.image_zero, Part.image_preimage,
    inf_of_le_right hin]
  have hA' := tendsto_transfer (fun i => N.cut (t i)) (fun _ => 0)
  simp only [transfer, Part.star_zero] at hA'
  exact le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal (hlim.comp (ht.mono_left cofinal)))
    hA' (fun _ => (g.cost _).symm.le)

end Profile
end Net

lemma decompose (A B C : L.Part) :
    A ⊓ (B + C) ≤ (B ⊓ (A-C)) + (C ⊓ (A-B)) := by
  rintro U x ⟨hx,e⟩
  rw [Part.add_apply] at e ⊢
  refine e.mono ?_
  rintro V f ⟨y,z,hy,hz,e⟩
  refine ⟨y,z,⟨hy,?_⟩,⟨hz,?_⟩,e⟩
  · simpa [← e] using Part.mem_sub (A.res f hx) hz
  · simpa [← e] using Part.mem_sub (A.res f hx) hy

namespace Net.Profile

open Real (log)

variable {N : Net L} (g : N.Profile)

include g

/-- MS loss bound in one coordinate, including radius reduction from the huge search ball.
Here q is the denominator; u is the error scale; R the huge radius; rq is the target radius;
s is a (much smaller) success radius. -/
lemma search (q : ℕ) (hq : 0 < q) {r s u R : ℝ}
    (hu : 0 < u) (hr : 0 < r) (hs : r+u ≤ s) (hR : 0 < R) :
    h (N.cut (r*q)) (N.cut (u*q) + (N.cut s).image (q • 𝟙 L)) ≤
      ENNReal.ofReal (N.b ((R+s)*q) + N.b u - (N.b R + N.b (u*q))) := by
  let A := N.cut (r*q)
  let B := (N.cut R).image (q • 𝟙 L)
  let C := N.cut (u*q)
  have hAC : A - C ≤ N.cut (s*q) := by
    dsimp [A, C]
    rw [sub_eq_add_neg, N.neg]
    apply (N.add (by positivity) (by positivity)).trans
    rw [← add_mul]
    exact N.mono (by gcongr)
  have hACB : A + B - C ≤ N.cut ((R+s)*q) := by
    rw [add_mul, add_comm A B, sub_eq_add_neg, add_assoc]
    have spos := (add_pos hr hu).trans_le hs
    exact (add_le_add (N.cut_image_nsmul hR.le q) hAC).trans (N.add (by positivity) (by positivity))
  have hin : A ⊓ (C - B) ≤ C + (N.cut s).image (q • 𝟙 L) := by
    have hb : -B = B := by rw [← Part.image_neg, N.neg]
    rw [sub_eq_add_neg, hb]
    refine (decompose ..).trans (add_le_add inf_le_left ((inf_le_inf_left _ hAC).trans ?_))
    dsimp [B]
    rw [← Part.image_inf_preimage, g.homog q hq ((add_pos hr hu).trans_le hs)]
    exact Part.image_mono _ inf_le_right
  refine (h_anti_right A hin).trans ?_
  rw [h_inf_self, ENNReal.ofReal_sub _ (add_nonneg (N.b_nonneg _) (N.b_nonneg _)),
    ENNReal.ofReal_add (N.b_nonneg _) (N.b_nonneg _),
    ENNReal.ofReal_add (N.b_nonneg _) (N.b_nonneg _)]
  apply ENNReal.le_sub_of_add_le_right (by finiteness)
  simp only [← g.cost]
  change _ + (_ + h C 0) ≤ _
  have hB := h_triangle (N.cut R) (N.cut u) 0
  have he : h B C = h (N.cut R) (N.cut u) := by rw [h_image, g.homog q hq hu]
  refine (add_le_add le_rfl (add_le_add hB le_rfl)).trans ?_
  rw [← he, add_right_comm (h B C), ← add_assoc, ← add_assoc]
  refine add_le_add ((add_le_add (h_shear A B C) le_rfl).trans ?_) le_rfl
  exact (h_add_le_sub ..).trans (h_mono_left hACB _)

/-- Growth cancellation for the four-term search bound. -/
lemma cancel {u q R s : ℕ → ℝ}
    (hu : Tendsto u F atTop) (hq : ∀ i, 1 ≤ q i)
    (hR : Tendsto R F atTop) (hs : ∀ i, 0 ≤ s i) (hs' : Tendsto (fun i => s i / R i) F (𝓝 0)) :
    Tendsto (fun i => N.b ((R i + s i)*q i) + N.b (u i) -
                          (N.b (R i) + N.b (u i * q i))) F (𝓝 0) := by
  have hR' := tendsto_atTop_mono (fun i => le_add_of_nonneg_right (hs i)) hR
  have mul {z : ℕ → ℝ} (hz : Tendsto z F atTop) : Tendsto (fun i => z i * q i) F atTop :=
    tendsto_atTop_mono' _ ((hz.eventually (eventually_ge_atTop 0)).mono fun i h =>
      le_mul_of_one_le_right h (hq i)) hz
  have e := g.asymptotic
  have W := ((e.comp (mul hR')).add (e.comp hu)).sub ((e.comp hR).add (e.comp (mul hu)))
  replace W := W.add (((hs'.const_add 1).log (by simp)).const_mul g.d)
  simp only [sub_self, add_zero, Real.log_one, mul_zero] at W
  refine W.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0),
    hu.eventually (eventually_gt_atTop 0)] with i hr hu
  have hq := (zero_lt_one.trans_le (hq i)).ne'
  have h := (add_pos_of_pos_of_nonneg hr (hs i)).ne'
  dsimp
  rw [show 1 + s i / R i = (R i + s i)/R i by field,
    Real.log_div h hr.ne', Real.log_mul h hq, Real.log_mul hu.ne' hq]
  ring

/-- Search for division to infinitesimal accuracy, transferred. -/
lemma divide {a : Scale} (ha : a.Large) (q : Scale) {r : ℝ} (hr : 0 < r) :
    (N.zoom (a*q)).cut r ≤
      N.tight (a*q) 0 + ((N.zoom a).cut (r+1)).image (stretch L q) := by
  unfold Scale.Large at ha
  let u i := √(a i : ℝ)
  have hu : Tendsto u F atTop := Real.tendsto_sqrt_atTop.comp ha
  have hu' : Tendsto (fun i => u i / a i) F (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hu).congr fun i => by
      have ha := a.cast_pos i
      dsimp [u]
      field_simp
      exact (Real.sq_sqrt ha.le).symm
  let E i := N.cut (u i * q i)
  have hE : transfer E ≤ N.tight (a*q) 0 := by
    refine le_iInf₂ fun t ht => Part.star_mono_eventually ?_
    filter_upwards [hu'.eventually (gt_mem_nhds ht)] with i hi
    rw [mul_apply, Nat.cast_mul, ← mul_assoc]
    exact N.mono (mul_le_mul_of_nonneg_right ((div_lt_iff₀ (a.cast_pos i)).mp hi).le
      (q.cast_pos i).le)
  let s i := (r+1) * a i
  have hs : ∀ i, 0 ≤ s i := fun _ => by dsimp [s]; positivity
  have hs' : Tendsto (fun i => s i / ((a i : ℝ) * a i)) F (𝓝 0) := by
    simpa only [s, mul_div_mul_right _ _ (a.cast_pos _).ne'] using
      (tendsto_const_nhds (x := r+1)).div_atTop ha
  have hq : ∀ i, (1 : ℝ) ≤ q i := fun i => by exact_mod_cast (q.pos i)
  have lim := ENNReal.tendsto_ofReal (g.cancel hu hq (ha.atTop_mul_atTop₀ ha) hs hs')
  refine le_trans ?_ (add_le_add hE le_rfl)
  rw [cut_zoom, cut_zoom, stretch, transferMap]
  unfold transfer
  rw [← Part.star_image, ← Part.star_add, ← h_eq_zero, ← nonpos_iff_eq_zero,
    ← ENNReal.ofReal_zero]
  refine le_of_tendsto_of_tendsto (tendsto_transfer ..) lim ?_
  filter_upwards [hu'.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [mul_apply, Nat.cast_mul, ← mul_assoc]
  have ai := a.cast_pos i
  exact g.search _ (q.pos i) (Real.sqrt_pos.mpr ai) (by positivity)
    (by rw [add_mul]; exact add_le_add le_rfl ((div_lt_iff₀ ai).mp hi).le)
    (by positivity)

end Net.Profile
end BSD.P3.Zoom

end OAI.NumberTheory.BirchSwinnertonDyer
