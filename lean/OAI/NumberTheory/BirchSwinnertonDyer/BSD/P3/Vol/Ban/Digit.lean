module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter Real
open scoped ENNReal Topology

namespace BSD.P3.Vol
namespace Ban

open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] [P.Saturated]
  {X Y : Ban 𝕜 P}

private theorem stepInduction {a b : ℝ} (hb : 0 < b) (p : ℝ → Prop)
    (base : ∀ t, a ≤ t → t ≤ a + b → p t)
    (step : ∀ t, a ≤ t → p t → p (t + b))
    (t : ℝ) (ht : a ≤ t) : p t := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / b)
  rw [div_lt_iff₀ hb] at hn
  induction n generalizing t with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases ht' : t ≤ a + b
    · exact base _ ht ht'
    · have hs : a ≤ t - b := by linarith
      simpa using step _ hs (ih _ hs (by push_cast at hn; linarith))

private theorem slope_affine (d : ℝ≥0∞) (a : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Tendsto (fun t => (d * ENNReal.ofReal (t + a) + c) / ENNReal.ofReal t) atTop (𝓝 d) := by
  have hf : Tendsto (fun t : ℝ => a / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hg := ENNReal.tendsto_ofReal (hf.const_add 1)
  rw [add_zero, ENNReal.ofReal_one] at hg
  have hh := (ENNReal.Tendsto.const_mul (a := d) hg (.inl one_ne_zero)).add
    (ENNReal.Tendsto.div tendsto_const_nhds (.inr ENNReal.top_ne_zero)
      ENNReal.tendsto_ofReal_atTop (.inr hc))
  rw [mul_one, ENNReal.div_top, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [show 1 + a / t = (t + a) / t by rw [add_div, div_self ht.ne']]
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.add_div, mul_div_assoc]

private theorem slope_lower {g G : ℝ → ℝ≥0∞} {a b : ℝ} (hb : 0 < b)
    {c : ℝ≥0∞} (step : ∀ t ≥ a, g t + c ≤ g (t + b))
    (hg : ∀ t, g t ≤ G t) :
    c ≤ liminf (fun t => G t / ENNReal.ofReal t) atTop * ENNReal.ofReal b := by
  rw [← ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top]
  let d := c / ENNReal.ofReal b
  let A := -(a + b)
  have h : ∀ t ≥ a, d * ENNReal.ofReal (t + A) ≤ g t := by
    apply stepInduction hb
    · intro t ht ht'
      have hm : t + A ≤ 0 := sub_nonpos.mpr ht'
      simp [ENNReal.ofReal_of_nonpos hm]
    · intro t ht ih
      rw [add_right_comm]
      refine le_trans (mul_le_mul_right ENNReal.ofReal_add_le _) ?_
      rw [mul_add, show d * ENNReal.ofReal b = c from
        ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
      exact (add_le_add ih le_rfl).trans (step t ht)
  apply le_trans (slope_affine d A ENNReal.zero_ne_top).liminf_eq.ge
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  rw [add_zero]
  exact ENNReal.div_le_div_right ((h t ht).trans (hg t)) _

private theorem slope_upper {g : ℝ → ℝ≥0∞} (hg : Monotone g) {T : ℝ} (hT : g T ≠ ⊤)
    {b : ℝ} (hb : 0 < b) {c : ℝ≥0∞} (step : ∀ t, g (t + b) ≤ g t + c) :
    limsup (fun t => g t / ENNReal.ofReal t) atTop ≤ c / ENNReal.ofReal b := by
  let d := c / ENNReal.ofReal b
  let a := T - b
  have h : ∀ t ≥ a, g t ≤ d * ENNReal.ofReal (t + -a) + g T := by
    apply stepInduction hb
    · exact fun t _ ht => (hg (by simpa [a] using ht)).trans le_add_self
    · intro t ht ih
      refine (step _).trans <| (add_le_add ih le_rfl).trans ?_
      rw [add_right_comm t, ← sub_eq_add_neg, ENNReal.ofReal_add (sub_nonneg.mpr ht) hb.le, mul_add,
        show d * ENNReal.ofReal b = c from
          ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top, add_right_comm]
  refine le_trans ?_ (slope_affine d (-a) hT).limsup_eq.le
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  exact ENNReal.div_le_div_right (h t ht) _

private theorem slope_ocost_upper (f : X ⟶ Y) (Z : Ban 𝕜 P)
    (step : ∀ s t, ocost f (s + t) ≤ ocost f s + ocost (𝟙 Z) t) :
    limsup (fun t => ocost f (-t) / ENNReal.ofReal t) atTop ≤ Z.rank := by
  obtain ⟨T, hT⟩ := ((ocost_tendsto f).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  refine le_iInf fun b => le_iInf fun hb =>
    slope_upper (fun _ _ h => ocost_mono _ (neg_le_neg h)) (T := -T) ?_ hb ?_
  · exact (show ocost f (- -T) < _ by rwa [neg_neg]).ne
  intro t
  rw [neg_add]
  exact (step _ _).trans (by rw [ocost_preimage (𝟙 Z)]; rfl)

theorem limsup_ocost_le_target (f : X ⟶ Y) :
    limsup (fun t => ocost f (-t) / ENNReal.ofReal t) atTop ≤ Y.rank :=
  slope_ocost_upper f Y fun s t => by simpa using ocost_comp f (𝟙 _) s t

theorem limsup_ocost_le_source (f : X ⟶ Y) :
    limsup (fun t => ocost f (-t) / ENNReal.ofReal t) atTop ≤ X.rank :=
  slope_ocost_upper f X fun s t => by
    rw [add_comm, add_comm (ocost _ _)]
    simpa using ocost_comp (𝟙 _) f t s

theorem h_ball_lower (X : Ban 𝕜 P) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    X.rank * ENNReal.ofReal (log (r/s)) ≤ h (X.ball r) (X.ball s) := by
  set t := log (r/s)
  rcases le_or_gt t 0 with ht|ht
  · simp [ENNReal.ofReal_of_nonpos ht]
  rw [← ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top)]
  refine (iInf₂_le t ht).trans ?_
  suffices h (X.ball 1) (X.ball (exp (-t))) = h (X.ball r) (X.ball s) by
    exact le_of_eq (congrArg (· / _) this)
  refine (ocost_preimage (𝟙 X) _).symm.trans ?_
  have e : exp (-t) * r = s := by
    rw [exp_neg, exp_log (div_pos hr hs), inv_div, div_mul_cancel₀ _ hr.ne']
  rw [ocost_scaled_preimage _ _ hr, e]; rfl

theorem h_ball_limit (X : Ban 𝕜 P) :
    Tendsto (fun t => h (X.ball 1) (X.ball (exp (-t))) / ENNReal.ofReal t) atTop (𝓝 X.rank) := by
  refine tendsto_of_le_liminf_of_limsup_le (le_liminf_of_le (h := ?_)) ?_
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun t ht => iInf₂_le t ht
  · simpa only [ocost_preimage] using! limsup_ocost_le_source (𝟙 X)

omit [P.Saturated] in
private theorem h_decode (Y : Ban 𝕜 P) (Z : Y.obj.Part) (r b : ℝ) :
    h Z (Y.ball r) ≤ h (Z.image (Y.gauge.real.scalar (exp (-b)))) (Y.ball (exp (-b)*r)) := by
  apply le_trans _ (h_image_le _ _ (Y.gauge.real.scalar (exp b)))
  have e : Y.gauge.real.scalar (exp (-b)) ≫ Y.gauge.real.scalar (exp b) = 𝟙 _ := by
    rw [← Y.gauge.real.scalar.mul, ← exp_add, add_neg_cancel, exp_zero, Y.gauge.real.scalar.one]
  rw [← Part.image_comp, e, Part.image_id]
  have e' : (Y.ball (exp (-b)*r)).image (Y.gauge.real.scalar (exp b)) = Y.ball r := by
    change (Y.gauge.real.ball _).image _ = Y.gauge.real.ball _
    rw [Y.gauge.real.image_ball_scalar, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [e']

private theorem digit_weight (f : X ⟶ Y) (K D Z : Y.obj.Part)
    {R δ b : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hb : 0 < b)
    (hZ : Z ≤ (X.ball R).image f.hom)
    (encode : K + Z.image (Y.gauge.real.scalar (exp (-b))) ≤ Z)
    (decode : Y.ball δ - Z.image (Y.gauge.real.scalar (exp (-b))) ≤ D) :
    h K D ≤ liminf (fun t => ocost f (-t) / ENNReal.ofReal t) atTop * ENNReal.ofReal b := by
  refine slope_lower (g := fun t => h Z (Y.ball (exp (-t) * R))) (a := -log (δ/R)) hb ?_ ?_
  · intro t ht
    have he : exp (-(t+b)) * R ≤ δ := by
      rw [← le_div_iff₀ hR, ← exp_log (div_pos hδ hR)]
      exact exp_le_exp.mpr (by linarith)
    rw [add_comm]
    refine le_trans ?_ (h_mono_left encode _)
    refine le_trans (add_le_add ?_ ?_) (h_shear ..)
    · exact h_anti_right _ ((Part.sub_mono (Y.gauge.ball_mono he) le_rfl).trans decode)
    · rw [show -(t+b) = -b + -t by ring, exp_add, mul_assoc]
      exact h_decode Y Z _ b
  · intro t
    rw [ocost_scaled _ _ hR]
    exact h_mono_left hZ _

private theorem slack {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {c d : ℝ≥0∞}
    (bound : ∀ ε > 0, 0 < s-2*ε → c ≤ d * ENNReal.ofReal (log ((r+s)/(s-2*ε)))) :
    c ≤ d * ENNReal.ofReal (log (1+r/s)) := by
  rw [show 1+r/s = (r+s)/s by rw [add_div, div_self hs.ne', add_comm]]
  have he : Tendsto (fun ε : ℝ => s-2*ε) (𝓝[>] 0) (𝓝 s) := by
    have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (ht.const_mul 2).const_sub s
  have hp : 0 < log ((r+s)/s) := log_pos ((one_lt_div hs).mpr (by linarith))
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_ofReal ((tendsto_const_nhds.div he hs.ne').log (by positivity)))
    (.inl (by positivity))) ?_
  filter_upwards [self_mem_nhdsWithin, he.eventually (lt_mem_nhds hs)] with ε he hs'
  exact bound ε he hs'

omit [P.Saturated] in
private theorem cover (f : X ⟶ Y) (A A' B : Y.obj.Part)
    (h : A ≤ (⊤ : X.obj.Part).image f.hom + B) (h' : A - B ≤ A') :
    A ≤ ⨆ R, ((X.ball R).image f.hom ⊓ A') + B := by
  have e : A ≤ ((⊤ : X.obj.Part).image f.hom ⊓ A') + B := by
    intro U x hx
    refine (Part.add_apply ..).mpr (((Part.add_apply ..).mp (h hx)).mono ?_)
    rintro V g ⟨y, z, hy, hz, he⟩
    have hy' := h' (Part.mem_sub (A.res g hx) hz)
    rw [← he, add_sub_cancel_right] at hy'
    exact ⟨y, z, ⟨hy, hy'⟩, hz, he⟩
  rwa [← Part.iSup_add, ← iSup_inf_eq, ← Part.image_iSup, X.gauge.exhaust]

omit [P.Saturated] in
private theorem encode_ball (f : X ⟶ Y) {R T a : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (h : max R 1 + a*T ≤ T) :
    (X.ball R).image f.hom +
      ((X.ball T).image f.hom).image (Y.gauge.real.scalar a) ≤
    (X.ball T).image f.hom := by
  have e : f.hom ≫ Y.gauge.real.scalar a = X.gauge.real.scalar a ≫ f.hom :=
    (f.linear (a : 𝕜)).symm
  rw [← Part.image_comp, e, Part.image_comp, ← Part.image_add]
  refine Part.image_mono _ ?_
  change X.gauge.real.ball R + (X.gauge.real.ball T).image _ ≤ X.gauge.real.ball T
  rw [X.gauge.real.image_ball_scalar, Real.norm_of_nonneg ha]
  refine le_trans (add_le_add (X.gauge.ball_mono (le_max_left _ _)) le_rfl)
    (le_trans (X.gauge.add_ball ?_ (mul_nonneg ha hT)) (X.gauge.ball_mono h))
  exact zero_le_one.trans (le_max_right _ _)

private theorem body_upper_dense (f : X ⟶ Y)
    (hd : Y.gauge.cl ((⊤ : X.obj.Part).image f.hom) = ⊤)
    (V : ℝ → Y.obj.Part)
    (absorb : ∀ r > 0, ∃ δ > 0, Y.ball δ ≤ V r)
    (add : ∀ r > 0, ∀ s > 0, V r + V s ≤ V (r+s))
    (neg : ∀ r > 0, -V r ≤ V r)
    (scale : ∀ a > 0, ∀ r > 0, (V r).image (Y.gauge.real.scalar a) ≤ V (a*r))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    h (V r) (V s) ≤
      liminf (fun t => ocost f (-t) / ENNReal.ofReal t) atTop *
        ENNReal.ofReal (log (1+r/s)) := by
  refine slack hr hs ?_
  intro ε hε hs'
  obtain ⟨δ, hδ, hV⟩ := absorb ε hε
  let B := Y.ball δ
  have hd' : V r ≤ (⊤ : X.obj.Part).image f.hom + B :=
    ((le_top.trans (ge_of_eq hd))).trans (iInf₂_le δ hδ)
  have hv : V r - B ≤ V (r+2*ε) := by
    have hm : -B ≤ V ε := (Part.neg_mono hV).trans (neg _ hε)
    rw [two_mul, ← add_assoc]
    calc
      _ ≤ V r + V ε := add_le_add le_rfl hm
      _ ≤ V (r+ε) := add _ hr _ hε
      _ ≤ _ := (Part.le_add_l _ _).trans (add _ (add_pos hr hε) _ hε)
  refine le_trans (h_mono_left (cover f _ _ _ hd' hv) _) ?_
  rw [h_iSup]; refine iSup_le fun R => ?_
  let K := (X.ball R).image f.hom ⊓ V (r+2*ε)
  let D := V ε + V (s-2*ε)
  have hD : D + B ≤ V s := by
    refine (add_le_add (add _ hε _ hs') hV).trans ?_
    simpa only [show ε + (s - 2*ε) + ε = s by ring] using add _ (add_pos hε hs') _ hε
  refine le_trans (h_anti_right _ hD) (le_trans (h_add_add_le K B D B) ?_)
  rw [h_self, add_zero]

  let b := log ((r+s)/(s-2*ε))
  let a := exp (-b)
  have hb : 0 < b := log_pos ((one_lt_div hs').mpr (by linarith))
  have ha0 : 0 < a := exp_pos _
  have ha : 0 < 1 - a := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hscale : (V (r+s)).image (Y.gauge.real.scalar a) ≤ V (s-2*ε) := by
    have e : a*(r+s) = s-2*ε := by
      dsimp [a, b]
      rw [exp_neg, exp_log (by positivity), inv_div, div_mul_cancel₀ _ (by positivity)]
    rw [← e]
    exact scale _ ha0 _ (add_pos hr hs)

  let T := max R 1 / (1 - a)
  have hT : 0 < T := div_pos (zero_lt_one.trans_le (le_max_right _ _)) ha
  let Z := (X.ball T).image f.hom ⊓ V (r+s)
  have hZ : Z.image (Y.gauge.real.scalar a) ≤ V (s-2*ε) :=
    (Part.image_mono _ inf_le_right).trans hscale
  refine digit_weight f K D Z hT hδ hb inf_le_left (le_inf ?_ ?_) ?_
  · refine le_trans (add_le_add inf_le_left (Part.image_mono _ inf_le_left))
      (encode_ball f ha0.le hT.le ?_)
    have : T * (1 - a) = max R 1 := div_mul_cancel₀ _ ha.ne'
    linarith only [this]
  · refine (add_le_add inf_le_right hZ).trans ?_
    simpa only [show r+2*ε + (s-2*ε) = r+s by ring] using
      add (r+2*ε) (by positivity) _ hs'
  · exact add_le_add hV ((Part.neg_mono hZ).trans (neg _ hs'))

private theorem log_one_add_exp {t : ℝ} (ht : 0 ≤ t) :
    log (1+exp t) ≤ t+1 := by
  rw [log_le_iff_le_exp (by positivity), exp_add]
  have h : 2 ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp 1
  calc
    _ ≤ exp t * 2 := by linarith only [one_le_exp_iff.mpr ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos _).le

omit [P.Saturated] in
private theorem ball_scale (Y : Ban 𝕜 P) (a : ℝ) (ha : 0 < a) (r : ℝ) (_ : 0 < r) :
    (Y.ball r).image (Y.gauge.real.scalar a) ≤ Y.ball (a*r) := by
  simpa only [Real.norm_of_nonneg ha.le] using! (Y.gauge.real.image_ball_scalar a r).le

theorem ocost_limit_dense (f : X ⟶ Y)
    (hd : Y.gauge.cl ((⊤ : X.obj.Part).image f.hom) = ⊤) :
    Tendsto (fun t => ocost f (-t) / ENNReal.ofReal t) atTop (𝓝 Y.rank) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_ocost_le_target f)
  refine le_of_tendsto_of_tendsto (h_ball_limit Y)
    (slope_affine _ 1 ENNReal.zero_ne_top) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [add_zero]
  refine ENNReal.div_le_div_right ?_ _
  refine (body_upper_dense f hd Y.ball (fun r hr => ⟨r, hr, le_rfl⟩)
    (fun _ hr _ hs => Y.gauge.add_ball hr.le hs.le) (fun r _ => (Y.gauge.neg_ball r).le)
    (ball_scale Y) zero_lt_one (exp_pos _)).trans ?_
  rw [exp_neg, one_div, inv_inv]
  gcongr
  exact log_one_add_exp ht

theorem h_body_upper (Y : Ban 𝕜 P)
    (V : ℝ → Y.obj.Part)
    (absorb : ∀ r > 0, ∃ δ > 0, Y.ball δ ≤ V r)
    (add : ∀ r > 0, ∀ s > 0, V r + V s ≤ V (r+s))
    (neg : ∀ r > 0, -V r ≤ V r)
    (scale : ∀ a > 0, ∀ r > 0, (V r).image (Y.gauge.real.scalar a) ≤ V (a*r))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    h (V r) (V s) ≤ Y.rank * ENNReal.ofReal (log (1+r/s)) := by
  have hd : Y.gauge.cl ((⊤ : Y.obj.Part).image (Hom.hom (𝟙 Y))) = ⊤ := by
    simp [Balls.cl]
  rw [← (ocost_limit_dense (𝟙 Y) hd).liminf_eq]
  exact body_upper_dense _ hd V absorb add neg scale hr hs

theorem h_ball_upper (X : Ban 𝕜 P) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    h (X.ball r) (X.ball s) ≤ X.rank * ENNReal.ofReal (log (1+r/s)) :=
  h_body_upper X X.ball (fun r hr => ⟨r, hr, le_rfl⟩)
    (fun _ hr _ hs => X.gauge.add_ball hr.le hs.le) (fun r _ => (X.gauge.neg_ball r).le)
    (ball_scale X) hr hs

theorem ocost_id_shrink (X : Ban 𝕜 P) (t : ℝ) :
    ocost (𝟙 X) (-t) ≤ X.rank * ENNReal.ofReal (1+t) := by
  rcases le_total t 0 with ht|ht
  · rw [ocost_id X (neg_nonneg.mpr ht)]
    exact bot_le
  rw [ocost_preimage]
  refine (h_ball_upper X zero_lt_one (exp_pos _)).trans ?_
  rw [exp_neg, one_div, inv_inv, add_comm _ t]
  gcongr
  exact log_one_add_exp ht

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
