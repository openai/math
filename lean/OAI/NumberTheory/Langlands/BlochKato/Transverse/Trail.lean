module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Packing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Trail: second coefficient calculus

Gap as a function of horizontal triangle order t, at slope s.
Shape of a trail: rank r quadratic area plus (t/s) times a second
coefficient. Sign as-is: e.g. triangle at order t+c has second
coefficient r*c. For intrinsic dark coefficients the trail of
a loss has second coefficient *minus* the coefficient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

structure Trail (s : ℝ) (f : ℝ → ℝ≥0∞) (r d : ℝ) : Prop where
  fin : ∀ᶠ t in atTop, f t ≠ ⊤
  limit : Tendsto (fun t => s/t * (f t).toReal - r*t/2) atTop (𝓝 d)

namespace Trail

variable {s : ℝ} {f g h : ℝ → ℝ≥0∞} {r d u e : ℝ}

lemma cast (a : Trail s f r d) (hr : r = u) (hd : d = e) : Trail s f u e :=
  hr ▸ hd ▸ a

lemma unique (a : Trail s f r d) (b : Trail s f r e) : d = e :=
  tendsto_nhds_unique a.limit b.limit

lemma mono (hs : 0 < s) (a : Trail s f r d) (b : Trail s g r e) (h : f ≤ᶠ[atTop] g) :
    d ≤ e := by
  refine le_of_tendsto_of_tendsto a.limit b.limit ?_
  filter_upwards [eventually_ge_atTop 0, h, b.fin] with t ht he hb
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hb he) (by positivity)) _

lemma squeeze (hs : 0 < s) (a : Trail s f r d) (b : Trail s g r d)
    (lo : f ≤ᶠ[atTop] h) (hi : h ≤ᶠ[atTop] g) :
    Trail s h r d := by
  have k := (hi.and b.fin).mono fun _ hh => ne_top_of_le_ne_top hh.2 hh.1
  refine ⟨k,tendsto_of_tendsto_of_tendsto_of_le_of_le' a.limit b.limit ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 0, lo, k] with t ht he hb
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hb he) (by positivity)) _
  · filter_upwards [eventually_ge_atTop 0, hi, b.fin] with t ht he hb
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hb he) (by positivity)) _

lemma transfer (a : Trail s f r d) (e : g =ᶠ[atTop] f) : Trail s g r d where
  fin := (a.fin.and e).mono fun _ h => h.2.symm ▸ h.1
  limit := a.limit.congr' (e.symm.mono fun _ he => by rw [he])

lemma add (a : Trail s f r d) (b : Trail s g u e) :
    Trail s (fun t => f t + g t) (r+u) (d+e) where
  fin := (a.fin.and b.fin).mono fun _ h => ENNReal.add_ne_top.mpr h
  limit := (a.limit.add b.limit).congr' ((a.fin.and b.fin).mono fun _ h => by
    beta_reduce; rw [ENNReal.toReal_add h.1 h.2]; ring)

lemma drop (a : Trail s f r d) (b : Trail s g u e) (eqn : ∀ᶠ t in atTop, f t = h t + g t) :
    Trail s h (r-u) (d-e) := by
  refine ⟨(a.fin.and eqn).mono fun _ k => (ENNReal.add_ne_top.mp (k.2 ▸ k.1)).1,
    (a.limit.sub b.limit).congr' ?_⟩
  filter_upwards [a.fin,eqn] with t ht eq
  rw [eq] at ht ⊢
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp ht).1 (ENNReal.add_ne_top.mp ht).2]
  ring

lemma shift (a : Trail s f r d) (c) :
    Trail s (fun t => f (t+c)) r (d + r*c) := by
  have h : Tendsto (fun t => t+c) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine ⟨h.eventually a.fin, ?_⟩
  have k := ((a.limit.comp h).mul (Packs.ratio_real tendsto_id (-c))).add
    (tendsto_const_nhds (x := r*c) |>.add
      ((tendsto_const_nhds (x := r*c^2/2)).div_atTop tendsto_id))
  rw [mul_one,add_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_gt_atTop 0)] with t ht ht'
  simp only [Function.comp, id, sub_neg_eq_add]
  field_simp
  ring

lemma const {c : ℝ≥0∞} (hc : c ≠ ⊤) : Trail s (fun _ => c) 0 0 where
  fin := Eventually.of_forall fun _ => hc
  limit := by simpa using ((tendsto_const_nhds (x := s)).div_atTop tendsto_id).mul_const c.toReal

lemma zero : Trail s (fun _ => 0) 0 0 := const ENNReal.zero_ne_top

lemma nonneg (a : Trail s f 0 d) (hs : 0 < s) : 0 ≤ d :=
  mono hs zero a (Eventually.of_forall fun _ => zero_le)

lemma area (hs : 0 < s) (hr : 0 ≤ r) : Trail s (fun t => e+ (r*t^2/(2*s))) r 0 where
  fin := Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  limit := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp; ring)

lemma line (hs : 0 < s) (hd : 0 ≤ d) : Trail s (fun t => e+ (t/s*d)) 0 d where
  fin := Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  limit := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ENNReal.toReal_ofReal (by positivity),zero_mul,zero_div,sub_zero]
    field_simp)

lemma polynomial (hs : 0 < s) (hr : 0 ≤ r) (hd : 0 ≤ d) {c} (hc : 0 ≤ c) :
    Trail s (fun t => e+ (r*t^2/(2*s) + t/s*d + c)) r d := by
  refine (((area hs hr).add (line hs hd)).add
    (const (c := e+ c) ENNReal.ofReal_ne_top)).cast (by simp) (by simp) |>.transfer ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [ENNReal.ofReal_add (by positivity) hc,ENNReal.ofReal_add (by positivity) (by positivity)]

lemma enn_limit (a : Trail s f 0 d) (hs : 0 < s) :
    Tendsto (fun t => e+ (s/t) * f t) atTop (𝓝 (e+ d)) := by
  refine (ENNReal.tendsto_ofReal a.limit).congr' ?_
  filter_upwards [a.fin,eventually_ge_atTop 0] with t hf ht
  simp [ENNReal.ofReal_mul (div_nonneg hs.le ht),ENNReal.ofReal_toReal hf]

/-- A packing gap upper bounded by a trail of zero rank
has a (finite) trail. -/
lemma packs (hs : 0 < s) (k : Packs 0 f) (a : Trail s g 0 d)
    (le : f ≤ᶠ[atTop] g) : ∃ e, Trail s f 0 e := by
  have lim : Tendsto (fun t => e+ (s/t) * f t) atTop (𝓝 (e+ s * peak 0 f)) :=
    (ENNReal.Tendsto.const_mul k.tendsto (.inr ENNReal.ofReal_ne_top)).congr fun _ => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, ← mul_div_assoc, mul_one]
  have hi := le_of_tendsto_of_tendsto lim (a.enn_limit hs)
    (le.mono fun _ hx => mul_le_mul_right hx _)
  refine ⟨_,(le.and a.fin).mono (fun _ h => ne_top_of_le_ne_top h.2 h.1),
    ((ENNReal.tendsto_toReal (hi.trans_lt ENNReal.ofReal_lt_top).ne).comp lim).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg hs.le ht)]

lemma packs_add (hs : 0 < s) (k : Packs 0 f) (a : Trail s g r d) (b : Trail s h r e)
    (le : ∀ᶠ t in atTop, f t + g t ≤ h t) :
    ∃ v ≤ e-d, Trail s f 0 v := by
  have c : Trail s (fun t => h t - g t) 0 (e-d) :=
    (b.drop a (le.mono fun _ ht => (tsub_add_cancel_of_le (le_add_self.trans ht)).symm)).cast
      (sub_self _) rfl
  have lo : f ≤ᶠ[atTop] (fun t => h t - g t) := by
    filter_upwards [le,a.fin] with t ht hf using (ENNReal.le_sub_of_add_le_right hf ht)
  obtain ⟨v,hv⟩ := packs hs k c lo
  exact ⟨v,mono hs hv c lo,hv⟩

end Trail
end OAI.NumberTheory.Langlands.BlochKato.Transverse
