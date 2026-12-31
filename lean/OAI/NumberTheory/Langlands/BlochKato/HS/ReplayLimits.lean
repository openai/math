module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Replay.Near
public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic

import OAI.NumberTheory.Langlands.Concave.MoreauLimit

/-!
# Replay of envelopes and stability radii
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS
open Filter
open scoped Topology

variable {X : Type} [MetricSpace X] {D : DegreePair X} {x y : X}

lemma tendsto_rad [CompleteSpace X] [CAT0 X] (hx : x ∈ D.dom) (c : ℝ) :
    Tendsto (fun t => rad D c t t x x) (𝓝[>] 0) (𝓝 0) := by
  have hm := (D.mix 1 1).tendsto_M_zero hx
  have ht : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha := ((hm.sub (D.h.tendsto_M_zero hx.1)).sub (D.v.tendsto_M_zero hx.2)).sub
    (ht.mul_const c)
  have hb := hm.sub_const (D.mix 1 1 x)
  rw [sub_self] at hb
  have hl := ((hb.const_mul 4).mul (ha.add hb)).sqrt
  rw [mul_zero, zero_mul, Real.sqrt_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
  have he := D.M_mix_scale h zero_lt_one zero_lt_one x
  rw [mul_one] at he
  simp only [rad, miss, above, DegreePair.surplus, he, D.mix_apply h h, D.mix_one_one, dist_self]
  congr 1
  field_simp
  ring

namespace Replay

variable {I : Type} {Y : I → Type}
  [∀ i, MetricSpace (Y i)]
  {U : UFrame I} {F : ∀ i, DegreePair (Y i)} (R : Replay U D F)

variable {a b : ℝ}

lemma mixM_all (ha : 0 < a) (hb : 0 < b) (x) {t} (ht : 0 < t) :
    Tendsto (fun i => (((F i).mix a b).M t (R.play i x) - (a * R.ch i + b * R.cv i)) / R.r i ^ 2)
      U.f (𝓝 ((D.mix a b).M t x)) := by
  have h := (R.mixM (mul_pos ht ha) (mul_pos ht hb) x).div_const t
  rw [D.M_mix_scale ht ha hb, mul_div_cancel_left₀ _ ht.ne'] at h
  exact h.congr (fun i => by
    rw [(F i).M_mix_scale ht ha hb, mul_assoc, mul_assoc, ← mul_add, ← mul_sub, mul_div_assoc,
      mul_div_cancel_left₀ _ ht.ne'])

variable {u v : ∀ i, Y i}

lemma imits_play (hx : x ∈ D.dom) : R.Imits x (fun i => R.play i x) :=
  ⟨R.near_play x, R.mem hx, R.h hx, R.v hx⟩

variable {R}

lemma Imits.near (h : R.Imits x u) : R.Near x u := h.close

lemma Imits.mix (h : R.Imits x u) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i => ((F i).mix a b (u i) - (a * R.ch i + b * R.cv i)) / R.r i ^ 2)
      U.f (𝓝 (D.mix a b x)) := by
  rw [D.mix_apply ha hb]
  refine ((h.h.const_mul a).add (h.v.const_mul b)).congr fun i => ?_
  rw [(F i).mix_apply ha hb]
  ring

variable [CompleteSpace X] [CAT0 X] [∀ i, CompleteSpace (Y i)] [∀ i, CAT0 (Y i)]

namespace Near

private lemma M (h : R.Near x u)
    {f : Concave X} {g : ∀ i, Concave (Y i)} {c : I → ℝ}
    (hl : ∀ t, 0 < t →
      Tendsto (fun i => ((g i).M t (R.play i x) - c i) / R.r i ^ 2) U.f (𝓝 (f.M t x)))
    {t} (ht : 0 < t) :
    Tendsto (fun i => ((g i).M t (u i) - c i) / R.r i ^ 2) U.f (𝓝 (f.M t x)) := by
  have cont := f.tendsto_M ht tendsto_id (tendsto_const_nhds (x := x))
  have err (s : ℝ) := (h.pow 2).div_const (2*s)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have lc : ∀ᶠ s in 𝓝[<] t, y < f.M s x ∧ 0 < s :=
      ((cont.eventually (lt_mem_nhds hy)).and (lt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,⟨hy',hs⟩,hst : s < t⟩ := (lc.and self_mem_nhdsWithin).exists
    have lo := (hl s hs).sub (err (t-s))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at lo
    filter_upwards [lo.eventually (lt_mem_nhds hy')] with i hi
    apply lt_of_lt_of_le hi
    have cmp := (g i).M_step hs (sub_pos.mpr hst) (u i) (R.play i x)
    rw [add_sub_cancel] at cmp
    rw [d, div_pow, div_right_comm _ (_ ^ 2), ← sub_div, sub_right_comm]
    exact div_le_div_of_nonneg_right (sub_le_sub_right cmp _) (sq_nonneg _)
  · intro y hy
    have lc : ∀ᶠ s in 𝓝[>] t, f.M s x < y :=
      (cont.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,hy',hst : t < s⟩ := (lc.and self_mem_nhdsWithin).exists
    have hi := (hl s (ht.trans hst)).add (err (s-t))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hi
    filter_upwards [hi.eventually (gt_mem_nhds hy')] with i hi
    apply lt_of_le_of_lt _ hi
    have cmp := (g i).M_step ht (sub_pos.mpr hst) (R.play i x) (u i)
    rw [add_sub_cancel, dist_comm] at cmp
    rw [← sub_le_iff_le_add, d, div_pow, div_right_comm _ (_ ^ 2), ← sub_div, sub_right_comm]
    exact div_le_div_of_nonneg_right (sub_le_sub_right cmp _) (sq_nonneg _)

lemma mixM (h : R.Near x u) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i => (((F i).mix a b).M 1 (u i) - (a * R.ch i + b * R.cv i)) / R.r i ^ 2)
      U.f (𝓝 ((D.mix a b).M 1 x)) :=
  h.M (fun _ ht => R.mixM_all ha hb x ht) zero_lt_one

lemma surplus (h : R.Near x u) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i => (F i).surplus a b (u i) / R.r i ^ 2) U.f (𝓝 (D.surplus a b x)) := by
  have hh := h.M (fun _ ht => R.hM ht x) ha
  have hv := h.M (fun _ ht => R.vM ht x) hb
  exact (((h.mixM ha hb).sub (hh.const_mul a)).sub (hv.const_mul b)).congr fun i => by
    rw [DegreePair.surplus]; ring

lemma tendsto_above (h : R.Near x u) (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Tendsto (fun i => above (F i) (R.r i ^ 2 * c) a b (u i) / R.r i ^ 2)
      U.f (𝓝 (above D c a b x)) :=
  (((h.surplus ha hb).div_const _).sub_const c).congr fun i => by
    rw [above, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero _ (R.pos i).ne'), div_right_comm]

lemma tendsto_miss (h : R.Near x u) (hy : R.Imits y v) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i => miss (F i) a b (u i) (v i) / R.r i ^ 2)
      U.f (𝓝 (miss D a b x y)) :=
  (((h.mixM ha hb).sub (hy.mix ha hb)).add (((h.sep hy.near).pow 2).div_const 2)).congr
    fun i => by rw [miss, d]; ring

lemma tendsto_rad (h : R.Near x u) (hy : R.Imits y v)
    (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Tendsto (fun i => rad (F i) (R.r i ^ 2 * c) a b (u i) (v i) / R.r i ^ 2)
      U.f (𝓝 (rad D c a b x y)) := by
  have hm := h.tendsto_miss hy ha hb
  refine ((hm.const_mul 4).mul ((h.tendsto_above ha hb c).add (hm.div_const _))).sqrt.congr
    fun i => ?_
  rw [rad]
  rw [show ∀ A : ℝ, Real.sqrt A / R.r i ^ 2 = Real.sqrt (A / (R.r i ^ 2) ^ 2)
    by intro A; rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]]
  congr 1
  ring

end Near
end Replay
end OAI.NumberTheory.Langlands.BlochKato.HS
