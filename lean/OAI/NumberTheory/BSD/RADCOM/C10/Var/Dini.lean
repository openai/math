module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A secant argument for pointwise limits
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk
open Filter Set Topology

/-- Upper right slope bound. -/
def Upper (f : ℝ → ℝ) (t c : ℝ) : Prop :=
  ∀ b > c, ∀ᶠ h in 𝓝[>] (0 : ℝ), f (t+h) - f t ≤ h*b

namespace Upper
variable {f g : ℝ → ℝ} {t c d a : ℝ}

lemma mono (hf : Upper f t c) (h : c ≤ d) : Upper f t d :=
  fun b hb => hf b (h.trans_lt hb)

/-- Use a bound at zero for a shifted function. -/
lemma shift (hf : Upper f 0 c) (he : ∀ x, 0 ≤ x → f x = g (t + x)) :
    Upper g t c := by
  intro b hb
  filter_upwards [hf b hb, self_mem_nhdsWithin] with x h (hx : 0 < x)
  rwa [zero_add, he _ hx.le, he _ le_rfl, add_zero] at h

lemma mul (hf : Upper f t c) (ha : 0 < a) : Upper (fun x => a * f x) t (a*c) := by
  intro b hb
  filter_upwards [hf (b/a) ((lt_div_iff₀' ha).mpr hb)] with x h
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  field_simp

lemma le (hf : Upper f t c) (hd : HasDerivAt f d t) : d ≤ c := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb =>
    le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [hf b hb, self_mem_nhdsWithin] with x h (hx : 0 < x)
  exact (inv_mul_le_iff₀ hx).mpr h

lemma slope (hf : Upper f t c) {b} (hb : c < b) :
    ∀ᶠ x in 𝓝[>] t, slope f t x < b := by
  obtain ⟨b', h', h'b⟩ := exists_between hb
  have ht : Tendsto (fun x => x - t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hm : (𝓝[>] t) ≤ 𝓝 t := nhdsWithin_le_nhds
    exact ⟨by simpa using ((tendsto_id'.mpr hm).sub_const t),
      (eventually_mem_nhdsWithin).mono fun x (h : t < x) => sub_pos.mpr h⟩
  filter_upwards [ht.eventually (hf b' h'), self_mem_nhdsWithin] with x h hx
  rw [add_sub_cancel] at h
  rw [slope_def_field]
  exact ((div_le_iff₀' (sub_pos.mpr hx)).mpr h).trans_lt h'b

lemma segment (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t))
    (h : ∀ x ∈ Icc 0 t, Upper f x c) :
    f t - f 0 ≤ t*c := by
  let B := fun x => f 0 + x*c
  suffices h : f t ≤ B t by linarith [show B t = f 0 + t*c from rfl]
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := fun _ => c) hf
    (by simp [B]) (by unfold B; fun_prop) ?_ ?_ (right_mem_Icc.mpr ht)
  · exact fun x _ => HasDerivAt.hasDerivWithinAt
      (by simpa [B] using ((hasDerivAt_id' x).mul_const c).const_add (f 0))
  · exact fun x hx _ hr => ((h x (Ico_subset_Icc_self hx)).slope hr).frequently

end Upper


variable {J : Type*} [Fintype J]

/-- On the ray, the distinguished function f (and auxiliary g's)
decrease; f has an upper slope bound involving the tuple. -/
structure Decay (b k : ℝ) (w : J → ℝ) (f : ℝ → ℝ) (g : J → ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici 0)
  anti : AntitoneOn f (Ici 0)
  aux (j) : AntitoneOn (g j) (Ici 0)
  upper (x) : 0 ≤ x → Upper f x (b - k * f x + ∑ j, w j * (f x - g j x))

namespace Decay

variable {b k : ℝ} {w : J → ℝ} {f : ℝ → ℝ} {g : J → ℝ → ℝ}

lemma secant (h : Decay b k w f g) (hw : ∀ j, 0 ≤ w j) {t} (ht : 0 ≤ t) :
    f t - f 0 ≤ t * (b - min (k * f 0) (k * f t) + ∑ j, w j * (f 0 - g j t)) := by
  refine Upper.segment ht (h.cont.mono Icc_subset_Ici_self) fun x hx => (h.upper x hx.1).mono ?_
  have hx0 := h.anti self_mem_Ici hx.1 hx.1
  have hxt := h.anti hx.1 ht hx.2
  refine add_le_add (sub_le_sub_left ?_ _) (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub hx0 (h.aux j hx.1 ht hx.2)) (hw j))
  rcases le_total k 0 with hk|hk
  · exact (min_le_left ..).trans (mul_le_mul_of_nonpos_left hx0 hk)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonneg_left hxt hk)

/-- The upper bound passes to a pointwise limit wherever the auxiliaries
are continuous. -/
lemma limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} {G : ι → J → ℝ → ℝ}
    (h : ∀ᶠ i in l, Decay b k w (F i) (G i)) (hw : ∀ j, 0 ≤ w j)
    (hf : ∀ x, 0 ≤ x → Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hg : ∀ j x, 0 ≤ x → Tendsto (fun i => G i j x) l (𝓝 (g j x)))
    {d} (hd : HasDerivAt f d 0) (hc : ∀ j, ContinuousAt (g j) 0) :
    d ≤ b - k * f 0 + ∑ j, w j * (f 0 - g j 0) := by
  rw [← min_self (k * f 0)]
  have ht : ContinuousAt
      (fun x => b - min (k * f 0) (k * f x) + ∑ j, w j * (f 0 - g j x)) 0 := by
    have := hd.continuousAt
    fun_prop
  refine le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right
    (ht.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
  rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht']
  have h0 := hf 0 le_rfl
  have h1 := hf t ht'.le
  exact le_of_tendsto_of_tendsto (h1.sub h0) (tendsto_const_nhds.mul
    ((tendsto_const_nhds.sub ((h0.const_mul k).min (h1.const_mul k))).add
      (tendsto_finsetSum _ fun j _ => (h0.sub (hg j t ht'.le)).const_mul _)))
    (h.mono fun _ hi => hi.secant hw ht'.le)

end Decay
end OAI.NumberTheory.BSD.RADCOM.C10.Walk
