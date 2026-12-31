module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ResidueTube.Tube

/-!
# Cheapening the tube
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace ResidueTube

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

def ask (v u : Plane) (T δ : ℝ) (q : Plane) :=
  ⟪v,q⟫⁺ + ⟪δ • u,q⟫⁺ + δ*(T+δ)

lemma continuous_ask (v u : Plane) (T δ : ℝ) :
    Continuous (ask v u T δ) := by unfold ask; fun_prop

lemma tendsto_ask (v u : Plane) (T : ℝ) (q : Plane) :
    Tendsto (fun δ => ask v u T δ q) (𝓝[>] 0) (𝓝 ⟪v,q⟫⁺) := by
  have hc : Continuous (fun δ => ask v u T δ q) := by unfold ask; fun_prop
  simpa [ask] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))

lemma ask_le (v u : Plane) {T δ : ℝ} (hT : 0 < T)
    (hδ : δ ∈ Set.Ioo (0:ℝ) 1) (q) :
    ask v u T δ q ≤ ask v u T 1 q := by
  unfold ask; rw [one_smul]
  have h := smul_le_pos (c := δ) ⟨hδ.1.le,hδ.2.le⟩ u q
  exact add_le_add (add_le_add le_rfl (max_le h (posPart_nonneg _)))
    (mul_le_mul hδ.2.le (add_le_add le_rfl hδ.2.le) (add_pos hT hδ.1).le zero_le_one)

private lemma slabOpen (u : Plane) (b c : ℝ) : IsOpen (slab u b c) :=
  isOpen_Ioo.preimage (show Continuous (fun q => |⟪u,q⟫|) by fun_prop)

variable [VerticalSystem]
variable {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N]
variable [Finite X] [Finite L] [Nonempty L]
variable (w : Window p N) {S : w.State L} {x : L → X} {t : ℝ}

section Buy

variable [TestAPI]

/-- Low-cost purchases of the ask on variable regions, known to the extent
needed in the limit (or disappearing). -/
private lemma cheap_ask
    (hx : w.Held S (0,t) x)
    (a : Apt N) {r : Reading p X} (hr : r.Valid) (hw : r.weight = 1)
    (v u : Plane) {T : ℝ} (hT : 0 < T)
    (hint : ∀ r b : ℝ, 0 < r → IntegrableOn (ask v u T 1) (slab u r b) (Λ Plane))
    (D : ℝ → Set Plane) (hD : ∀ δ, IsOpen (D δ))
    {c d : ℝ} (hc : 0 < c)
    (hsub : ∀ᶠ δ in 𝓝[>] (0:ℝ), D δ ⊆ slab u c d)
    (hlim : ∀ᵐ q ∂Λ Plane,
      (∀ᶠ δ in 𝓝[>] (0:ℝ), q ∉ D δ) ∨
      ((∀ᶠ δ in 𝓝[>] (0:ℝ), q ∈ D δ) ∧
        ENNReal.ofReal ⟪v,q⟫ ≤ (w.spectrum S).profile a t x r q)) :
    ∀ᶠ z in w.cheap S (𝓝[>] (0:ℝ)), ∀ q ∈ D z.1,
      ENNReal.ofReal (ask v u T z.1 q) ≤ (w.spectrum z.2).profile a t x r q := by
  let f δ := (D δ).indicator (ask v u T δ)
  have hf (δ) : IsDepth (f δ) := (.of_continuous (continuous_ask ..) : IsDepth _).indicator (hD δ)
  have hi := (hint c d hc).integrable_indicator (slabOpen u c d).measurableSet
  have h : ∀ᶠ z in w.cheap S (𝓝[>] (0:ℝ)), ∀ q, q ≠ 0 →
      ENNReal.ofReal (f z.1 q) ≤ (w.spectrum z.2).profile a t x r q := by
    apply w.cheap_profile hx a hr hw hf hi
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hsub] with δ hδ hD q
      by_cases hq : q ∈ D δ
      · simpa [f,hq,hD hq] using ask_le v u hT hδ q
      · simp only [f, Set.indicator_of_notMem hq]
        exact Set.indicator_nonneg (by intro i _; unfold ask; positivity) q
    · filter_upwards [hlim] with q hq
      rcases hq with hn|⟨hm,h⟩
      · exact ⟨0,tendsto_const_nhds.congr' (hn.mono fun _ hn => (Set.indicator_of_notMem hn _).symm),
          by simp⟩
      · exact ⟨_,(tendsto_ask v u T q).congr'
          (hm.mono fun _ hm => (Set.indicator_of_mem hm _).symm), by rw [depth_ofReal_posPart]; exact h⟩
  filter_upwards [h,w.cheap_param hsub S] with z hz hsub q hq
  have hq₀ : q ≠ 0 := by
    rintro rfl
    have h' := hc.trans (hsub hq).1
    simp at h'
  simpa only [f, Set.indicator_of_mem hq] using hz q hq₀

variable {v u : Plane} {T : ℝ} {a : Apt N}

private lemma cheap_shell
    (hx : w.Held S (0,t) x)
    (y : X → unitBall (Cp p))
    {r} (hr : 0 < r) (hT : 0 < T)
    (hint : ∀ r b : ℝ, 0 < r → IntegrableOn (ask v u T 1) (slab u r b) (Λ Plane))
    (hae : ∀ c : ℝ, ∀ᵐ q ∂Λ Plane, |⟪u,q⟫| ≠ c)
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u r T → ENNReal.ofReal ⟪v,q⟫ ≤
      (w.spectrum S).profile a t x (.physical y) q) :
    ∀ᶠ z in w.cheap S (𝓝[>] (0:ℝ)), ∀ q ∈ slab u (r-2*z.1) (T+z.1),
      ENNReal.ofReal (ask v u T z.1 q) ≤
        (w.spectrum z.2).profile a t x (.physical y) q := by
  apply cheap_ask w hx a (Reading.valid_physical y) rfl v u hT hint (fun δ => slab u (r-2*δ) (T+δ))
    (fun _ => slabOpen _ _ _) (c := r/2) (d := T+1) (half_pos hr)
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < r/4 by positivity), Ioo_mem_nhdsGT zero_lt_one]
      with δ hδ h₁ q hq
    exact ⟨by linarith only [hδ.2,hq.1], by linarith only [h₁.2,hq.2]⟩
  · filter_upwards [hae r, hae T, h] with q hr' ht' hq
    rcases lt_or_gt_of_ne hr' with hℓ|hℓ
    · left
      filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hℓ))] with δ hδ hm
      linarith only [hm.1,hδ.2]
    rcases lt_or_gt_of_ne ht' with hu|hu
    · right
      refine ⟨?_, hq ⟨hℓ,hu⟩⟩
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact ⟨by linarith only [hℓ,hδ], by linarith only [hu,hδ]⟩
    · left
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu)] with δ hδ hm
      linarith only [hm.2,hδ.2]

private lemma cheap_tail
    (hx : w.Held S (0,t) x) (a : Apt N) (hT : 0 < T)
    (hint : ∀ r b : ℝ, 0 < r → IntegrableOn (ask v u T 1) (slab u r b) (Λ Plane)) :
    ∀ᶠ z in w.cheap S (𝓝[>] (0:ℝ)), ∀ i, ∀ q ∈ slab u (T/p) T ∩ {q | 1 < z.1 * ⟪v,q⟫},
      ENNReal.ofReal (ask v u T z.1 q) ≤
        (w.spectrum z.2).profile a t x (lamp p i) q := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [eventually_all]
  intro i
  refine cheap_ask w hx a (r := lamp p i) (Reading.valid_digit ..)
    (Nat.cast_one (R := ℝ)) v u hT hint (fun δ => slab u (T/p) T ∩ {q | 1 < δ * ⟪v,q⟫})
    (fun _ => (slabOpen u (T/p) T).inter (isOpen_lt continuous_const (by fun_prop)))
    (div_pos hT hp) (Eventually.of_forall fun _ => Set.inter_subset_left) ?_
  refine Eventually.of_forall fun q => .inl ?_
  have hl : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ * ⟪v,q⟫ < 1 := by
    apply (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const ⟪v,q⟫)).eventually (p := (· < 1))
    exact gt_mem_nhds (by simp)
  exact hl.mono fun _ hδ hm => hδ.not_ge (show (1:ℝ) < _ from hm.2).le

end Buy

variable [SaveAPI] [DigitLaws]

/-- Activation given spectral integral and coefficient lifts. -/
lemma cheap_advance
    (hx : w.Held S (0,t) x)
    {a : Apt N} {v u : Plane} (hu : u ≠ 0)
    {C : Type} [Finite C] {side : X → C}
    (hside : w.Held S (a.atTime t v) (side ∘ x))
    {j : X → AinfC p} {y : X → unitBall (Cp p)}
    (hjy : ∀ i, Ainf.theta p (Cp p) (j i) = y i)
    {M : ℕ} (hM : 1 ≤ M)
    (hcard : ∀ c, Nat.card {i // side i = c} ≤ M)
    (hsep : ∀ i k, side i = side k → i ≠ k → IsUnit (j i - j k))
    {r T : ℝ} (hr : 0 < r) (hT : 0 < T) (he : (M : ℝ)*r ≤ T)
    (hint : ∀ r b : ℝ, 0 < r → IntegrableOn (ask v u T 1) (slab u r b) (Λ Plane))
    (hae : ∀ c : ℝ, ∀ᵐ q ∂Λ Plane, |⟪u,q⟫| ≠ c)
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u r T → ENNReal.ofReal ⟪v,q⟫ ≤
      (w.spectrum S).profile a t x (.physical y) q) :
    w.Held S (a.atTime t v) x := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let l := 𝓝[>] (0:ℝ)
  have hx₀ : w.Held S (a.atTime t 0) x := by simpa [Apt.atTime]
  have hδ : Tendsto (fun δ : ℝ => δ • u) l (𝓝 0) := by
    simpa only [zero_smul] using
      (show Tendsto (fun δ : ℝ => δ • u) l (𝓝 ((0:ℝ) • u)) from
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul tendsto_const_nhds)
  have hb : ∀ᶠ δ in l, δ*T + δ^2 < Real.log p := by
    have hl : Tendsto (fun δ : ℝ => δ*T + δ^2) l (𝓝 ((0:ℝ)*T + 0^2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.mul_const T).add (tendsto_id.pow 2))
    exact hl.eventually (gt_mem_nhds (by simpa using Real.log_pos hp))
  have book (z : ℝ → Plane) (hz : Tendsto z l (𝓝 0)) :
      ∀ᶠ i in w.cheap S l, w.Held i.2 (a.atTime t (z i.1)) (side ∘ x) ∧
        w.Held i.2 (a.atTime t (v+z i.1)) (side ∘ x) :=
    (w.cheap_held (show w.Held S (a.atTime t 0) (side ∘ x) from Bits.comp hx₀ side) hz).and
      (w.cheap_held hside (v := fun δ => v+z δ) (by simpa using hz.const_add v))

  have hxcheap : ∀ᶠ z in w.cheap S l, w.Held z.2 (0,t) x := by
    simpa only [show a.atTime t 0 = (0,t) by simp [Apt.atTime]] using
      w.cheap_held (l := l) hx₀ tendsto_const_nhds
  apply w.held_of_cheap (l := l)
  filter_upwards [
    w.cheap_param (show ∀ᶠ δ in l, δ ∈ Set.Ioo 0 r from Ioo_mem_nhdsGT hr) S,
    w.cheap_param hb S, hxcheap, w.cheap_held hx₀ hδ,
    book (fun δ => -(δ • u)) (by simpa using hδ.neg),
    book (fun δ => δ • u + δ • u) (by simpa using hδ.add hδ),
    cheap_shell w hx y hr hT hint hae h, cheap_tail w hx a hT hint]
  rintro ⟨δ,S'⟩ ⟨hδ,hδr⟩ hb hx hj hm hp hs ht
  dsimp only at hδ hδr hb hx hj hm hp hs ht ⊢
  have heq : δ*T + δ^2 = δ*(T+δ) := by ring
  have absEq (q : Plane) : |⟪δ • u,q⟫| = δ * |⟪u,q⟫| := by
    rw [real_inner_smul_left, abs_mul, abs_of_pos hδ]
  refine advance w hx (smul_ne_zero hδ.ne' hu) hj ?_ hjy hcard hsep
    (mul_pos hδ (sub_pos.mpr hδr)) (pow_pos hδ 2) (mul_pos hδ hT) ?_ hb.le ?_
    (one_div_pos.mpr hδ) ?_
  · rintro _ (rfl|rfl)
    · exact hm
    · exact hp
  · have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
    linarith only [mul_le_mul_of_nonneg_left he hδ.le,
      mul_le_mul_of_nonneg_right hm' (sq_nonneg δ)]
  · intro q hq hq'
    rw [heq] at hq' ⊢
    rw [absEq] at hq hq'
    exact hs q ⟨(show r-2*δ < r-δ by linarith only [hδ]).trans_le
      ((mul_le_mul_iff_right₀ hδ).mp hq), (mul_lt_mul_iff_right₀ hδ).mp hq'⟩
  · intro i q hq hbq
    change |⟪δ • u,q⟫| ∈ Set.Ioo (δ*T/p) (δ*T) at hq
    rw [absEq, mul_div_assoc] at hq
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (mul_pos hδ (add_pos hT hδ)).le)).trans (ht i q ⟨
        ⟨(mul_lt_mul_iff_right₀ hδ).mp hq.1,(mul_lt_mul_iff_right₀ hδ).mp hq.2⟩,
        (div_lt_iff₀' hδ).mp hbq⟩)

end ResidueTube
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
