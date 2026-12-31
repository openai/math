module

public import OAI.Analysis.NormEstimates.Absorption
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.BasicAlgebra
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Envelope tests: calculus

* Differentiation (`Weak.diff`) has test cost equal to scanner speed.
  (Supply a pointwise bound independently.)
* Inverse differentiation (`Weak.center`) has no loss at all:
  the tests can see a primitive up to a constant of integration.
* Band bounds close under primitives. For differentiation we instead
  take smooth approximations (`Band.approx`).
* Picard and substitution rules for band estimates.

The frequency estimates use integration by parts: a derivative falling
on an envelope rather than a nonconstant carrier saves a strict factor;
many such terms can be absorbed. Integral identities only require Col
near-internality (NIOn) and modest differentiability on the closed span.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear

open Analysis.AsymptoticField Set Real
open scoped Topology

variable [Scale]

variable {W : Window} {m n : ℝ} {φ ψ : 𝓡 → 𝓡}
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [ModelVectorSpace X X₀] {f g : 𝓡 → X}

/-! ## Carriers -/

theorem ccos_shift (x : 𝓡) : ccos (x + cpi / 2) = -csin x := by
  have : fixed (Real.pi / 2) = cpi / 2 := by
    simp [cpi, fixed_div, fixed_ofNat]
  simp [← this, ccos_add, ccos_fixed, csin_fixed]

namespace Window

variable (W : Window)

/-- Carrier frequency. -/
def freq (k : ℤ) : 𝓡 := k / 2 * W.Ω

theorem norm_freq {k : ℤ} (hk : k ≠ 0) : ‖W.freq k‖ = exp W.ω := by
  rw [freq, norm_mul, norm_div, norm_intCast_col hk, norm_ofNat_col, div_one, one_mul, W.norm_Ω]

theorem norm_freq_le (k : ℤ) : ‖W.freq k‖ ≤ exp W.ω := by
  by_cases h : k = 0
  · subst k; simp [freq, (Real.exp_pos _).le]
  exact (W.norm_freq h).le

theorem carrier_shift (k : ℤ) (r t : 𝓡) :
    W.carrier k (r + cpi / 2) t = -csin (W.freq k * t + r) := by
  rw [carrier, ← add_assoc, ccos_shift]; rfl

theorem carrier_deriv (k : ℤ) (r t : 𝓡) :
    HasDerivAt (W.carrier k r) (W.freq k * W.carrier k (r + cpi / 2) t) t := by
  rw [carrier_shift, mul_comm]
  exact (hasDerivAt_ccos _).comp t ((hasDerivAt_const_mul _).add_const _)

/-- Envelope derivative cost. -/
def rate : ℝ := exp (4/5 * W.ω)

theorem rate_pos : 0 < W.rate := exp_pos _
theorem one_lt_rate : 1 < W.rate := by unfold rate; trop [lin% W.ω_pos]
theorem rate_lt : W.rate < exp W.ω := by unfold rate; trop [lin% W.ω_pos]
theorem ratio_lt : W.rate / exp W.ω < 1 := (div_lt_one (exp_pos _)).mpr W.rate_lt

end Window

/-! ## Differentiating and translating envelopes -/

/-- Global time derivative. -/
abbrev dt (f : 𝓡 → X) : 𝓡 → X := dirDerivWithin univ 1 f

omit [ModelVectorSpace X X₀] in
theorem dt_spec (hf : Regular f) (t : 𝓡) : HasDerivAt f (dt f t) t :=
  hasDerivAt_dirDerivWithin hf.atPoint.diff

omit [ModelVectorSpace X X₀] in
theorem dt_regular (hf : Regular f) : Regular (dt f) := hf.gcd _

private theorem jet_dt {t : 𝓡} (h : JetBound W.dirs φ t m) :
    JetBound W.dirs (dt φ) t (W.rate * m) := by
  rw [mul_comm]
  refine h.dirDerivWithin_of_cost 1 W.rate_pos fun c hc => ?_
  change ‖c • (1 : 𝓡)‖ ≤ exp _
  unfold Window.rate at hc
  trop [hc]

theorem Slow.diff (h : Slow W φ m) : Slow W (dt φ) (W.rate * m) :=
  ⟨dt_regular h.reg, fun t ht => jet_dt (h.jet t ht)⟩

theorem Slow.mod_deriv (h : Slow W φ m) (k : ℤ) (r t : 𝓡) :
    HasDerivAt (W.modulate k r φ)
      (W.modulate k r (dt φ) t + W.freq k * W.modulate k (r + cpi / 2) φ t) t := by
  unfold Window.modulate
  rw [mul_left_comm (W.freq k)]
  exact (dt_spec h.reg t).mul (W.carrier_deriv k r t)

namespace Bump

theorem zero_near (h : Bump W φ m) (t : 𝓡) (ht : t ∉ W.core) :
    Filter.EventuallyEq (𝓝 t) φ (fun _ => 0) :=
  Filter.mem_of_superset (Metric.ball_mem_nhds _ W.margin_pos) (fun _ hu =>
    h.supp _ (Window.not_core_near ht hu))

theorem jet_global (h : Bump W φ m) (t : 𝓡) : JetBound W.dirs φ t m := by
  by_cases ht : t ∈ W.core
  · exact h.jet _ ht.1
  exact ((JetBound.const 0).mono (by rw [norm_zero]; exact h.nonneg)).congr (h.zero_near _ ht)

theorem diff (h : Bump W φ m) : Bump W (dt φ) (W.rate * m) :=
  ⟨h.toSlow.diff, fun _ ht => (dirDerivWithin_congr_near (h.zero_near _ ht) 1).trans
    (dirDerivWithin_const ..)⟩

/-- Cost of translating a test envelope by a small shift. -/
theorem shift_sub (h : Bump W φ m) {y : 𝓡} (hy : ‖y‖ < W.margin) :
    Bump W (fun t => φ (t + y) - φ t) (‖y‖ * (W.rate * m)) := by
  simp only [add_comm _ y]
  have hr : Regular (fun t => φ (y + t)) := h.reg.after (.add (.const _) .id)
  refine ⟨⟨hr.sub h.reg, fun t _ => ⟨(hr.sub h.reg).atPoint, fun vs hv => ?_⟩⟩, ?_⟩
  · rw [hr.gcdr.cds_sub h.reg.gcdr, h.reg.gcdr.cds_after_const_add]
    have f := h.reg.cds uniqueDiffOn_univ vs
    simpa using (f.ni.onSet (S := uIcc t (y + t))).norm_sub_le'
      (fun z _ => (dt_spec f z).hasDerivWithinAt)
      (fun z _ => (jet_dt ((h.jet_global z).cds vs hv)).norm)
  intro t ht
  have e : dist (y + t) t < W.margin := by simpa [dist_eq_norm] using hy
  rw [h.supp _ (Window.not_core_near ht e), h.supp _ ht, sub_self]

theorem sub (h : Bump W φ m) (h' : Bump W ψ n) :
    Bump W (fun t => φ t - ψ t) (max m n) where
  toSlow := h.toSlow.sub h'.toSlow
  supp t ht := by rw [h.supp _ ht, h'.supp _ ht, sub_self]

theorem ni (h : Bump W φ m) {S : Set 𝓡} : NearlyInternalOn φ S := h.reg.ni.onSet

end Bump

/-! ## Integrating envelopes and preparing bumps -/

theorem Slow.primitive (h : Slow W φ m) :
    Slow W (fun t => intervalIntegral W.a t φ) m ∧ dt (fun t => intervalIntegral W.a t φ) = φ := by
  let θ := fun t => intervalIntegral W.a t φ
  have hr : Regular θ := regular_intervalIntegral_right h.reg _
  have hd t : HasDerivAt θ (φ t) t := hasDerivAt_intervalIntegral h.reg.ni _ _
  refine ⟨⟨hr, fun t ht => ?_⟩, funext fun t => dirDerivWithin_of_hasDerivAt (hd t)⟩
  apply JetBound.of_deriv hr.atPoint (h.jet _ ht) (Filter.Eventually.of_forall hd)
  · exact W.int_le W.left_mem ht h.reg.ni.onSet h.norm
  · exact fun v hv => mul_le_of_le_one_left h.nonneg (W.norm_dir hv)

/-- With zero mass, a primitive is again a bump. -/
theorem Bump.primitive (h : Bump W φ m) (hm : intervalIntegral W.a W.b φ = 0) :
    ∃ θ, Bump W θ m ∧ dt θ = φ := by
  let θ := fun t => intervalIntegral W.a t φ
  obtain ⟨hs, hd⟩ := h.toSlow.primitive
  refine ⟨θ, ⟨hs, ?_⟩, hd⟩
  intro t ht
  have aux (s : 𝓡) (hs : ∀ u ∈ uIcc s t, u ∉ W.core) : intervalIntegral s t φ = 0 :=
    intervalIntegral_eq_zero_of_uIcc fun u hu => h.supp u (hs u hu)
  rw [W.core_iff, not_and_or] at ht
  rcases ht with ht | ht
  · refine aux W.a (fun u hu hc => ht ?_)
    have e := (W.core_iff.mp hc).1
    have hut : u ≤ t := (le_max_iff.mp hu.2).resolve_left (sub_pos.mp e.1).not_ge
    exact e.mono (sub_le_sub_right hut _)
  unfold θ
  rw [← intervalIntegral_add_adjacent (b := W.b) h.ni h.ni, hm, zero_add]
  refine aux W.b (fun u hu hc => ht ?_)
  have e := (W.core_iff.mp hc).2
  have hut : t ≤ u := (min_le_iff.mp hu.1).resolve_left (sub_pos.mp e.1).not_ge
  exact e.mono (sub_le_sub_left hut _)

/-- Split a bump into a multiple of a chosen mass-one bump
and a time derivative. -/
theorem Bump.split (p : Bump W φ 1) (mass : intervalIntegral W.a W.b φ = 1) (q : Bump W ψ 1) :
    let c := intervalIntegral W.a W.b ψ
    ‖c‖ ≤ 1 ∧ Bump W (fun t => c * φ t) 1 ∧
      ∃ θ, Bump W θ 1 ∧ dt θ = fun t => ψ t - c * φ t := by
  intro c
  have hc : ‖c‖ ≤ 1 := W.int_le W.left_mem W.right_mem q.ni q.norm
  have b : Bump W (fun t => c * φ t) 1 := by
    simpa only [mul_comm, one_mul] using p.mul ((Slow.const c).mono hc)
  refine ⟨hc, b, ((q.sub b).mono (max_le le_rfl le_rfl)).primitive ?_⟩
  rw [intervalIntegral_sub q.ni b.ni, intervalIntegral_const_mul p.ni, mass, mul_one]
  exact sub_self c

/-- A mass-one test bump. -/
theorem Window.mass (W : Window) : ∃ ψ, Bump W ψ 1 ∧ intervalIntegral W.a W.b ψ = 1 := by
  let r := (W.b - W.a) / 3
  have hr : 0 < r := div_pos (sub_pos.mpr W.lt) (by norm_num)
  have rn : ‖r‖ = 1 := by unfold r; rw [norm_div, W.length, norm_ofNat_col, div_one]
  -- Speed profile of a unit step through the middle third.
  let s := W.a + r
  have lo : W.a ≤ s := le_add_of_nonneg_right hr.le
  have gap : W.b - (s + r) = r := by dsimp [s, r]; ring
  have hi : s + r ≤ W.b := sub_nonneg.mp (gap.symm ▸ hr.le)
  have far : W.Far r := ⟨hr, W.margin_lt_one.le.trans_eq rn.symm⟩
  have reg := cramp.reg s r
  refine ⟨_, ⟨⟨dt_regular reg, fun t _ => ?_⟩, fun t ht => ?_⟩, ?_⟩
  · exact ((cramp.jetNorm rn.ge).cd (show ‖(1 : 𝓡)‖ ≤ 1 from norm_one.le)).mono_set
      fun _ hv => W.norm_dir hv
  · suffices ∃ c, Filter.EventuallyEq (𝓝 t) (cramp s r) (fun _ => c) from
      let ⟨_, e⟩ := this
      (dirDerivWithin_congr_near e 1).trans (dirDerivWithin_const ..)
    rcases lt_or_ge t s with l | l
    · exact ⟨0, (gt_mem_nhds l).mono fun _ h => cramp.left hr h.le⟩
    rcases lt_or_ge (s + r) t with u | u
    · exact ⟨1, (lt_mem_nhds u).mono fun _ h => cramp.right hr h.le⟩
    exact (ht (W.core_iff.mpr ⟨far.mono (le_sub_iff_add_le'.mpr l),
      far.mono (gap.symm.trans_le (sub_le_sub_left u _))⟩)).elim
  · rw [intervalIntegral_eq_sub reg.ni.onSet
      (fun t _ => (dt_spec reg t).hasDerivWithinAt),
      cramp.left hr lo, cramp.right hr hi, sub_zero]

/-! ## Differentiation and integration in the weak sense -/

/-- Time derivative within the span. -/
def Window.HasDt (W : Window) (f g : 𝓡 → X) : Prop :=
  ∀ t ∈ W.span, HasDerivWithinAt f (g t) W.span t

private theorem Window.parts (hn : NearlyInternalOn φ W.span) (supp : ∀ t, t ∉ W.core → φ t = 0)
    (hp : NearlyInternalOn ψ W.span) (hd : W.HasDt φ ψ)
    (hf : NearlyInternalOn f W.span) (hg : NearlyInternalOn g W.span) (hfg : W.HasDt f g) :
    W.pair φ g = -W.pair ψ f := by
  simp only [pair, intervalIntegral_parts hn hp hf hg hd hfg,
    supp _ W.core_left, supp _ W.core_right, zero_smul, sub_zero, zero_sub]

theorem Bump.parts (h : Bump W φ m)
    (hf : NearlyInternalOn f W.span) (hg : NearlyInternalOn g W.span) (hfg : W.HasDt f g) :
    W.pair φ g = -W.pair (dt φ) f :=
  Window.parts h.ni h.supp h.diff.ni (fun t _ => (dt_spec h.reg t).hasDerivWithinAt) hf hg hfg

private theorem mod_parts (h : Bump W φ m) (k : ℤ) (r : 𝓡)
    (hf : NearlyInternalOn f W.span) (hg : NearlyInternalOn g W.span) (hfg : W.HasDt f g) :
    W.pair (W.modulate k r φ) g =
      -(W.pair (W.modulate k r (dt φ)) f +
        W.freq k • W.pair (W.modulate k (r + cpi / 2) φ) f) := by
  have n₁ := h.diff.mod_ni k r
  have n₂ := h.mod_ni k (r + cpi / 2)
  have n₃ := (NearlyInternalOn.const (W.freq k)).mul n₂
  rw [Window.parts (h.mod_ni k r) (h.mod_supp _ _) (n₁.add n₃)
    (fun t _ => (h.mod_deriv k r t).hasDerivWithinAt) hf hg hfg,
    Window.add_pair n₁ n₃ hf, Window.smul_pair n₂ hf]

/-- Weak differentiation rule. The pointwise part of the weak bound on
the derivative is checked separately. -/
theorem Weak.diff (hf : Weak W f m) (hg : NearlyInternalOn g W.span) (hd : W.HasDt f g)
    (hb : ∀ t ∈ W.span, exp (-W.δ) * ‖g t‖ ≤ n)
    (hc : exp W.ω * m ≤ n) : Weak W g n := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  refine ⟨hg, hb, ?_⟩
  rintro _ ⟨φ, k, r, h, rfl⟩
  rw [mod_parts h k r hf.ni hg hd, norm_neg]
  trop [hf.test_mod h.diff k r, hf.test (h.modulate k (r + cpi / 2)), hc, W.norm_freq_le k,
    W.rate_pos, W.rate_lt, hf.nonneg]

omit [ModelVectorSpace X X₀] in
theorem Weak.price : AbsorptionTest (Weak W f) where
  mono := mono
  of_gt {a} h := ⟨(h _ (lt_add_one a)).ni,
    fun t ht => (AbsorptionTest.bound _).of_gt (fun b hb => (h b hb).bound t ht),
    fun _ hp => (AbsorptionTest.bound _).of_gt (fun b hb => (h b hb).test hp)⟩

theorem Weak.finite (hf : NearlyInternalOn f W.span) : ∃ p, Weak W f p :=
  let ⟨p, hp⟩ := hf.interval_bounded
  ⟨p, of_bound hf hp⟩

/-- Nonzero carrier: control a pairing with any primitive.
Integration by parts transfers the derivative to the modulated bump.
The term differentiating the envelope rather than the carrier can be
absorbed with factor `rate / exp ω`. -/
theorem Weak.high (hg : Weak W g m) (hf : NearlyInternalOn f W.span) (hd : W.HasDt f g)
    {k : ℤ} (hk : k ≠ 0) :
    ∀ n φ, Bump W φ n → ∀ r, ‖W.pair (W.modulate k r φ) f‖ ≤ n * m := by
  let P (p : ℝ) := ∀ n φ, Bump W φ n → ∀ r, ‖W.pair (W.modulate k r φ) f‖ ≤ n * p
  have h : AbsorptionTest P := .all fun n => .all fun φ => .all fun b => .all fun r =>
    (AbsorptionTest.bound _).scale b.nonneg
  obtain ⟨p, hp⟩ := Weak.finite hf
  refine h.absorb_max hg.nonneg W.ratio_lt ⟨p, fun _ _ b r => hp.test_mod b k r⟩ ?_
  intro x hx ih n φ b r
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  let s := r - cpi / 2
  have e := mod_parts b k s hf hg.ni hd
  rw [show s + cpi / 2 = r from sub_add_cancel .., ← neg_eq_iff_eq_neg, ← sub_eq_iff_eq_add'] at e
  apply le_of_mul_le_mul_left _ (exp_pos W.ω)
  conv_lhs => rw [← W.norm_freq hk, ← norm_smul, ← e]
  trop [hg.test_mod b k s, ih _ _ b.diff s, hg.nonneg, b.nonneg, hx, W.one_lt_rate]

/-- Full-window integration kills a nonzero frequency test. -/
theorem Window.kill (h : Bump W φ m) {k : ℤ} (hk : k ≠ 0) (r : 𝓡) :
    intervalIntegral W.a W.b (W.modulate k r φ) = 0 := by
  have a := Weak.zero.high (NearlyInternalOn.const (1 : 𝓡))
    (fun t _ => hasDerivWithinAt_const ..) hk _ _ h r
  rw [pair_const (h.mod_ni k r)] at a
  simpa using a

/-- Converse differentiation rule, fixing the constant by pairing with
a chosen mass-one bump (see `Window.mass`). -/
theorem Weak.center (hg : Weak W g m) (hf : NearlyInternalOn f W.span) (hd : W.HasDt f g)
    (hp : Bump W φ 1) (hm : intervalIntegral W.a W.b φ = 1) :
    Weak W (fun t => f t - W.pair φ f) m := by
  have n := hf.sub (NearlyInternalOn.const (W.pair φ f))
  refine ⟨n, fun t ht => ?_, ?_⟩
  · -- Pair the pointwise difference f t - f s, controlled by integrating g.
    rw [← le_div_iff₀' (exp_pos _)]
    rw [← one_smul 𝓡 (f t), ← hm, ← Window.pair_const hp.ni, ← Window.pair_sub hp.ni (.const _) hf]
    refine (of_bound ((NearlyInternalOn.const (f t)).sub hf) (fun s hs => ?_)).test hp.test
    have sub := uIcc_subset_uIcc hs ht
    rw [← intervalIntegral_eq_sub (hf.mono sub) (fun u hu => (hd u (sub hu)).mono sub)]
    exact W.int_le hs ht hg.ni (fun u hu => (le_div_iff₀' (exp_pos _)).mpr (hg.bound u hu))
  rintro _ ⟨η, k, r, b, rfl⟩
  by_cases hk : k ≠ 0
  · simpa using hg.high n (fun t ht => (hd t ht).sub_const _) hk _ _ b r
  -- Low carrier: subtract off the mass and move derivative to f.
  obtain rfl := not_ne_iff.mp hk
  have q : Bump W (W.modulate 0 r η) 1 := ⟨b.mod_low r, b.mod_supp 0 r⟩
  obtain ⟨_, v, θ, hθ, dθ⟩ := hp.split hm q
  have e := hθ.parts hf hg.ni hd
  rw [dθ, Window.sub_pair q.ni v.ni hf, Window.smul_pair hp.ni hf] at e
  rw [Window.pair_sub q.ni hf (.const _), Window.pair_const q.ni, ← norm_neg, ← e]
  exact hg.test hθ.test

/-! ## Approximation for differentiating band functions -/

/-- Smooth approximation to a band function, with band derivative control. -/
theorem Band.approx (h : Band W f m) :
    ∃ g, Regular g ∧ Band W g m ∧ Band W (dt g) (exp W.ω * m) ∧
      ∀ t ∈ W.span, ‖f t - g t‖ ≤ exp (-W.δ) * m := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have he := (Real.exp_pos W.ω).le
  have hd := (Real.exp_pos (-W.δ)).le
  induction h with
  | @atom φ h k r x =>
    have hr := (h.mod_regular k r).smul (.const x)
    refine ⟨_, hr, atom h k r x, ?_, fun _ _ => by simp only [sub_self, norm_zero]; positivity⟩
    have h' := ((h.diff.band_mod k r).add ((Band.const (W.freq k)).mul
      (h.band_mod k (r + cpi / 2)))).mono (n := exp W.ω) (by
        rw [mul_one, mul_one]
        exact max_le W.rate_lt.le (W.norm_freq_le k))
    exact (h'.smul (.const x)).congr fun t _ =>
      dirDerivWithin_of_hasDerivAt ((h.mod_deriv k r t).smul_const x)
  | tiny hf h =>
    have hn := (tiny hf h).nonneg
    refine ⟨_, .const 0, zero.mono hn, (zero.mono (mul_nonneg he hn)).congr (fun _ _ =>
      dirDerivWithin_const ..), fun t ht => by simpa using h t ht⟩
  | mono _ le ih =>
    obtain ⟨g, hr, hg, hg', hb⟩ := ih
    exact ⟨g, hr, hg.mono le, hg'.mono (mul_le_mul_of_nonneg_left le he), fun t ht =>
      (hb t ht).trans (mul_le_mul_of_nonneg_left le hd)⟩
  | add _ _ i₁ i₂ =>
    obtain ⟨g₁, r₁, h₁, d₁, b₁⟩ := i₁
    obtain ⟨g₂, r₂, h₂, d₂, b₂⟩ := i₂
    refine ⟨_, r₁.add r₂, h₁.add h₂, ?_, fun t ht => ?_⟩
    · rw [mul_max_of_nonneg _ _ he]
      exact (d₁.add d₂).congr fun t _ =>
        dirDerivWithin_of_hasDerivAt ((dt_spec r₁ t).add (dt_spec r₂ t))
    rw [add_sub_add_comm, mul_max_of_nonneg _ _ hd]
    exact um_add' (b₁ t ht) (b₂ t ht)

/-! ## Integrating band functions -/

/-- A slow envelope times a carrier can be integrated, preserving band cost.
For a nonzero carrier integrate by parts: the boundary term is band-controlled
and what's left has the same form with a cost improvement from frequency
separation. Start with a coarse estimate by sup norm and iterate. -/
private theorem Slow.band_antiderivative (h : Slow W φ m) (k : ℤ) (r : 𝓡) :
    Band W (fun t => intervalIntegral W.a t (W.modulate k r φ)) m := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact (h.mod_low r).primitive.1.band
  let P (p : ℝ) := ∀ n ψ, Slow W ψ n → ∀ r,
    Band W (fun t => intervalIntegral W.a t (W.modulate k r ψ)) (p * n)
  suffices P 1 from (this m φ h r).mono (one_mul _).le
  refine absorb_to_pos zero_lt_one W.ratio_lt (one_lt_exp_iff.mpr W.δ_pos).le ?_ ?_
  · intro n ψ a u
    exact .tiny ((a.mod_ni k u).intervalIntegral_right ordConnected_uIcc W.left_mem) fun t ht => by
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      exact W.int_le W.left_mem ht (a.mod_ni k u) (a.mod_norm k u)
  intro p hp _ ih n ψ a u
  let s := u - cpi / 2
  have b := a.band_mod k s
  have c := ih _ _ a.diff s
  have bd := b.sub (.const (W.modulate k s ψ W.a))
  refine (((bd.sub c).smul_const (W.freq k)⁻¹).congr ?_).mono ?_
  · intro t ht
    have sub := uIcc_subset_uIcc_left ht
    have v := (a.mod_ni k u).mono sub
    have hn : W.freq k ≠ 0 := norm_pos_iff.mp (by rw [W.norm_freq hk]; exact exp_pos _)
    dsimp only
    rw [← intervalIntegral_eq_sub (b.ni.mono sub) (fun z _ => (a.mod_deriv k s z).hasDerivWithinAt),
      show s + cpi / 2 = u from sub_add_cancel ..,
      intervalIntegral_add ((a.diff.mod_ni k s).mono sub)
        ((NearlyInternalOn.const _).mul v), intervalIntegral_const_mul v,
      add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ hn]
  · trop [a.nonneg, b.norm _ W.left_mem, W.norm_freq hk, hp, W.one_lt_rate]

theorem Band.primitive (h : Band W f m) : Band W (fun t => intervalIntegral W.a t f) m := by
  induction h with
  | atom hp k r x =>
    have b := (hp.band_antiderivative k r).smul (.const x)
    refine (b.mono (one_mul _).le).congr (fun _ ht => ?_)
    exact intervalIntegral_smul_const ((hp.mod_ni k r).mono (uIcc_subset_uIcc_left ht)) x
  | tiny hf h =>
    exact .tiny (hf.intervalIntegral_right ordConnected_uIcc W.left_mem) fun _ ht =>
      W.int_le W.left_mem ht hf h
  | mono _ h ih => exact ih.mono h
  | add hf hg ih jh =>
    refine (ih.add jh).congr fun _ ht => ?_
    have sub := uIcc_subset_uIcc_left ht
    exact intervalIntegral_add (hf.ni.mono sub) (hg.ni.mono sub)

/-- Picard bootstrap for an ODE. The RHS preserves band bounds,
and the state dependence is small. Given a uniform estimate, Picard
iteration improves it to a band estimate. -/
theorem Band.picard {q : ℝ} (F : 𝓡 → X → X)
    (hr : Regular f) (hb : ∀ t ∈ W.span, ‖f t‖ ≤ m)
    (hd : ∀ t ∈ W.span, dt f t = F t (f t))
    (band : ∀ g, Band W g m → Band W (fun t => F t (g t)) m)
    (hq : q < 1) (hp : 0 ≤ q)
    (lip : ∀ t ∈ W.span, ∀ x, ‖x‖ ≤ m → ‖F t (f t) - F t x‖ ≤ q * ‖f t - x‖) :
    Band W f m := by
  let P (p : ℝ) := ∃ g, Band W g m ∧ ∀ t ∈ W.span, ‖f t - g t‖ ≤ p * m
  have hn := hr.ni.onSet (S := W.span)
  suffices P (exp (-W.δ)) from let ⟨_, hg, h⟩ := this; hg.of_close hn h
  have hm := (norm_nonneg _).trans (hb _ W.left_mem)
  refine absorb_to_pos (exp_pos _) hq W.discount ?_ ?_
  · exact ⟨_, zero.mono hm, fun t ht => by simpa using hb t ht⟩
  rintro p _ _ ⟨g, hg, h⟩
  have b := band g hg
  refine ⟨_, ((const (f W.a)).add b.primitive).mono (max_le (hb _ W.left_mem) le_rfl),
    fun t ht => ?_⟩
  have sub := uIcc_subset_uIcc_left ht
  have d := (dt_regular hr).ni.onSet (S := W.span)
  rw [← sub_sub, ← intervalIntegral_eq_sub (hn.mono sub) (fun u _ => (dt_spec hr u).hasDerivWithinAt),
    ← intervalIntegral_sub (d.mono sub) (b.ni.mono sub)]
  refine W.int_le W.left_mem ht (d.sub b.ni) (fun s hs => ?_)
  rw [hd s hs]
  refine (lip s hs _ (hg.norm s hs)).trans ((mul_le_mul_of_nonneg_left (h s hs) hp).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hm

/-! ## Substituting small band inputs -/

private theorem Band.pos_power (h : Band W φ n) (l : n ≤ 1) (k : ℕ) :
    Band W (fun t => φ t ^ (k + 1)) n := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [pow_succ _ (k + 1)]
    exact (ih.mul h).mono (mul_le_of_le_one_left h.nonneg l)

/-- Expand along a line with a strictly small band parameter. With band
estimates on the Taylor coefficients, we get a band estimate with one
power of the parameter on the difference. Take sufficiently many (standard
finite) terms, so a sup bound suffices on the remainder. -/
theorem Band.taylor {F : X → 𝓡} {S P : Set X} {v : X}
    (b : Band W φ n) (hn : n < 1)
    (hf : NearlyInternalOn f W.span) (hr : RegularOn F S) (hs : IsOpen S) (hv : v ∈ P)
    (line : ∀ t ∈ W.span, ∀ s : 𝓡, ‖s‖ < 1 →
      f t + s • v ∈ S ∧ JetBound P F (f t + s • v) m)
    (coef : ∀ k, Band W (fun t => cds univ (List.replicate k v) F (f t)) m) :
    Band W (fun t => F (f t + φ t • v) - F (f t)) (n * m) := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (exp_pos (-W.δ)) hn
  have hm := (coef 0).nonneg
  let term k t := (φ t ^ k / (Nat.factorial k : 𝓡)) • cds univ (List.replicate k v) F (f t)
  have p : Band W (fun t => ∑ k ∈ Finset.range N, term (k + 1) t) (n * m) := by
    refine sum (mul_nonneg b.nonneg hm) (fun k _ => ?_)
    simp only [term, div_eq_mul_inv]
    refine (((b.pos_power hn.le k).mul (.const _)).mono ?_).smul (coef _)
    rw [norm_inv, norm_natCast_col (Nat.factorial_ne_zero _), inv_one, mul_one]
  have ni := hr.ni.comp (hf.add (b.ni.smul (.const v)))
    (fun t ht => (line t ht _ ((b.norm t ht).trans_lt hn)).1)
  refine p.of_close (ni.sub (coef 0).ni) (fun t ht => ?_)
  have l := b.norm t ht
  have seg s (h : s ∈ uIcc 0 (φ t)) := line t ht s (((dc_norm_step h).trans l).trans_lt hn)
  have err := hr.taylor_le_open hs (N + 1) (fun s h => (seg s h).1)
    (fun s h => (seg s h).2.bound _ (fun _ hw => (List.mem_replicate.mp hw).2 ▸ hv))
  rw [Finset.sum_range_succ', List.replicate_zero, cds_nil, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, add_comm _ (F _), ← sub_sub] at err
  rw [← mul_assoc]
  refine err.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) l _).trans ?_) hm)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right hN.le b.nonneg

def Window.knobs (W : Window) : Set (𝓡 × X) := W.dirs ×ˢ {x | ‖x‖ ≤ 1}

/-- A uniform slow function with auxiliary variables. -/
structure Knob (W : Window) (F : 𝓡 × X → 𝓡) (m : ℝ) : Prop where
  reg : Regular F
  jet : ∀ t ∈ W.span, ∀ x, ‖x‖ ≤ 1 → JetBound W.knobs F (t, x) m

namespace Knob

variable {F : 𝓡 × X → 𝓡} {v : X}

/-- Induction invariant: all substitutions along this curve
respect costs. -/
private structure Fits (W : Window) (f : 𝓡 → X) : Prop where
  ni : NearlyInternalOn f W.span
  norm : ∀ t ∈ W.span, ‖f t‖ ≤ 1
  band : ∀ {F m}, Knob W F m → Band W (fun t => F (t, f t)) m

-- Taylor at a previously fitted curve: even the coefficients, as
-- Knob substitutions themselves, are band-controlled.
private theorem Fits.atom (hf : Fits W f) (hg : Band W φ n) (hn : n < 1) (hv : ‖v‖ ≤ 1) :
    Fits W (fun t => f t + φ t • v) := by
  have nd := hf.ni.add (hg.ni.smul (.const v))
  have := ModelVectorSpace.ultraDist (Y := X)
  refine ⟨nd, fun t ht => by trop [hf.norm t ht, hg.norm t ht, hn, hv], ?_⟩
  intro F m h
  have vmem : (0, v) ∈ W.knobs := ⟨by simp [Window.dirs, exp_nonneg], hv⟩
  have a := hf.band h
  have d : Band W (fun t => F (t, f t + φ t • v) - F (t, f t)) (n * m) := by
    have e (t s : 𝓡) : (t, f t + s • v) = (t, f t) + s • ((0 : 𝓡), v) := by simp
    simp_rw [e]
    apply hg.taylor hn (NearlyInternalOn.id.prod hf.ni) h.reg isOpen_univ vmem
    · intro t ht s hs
      rw [← e]
      exact ⟨trivial, h.jet t ht _ (by trop [hs, hv, hf.norm t ht])⟩
    intro k
    exact hf.band ⟨h.reg.cds uniqueDiffOn_univ _, fun t ht x hx =>
      (h.jet t ht x hx).cds _ (fun _ hw => (List.mem_replicate.mp hw).2 ▸ vmem)⟩
  simpa using (d.mono (mul_le_of_le_one_left a.nonneg hn.le)).add a

private theorem Fits.add (hf : Fits W f) (hg : Band W g n) (hn : n < 1) :
    Fits W (fun t => f t + g t) := by
  have := ModelVectorSpace.ultraDist (Y := X)
  induction hg generalizing f with
  | atom h k r x =>
    -- An atom adds a single direction, with a small scalar parameter.
    obtain ⟨a, hx, ha⟩ := exists_between hn
    let z := cpowN (Real.log a)
    have e : ‖z‖ = a := (norm_cpowN _).trans (Real.exp_log ((norm_nonneg _).trans_lt hx))
    have hz : z ≠ 0 := (cpowN_pos _).ne'
    have h := hf.atom ((h.band_mod k r).mul (.const z)) (by rw [one_mul, e]; exact ha)
      (v := z⁻¹ • x) (by trop [e, hx])
    simpa only [mul_smul, smul_inv_smul₀ hz] using h
  | @tiny g n hg hb =>
    -- A tiny increment: pointwise control suffices by Band.of_close and MVT.
    refine ⟨hf.ni.add hg, fun t ht => by trop [hf.norm t ht, hb t ht, W.discount, hn], ?_⟩
    intro F m h
    refine (hf.band h).of_close
      (h.reg.ni.after (NearlyInternalOn.id.prod (hf.ni.add hg))) fun t ht => ?_
    have small : ‖g t‖ ≤ exp (-W.δ) := by trop [hb t ht, hn]
    rw [mul_comm, show (t, f t + g t) = (t, f t) + ((0 : 𝓡), g t) by simp]
    apply h.reg.ni.segment_le h.reg.diff (fun _ _ => trivial)
    intro s hs
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    have j := h.jet t ht (f t + s • g t) (by trop [col_unit_le hs, small, W.discount, hf.norm t ht])
    refine (j.dirDerivWithin_of_cost _ (exp_pos _) (fun a ha => ?_)).norm
    rw [Prod.smul_mk, smul_zero]
    exact ⟨by simp [Window.dirs, exp_nonneg], by change ‖a • g t‖ ≤ 1; trop [small, ha]⟩
  | mono _ h ih => exact ih hf (h.trans_lt hn)
  | add _ _ ih jh =>
    obtain ⟨a, b⟩ := max_lt_iff.mp hn
    simpa only [add_assoc] using jh (ih hf a) b

private theorem fits_zero : Fits W (fun _ => (0 : X)) := by
  refine ⟨.const _, fun _ _ => by simp, ?_⟩
  intro F m h
  refine Slow.band ⟨h.reg.after (RegularOn.id.prod (.const 0)), fun t ht => ?_⟩
  exact JetBound.comp_linear (x := t) (.inl 𝓡 𝓡 X) (h.jet t ht 0 (by simp))
    (fun _ hv => ⟨hv, by simp⟩)

/-- Substitution preserves the band cost, provided the input has
band cost strictly smaller than the unit knob radius. -/
theorem band (h : Knob W F m) (hf : Band W f n) (hn : n < 1) :
    Band W (fun t => F (t, f t)) m := by
  simpa only [zero_add] using (fits_zero.add hf hn).band h

end Knob
end StableCascade.RotatingShear

end

end OAI.MathematicalPhysics.NavierStokes
