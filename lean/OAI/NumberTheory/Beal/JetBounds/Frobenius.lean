module

public import OAI.NumberTheory.Beal.JetBounds.Requests

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {f : ℝ → ℝ}

theorem supply_of_cool {A B : BProbe L.series c.J T.X} {t : ℝ}
    (ht : 0 ≤ t) (basal : W.HasTapMod c t 0 x)
    (hx : W.Supplies c B (T.push W x)) (hle : A.cool t ≤ B.cool t) :
    W.Supplies c A (T.push W x) := by
  have h : A.raw ⊔ Probe.tap (up t) ≤ B.raw ⊔ Probe.tap (up t) := by
    rw [← shift_cool A ht, ← shift_cool B ht, Probe.shift_le_shift_iff]
    exact hle
  refine World.Has.mono ?_ (Probe.focus_mono c.le (le_sup_left.trans h))
  rw [Probe.focus_sup _ _ _ c.le, World.has_sup]
  exact ⟨hx, basal.send_exact (fun i => (T.global i).toAddMonoidHom)⟩

theorem frame_one (av : Available v P) (L : ScaledModel v κ) (hk : 0 < κ) (hf : Window 0 f) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b) (g : Strip b),
      Ready T ∧ 1 ≤ b.shifts ∧ ∀ r, 0 < r → g r = f (freq v κ 1 * r) := by
  have w := hf.dilate (freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, _⟩ := available av L hk (u*M) 1 0
  refine ⟨b, T, Strip.clip b _ w, hr, hs, fun r h => Strip.clip_of_low h ?_⟩
  by_cases hn : f (freq v κ 1 * r) = 0
  · rw [hn, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he

theorem freq_step (v : FinPlace K) (κ r : ℝ) :
    v.resPrime.val * (freq v κ 0 * r) = freq v κ 1 * r := by
  simp only [freq, pow_one]
  ring

theorem step_threshold {r d C : ℝ} (hk : 0 < κ)
    (h : freq v κ 1 * r * d ≤ κ * C) : r * d ≤ C / v.resPrime.val := by
  rw [le_div_iff₀' (one_pos.trans (prime_gt _))]
  apply le_of_mul_le_mul_left _ hk
  rwa [freq, pow_one, mul_assoc, mul_assoc] at h

variable [IsGalois ℚ K]

/-- Twisting the slot to multiply frequency by p. -/
def twist (v : FinPlace K) (τ : Gal(K/ℚ)) : Gal(K/ℚ) :=
  τ * (frob v)⁻¹

theorem twist_spec (v : FinPlace K) (τ : Gal(K/ℚ)) (x : 𝓞 K) :
    ‖emb v (twist v τ) x - emb v τ x ^ v.resPrime.val‖ < 1 := by
  let y := τ⁻¹ • x
  let z := (frob v) y - (y:K)^v.resPrime.val
  have he : emb v (twist v τ) x - emb v τ x ^ v.resPrime.val = emb v 1 z := by
    rw [map_sub, map_pow]
    simp [twist, y, emb_apply]
    rfl
  rw [he, emb_norm, inv_one, AlgEquiv.one_apply]
  exact frob_spec v y

namespace Frame

variable (T)

/-- Contact with the next-shift slot moves its first jet inside
this slot's j-jet, under a j-fold energy bound. -/
theorem jet_twist (hu : v.abv (discr K) = 1) (hs : 1 ≤ b.shifts)
    (I : Sector) (τ : Gal(K/ℚ)) {j : ℕ} (hj : j ≤ 2) {g : Strip b}
    (low : g.Low (j * threshold v.resPrime 1)) :
    T.jet I (1,emb v (twist v τ)) 1 g ≤ T.jet I (0,emb v τ) j g := by
  let s : Slot v.resPrime K := (1,emb v (twist v τ))
  let t : Slot v.resPrime K := (0,emb v τ)
  have hw : P.w s (P.eta t) = threshold v.resPrime 1 := by
    have he : ‖P.ev s (P.eta t)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) 0 _ _ (twist_spec v τ)
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
    rfl
  have hn : P.ev s (P.eta t ^ j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (by simp [s, t]))
  change T.jet I s 1 g ≤ T.jet I t j g
  rw [T.jet_eq_ker I (s := t) (Nat.zero_le _) hj]
  refine T.C.le_ker.mpr ⟨T.jet_le .., ?_⟩
  rw [T.one_scalar I (s := s) hs hn, P.w_pow, hw, Strip.tilt_eq_bot low, jet_bot]

end Frame

variable [Profiles]

omit [IsGalois ℚ K] in
theorem Ready.realizesProfile_iff (h : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    (hf : Window 0 f) {g : Strip b} (eq : ∀ r, 0 < r → g r = f (freq v κ m * r)) :
    L.RealizesProfile W c f (τ⁻¹ • x) ↔ W.Typed c.I x ∧ W.At 0 x ∧
      W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) :=
  ⟨fun hx => ⟨Ready.typed hx, Ready.floor hx,
    h.of_realizesProfile hm hx hf fun r hr => (eq r hr).le⟩,
    fun hx => h.realizesProfile hm hx.1 hx.2.1 hx.2.2 hf fun r hr => (eq r hr).ge⟩

theorem realizesProfile_frob_iff (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val) :
    L.RealizesProfile W c (fun r => f (v.resPrime.val * r)) x ↔ L.RealizesProfile W c f (frob v • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have he : T.jet c.J (1,emb v (twist v 1)) 1 g = T.jet c.J (0,emb v 1) 1 g := by
    refine eq_of_cap_le (T.jet_twist hu hs c.J 1 (by decide) ?_) ?_
    · intro r hr
      rw [hg _ hr, Nat.cast_one, one_mul, threshold, pow_one]
      exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))
    · rw [T.cap_one c.J (s := (0,_)) (Nat.zero_le _), T.cap_one c.J (s := (1,_)) hs]
  have h₀ := h.realizesProfile_iff (c := c) (x := x) (g := g) (Nat.zero_le _) 1
    (hf.dilate (one_pos.trans (prime_gt v.resPrime)))
    (by intro r hr; rw [freq_step, hg _ hr])
  rw [inv_one, one_smul] at h₀
  rw [show frob v = (twist v 1)⁻¹ by simp [twist],
    h₀, h.realizesProfile_iff hs (twist v 1) hf hg, he]

theorem feeds_frob (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) {s : OAI.NumberTheory.Beal.Slot K} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (low : ∀ r, 0 < r → r * (f r - a) ≤ κ * (2 * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → f (v.resPrime.val * r) ≤ s.band.up a t r)
    (hx : L.Feeds W c s t x) (basal : W.HasTapMod c a 0 x) :
    L.RealizesProfile W c f (frob v • s.σ⁻¹ • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have gl (r) (hr : 0 < r) : g r ≤ s.band.up a t (κ*r) := by
    rw [hg r hr, ← freq_step, freq_zero]
    exact le _ (mul_pos hk hr)
  let D := s.band.scale _ (inv_pos.mpr hk)
  have d (r) : r ∈ D ↔ κ*r ∈ s.band := by
    rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have hw : (g.cut D).Wants (freq v κ 0) s.band t := by
    rw [freq_zero]
    refine ⟨fun r hr => ?_, fun r _ hd => g.cut_on D (mt (d r).mp hd)⟩
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
      exact (gl r hr).trans_eq (by rw [s.band.up_of_mem _ _ ((d r).mp hd), max_eq_right ht])
    · rw [g.cut_on D hd]
      exact ha.trans ht
  have eq : (g.cut D).cool a = g.cool a := by
    refine Strip.ext_pos fun r hr => ?_
    rw [Strip.cool_apply _ ha, Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
    · have := gl r hr
      rw [s.band.up_of_notMem _ _ (mt (d r).mpr hd)] at this
      rw [max_eq_left (sub_nonpos.mpr this), g.cut_on D hd, max_eq_left (sub_nonpos.mpr ha)]
  rw [← mul_smul, show frob v * s.σ⁻¹ = (twist v s.σ)⁻¹ by simp [twist],
    h.realizesProfile_iff hs _ hf hg]
  refine ⟨basal.typed, basal.floor,
    supply_of_cool ha basal (h.feeds (Nat.zero_le _) hx hw) ?_⟩
  rw [T.jet_cool _ _ _ _ ha, T.jet_cool _ _ _ _ ha, eq]
  refine T.jet_twist hu hs _ _ le_rfl ?_
  intro r hr
  rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, mul_zero, Nat.cast_ofNat]
  refine max_le (mul_pos (by norm_num) (threshold_pos ..)).le ?_
  rw [hg _ hr, threshold, pow_one, ← mul_div_assoc]
  exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))

end OAI.NumberTheory.Beal.Jets
