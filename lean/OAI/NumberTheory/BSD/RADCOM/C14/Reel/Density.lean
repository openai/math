module
public import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Entropy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Reel.Rigidity
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory
open scoped Topology

section Real
/-! Real estimates.

For integral comparisons we use a Darboux argument on nets of
antitone profiles, allowing one net over Finset of tests on a
fixed tape and then another net over tape lengths.
-/

variable {a b d : ℝ}

/-- Induct by positive steps. -/
lemma march (hd : 0 < d) {P : ℝ → Prop} (hab : a ≤ b)
    (start : ∀ x, a ≤ x → x < a+d → P x)
    (step : ∀ x, a ≤ x → P x → P (x+d)) :
    P b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/d)
  rw [div_lt_iff₀ hd] at hn
  induction n generalizing b with
  | zero => exfalso; simp at hn; linarith
  | succ n ih =>
    push_cast at hn
    by_cases h : a ≤ b-d
    · simpa using step (b-d) h (ih h (by linarith))
    · exact start b hab (by linarith)

lemma march_trans (hd : 0 < d) {P : ℝ → ℝ → Prop} (hab : a ≤ b)
    (short : ∀ x y, a ≤ x → x ≤ y → y-x ≤ d → P x y)
    (join : ∀ x y, a ≤ x → x ≤ y → P a x → P x y → P a y) :
    P a b :=
  march hd hab (fun x hx h => short a x le_rfl hx (by linarith)) fun x hx hp =>
    have hxy : x ≤ x+d := le_add_of_nonneg_right hd.le
    join x (x+d) hx hxy hp (short _ _ hx hxy (by linarith))

lemma remove_error {x y : ℝ} (C : ℝ) (h : ∀ d : ℝ, 0 < d → x ≤ y+d*C) : x ≤ y := by
  have t : Tendsto (fun d => y + d*C) (𝓝[>] 0) (𝓝 (y + 0*C)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul_const _)
  simpa using ge_of_tendsto t (eventually_mem_nhdsWithin.mono h)

variable {f : ℝ → ℝ}

lemma upper (hf : Antitone f) (hab : a ≤ b) :
    (∫ u in a..b, f u) ≤ (b-a)*f a := by
  simpa using intervalIntegral.integral_mono_on (μ := volume)
    hab hf.intervalIntegrable intervalIntegrable_const fun u hu => hf hu.1

lemma lower (hf : Antitone f) (hab : a ≤ b) :
    (b-a)*f b ≤ ∫ u in a..b, f u := by
  simpa using intervalIntegral.integral_mono_on (μ := volume)
    hab intervalIntegrable_const hf.intervalIntegrable fun u hu => hf hu.2

lemma telescope (hf : Antitone f) (a b c : ℝ) :
    (∫ u in a..b, f u) + (∫ u in b..c, f u) = ∫ u in a..c, f u :=
  intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable

/-- A lower integral bound passes to net limits of antitone profiles,
or even upper envelopes (using only eventual upper comparisons). -/
lemma pass_integral {ι : Type*} {L : Filter ι} [L.NeBot] (fᵢ : ι → ℝ → ℝ)
    (hfᵢ : ∀ᶠ i in L, Antitone (fᵢ i))
    (hf : Antitone f)
    (point : ∀ x z, f x < z → ∀ᶠ i in L, fᵢ i x ≤ z)
    (hab : a ≤ b) {v : ℝ}
    (bound : ∀ᶠ i in L, v ≤ ∫ u in a..b, fᵢ i u) :
    v ≤ ∫ u in a..b, f u := by
  apply remove_error (f a-f b + (b-a))
  intro d hd
  let P (x y : ℝ) := ∀ᶠ i in L, (∫ u in x..y, fᵢ i u) ≤
    (∫ u in x..y, f u) + d*(f x-f y + (y-x))
  suffices P a b by
    obtain ⟨_, h₁, h₂⟩ := (bound.and this).exists
    exact h₁.trans h₂
  refine march_trans hd hab ?_ ?_
  · intro x y _ hxy h
    filter_upwards [hfᵢ, point x (f x + d) (by linarith)] with i hi hb
    linarith [upper hi hxy, lower hf hxy,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hf hxy))]
  · intro x y _ _ h₁ h₂
    filter_upwards [hfᵢ, h₁, h₂] with i hi hi₁ hi₂
    linarith only [hi₁, hi₂, telescope hi a x y, telescope hf a x y]

lemma integral_le_increment (hf : Antitone f) (ℓ : ℝ → ℝ)
    (h : ∀ x y, 0 ≤ x → x ≤ y → (y-x)*f y ≤ ℓ y - ℓ x)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, f u) ≤ ℓ b - ℓ a := by
  apply remove_error (f a-f b)
  intro d hd
  refine march_trans (P := fun x y => (∫ u in x..y, f u) ≤ ℓ y - ℓ x + d*(f x-f y))
    hd hab ?_ ?_
  · intro x y hx hxy hy
    linarith only [upper hf hxy, h x y (ha.trans hx) hxy,
      mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (hf hxy))]
  · intro x y _ _ h₁ h₂
    linarith only [h₁, h₂, telescope hf a x y]

end Real

/-! Last freedom principle for arbitrary books. -/

variable {C : Sheet} [C.Length]

section Density

variable {R : Reel C} {X Y : ℝ → C.Cut} {d w : ℝ}

def density (X : ℝ → C.Cut) : ℝ :=
  ⨅ w : Set.Ioi (0:ℝ), len (X w) / w

lemma density_nonneg (X : ℝ → C.Cut) : 0 ≤ density X :=
  le_ciInf fun w => div_nonneg (X w).len_nonneg (le_of_lt w.property)

lemma density_le (X : ℝ → C.Cut) (hw : 0 < w) :
    density X ≤ len (X w) / w := by
  have hb : BddBelow (Set.range fun u : Set.Ioi (0:ℝ) => len (X u) / u) :=
    ⟨0, by rintro _ ⟨u,rfl⟩; exact div_nonneg (X u).len_nonneg (le_of_lt u.property)⟩
  exact ciInf_le hb ⟨w,hw⟩

lemma density_mono (h : X ≤ Y) : density X ≤ density Y :=
  le_ciInf fun w => (density_le X w.property).trans
    (div_le_div_of_nonneg_right (len_mono (h _)) (le_of_lt w.property))

lemma density_witness {z : ℝ} (hz : density X < z) :
    ∃ w, 0 < w ∧ len (X w) / w < z := by
  by_contra! h
  exact hz.not_ge (le_ciInf fun w => h w w.property)

/-- A d-step costs at most last freedom at width w once past w.
Hence affine majorant with slope this last freedom rate. -/
lemma eventually_last (hc : R.Calibrated) (h : R.Book X)
    (hd : 0 < d) (hdw : d ≤ w) {z : ℝ}
    (hz : len (R.last d w (X w)) / d < z) :
    ∀ᶠ v in atTop, len (X v) / v < z := by
  let r := len (R.last d w (X w)) / d
  have hr : 0 ≤ r := div_nonneg (Cut.len_nonneg _) hd.le
  let B := R.ρ * (w+d)
  -- Extend in blocks from [w,w+d).
  have allV (v : ℝ) (hv : w ≤ v) : len (X v) ≤ B + v*r := by
    refine march (P := fun v => len (X v) ≤ B + v*r) hd hv ?_ ?_
    · intro u hu hlt
      have hu' := hd.le.trans (hdw.trans hu)
      exact (h.len_le hc hu').trans <|
        (mul_le_mul_of_nonneg_left hlt.le hc.pos.le).trans (le_add_of_nonneg_right
          (mul_nonneg hu' hr))
    · intro u hu hle
      have huw := hu.trans (le_add_of_nonneg_right hd.le)
      refine (h.len_step hc.toGood hd.le (hdw.trans huw)).trans ?_
      rw [add_sub_cancel_right]
      refine (add_le_add hle (len_mono (h.last_anti hc.toGood hd.le hdw huw))).trans ?_
      rw [add_mul, show d*r = _ from mul_div_cancel₀ _ hd.ne', add_assoc]
  filter_upwards [eventually_ge_atTop w, eventually_gt_atTop (B/(z-r))] with v hv hv'
  rw [div_lt_iff₀ (sub_pos.mpr hz)] at hv'
  rw [div_lt_iff₀ (hd.trans_le (hdw.trans hv))]
  linarith only [allV v hv, hv']

lemma freedom (hc : R.Calibrated) (h : R.Book X)
    (hd : 0 ≤ d) (hdw : d ≤ w) :
    d * density X ≤ len (R.last d w (X w)) := by
  rcases hd.eq_or_lt with rfl|hd
  · simpa using (R.last 0 w (X w)).len_nonneg
  rw [mul_comm, ← le_div_iff₀ hd]
  by_contra! hz
  obtain ⟨v, h₁, h₂⟩ := ((eventually_last hc h hd hdw hz).and (eventually_gt_atTop 0)).exists
  exact h₁.not_ge (density_le _ h₂)

lemma eventually_density (hc : R.Calibrated) (h : R.Book X)
    {z : ℝ} (hz : density X < z) :
    ∀ᶠ v in atTop, len (X v) / v < z := by
  obtain ⟨w, hw, hz'⟩ := density_witness hz
  refine eventually_last hc h hw le_rfl ?_
  rwa [hc.last_self hw.le (h.bound hw.le)]

end Density

/-! Set up survival language K. -/

structure World (C : Sheet) [C.Length] where
  R : Reel C
  H : ℝ → C.Cut
  J : ℝ → C.Cut
  m : ℝ
  c : ℝ
  mean : ℝ
  hR : R.Calibrated
  hH : R.Tree H
  hc : 0 < c
  stops : R.Stops H c
  hJ : R.Extra J m
  survives : R.Survival H J m c mean

namespace World

variable (A : World C) {t u v w : ℝ}

lemma good : A.R.Good := A.hR.toGood

lemma hm : 0 ≤ A.m := A.hJ.nonneg

lemma hplus : A.R.Tree (A.H ⊔ A.J) := A.hH.sup A.hJ.toTree

/-- Survival language at threshold t, all valid tests. -/
def K (t w : ℝ) : C.Cut :=
  A.R.alive A.H A.J A.m w {τ | τ.Valid A.m w} t

/-- Density of survivors (raw units). -/
def η (t : ℝ) := density (A.K t)

variable [C.Complete]

lemma K_anti : Antitone A.K :=
  fun _ _ h _ => A.R.alive_anti _ _ _ _ _ h

lemma le_K {U : C.Cut} :
    U ≤ A.K t w ↔ U ≤ A.R.full w ∧
      ∀ τ : Test, τ.Valid A.m w → τ.cost < t →
        (A.R.read w τ.a (τ.width A.m)).map U ≤ τ.target A.H A.J (τ.width A.m) := by
  have := A.good
  rw [K, le_alive_iff]
  apply and_congr_right
  intro h
  simp (disch := wt) only [pass, Set.mem_ofPred, Arr.map_le_iff_le_comap]

lemma K_bound (t w) : A.K t w ≤ A.R.full w :=
  (A.le_K.mp le_rfl).1

lemma K_read (t) {a} (ha : 0 ≤ a) (haw : a+u ≤ w) :
    (A.R.read w a u).map (A.K t w) ≤ A.K t u := by
  have := A.good
  refine A.le_K.mpr ⟨by wt, fun τ hτ ht => ?_⟩
  rw [← Arr.map_comp, A.good.read_read ha haw hτ.start hτ.stop]
  let σ := {τ with a := a + τ.a}
  have hσ : σ.Valid A.m w :=
    ⟨add_nonneg ha hτ.start, hτ.cost,
      show a + τ.a + τ.width A.m ≤ w by linarith [hτ.stop]⟩
  exact (A.le_K.mp le_rfl).2 σ hσ ht

lemma K_book (t) : A.R.Book (A.K t) where
  bound _ := A.K_bound ..
  pre_le _ huw := by rw [← A.good.read_zero]; exact A.K_read t le_rfl (by simpa)
  suf_le _ huw := by
    rw [← A.good.read_end]
    exact A.K_read t (sub_nonneg.mpr huw) (sub_add_cancel ..).le

lemma H_le_K (t) (hw : 0 ≤ w) : A.H w ≤ A.K t w := by
  refine A.le_K.mpr ⟨A.hH.bound hw, fun τ hτ _ => ?_⟩
  refine (A.hH.read_le hτ.start (hτ.width A.hm) hτ.stop).trans ?_
  unfold Test.target
  split
  · exact le_sup_left
  · exact le_rfl

lemma K_zero (w) : A.K 0 w = A.R.full w :=
  (A.K_bound ..).antisymm (A.le_K.mpr ⟨le_rfl, fun _ h ht => (ht.not_ge h.cost).elim⟩)

omit [C.Complete] in
lemma η_nonneg (t) : 0 ≤ A.η t := density_nonneg (A.K t)

lemma η_anti : Antitone A.η := fun _ _ h => density_mono (A.K_anti h)

lemma η_zero : A.η 0 = A.R.ρ := by
  have h (w) (hw : 0 < w) : len (A.K 0 w) / w = A.R.ρ := by
    rw [A.K_zero, A.hR.len_full hw.le, mul_div_cancel_right₀ _ hw.ne']
  exact le_antisymm ((density_le _ zero_lt_one).trans_eq (h 1 zero_lt_one))
    (le_ciInf fun w => (h _ w.property).ge)

lemma K_left (t w) :
    Tendsto (fun s : Set.Iio t => A.K s w) atTop (𝓝 (A.K t w)) := by
  refine tendsto_atTop_isGLB (fun s s' h => A.K_anti h w) ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact A.K_anti (le_of_lt s.property) w
  intro U hu
  have h (s) (hs : s < t) := A.le_K.mp (hu (Set.mem_range_self (⟨s, hs⟩ : Set.Iio t)))
  refine A.le_K.mpr ⟨(h (t-1) (by linarith)).1, fun τ hτ ht => ?_⟩
  obtain ⟨s,hs,hst⟩ := exists_between ht
  exact (h s hst).2 τ hτ hs

/-- Left continuity (in the form used here). Infima over widths
and over thresholds commute. -/
lemma η_left {t z : ℝ} (hz : A.η t < z) : ∃ s, s < t ∧ A.η s < z := by
  obtain ⟨w, hw, hwz⟩ := density_witness hz
  have lim := ((continuous_len.tendsto _).comp (A.K_left t w)).div_const w
  obtain ⟨s, hs⟩ := (lim.eventually (gt_mem_nhds hwz)).exists
  exact ⟨s, s.property, (density_le (A.K s) hw).trans_lt hs⟩

/-! Survival integral. Finite test sets first tend to the cut for
all tests (passing the integral by 'pass_integral'); then pass again
with w → ∞ by the asymptotic density bound. -/

lemma survival_K (hw : A.c ≤ w) :
    A.R.ρ * w * A.mean ≤ ∫ t in (0:ℝ)..A.c, len (A.K t w) := by
  classical
  let valid (τ : Test) := τ.Valid A.m w
  let F (s : Finset Test) := A.R.alive A.H A.J A.m w (s.filter valid)
  have lim (t) : Tendsto (fun s => F s t) atTop (𝓝 (A.K t w)) := by
    refine tendsto_atTop_isGLB
      (fun _ _ h => A.R.alive_mono_set _ _ _ _ (Finset.filter_subset_filter valid h) _)
      ⟨?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact A.R.alive_mono_set _ _ _ _ (fun _ h => (Finset.mem_filter.mp h).2) _
    intro U hu
    have h (s) := le_alive_iff.mp (hu (Set.mem_range_self s))
    refine le_alive_iff.mpr ⟨(h ∅).1, fun τ hτ => (h {τ}).2 τ ?_⟩
    exact Finset.mem_filter.mpr ⟨by simp, hτ⟩
  refine pass_integral (L := atTop) (fun s t => len (F s t))
    (.of_forall fun _ => A.R.len_alive_anti ..)
    (fun _ _ h => len_mono (A.K_anti h w)) ?_ A.hc.le ?_
  · intro t z hz
    exact ((continuous_len.tendsto _).comp (lim t)).eventually (ge_mem_nhds hz)
  · exact .of_forall fun s =>
      A.survives w hw (s.filter valid) fun _ h => (Finset.mem_filter.mp h).2

lemma survival_η :
    A.R.ρ * A.mean ≤ ∫ t in (0:ℝ)..A.c, A.η t := by
  refine pass_integral (L := atTop) (fun w t => len (A.K t w) / w)
    ?_ A.η_anti ?_ A.hc.le ?_
  · filter_upwards [eventually_ge_atTop 0] with w hw
    exact fun _ _ h => div_le_div_of_nonneg_right (len_mono (A.K_anti h w)) hw
  · intro t z hz
    exact (eventually_density A.hR (A.K_book t) hz).mono fun _ h => h.le
  · filter_upwards [eventually_ge_atTop A.c] with w hw
    rw [intervalIntegral.integral_div, le_div_iff₀ (A.hc.trans_le hw), mul_right_comm]
    exact A.survival_K hw

end World
end OAI.NumberTheory.BSD.RADCOM.C14.Reel.Rigidity
