module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Play

import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Mixed

/-!
# Saturation and interpolation

Having the positive Anti signal at finite stages on active-only
cones, we need to show it survives both
* replacing active cones with the whole cone;
* varying all widths arbitrarily high, at correct scaling.

The key is to evaluate at saturated spectator widths first:
there whole readings recover all the active-cone signal asymptotically.
Indeed the nonnegative difference of rankings bounds the difference
of signals if measured at a dominating width (`pair_signal_le`);
we can keep the spectators saturated even there.
Then interpolate high spectator widths at the finite-stage level
via square affinity and mixed positivity. All eventual statements are
for each fixed width, not uniform in how high.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF HMat Filter
open scoped Quaternion Topology

variable {p r : Finset Pos} {A B : HMat ℕ}

lemma mem_add_union (ha : Fit p A) (hb : B ∈ arena r) (d : Disjoint p r) :
    A + B ∈ arena (p ∪ r) := by
  obtain ⟨hw, X, hx, hle⟩ := hb
  refine ⟨?_, A + X, ha.add_union hx d, add_le_add le_rfl hle⟩
  exact (ha.width.mono (marks_mono Finset.subset_union_left)).add
    (hw.mono (marks_mono Finset.subset_union_right))

lemma slice_beam {f} (h : Beam (marks (p ∪ r)) (arena (p ∪ r)) f)
    (ha : Fit p A) (d : Disjoint p r) :
    Beam (marks r) (arena r) (fun B => f (A + B)) where
  toUpper := arena_upper _
  nonneg hb := h.nonneg (mem_add_union ha hb d)
  mid hb hd := by
    have hd' := hd.mono (marks_mono (Finset.subset_union_right (s₁ := p)))
    simpa only [add_assoc] using h.mid (mem_add_union ha hb d) hd'

section Interpolation

variable {a b t : ℚ}

/-- Midpoint relation in one spectator pair. -/
lemma point_mid (x : Pos) (ht : a + b = 2*t) :
    band {x} a b + (t-a) • diagId {x.b} =
      band {x} t t + (t-a) • diagId {x.a} := by
  simp only [band, yAxes, zAxes, Finset.image_singleton]
  rw [add_right_comm _ (b • _), ← add_smul, add_sub_cancel, add_assoc, ← add_smul,
    show t + (t-a) = b by linarith]

lemma point_mid' (x : Pos) (ht : a + b = 2*t) :
    band {x} b a + (t-a) • diagId {x.a} =
      band {x} t t + (t-a) • diagId {x.b} := by
  simp only [band, yAxes, zAxes, Finset.image_singleton]
  rw [add_assoc, ← add_smul, add_sub_cancel, add_right_comm _ _ ((t-a) • _),
    ← add_smul, show t + (t-a) = b by linarith]

lemma one_mid {x : Pos} (d : Disjoint ({x} : Finset Pos) p)
    {f} (h : Beam (marks ({x} ∪ p)) (arena ({x} ∪ p)) f)
    (ha : 0 < a) (hab : a ≤ b) (hs : a + b = a * b)
    (ht : a + b = 2*t) (ht' : 2 ≤ t) (ha' : Fit p A) :
    f (band {x} a b + A) + f (band {x} b a + A) ≤ 2 * f (band {x} t t + A) := by
  have hb := ha.trans_le hab
  have hm := (band_fit_two _ ht' ht').add_union ha' d
  have h₁ := (band_fit _ ha hb hs.le).add_union ha' d
  have h₂ := (band_fit _ hb ha (by rw [mul_comm, add_comm, hs])).add_union ha' d
  have h0 : 0 ≤ t-a := by linarith
  refine h.midpoint h₁.mem h₂.mem hm.mem
    ((Ray.axis (i := x.b) (by simp)).smul h0)
    ((Ray.axis (i := x.a) (by simp)).smul h0) ?_ ?_
  · rw [add_right_comm _ A, point_mid x ht, add_right_comm]
  · rw [add_right_comm _ A, point_mid' x ht, add_right_comm]

lemma interpolate {f : ℕ → HMat ℕ → ℝ} {l : Filter ℕ} {δ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hs : a + b = a * b)
    (ht : a + b = 2*t) (ht' : 2 ≤ t)
    (h : ∀ᶠ i in l, Beam (marks p) (arena p) (f i))
    (bdry : ∀ A, Fit p A → Full p A → ∀ᶠ i in l, δ * weight p A ≤ f i A) :
    ∀ᶠ i in l, δ * weight p (band p t t) ≤ f i (band p t t) := by
  induction p using Finset.induction_on generalizing f δ with
  | empty => exact bdry _ (band_fit_two _ ht' ht') (by simp [Full])
  | @insert x p hx ih =>
    rw [← Finset.singleton_union] at h bdry ⊢
    have d : Disjoint ({x} : Finset Pos) p := Finset.disjoint_singleton_left.mpr hx
    let val := δ * weight ({x} ∪ p) (band ({x} ∪ p) t t)
    have aux (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (hs : a+b = a*b)
        (ht : a+b = 2*t) :
        ∀ᶠ i in l, val ≤ f i (band {x} a b + band p t t) := by
      have hw := band_fit ({x} : Finset Pos) ha hb hs.le
      have hw' := band_full ({x} : Finset Pos) hs
      have eqw : weight {x} (band {x} t t) = weight {x} (band {x} a b) := by
        have : t+t = a+b := by rw [ht, two_mul]
        rw [weight_band, weight_band, ← Rat.cast_add, this, Rat.cast_add]
      have eqv : val = (δ * weight {x} (band {x} a b)) * weight p (band p t t) := by
        unfold val
        rw [band_union d, weight_add_union (band_width _ _ _).on (band_width _ _ _).on d,
          eqw, mul_assoc]
      rw [eqv]
      refine ih (h.mono fun _ hi => slice_beam hi hw d) ?_
      intro A ha' fa
      rw [mul_assoc, ← weight_add_union hw.on ha'.on d]
      exact bdry _ (hw.add_union ha' d) (hw'.add_union fa hw.on ha'.on d)
    have hb := ha.trans_le hab
    filter_upwards [h, aux a b ha hb hs ht,
      aux b a hb ha (by rw [add_comm, mul_comm, hs]) (by rw [add_comm, ht])] with i hi h1 h2
    change val ≤ _
    rw [band_union d]
    linarith only [one_mid d hi ha hab hs ht ht' (band_fit_two p ht' ht'), h1, h2]

lemma interpolate_scaled {f : ℕ → HMat ℕ → ℝ} {l : Filter ℕ} {δ : ℝ}
    (h : ∀ᶠ i in l, Beam (marks p) (arena p) (f i))
    (bdry : ∀ A, Fit p A → Full p A → ∀ᶠ i in l, δ * weight p A ≤ f i A)
    (n : ℕ) (hn : 2 ≤ stretch n / 2) :
    ∀ᶠ i in l, δ * (stretch n : ℝ)^p.card ≤
      f i (band p (stretch n / 2) (stretch n / 2)) := by
  have eqw : weight p (band p (stretch n / 2) (stretch n / 2)) =
      (stretch n : ℝ)^p.card := by
    rw [weight_band, ← Rat.cast_add, add_halves]
  rw [← eqw]
  refine interpolate (a := 1 + (meter n ^ 2)⁻¹) (b := 1 + meter n ^ 2)
    (by positivity) ?_ ?_ ?_ hn h bdry
  · have h1 := one_le_pow₀ (meter_one_le n) (n := 2)
    exact add_le_add le_rfl ((inv_le_one_of_one_le₀ h1).trans h1)
  · have hm := meter_pos n
    field_simp
    ring
  · rw [stretch_split]; ring

end Interpolation

section Signal

variable {R S : ℕ → Readings p} {l : Filter ℕ} {σ : Pin p}

lemma error_tends (h : Series R l)
    (ha : Fit σ.rest A) (fa : Full σ.rest A) :
    Tendsto (fun i => ((R i).pair σ - (R i).whole) (σ.probe A + band σ.pair 2 2))
      l (𝓝 0) := by
  have hb := band_fit_two σ.pair
    (show 2 ≤ wide+2 by unfold wide copies; norm_num)
    (show (2:ℚ) ≤ 100+2 by norm_num)
  simp_rw [Pin.probe, add_right_comm _ A, ← band_add, Pi.sub_apply]
  have hx := σ.fit_add hb ha
  have hf := fa.add_left hb.on σ.disjoint
  simpa only [sub_self] using (h.pair σ hx hf).sub (h.whole hx)

variable [Pen.Steps]

lemma signal_at (hr : Series R l) (hs : Series S l)
    (anti : Signal R S l) (hm : σ.x.src = .M)
    (ha : Fit σ.rest A) (fa : Full σ.rest A) :
    ∀ᶠ i in l, level * weight σ.rest A ≤
      σ.both qi ((R i).whole + (S i).whole) (σ.probe A) := by
  have err := (error_tends hr ha fa).add (error_tends hs ha fa)
  rw [add_zero] at err
  have pos := mul_pos level_pos ha.weight_pos
  filter_upwards [hr.sound, hs.sound, anti σ hm A ha fa, err.eventually (gt_mem_nhds pos)]
    with i hr' hs' hanti herr
  have hq : qi ∈ σ.x.src.coeff := by simp [hm]
  have hm' := (σ.fit_probe ha).mem
  have h1 := hr'.pair_signal_le σ hm' (neg_mem hq) (by simp)
  have h2 := hs'.pair_signal_le σ hm' hq (by simp)
  rw [Anti, ← fa.weight_eq] at hanti
  rw [σ.both_neg] at h1
  rw [σ.both_add, Pi.add_apply]
  linarith only [h1,h2,hanti,herr]

lemma signal_center (hr : Series R l) (hs : Series S l)
    (anti : Signal R S l) (hm : σ.x.src = .M)
    (n : ℕ) (hn : wide ≤ stretch n / 2) :
    ∀ᶠ i in l, level * (stretch n : ℝ)^σ.rest.card ≤
      σ.both qi ((R i).whole + (S i).whole)
        (band p (stretch n / 2) (stretch n / 2)) := by
  have ht : 2 ≤ stretch n / 2 := le_trans (by unfold wide copies; norm_num) hn
  have ht' : 100 ≤ stretch n / 2 := le_trans (by unfold wide copies; norm_num) hn
  have h : ∀ᶠ i in l, Beam (marks p) (arena p) (σ.both qi ((R i).whole + (S i).whole)) := by
    filter_upwards [hr.sound, hs.sound] with i h1 h2
    exact (h1.whole.plus h2.whole).both_beam (by simp [hm])
  have h' : ∀ᶠ i in l, Beam (marks σ.rest) (arena σ.rest)
      (fun A => σ.both qi ((R i).whole + (S i).whole) (σ.probe A)) := by
    filter_upwards [h] with i hi
    unfold Pin.probe
    refine slice_beam ?_ (band_fit_two _ (by unfold wide copies; norm_num) (by norm_num)) σ.disjoint
    rwa [σ.union]
  filter_upwards [h, interpolate_scaled h' (fun _ => signal_at hr hs anti hm) n ht] with i hi hlow
  refine hlow.trans (hi.mono (σ.fit_probe (band_fit_two _ ht ht)).mem
    (band_fit_two _ ht ht).mem ?_)
  rw [σ.split_band]
  exact add_le_add (band_mono _ hn ht') le_rfl

end Signal

section Display

variable {l : Filter ℕ} [l.NeBot]
  {R S : ℕ → Readings p} {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]
  {F G : Pen T C}

lemma high_of_displays (hr : Series R l) (hf : Displays R l F) : High F p where
  ex := hf.ex
  linear := hf.linear
  supp := hf.supp
  dom := hf.dom
  diag ha hd :=
    tendsto_nhds_unique (hf.tends ha) (hr.whole (fit_of_high ha hd))

lemma gaps [Pen.Steps] (hr : Series R l) (hs : Series S l)
    (anti : Signal R S l)
    (hf : Displays R l F) (hg : Displays S l G)
    (n : ℕ) (hn : wide ≤ stretch n / 2) :
    Gaps (fun W => read F p n W + read G p n W) p
      (level * (stretch n : ℝ)^p.card) := by
  have ht := (stretch_pos n).le
  have ht' : 2 ≤ stretch n / 2 := le_trans (by unfold wide copies; norm_num) hn
  have hc := band_fit_two p ht' ht'
  let u (i : ℕ) (W : HMat ℕ) := ((R i).whole + (S i).whole) (stretch n • (W + base p))
  have hu (W : HMat ℕ) (hw : W.Width (marks p)) (hnn : 0 ≤ W) :
      Tendsto (fun i => u i W) l (𝓝 (read F p n W + read G p n W)) := by
    have mh : stretch n • base p ∈ high p := by
      rw [base, smul_smul, mul_one_div]
      exact mem_high_diagId _ (lt_of_lt_of_le (by unfold wide copies; norm_num) hn)
    have mh' : stretch n • (W + base p) ∈ high p := by
      rw [smul_add, add_comm]
      exact (high_domain p).upper mh ((high_pd mh).width.add (hw.rat_smul _))
        (le_add_of_nonneg_right (smul_nonneg ht hnn))
    exact (hf.tends mh').add (hg.tends mh')
  constructor
  · intro x y sw ne
    let σ : Pin p := ⟨x,y,sw,ne⟩
    have hq : (1:ℍ) ∈ σ.x.src.coeff := one_mem _
    apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gap_nonneg σ.sw hq hu)
      tendsto_const_nhds
    filter_upwards [hr.sound, hs.sound] with i h1 h2
    unfold u
    rw [(h1.whole.plus h2.whole).gap_stretch hq ht hc.mem, σ.both_add,
      Pi.add_apply, h1.real_whole σ hc, h2.real_whole σ hc, add_zero, mul_zero]
  · intro x y sw ne hx
    let σ : Pin p := ⟨x,y,sw,ne⟩
    have hm : σ.x.src = .M := hx
    have hq : qi ∈ σ.x.src.coeff := by simp [hm]
    apply ge_of_tendsto (tendsto_gap_nonneg σ.sw hq hu)
    filter_upwards [hr.sound, hs.sound, signal_center hr hs anti hm n hn] with i h1 h2 hi
    unfold u
    rw [(h1.whole.plus h2.whole).gap_stretch hq ht hc.mem, σ.card_split,
      pow_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

end Display

public theorem provePlay [Pen.Steps] : Play where
  test hr hs anti hf hg := by
    refine ⟨high_of_displays hr hf, high_of_displays hs hg, ?_⟩
    filter_upwards [tendsto_stretch.eventually (eventually_ge_atTop (wide * 2))]
      with n hn
    exact gaps hr hs anti hf hg n ((le_div_iff₀ (by norm_num)).mpr hn)

end OAI.NumberTheory.BSD.RADCOM.Paired
