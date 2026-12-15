module

public import OAI.NumberTheory.Beal.JetBounds.Frobenius
public import OAI.NumberTheory.Beal.JetBounds.Separation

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

variable {c : Cut} {I : Sector}

variable [IsGalois ℚ K] [Profiles]

/-- All conjugates, at an iterated shift. -/
theorem realizesProfile_iter (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {f : ℝ → ℝ} (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W c f (σ • x)) (n : ℕ) :
    ∀ σ : Gal(K/ℚ), L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) (σ • x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro σ
    simp_rw [pow_succ, mul_assoc]
    have h := prime_gt v.resPrime
    have hp := pow_pos (one_pos.trans h) n
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate hp) ?_).mpr
    · rw [← mul_smul]
      exact ih _
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

variable {t : ℝ}

theorem period_at (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {D : Band} (hd : Period v.resPrime D) (ht : 0 ≤ t)
    (low : t * D.hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W (.full I) (D.up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, he, _, hb⟩ := available av L hk (Real.log v.resPrime.val) 0 1
  let R := D.scale _ (inv_pos.mpr hk)
  have hr : Period v.resPrime R := by
    rw [Period, Band.hi_scale, Band.lo_scale, hd, mul_left_comm]
  have rl : R.hi * t ≤ Real.log v.resPrime.val := by
    rwa [Band.hi_scale, mul_assoc, mul_comm D.hi, inv_mul_le_iff₀ hk]
  let g := Strip.rect b R t
  have hf : g.Flat R t := Strip.rect_flat ht (rl.trans he)
  have hw : g.Wants (freq v κ 0) D t := by
    rw [freq_zero]
    refine ⟨hf.ceil, fun r _ hn => hf.onBand ?_⟩
    rwa [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have one τ := h.of_realizesProfile (Nat.zero_le _) (hx τ⁻¹) (D.window_up ..) hw.le
  have joint : W.Supplies (.full I) (T.block I 0 1 g) (T.push W x) := by
    rw [← T.joint_unram ((discr_norm v).trans hu) (Nat.zero_le _) le_rfl (by decide)]
    refine (World.supplies_finset_sup ((one 1).mono bot_le)).mpr ?_
    intro σ _
    obtain ⟨τ, rfl⟩ := emb_surj v σ
    exact one τ
  have h₀ : L.RealizesProfile W (.full I) (D.up 0 t) x := by simpa using hx 1
  have lit : W.Has ((T.block I 0 1 g).pull T.lit).raw (fun i w => modO _ (x i w)) :=
    World.supplies_full.mp (Frame.supply_lit h₀.typed h₀.floor joint)
  have lowg : g.Low (threshold v.resPrime 0) :=
    (hf.onBand.low hf.ceil).mono (by rwa [threshold_zero])
  rw [T.lit_block I hr hf lowg hb, has_pull, raw_tap ht] at lit
  have tap := (World.has_tap.mp lit.2).2
  simp only [down_modO] at tap
  rwa [pow_one] at tap

theorem covers (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {ι : Type} [Finite ι] {D : ι → Band} (ht : 0 ≤ t)
    (cover : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ D i)
    (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  have : Nonempty ι := (cover 1 one_pos).nonempty
  let := Fintype.ofFinite ι
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i => (D i).lo) Finset.univ_nonempty
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (fun i => (D i).hi) Finset.univ_nonempty
  have hp := prime_gt v.resPrime
  have pp := one_pos.trans hp
  let R := Strip.period v.resPrime _ (div_pos (D a).pos pp)
  have hi : R.hi = (D a).lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((D z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  refine period_at lower hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (D a).lt.le ht).trans (low a)
  intro σ
  let f (j : ι × Fin (N+1)) (r : ℝ) :=
    (D j.1).up 0 t ((v.resPrime.val:ℝ)^j.2.val * r)
  have hf j : Window 0 (f j) :=
    ((D j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i, n⟩ _
    refine realizesProfile_iter lower hk hu ((D i).window_up ..) ?_ (fun τ => hx τ i) n.val σ
    intro r hr
    by_cases hd : r ∈ D i
    · rw [(D i).up_of_mem _ _ hd, max_eq_right ht, mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low i)
    · rw [(D i).up_of_notMem _ _ hd, mul_zero]
      exact mul_nonneg hk.le (log_prime_pos _).le
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i, n, hn⟩ := cover r hr
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have lt : r < (D i).lo :=
        (hr'.2.trans_eq hi).trans_le (ha i (Finset.mem_univ _))
      exact lt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le h.le)))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [zpow_natCast] at hn
    have lt : n < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le ge) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz i (Finset.mem_univ _))))
    refine ⟨⟨i, n, lt.trans (Nat.lt_succ_self _)⟩, Finset.mem_univ _, ?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D i).up_of_mem _ _ hn).ge
  · exact ⟨(a,0), Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

end OAI.NumberTheory.Beal.Jets
