module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Project
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Physical LP estimates (V.D)

For the real-linear operators `tLP p` and `cLP p` (frequency parameter):
* exact identities with Fourier and differentiation;
* regularity, spectral support, reconstruction and separation;
* one class `LPAPI` giving the moment estimates (and wrappers below).
* Price versions `Stamp.tLP`, `Slip.tLP`, `Tariff.Bill.tLP` etc.

All hypotheses `TReg` on a torus or `CReg` in physical coordinates;
in particular effective spectral localization of the input is not needed
for a projection estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

noncomputable section

open scoped Ultra.Grow

open Ultra Micro Cyl
open scoped ContDiff FastInstances FastInstances.Normed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

/-! ## Exact identities -/

section
open SmoothBranching.Extensions
variable {p : ℝ}

theorem tLP_complex (p : ℝ) (f : V n → ℂ) :
    tLP p f = synth (lpBandC p (analyze f)) := by
  rw [tLP_def, liftReal_complex]
  · rfl
  · intro g
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← flipConj_analyze,
      ← flipConj_lpBandC, synth_flipConj]
    rfl

theorem tLP_clm (p : ℝ) (L : E →L[ℝ] F) (f : V n → E) :
    tLP p (L ∘ f) = L ∘ tLP p f := tLP_map p L.toLinearMap f

theorem tLP_vector (p : ℝ) (f : V n → ι → ℂ) :
    tLP p f = vsynth (lpBand p (vanalyze f)) := by
  funext x i
  rw [vsynth_apply, pr_lpBand, pr_vanalyze, ← tLP_complex]
  exact congrFun (tLP_clm p (ContinuousLinearMap.proj i) f).symm _

theorem tLP_lift (p : ℝ) :
    tLP (n := n) (E := E) p = Physical.lift (lpBandC p) := by
  refine LinearMap.ext fun f => funext fun x => real_dual_ext fun L => ?_
  rw [Physical.lift_real, tLP_def, liftReal]
  exact liftFinite_dual _ f L.toLinearMap x

theorem per_tLP (p : ℝ) (f : V n → E) : TPer (tLP p f) := by
  rw [tLP_lift]
  exact Physical.tper_lift _ _

private theorem lp_fin (hp : 0 < p) :
    FinSupp (fun k : Λ n => (lpBandSym p (freq k) : ℂ)) := by
  change _ ∈ Filter.cofinite
  filter_upwards [tendsto_brk_freq (Filter.eventually_ge_atTop (1 + 2 * p))]
  intro k hk
  by_contra h
  have he := (lpBandSym_support hp (Complex.ofReal_ne_zero.mp h)).1
  exact not_lt.mpr hk ((brk_le_one_add_eucl _).trans_lt (by gcongr))

private theorem lp_real (p : ℝ) :
    flipConj (fun k : Λ n => (lpBandSym p (freq k) : ℂ)) =
      (fun k => (lpBandSym p (freq k) : ℂ)) := by
  funext k
  rw [flipConj_apply, freq_neg, lpBandSym_neg, Complex.conj_ofReal]

theorem sends_tLP (hp : 0 < p) (f : V n → E) :
    Physical.Sends (lpBandC p) f (tLP p f) := by
  rw [tLP_lift]
  exact sends_diag_finite (lp_fin hp) (lp_real p) f

theorem contDiff_tLP (hp : 0 < p) (f : V n → E) :
    ContDiff ℝ ∞ (tLP p f) := by
  rw [tLP_lift]
  exact smooth_lift_diag_finite (lp_fin hp) (lp_real p) f

theorem isCd_cLP (hp : 0 < p) (f : V n → E) : IsCd ∞ (cLP p f) :=
  (cLP_def p f).symm ▸ isCd_putSpots le_rfl (fun _ => contDiff_tLP hp _)

theorem pd_tLP (hp : 0 < p) {f : V n → E} (hf : TPer f) (hc : ContDiff ℝ 1 f) (i : Fin n) :
    pd i (tLP p f) = tLP p (pd i f) := by
  apply ((sends_pd (per_tLP p f) ((contDiff_tLP hp f).of_le (by simp)) i).comp
    (sends_tLP hp f)).unique
  rw [show diffOp i ∘ₗ lpBandC p = lpBandC p ∘ₗ diffOp i by
    refine LinearMap.ext fun _ => funext fun _ => ?_
    simp only [LinearMap.comp_apply, lpBandC_apply, diffOp_apply]
    exact mul_left_comm ..]
  exact (sends_tLP hp _).comp (sends_pd hf hc i)

theorem pds_tLP (hp : 0 < p) {f : V n → E} (hf : TPer f) (l : List (Fin n))
    (hc : ContDiff ℝ l.length f) :
    pds l (tLP p f) = tLP p (pds l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hc
    rw [pds_cons, pds_cons, ih (hc.of_le le_self_add)]
    exact pd_tLP hp (hf.pds l) (hc.pds l (by rw [add_comm])) _

end

/-! ## Spectrum -/

variable [Freq] {α β : Prop} {p q A B : Hy ℝ}
local notation "N" => Freq.N

section

theorem TReg.pd_tLP {f : Hy (V n → E)} (hf : TReg f) (hp : Scale p) (i : Fin n) :
    Ev (pd i (tLP p f) = tLP p (pd i f)) := by
  filter_upwards [hp.pos, hf.per, hf.cd 1] with _ h a b using Stat.pd_tLP h a b i

omit [Freq] in
private theorem proj_le (x : V n) (a : ℂ) (p : ℝ) :
    ‖(lpBandSym p x : ℂ) * a‖ ≤ ‖a‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lpBandSym_nonneg ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (lpBandSym_le_one ..)

protected theorem TReg.tLP [PacketAPI] {f : Hy (V n → E)} (hf : TReg f) (p : Hy ℝ) :
    TReg (tLP p f) := by
  obtain ⟨ι, _, L, R, h⟩ := Pay.frame E
  suffices t : TReg (L ∘ tLP p f) from (t.map R).congr (.of_forall (funext fun _ => h _))
  refine .pi fun i => ?_
  let M := (ContinuousLinearMap.proj i).comp L
  have s : Soft (lpBandC p (analyze (M ∘ f))) :=
    (hf.map M).soft.of_le fun k => .of_le (.of_forall (norm_nonneg _)) (.of_forall (proj_le _ _ _))
  exact s.reg_synth.congr (.of_forall ((tLP_complex p (M ∘ f)).symm.trans (tLP_clm p M f)))

variable {f g : Hy (V n → E)} {k : Hy (Λ n)}

theorem Spect.of_tLP (h : Spect (tLP p f) k) (hp : Ev (0 < p)) : Spect f k := by
  obtain ⟨L, h⟩ := h
  refine ⟨L, fun h' => h (h'.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_))⟩
  exact hp.mono fun hp => by rw [(sends_tLP hp f).project, lpBandC_apply]; exact proj_le ..

theorem Spect.tLP_ne (h : Spect (tLP p f) k) (hp : Ev (0 < p)) :
    Ev (lpBandSym p (freq k) ≠ 0) := by
  obtain ⟨L, h⟩ := h
  rw [ev_not]
  intro he
  refine h (.of_zero ?_)
  filter_upwards [hp, he] with _ hp he
  rw [(sends_tLP hp f).project, lpBandC_apply, he, Complex.ofReal_zero, zero_mul, norm_zero]

theorem Spect.tLP_brk (h : Spect (tLP p f) k) (hp : Ev (1 ≤ p)) :
    Ev (brk (freq k) ∈ Set.Icc (p / 2) (3 * p)) := by
  filter_upwards [hp, h.tLP_ne (hp.mono (zero_lt_one.trans_le ·))] with _ a b
  exact lpBandSym_brk a b

omit [Freq] in
theorem eucl_eq_rad (x : V n) : eucl x = rad x := by
  simp only [eucl, rad, sq, dotProduct]

omit [Freq] in
theorem eucl_bound (x : Hy (V n)) : eucl x ≐ ‖x‖ := by
  have hu : Ev (eucl x ≤ Real.sqrt n * ‖x‖) := .of_forall (by intro; rw [eucl_eq_rad]; exact rad_le x)
  have hl : Ev (‖x‖ ≤ eucl x) := .of_forall (norm_le_eucl x)
  ugrow [hu, hl]

theorem Spect.tLP_upper (h : Spect (tLP p f) k) (hp : Ev (0 < p)) : ‖freq k‖ ≲ p := by
  have hu : Ev (‖freq k‖ < 2 * p) := (hp.and (h.tLP_ne hp)).mono fun ⟨a,b⟩ =>
    (norm_le_eucl _).trans_lt (lpBandSym_support a b).1
  ugrow [hu]

theorem Spect.tLP_lower (h : Spect (tLP p f) k) (hp : Ev (0 < p)) (hne : Ev (p ≠ 1)) :
    p ≲ ‖freq k‖ := by
  have hl : Ev (p / 2 < eucl (freq k)) := (hp.and ((h.tLP_ne hp).and hne)).mono fun ⟨a,b,c⟩ =>
    (lpBandSym_support a b).2 c
  ugrow [hp, hl, eucl_bound (freq k)]

theorem High.ne_one_tLP (hp : High p) : Ev (p ≠ 1) :=
  hp.large.strict.lt.mono fun h he => (ne_of_lt h) (congrArg _ he.symm)

variable [PacketAPI]

theorem TReg.packed_tLP (h : TReg f) (hp : Ev (0 < p)) (hne : Ev (p ≠ 1)) (b : Budget) :
    Packed b p (tLP p f) :=
  ⟨h.tLP p, fun _ hk => ⟨b.of_bound (hk.tLP_upper hp), b.of_bound (hk.tLP_lower hp hne)⟩⟩

theorem TReg.bundle_tLP (h : TReg f) (hp : Scale p) :
    Bundle True p (tLP p f) :=
  ⟨⟨h.tLP p, fun _ hk => subpow.of_bound (hk.tLP_upper hp.pos)⟩,
    fun _ h' => h.packed_tLP hp.pos h'.ne_one_tLP _⟩

protected theorem Bundle.tLP (h : Bundle α p f) (hq : Scale q) : Bundle α p (tLP q f) := by
  have hr := h.low.reg.tLP q
  exact ⟨⟨hr, fun _ hk => h.low.spect (hk.of_tLP hq.pos)⟩, fun a b =>
    ⟨hr, fun _ hk => (h.packet a b).spect (hk.of_tLP hq.pos)⟩⟩

protected theorem Fuzz.tLP (h : f ≋ g) (hf : TReg f) (hg : TReg g) (hp : Ev (0 < p)) :
    tLP p f ≋ tLP p g := by
  suffices tLP p (f - g) ≋ 0 by simpa only [map_sub, Fuzz.sub_zero_iff] using this
  exact ((hf.sub hg).tLP p).fuzz_iff.mpr fun k hk =>
    (hf.sub hg).fuzz_iff.mp (Fuzz.sub_zero_iff.mpr h) k (hk.of_tLP hp)

end

section
variable [Later]

omit [FiniteDimensional ℝ E] in
protected theorem Fuzz.patchSum {f g : Hy (ℤ → V 4 → E)} {η : V 4 → ℝ}
    (hη : Mask η) (h : ∀ j : Hy ℤ, f j ≋ g j) :
    patchSum η f ≋ patchSum η g := by
  refine .of_spot (.of_forall ?_) fun k => ?_
  · intro; rw [patchSum_at_zero, patchSum_at_zero] <;> exact hη.annular
  · obtain ⟨s, hs, he⟩ := spot_patchSum (E := E) hη.annular k poly
    refine (Fuzz.of_eq (he.mono fun h => h f)).trans
      (Fuzz.trans ?_ (Fuzz.of_eq (he.mono fun h => (h g).symm)))
    refine (Fuzz.hsum hs fun j _ => ?_).spot k
    simpa only [Film.shell_push] using (Film.shell_good j hη).push_fuzz (h j)

variable [PacketAPI] {f g : Hy (V 4 → E)}

protected theorem Fuzz.cLP (h : f ≋ g) (hf : CReg f) (hg : CReg g) (hp : Ev (0 < p)) :
    cLP p f ≋ cLP p g := by
  simp only [cLP_def]
  exact .patchSum mask_spotOut fun j =>
    (h.spot j).tLP ((cReg_iff.mp hf).2 j) ((cReg_iff.mp hg).2 j) hp

variable [BridgeAPI]

theorem CReg.bundle_cLP (h : CReg f) (hp : Scale p) : CBundle True p (cLP p f) := by
  simp only [cLP_def]
  exact .patchSum mask_spotOut hp fun j => ((cReg_iff.mp h).2 j).bundle_tLP hp

protected theorem CBundle.cLP (h : CBundle α p f) (hp : Scale p) (hq : Scale q) :
    CBundle α p (cLP q f) := by
  simp only [cLP_def]
  exact .patchSum mask_spotOut hp fun j => (h.spot j).tLP hq

end

/-! ### Separation test -/

section
variable [PacketAPI]

theorem Bundle.tLP_fuzz {f : Hy (V n → E)}
    (h : Bundle α p f) (hp : Scale p) (hq : Scale q)
    (hs : ¬ (q ≲ₛ p ∧ (α → p ≲ₛ q))) :
    tLP q f ≋ 0 := by
  have a := h.tLP hq
  have b := TReg.bundle_tLP h.low.reg hq
  by_cases hg : q ≲ₛ p
  · obtain ⟨ha, h'⟩ := Classical.not_imp.mp (mt (And.intro hg) hs)
    have hp' : High p := ⟨hp.pos, fun g => h' (g.trans hq.lower), hp.upper⟩
    exact a.tiny_of_separated b ha hp' h'
  · have hq' : High q := ⟨hq.pos, fun g => hg (g.trans hp.lower), hq.upper⟩
    exact b.tiny_of_separated a trivial hq' hg

theorem CBundle.cLP_fuzz [Later] [BridgeAPI] {f : Hy (V 4 → E)}
    (h : CBundle α p f) (hp : Scale p) (hq : Scale q)
    (hs : ¬ (q ≲ₛ p ∧ (α → p ≲ₛ q))) :
    cLP q f ≋ 0 := by
  have a := h.cLP hp hq
  have b := CReg.bundle_cLP h.low.reg hq
  by_cases hg : q ≲ₛ p
  · obtain ⟨ha, h'⟩ := Classical.not_imp.mp (mt (And.intro hg) hs)
    have hp' : High p := ⟨hp.pos, fun g => h' (g.trans hq.lower), hp.upper⟩
    exact a.tiny_of_separated b ha hp' h'
  · have hq' : High q := ⟨hq.pos, fun g => hg (g.trans hp.lower), hq.upper⟩
    exact b.tiny_of_separated a trivial hq' hg
end

/-! ## Reconstruction on `blocks N` -/

section
variable [PacketAPI]

theorem Low.sum_tLP {f : Hy (V n → E)} (h : Low p f) (hsmall : p ≺ₛ N ^ 3) :
    (∑ i ∈ blocks N, tLP (2 ^ i) f) ≋ f := by
  refine Fuzz.sub_zero_iff.mp (((TReg.hsum (blocks_card.mono subpow_le_poly)
    fun i _ => h.reg.tLP _).sub h.reg).fuzz_iff.mpr fun k hk => ?_)
  have hk' : Spect f k := by
    rcases hk.sub with hk|hk
    · obtain ⟨i, _, hi⟩ := hk.hsum (blocks_card.mono subpow_le_poly)
      exact hi.of_tLP (.of_forall (pow_pos (by norm_num) _))
    exact hk
  have htop : Ev (0 < (2:ℝ) ^ lastBlock N) := .of_forall (pow_pos (by norm_num) _)
  have hlow : eucl (freq k) ≺ₛ 2 ^ lastBlock N := by
    ugrow [h.spect hk', hsmall, lastBlock_size, eucl_bound (freq k)]
  have hle : Ev (eucl (freq k) ≤ 2 ^ lastBlock N) := by
    filter_upwards [htop, hlow.strict.lt] with _ a b
    exact (le_abs_self _).trans (b.le.trans_eq (abs_of_pos a))
  obtain ⟨L, hn⟩ := hk
  refine hn (.of_zero ?_)
  filter_upwards [htop, hle] with _ a b
  let φ := (analyze.restrictScalars ℝ) ∘ₗ L.toLinearMap.compLeft (V n)
  have hφ (i : ℕ) : φ (tLP (2 ^ i) f) = lpBandC (2 ^ i) (φ f) :=
    (sends_tLP (by positivity) f).project L
  change ‖φ (_ - _) k‖ = _
  rw [map_sub, map_sum]
  simp only [hφ]
  rw [← LinearMap.sum_apply, blocks, lpBandC_sum, Pi.sub_apply, lpLowC_apply,
    lpLowSym_eq_one a b, Complex.ofReal_one, one_mul, sub_self, norm_zero]

theorem CLow.sum_cLP [Later] {f : Hy (V 4 → E)} (h : CLow p f) (hsmall : p ≺ₛ N ^ 3) :
    (∑ i ∈ blocks N, cLP (2 ^ i) f) ≋ f := by
  simp only [cLP_def, ← map_sum]
  refine (Fuzz.patchSum mask_spotOut ?_).trans
    (.of_eq (h.zero.mono fun hz => putSpots_spot hz))
  intro j
  simp only [Finset.sum_apply]
  exact (h.spot j).sum_tLP hsmall

omit [PacketAPI] in
theorem blocks_subset_card {s : Hy (Finset ℕ)} (hs : Ev (s ⊆ blocks N)) :
    ↑s.card ≲ₛ 1 :=
  .trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (hs.mono fun h => Nat.cast_le.mpr (Finset.card_le_card h))) blocks_card

variable {s : Hy (Finset ℕ)}

omit [PacketAPI] in
private theorem missing_card : Nat.cast (blocks N \ s).card ≲[poly] 1 :=
  (blocks_subset_card (.of_forall (by intro; exact Finset.sdiff_subset))).mono subpow_le_poly

omit [PacketAPI] in
private theorem missing {i : Hy ℕ} (hi : Ev (i ∈ blocks N \ s)) :
    Ev (i ∈ blocks N) ∧ ¬ Ev (i ∈ s) :=
  ⟨hi.mono (fun h => (Finset.mem_sdiff.mp h).1),
    ev_not.mp (hi.mono fun h => (Finset.mem_sdiff.mp h).2)⟩

omit [PacketAPI] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem remainder_fuzz {f : Hy (V n → E)} {u : Hy (ℕ → V n → E)}
    (hs : Ev (s ⊆ blocks N)) (h : (∑ i ∈ blocks N, u i) ≋ f) :
    (∑ i ∈ blocks N \ s, u i) ≋ f - ∑ i ∈ s, u i :=
  (Fuzz.of_eq (hs.mono fun h => Finset.sum_sdiff_eq_sub h)).trans (h.sub (.refl _))

omit [PacketAPI] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem complete_fuzz {f : Hy (V n → E)} {u : Hy (ℕ → V n → E)}
    (hs : Ev (s ⊆ blocks N)) (h : (∑ i ∈ blocks N, u i) ≋ f)
    (hm : ∀ i : Hy ℕ, Ev (i ∈ blocks N \ s) → u i ≋ 0) :
    (∑ i ∈ s, u i) ≋ f := by
  have z := (remainder_fuzz hs h).symm.trans (.hsum (g := fun _ => 0) missing_card hm)
  simp only [Finset.sum_const_zero, Fuzz.sub_zero_iff] at z
  exact z.symm

namespace Bundle

variable {f : Hy (V n → E)}

theorem sum_tLP (h : Bundle α p f)
    (hs : Ev (s ⊆ blocks N)) : Bundle α p (∑ i ∈ s, tLP (2 ^ i) f) := by
  refine .hsum ((blocks_subset_card hs).mono subpow_le_poly) fun i hi => h.tLP ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem reconstruct (h : Bundle α p f) (hp : Scale p) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (hit : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → 2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → Ev (i ∈ s)) :
    (∑ i ∈ s, tLP (2 ^ i) f) ≋ f := by
  refine complete_fuzz hs (h.low.sum_tLP hsmall) fun i hi => ?_
  obtain ⟨hi, hm⟩ := missing hi
  exact h.tLP_fuzz hp (block_scale hi) fun h => hm (hit i hi h.1 h.2)
end Bundle

namespace CBundle

variable [Later] [BridgeAPI]

variable {f : Hy (V 4 → E)}

theorem sum_cLP (h : CBundle α p f) (hp : Scale p)
    (hs : Ev (s ⊆ blocks N)) : CBundle α p (∑ i ∈ s, cLP (2 ^ i) f) := by
  refine .hsum ((blocks_subset_card hs).mono subpow_le_poly) fun i hi => h.cLP hp ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem reconstruct (h : CBundle α p f) (hp : Scale p) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (hit : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → 2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → Ev (i ∈ s)) :
    (∑ i ∈ s, cLP (2 ^ i) f) ≋ f := by
  refine complete_fuzz hs (h.low.sum_cLP hsmall) fun i hi => ?_
  obtain ⟨hi, hm⟩ := missing hi
  exact h.cLP_fuzz hp (block_scale hi) fun h => hm (hit i hi h.1 h.2)
end CBundle

theorem Bundle.remainder {f : Hy (V n → E)}
    (h : Bundle α p f) (hp : Scale p) (hsmall : p ≺ₛ N ^ 3) (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    Low q (f - ∑ i ∈ s, tLP (2 ^ i) f) := by
  have reg := (h.sub (h.sum_tLP hs)).low.reg
  refine (Bundle.fuzz (α := False) (.hsum missing_card ?_) reg
    (remainder_fuzz hs (h.low.sum_tLP hsmall))).low
  intro i hi
  obtain ⟨hi, hm⟩ := missing hi
  have hi' := block_scale hi
  have hl := (TReg.bundle_tLP h.low.reg hi').low
  by_cases ha : 2 ^ i ≲ₛ p ∧ (α → p ≲ₛ 2 ^ i)
  · exact (hl.mono (miss i hi hm ha.1 ha.2)).bundle
  exact Bundle.zero.fuzz hl.reg (h.tLP_fuzz hp hi' ha).symm

theorem CBundle.remainder [Later] [BridgeAPI] {f : Hy (V 4 → E)}
    (h : CBundle α p f) (hp : Scale p) (hsmall : p ≺ₛ N ^ 3) (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    CLow q (f - ∑ i ∈ s, cLP (2 ^ i) f) := by
  have reg := (h.sub (h.sum_cLP hp hs)).low.reg
  refine (CBundle.fuzz (α := False) (.hsum missing_card ?_) reg
    (remainder_fuzz hs (h.low.sum_cLP hsmall))).low
  intro i hi
  obtain ⟨hi, hm⟩ := missing hi
  have hi' := block_scale hi
  have hl := (CReg.bundle_cLP h.low.reg hi').low
  by_cases ha : 2 ^ i ≲ₛ p ∧ (α → p ≲ₛ 2 ^ i)
  · exact (hl.mono (miss i hi hm ha.1 ha.2)).bundle
  exact CBundle.zero.fuzz hl.reg (h.cLP_fuzz hp hi' ha).symm
end

/-! ## Moment input

A finite convolution, total variation bounded and effective radius
`Oₛ(1/p)`, works on every regular field to negligible error.
This slightly stronger form of the usual moment input is convenient
because it works unchanged with arbitrary tariffs.
-/

structure LPStencil (p : Hy ℝ) (s : Hy (Finset (Λ n))) (w : Hy (Λ n → ℝ))
    (z : Hy (Λ n → V n)) : Prop where
  mass : (∑ k ∈ s, |w k|) ≲ 1
  nz ⦃k : Hy (Λ n)⦄ : Ev (k ∈ s) → Ev (w k ≠ 0)
  short ⦃k : Hy (Λ n)⦄ : Ev (k ∈ s) → ‖z k‖ ≲ₛ p⁻¹
  approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Hy (V n → E)} (hf : TReg f) :
    (∑ k ∈ s, w k • (fun x => f (z k + x))) ≋ tLP p f

omit [Freq] in
class LPAPI : Prop where
  stencil [Freq] (n : ℕ) {p : Hy ℝ} (hp : Scale p) :
    ∃ s w z, LPStencil (n := n) p s w z

variable {b : Budget}

omit [FiniteDimensional ℝ E] in
theorem TReg.hsum_weights {J : Hy Type} [Testable J]
    {s : Family (Finset J)} {w : Family (J → ℝ)} {f : Family (J → V n → E)}
    (hw : (∑ j ∈ s, |w j|) ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → TReg (f j)) :
    TReg (∑ j ∈ s, w j • f j) where
  per := by
    have hc : Ev (∀ j ∈ s, TPer (f j)) :=
      Testable.ev_all fun j => ev_imp.mpr fun hj => (h j hj).per
    filter_upwards [hc] with i hi
    intro x k
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j hj => congrArg _ (hi j hj x k)
  mod x k := by
    refine ((hsum_jet ?_ k).mono hw)
    intro j hj l
    exact (((h j hj).mod x l).const_smul (.refl (w j))).mono (.of_ev_eq (.of_forall (mul_one _)))

namespace LPStencil

variable {s : Hy (Finset (Λ n))} {w : Hy (Λ n → ℝ)} {z : Hy (Λ n → V n)}

theorem mass_mul (h : LPStencil p s w z) : (∑ k ∈ s, |w k * A|) ≲[b] A := by
  simp only [abs_mul, ← Finset.sum_mul]
  ugrow [h.mass]

omit [FiniteDimensional ℝ E] in
theorem point {f : Hy (Λ n → V n → E)} {g : Hy (V n → E)}
    (h : LPStencil p s w z) (he : (∑ k ∈ s, w k • f k) ≋ g) (hA : Tame A)
    {x : Hy (V n)} (hf : ∀ k : Hy (Λ n), Ev (k ∈ s) → ‖f k x‖ ≲[b] A) :
    ‖g x‖ ≲[b] A := by
  have ha : ‖(∑ k ∈ s, w k • f k) x‖ ≲[b] A := by
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact .trans (GRel.norm_hsum (fun k hk => Pay.rsmul .rfl (hf k hk))) h.mass_mul
  have hb := b.of_bound (((he.symm.norm_sub x).rel hA).strict.bound)
  exact .trans (.of_ev_eq (.of_forall (congrArg norm (sub_add_cancel _ _).symm))) (Pay.add hb ha)

end LPStencil

variable {I : Hy Type}

namespace LPStencil

variable {s : Hy (Finset (Λ (n+1)))} {w : Hy (Λ (n+1) → ℝ)} {z : Hy (Λ (n+1) → V (n+1))}

variable [PacketAPI]

omit [FiniteDimensional ℝ E] in
theorem slice {f : Hy (Λ (n+1) → V (n+1) → E)} {g : Hy (V (n+1) → E)}
    (h : LPStencil p s w z) (he : (∑ k ∈ s, w k • f k) ≋ g) (hA : Tame A)
    (hg : TReg g)
    (hf : ∀ k : Hy (Λ (n+1)), Ev (k ∈ s) → TReg (f k) ∧ Slice b (f k) A) :
    Slice b g A :=
  (Slice.hsum_weighted h.mass_mul (fun k hk => (hf k hk).2.rsmul .rfl)).fuzz hA
    (.hsum_weights (poly.of_bound h.mass) fun k hk => (hf k hk).1) hg he

theorem cost {t : Tariff b I} {f : Family (Λ (n+1) → I → V (n+1) → ι → ℂ)}
    {g : Family (I → V (n+1) → ι → ℂ)} (h : LPStencil p s w z)
    (he : ∀ i : Family I, (∑ k ∈ s, w k • f k i) ≋ g i) (hA : Tame A)
    (hg : ∀ i : Family I, TReg (g i))
    (hf : ∀ k : Hy (Λ (n+1)), Ev (k ∈ s) → (∀ i : Family I, TReg (f k i)) ∧ t.SliceCost (f k) A) :
    t.SliceCost g A := by
  refine (Tariff.SliceCost.hsum (f := fun k => w k • f k) hA.nz h.mass_mul (fun k hk =>
    (hf k hk).2.rsmul .rfl (h.nz hk))).fuzz hA (fun i => ?_) hg (fun i => ?_)
  · simp only [Finset.sum_apply, Pi.smul_apply]
    exact .hsum_weights (poly.of_bound h.mass) fun k hk => (hf k hk).1 i
  · simp only [Finset.sum_apply, Pi.smul_apply]
    exact he i

end LPStencil

section

variable [LPAPI]

theorem TReg.tLP_local {f : Hy (V n → E)} (hf : TReg f) (hp : Scale p) (hA : Tame A)
    {x : Hy (V n)} (hl : ∀ y : Hy (V n), p * ‖y - x‖ ≲ₛ 1 → ‖f y‖ ≲[b] A) :
    ‖tLP p f x‖ ≲[b] A := by
  obtain ⟨s,w,z,h⟩ := LPAPI.stencil n hp
  refine h.point (h.approx hf) hA fun k hk => hl _ ?_
  simp only [add_sub_cancel_right]
  fgrow [h.short hk]

theorem TReg.tLP_point {f : Hy (V n → E)} (hf : TReg f) (hp : Scale p)
    {x : Hy (V n)} (hl : ∀ y : Hy (V n), p * ‖y - x‖ ≲ₛ 1 → Tiny ‖f y‖) :
    Tiny ‖tLP p f x‖ := by
  intro he
  obtain ⟨m, hm⟩ := bound_poly_iff.mp he
  have ha := Freq.tame.inv.pow (m+1)
  have hv := hf.tLP_local hp ha (fun y h => (hl y h).small ha)
  have h' : 1 ≲ₛ N^m * ‖tLP p f x‖ := by ugrow [hm]
  apply Freq.large
  simp only [pow_succ, inv_pow] at hv
  fgrow [h', hv]

variable [PacketAPI]

protected theorem Slice.tLP {f : Hy (V (n+1) → E)} (h : Slice b f A)
    (hf : TReg f) (hp : Scale p) (hA : Tame A) :
    Slice b (tLP p f) A := by
  obtain ⟨s,w,z,t⟩ := LPAPI.stencil (n+1) hp
  exact t.slice (t.approx hf) hA (hf.tLP _) fun _ _ => ⟨hf.shift _, h.shift hA.nz hf _⟩

protected theorem Tariff.SliceCost.tLP [Testable I] {t : Tariff b I}
    {f : Family (I → V (n+1) → ι → ℂ)} (h : t.SliceCost f A)
    (hf : ∀ i : Family I, TReg (f i)) (hp : Scale p) (hA : Tame A) :
    t.SliceCost (fun i => tLP p (f i)) A := by
  obtain ⟨s,w,z,g⟩ := LPAPI.stencil (n+1) hp
  exact g.cost (f := fun k i x => f i (z k + x)) (fun i => g.approx (hf i)) hA
    (fun i => (hf i).tLP _) fun _ _ => ⟨fun i => (hf i).shift _, h.shift hf _⟩

end

/-! ## Price versions -/

section
variable [PacketAPI] [LPAPI]

namespace Stamp

variable {f : Hy (V n → E)} {s : Hy (Finset ℕ)}

protected theorem tLP (h : Stamp α p f A) (hq : Scale q) :
    Stamp True q (tLP q f) A :=
  ⟨hq, h.tame, h.bundle.low.reg.bundle_tLP hq,
    fun _ => h.low.reg.tLP_local hq h.tame fun y _ => h.sup y⟩

theorem tLP_same (h : Stamp α p f A) (hq : Scale q) :
    Stamp α p (tLP q f) A :=
  ⟨h.scale, h.tame, h.bundle.tLP hq, (h.tLP hq).sup⟩

theorem sum_tLP (h : Stamp α p f A) (hs : Ev (s ⊆ blocks N)) :
    Stamp α p (∑ j ∈ s, tLP (2 ^ j) f) A := by
  refine .hsum h.scale h.tame (blocks_subset_card hs) fun i hi => h.tLP_same ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem remainder (h : Stamp α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    Stamp False q (f - ∑ j ∈ s, tLP (2 ^ j) f) A :=
  ⟨hq, h.tame, (h.bundle.remainder h.scale hsmall hs miss).bundle,
    (h.sub (h.sum_tLP hs)).sup⟩

end Stamp

namespace CStamp

variable [Later] [BridgeAPI]
variable {f : Hy (V 4 → E)} {s : Hy (Finset ℕ)}

protected theorem cLP (h : CStamp α p f A) (hq : Scale q) :
    CStamp True q (cLP q f) A := by
  simp only [cLP_def]
  exact .patchSum mask_spotOut fun j => (h.spot j).tLP hq

theorem cLP_same (h : CStamp α p f A) (hq : Scale q) :
    CStamp α p (cLP q f) A :=
  ⟨h.scale, h.tame, h.bundle.cLP h.scale hq, (h.cLP hq).sup⟩

theorem sum_cLP (h : CStamp α p f A) (hs : Ev (s ⊆ blocks N)) :
    CStamp α p (∑ j ∈ s, cLP (2 ^ j) f) A := by
  refine .hsum h.scale h.tame (blocks_subset_card hs) fun i hi => h.cLP_same ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem remainder (h : CStamp α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    CStamp False q (f - ∑ j ∈ s, cLP (2 ^ j) f) A :=
  ⟨hq, h.tame, (h.bundle.remainder h.scale hsmall hs miss).bundle,
    (h.sub (h.sum_cLP hs)).sup⟩

end CStamp

namespace Slip

variable {f : Hy (V (n+1) → E)} {s : Hy (Finset ℕ)}

protected theorem tLP (h : Slip α p f A) (hq : Scale q) :
    Slip True q (tLP q f) A :=
  ⟨hq, h.tame, h.bundle.low.reg.bundle_tLP hq,
    h.slice.tLP h.low.reg hq h.tame⟩

theorem tLP_same (h : Slip α p f A) (hq : Scale q) :
    Slip α p (tLP q f) A :=
  ⟨h.scale, h.tame, h.bundle.tLP hq, (h.tLP hq).slice⟩

theorem sum_tLP (h : Slip α p f A) (hs : Ev (s ⊆ blocks N)) :
    Slip α p (∑ j ∈ s, tLP (2 ^ j) f) A := by
  refine .hsum h.scale h.tame (blocks_subset_card hs) fun i hi => h.tLP_same ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem remainder (h : Slip α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    Slip False q (f - ∑ j ∈ s, tLP (2 ^ j) f) A :=
  ⟨hq, h.tame, (h.bundle.remainder h.scale hsmall hs miss).bundle,
    (h.sub (h.sum_tLP hs)).slice⟩

end Slip

namespace CSlip

variable [Later] [BridgeAPI]
variable {f : Hy (V 4 → E)} {s : Hy (Finset ℕ)}

protected theorem cLP (h : CSlip α p f A) (hq : Scale q) :
    CSlip True q (cLP q f) A := by
  simp only [cLP_def]
  exact .patchSum mask_spotOut fun j => (h.spot j).tLP hq

theorem cLP_same (h : CSlip α p f A) (hq : Scale q) :
    CSlip α p (cLP q f) A :=
  ⟨h.scale, h.tame, h.bundle.cLP h.scale hq, (h.cLP hq).slice⟩

theorem sum_cLP (h : CSlip α p f A) (hs : Ev (s ⊆ blocks N)) :
    CSlip α p (∑ j ∈ s, cLP (2 ^ j) f) A := by
  refine .hsum h.scale h.tame (blocks_subset_card hs) fun i hi => h.cLP_same ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem remainder (h : CSlip α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    CSlip False q (f - ∑ j ∈ s, cLP (2 ^ j) f) A :=
  ⟨hq, h.tame, (h.bundle.remainder h.scale hsmall hs miss).bundle,
    (h.sub (h.sum_cLP hs)).slice⟩

end CSlip

namespace Tariff.Bill

variable [Testable I] {t : Tariff subpow I}
variable {f : Family (I → V (n+1) → ι → ℂ)} {s : Hy (Finset ℕ)}

protected theorem tLP (h : t.Bill α p f A) (hq : Scale q) :
    t.Bill True q (fun i => tLP q (f i)) A :=
  ⟨hq, h.tame, fun i => (h.bundle i).low.reg.bundle_tLP hq,
    h.cost.tLP (fun i => (h.low i).reg) hq h.tame⟩

theorem tLP_same (h : t.Bill α p f A) (hq : Scale q) :
    t.Bill α p (fun i => tLP q (f i)) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).tLP hq, (h.tLP hq).cost⟩

theorem sum_tLP (h : t.Bill α p f A) (hs : Ev (s ⊆ blocks N)) :
    t.Bill α p (fun i => ∑ j ∈ s, tLP (2 ^ j) (f i)) A := by
  suffices t.Bill α p (∑ j ∈ s, fun i => tLP (2 ^ j) (f i)) A from
    this.congr (.of_forall (funext fun _ => Finset.sum_apply ..))
  refine .hsum h.scale h.tame (blocks_subset_card hs) fun i hi => h.tLP_same ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem remainder (h : t.Bill α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    t.Bill False q (fun i => (f i) - ∑ j ∈ s, tLP (2 ^ j) (f i)) A :=
  ⟨hq, h.tame, fun i => ((h.bundle i).remainder h.scale hsmall hs miss).bundle,
    (h.sub (h.sum_tLP hs)).cost⟩

end Tariff.Bill

namespace Tariff.CBill

variable [Later] [BridgeAPI]
variable [Testable I] {t : Tariff subpow I}
variable {f : Family (I → V 4 → ι → ℂ)} {s : Hy (Finset ℕ)}

protected theorem cLP (h : t.CBill α p f A) (hq : Scale q) :
    t.CBill True q (fun i => cLP q (f i)) A := by
  simp only [cLP_def]
  exact .patchSum (f := fun j i => tLP q (Cyl.spot j (f i))) mask_spotOut fun j => (h.spot j).tLP hq

theorem cLP_same (h : t.CBill α p f A) (hq : Scale q) :
    t.CBill α p (fun i => cLP q (f i)) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).cLP h.scale hq, (h.cLP hq).cost⟩

theorem sum_cLP (h : t.CBill α p f A) (hs : Ev (s ⊆ blocks N)) :
    t.CBill α p (fun i => ∑ j ∈ s, cLP (2 ^ j) (f i)) A := by
  suffices t.CBill α p (∑ j ∈ s, fun i => cLP (2 ^ j) (f i)) A from
    this.congr (.of_forall (funext fun _ => Finset.sum_apply ..))
  refine .hsum h.scale h.tame (blocks_subset_card hs) fun i hi => h.cLP_same ?_
  exact block_scale ((hi.and hs).mono fun h => h.2 h.1)

theorem remainder (h : t.CBill α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬ Ev (i ∈ s) →
      2 ^ i ≲ₛ p → (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    t.CBill False q (fun i => (f i) - ∑ j ∈ s, cLP (2 ^ j) (f i)) A :=
  ⟨hq, h.tame, fun i => ((h.bundle i).remainder h.scale hsmall hs miss).bundle,
    (h.sub (h.sum_cLP hs)).cost⟩

end Tariff.CBill
end

/-! ## Regularizing rough inputs -/

omit [Freq] in
theorem analyze_bound {f : Hy (V n → ℂ)}
    (hc : Ev (Continuous f)) (h : ∀ x : Hy (V n), ‖f x‖ ≲[b] A) (k : Hy (Λ n)) :
    ‖analyze f k‖ ≲[b] A := by
  obtain ⟨C,hC,_,he⟩ := uniform_norm f A h
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hC
  filter_upwards [he, hc] with _ a b
  simpa using (ball_analyze b a).coord k

section
variable [PacketAPI]

private theorem reg_tlp_c {f : Hy (V n → ℂ)} (hp : Scale p)
    (hc : Ev (Continuous f)) (h : ∀ x : Hy (V n), ‖f x‖ ≲[poly] 1) :
    TReg (tLP p f) := by
  simp only [tLP_complex]
  apply Soft.reg_synth
  refine .of_supported (fun k => .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (proj_le _ _ _))) (analyze_bound hc h k)) fun k hk => ?_
  have hu : Ev (‖freq k‖ < 2 * p) := by
    filter_upwards [hk, hp.pos] with _ hk hp
    rw [lpBandC_apply] at hk
    exact (norm_le_eucl _).trans_lt (lpBandSym_support hp
      (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hk))).1
  fgrow [hu, hp.tame]

theorem bundle_tLP {f : Hy (V n → E)} (hp : Scale p)
    (hc : Ev (Continuous f)) (h : ∀ x : Hy (V n), ‖f x‖ ≲[poly] 1) :
    Bundle True p (tLP p f) := by
  have hr : TReg (tLP p f) := by
    obtain ⟨ι, _, L, R, he⟩ := Pay.frame E
    suffices t : TReg (L ∘ tLP p f) from (t.map R).congr (.of_forall (funext fun _ => he _))
    refine .pi fun i => ?_
    let M := (ContinuousLinearMap.proj i).comp L
    exact (reg_tlp_c hp (hc.mono (M.continuous.comp ·))
      (fun x => Pay.map M (h x))).congr (.of_forall (tLP_clm p M f))
  refine ⟨⟨hr, fun _ hk => subpow.of_bound (hk.tLP_upper hp.pos)⟩,
    fun _ hi => ⟨hr, fun _ hk => ?_⟩⟩
  exact ⟨subpow.of_bound (hk.tLP_upper hp.pos), subpow.of_bound (hk.tLP_lower hp.pos hi.ne_one_tLP)⟩

theorem bundle_cLP [Later] [BridgeAPI] {f : Hy (V 4 → E)} (hp : Scale p)
    (hc : Ev (IsCd 0 f)) (h : ∀ x : Hy (V 4), ‖f x‖ ≲[poly] 1) :
    CBundle True p (cLP p f) := by
  simp only [cLP_def]
  exact .patchSum mask_spotOut hp fun j => bundle_tLP hp
    (hc.mono fun h => (h.contDiff_spot (by simp) j).continuous)
    (look_bound mask_spotIn h j)

end

/-! ## LP commutator with multiplication -/

open ContinuousLinearMap

section
variable {K : Type} [RCLike K] [NormedSpace K E] [NormedSpace K F]

@[expose] def lpComm (p : ℝ) (m : V n → E →L[K] F) (f : V n → E) : V n → F :=
  (fun x => m x (tLP p f x)) - tLP p (fun x => m x (f x))

omit [Freq] in
private theorem lpComm_pd_real {p : ℝ} (hp : 0 < p) {f : V n → E} {m : V n → E →L[ℝ] F}
    (pf : TPer f) (cf : ContDiff ℝ 1 f) (pm : TPer m) (cm : ContDiff ℝ 1 m) (i : Fin n) :
    pd i (lpComm p m f) - lpComm p (pd i m) f = lpComm p m (pd i f) := by
  have pg : TPer (fun x => m x (f x)) := fun x k => by dsimp only; rw [pm, pf]
  have dg : pd i (fun x => m x (f x)) =
      (fun x => pd i m x (f x)) + (fun x => m x (pd i f x)) :=
    funext fun x => pd_clm_apply (cm.differentiable one_ne_zero x) (cf.differentiable one_ne_zero x)
  have dm := cm.differentiable one_ne_zero
  have dt := (contDiff_tLP hp f).differentiable (by simp)
  funext x
  simp only [lpComm, Pi.sub_apply]
  rw [pd_sub ((dm x).clm_apply (dt x)) ((contDiff_tLP hp _).differentiable (by simp) x),
    pd_clm_apply (dm x) (dt x), pd_tLP hp pf cf, pd_tLP hp pg (cm.clm_apply cf),
    dg, map_add, Pi.add_apply]
  abel

variable [IsScalarTower ℝ K E] [IsScalarTower ℝ K F]

omit [Freq] in
theorem lpComm_pd {p : ℝ} (hp : 0 < p) {f : V n → E} {m : V n → E →L[K] F}
    (pf : TPer f) (cf : ContDiff ℝ 1 f) (pm : TPer m) (cm : ContDiff ℝ 1 m) (i : Fin n) :
    pd i (lpComm p m f) - lpComm p (pd i m) f = lpComm p m (pd i f) := by
  let R := restrictScalarsL K E F ℝ ℝ
  have e : pd i (fun x => R (m x)) = R ∘ pd i m :=
    funext fun x => pd_clm_comp R (cm.differentiable one_ne_zero x)
  have h := lpComm_pd_real hp pf cf (pm.map R) (R.contDiff.comp cm) i
  rw [e] at h
  exact h

theorem TReg.lpComm_pd {f : Hy (V n → E)} {m : Hy (V n → E →L[K] F)}
    (hf : TReg f) (hp : Scale p) (hm : TReg m) (i : Fin n) :
    Ev (pd i (lpComm p m f) - lpComm p (pd i m) f = lpComm p m (pd i f)) := by
  filter_upwards [hp.pos, hf.per, hf.cd 1, hm.per, hm.cd 1]
  exact fun _ h pf cf pm cm => Stat.lpComm_pd h pf cf pm cm i

theorem LPStencil.approx_comm
    {s : Hy (Finset (Λ n))} {w : Hy (Λ n → ℝ)} {z : Hy (Λ n → V n)}
    (h : LPStencil p s w z) {f : Hy (V n → E)} {m : Hy (V n → E →L[K] F)}
    (hf : TReg f) (hm : Stamp β 1 m 1) :
    (∑ k ∈ s, w k • fun x => (m x - m (z k + x)) (f (z k + x))) ≋ lpComm p m f := by
  let R := restrictScalarsL K E F ℝ ℝ
  have hr : TReg (fun x => m x (f x)) := hm.low.reg.bilinear R hf
  have a : (∑ k ∈ s, w k • fun x => m x (f (z k + x))) ≋
      fun x => m x (tLP p f x) := by
    refine Fuzz.sub_zero_iff.mp (Fuzz.zero_iff.mpr fun x => ?_)
    have e := (h.approx hf).norm_sub x
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply] at *
    change Tiny ‖(∑ k ∈ s, w k • R (m x) (f (z k + x))) - R (m x) _‖
    simp only [← map_smul, ← map_sum, ← map_sub]
    exact (e.mul_left ((Pay.map R (hm.sup x)).mono subpow_le_poly)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_opNorm _ _)))
  refine Fuzz.trans (.of_eq ?_) (a.sub (h.approx hr))
  refine .of_forall ?_
  intro
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => funext fun x => by
    simp only [Pi.smul_apply, _root_.sub_apply, Pi.sub_apply, smul_sub]

end

variable [PacketAPI]

theorem Stamp.short_diff {m : Hy (V n → E)} (hm : Stamp β 1 m 1)
    (hB : Tame B) {z : Hy (V n)} (hz : ‖z‖ ≲ₛ B) :
    Stamp β 1 (fun x => m x - m (z + x)) B := by
  refine ⟨.one, hB, (hm.sub (hm.shift z)).bundle, fun x => ?_⟩
  obtain ⟨C,hC,_,he⟩ := uniform_norm _ _ fun y =>
    ((hm.nice y).fderiv (.of_forall one_ne_zero)).val
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (show C * ‖z‖ ≲ₛ B by fgrow [hC,hz])
  filter_upwards [he, hm.low.reg.cd 1] with _ he hc
  simpa only [norm_sub_rev (m (z+x)), add_sub_cancel_right] using
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hc.differentiable one_ne_zero y) (fun y _ => he y)
      (Set.mem_univ x) (Set.mem_univ (z + x)))

variable [LPAPI]

namespace Stamp

variable {f : Hy (V n → E)} {m : Hy (V n → E →L[ℝ] F)}

protected theorem lpComm (h : Stamp α p f A) (hq : Scale q) (hm : Stamp β 1 m 1) :
    Stamp True q (lpComm q m f) (q⁻¹ * A) := by
  have crude : Stamp True q (lpComm q m f) A :=
    ((h.tLP hq).clm₁ hm).sub ((h.clm₁ hm).tLP hq)
  obtain ⟨s,w,z,g⟩ := LPAPI.stencil n hq
  have ha := hq.tame.inv.mul h.tame
  refine ⟨hq, ha, crude.bundle, fun x => ?_⟩
  refine g.point (g.approx_comm h.bundle.low.reg hm) ha fun k hk => ?_
  have term := (h.shift (z k)).clm (hm.short_diff hq.tame.inv (g.short hk)) (.mul_left h.scale .rfl)
  exact term.sup x

theorem lpComm_pds (h : Stamp α p f A) (hq : Scale q) (hm : Stamp β 1 m 1)
    (l : List (Fin n)) :
    Stamp True q (lpComm q m (pds l f)) (q ^ l.length * (q⁻¹ * A)) := by
  induction l generalizing m with
  | nil => simpa only [List.length_nil, pow_zero, one_mul, pds_nil] using h.lpComm hq hm
  | cons j l ih =>
    simp only [List.length_cons, pow_succ', mul_assoc, pds_cons]
    have ha := (ih hm).pd j
    have hm' : Stamp β 1 (pd j m) 1 := by simpa only [one_mul] using hm.pd j
    refine (ha.sub ((ih hm').trans (by fgrow [hq.lower]) ha.tame)).congr ?_
    exact (h.bundle.low.pds l).reg.lpComm_pd hq hm.low.reg j

end Stamp

namespace Slip

variable {f : Hy (V (n+1) → E)} {m : Hy (V (n+1) → E →L[ℝ] F)}

protected theorem lpComm (h : Slip α p f A) (hq : Scale q) (hm : Stamp β 1 m 1) :
    Slip True q (lpComm q m f) (q⁻¹ * A) := by
  have crude : Slip True q (lpComm q m f) A :=
    ((h.tLP hq).clm₁ hm).sub ((h.clm₁ hm).tLP hq)
  obtain ⟨s,w,z,g⟩ := LPAPI.stencil (n+1) hq
  have ha := hq.tame.inv.mul h.tame
  refine ⟨hq, ha, crude.bundle, ?_⟩
  refine g.slice (g.approx_comm h.bundle.low.reg hm) ha crude.low.reg fun k hk => ?_
  have term := (h.shift (z k)).clm (hm.short_diff hq.tame.inv (g.short hk)) (.mul_left h.scale .rfl)
  exact ⟨term.low.reg, term.slice⟩

theorem lpComm_pds [SliceFeeAPI] (h : Slip α p f A) (hq : Scale q) (hm : Stamp β 1 m 1)
    (l : List (Fin (n+1))) :
    Slip True q (lpComm q m (pds l f)) (q ^ l.length * (q⁻¹ * A)) := by
  induction l generalizing m with
  | nil => simpa only [List.length_nil, pow_zero, one_mul, pds_nil] using h.lpComm hq hm
  | cons j l ih =>
    simp only [List.length_cons, pow_succ', mul_assoc, pds_cons]
    have ha := (ih hm).pd j
    have hm' : Stamp β 1 (pd j m) 1 := by simpa only [one_mul] using hm.pd j
    refine (ha.sub ((ih hm').trans (by fgrow [hq.lower]) ha.tame)).congr ?_
    exact (h.bundle.low.pds l).reg.lpComm_pd hq hm.low.reg j

end Slip

namespace Tariff.Bill

variable [Testable I] {t : Tariff subpow I}

local instance fdClm : FiniteDimensional ℝ ((ι → ℂ) →L[ℂ] κ → ℂ) :=
  Module.Finite.trans ℂ _
variable {f : Family (I → V (n+1) → ι → ℂ)} {m : Hy (V (n+1) → (ι → ℂ) →L[ℂ] κ → ℂ)}

protected theorem lpComm (h : t.Bill α p f A) (hq : Scale q) (hm : Stamp β 1 m 1) :
    t.Bill True q (fun i => lpComm q m (f i)) (q⁻¹ * A) := by
  have crude : t.Bill True q (fun i => lpComm q m (f i)) A :=
    ((h.tLP hq).clm₁ hm).sub ((h.clm₁ hm).tLP hq)
  obtain ⟨s,w,z,g⟩ := LPAPI.stencil (n+1) hq
  have ha := hq.tame.inv.mul h.tame
  refine ⟨hq, ha, crude.bundle, ?_⟩
  refine g.cost (f := fun k i x => (m x - m (z k + x)) (f i (z k + x)))
    (fun i => g.approx_comm (h.bundle i).low.reg hm) ha (fun i => (crude.low i).reg) fun k hk => ?_
  have term := (h.shift (z k)).clm (hm.short_diff hq.tame.inv (g.short hk)) (.mul_left h.scale .rfl)
  exact ⟨fun i => (term.low i).reg, term.cost⟩

theorem lpComm_pds [SliceFeeAPI] (h : t.Bill α p f A) (hq : Scale q) (hm : Stamp β 1 m 1)
    (l : List (Fin (n+1))) :
    t.Bill True q (fun i => lpComm q m (pds l (f i))) (q ^ l.length * (q⁻¹ * A)) := by
  induction l generalizing m with
  | nil => simpa only [List.length_nil, pow_zero, one_mul, pds_nil] using h.lpComm hq hm
  | cons j l ih =>
    simp only [List.length_cons, pow_succ', mul_assoc, pds_cons]
    have ha := (ih hm).pd j
    have hm' : Stamp β 1 (pd j m) 1 := by simpa only [one_mul] using hm.pd j
    refine (ha.sub ((ih hm').trans (by fgrow [hq.lower]) ha.tame)).congr ?_
    exact Pay.family_ext fun i => ((h.bundle i).low.pds l).reg.lpComm_pd hq hm.low.reg j

end Tariff.Bill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
