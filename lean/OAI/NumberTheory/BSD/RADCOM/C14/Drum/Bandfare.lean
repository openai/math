module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Spend

/-!
# Quantitative choice of slots for survival

Choose bandwidth small, then height small, then frequencies
sufficiently high to absorb total toll and sample crossings.
If the low box has negligible (possibly zero) mass, no crossings
are needed.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum.Good
open Filter Topology

variable {W : Coh} [W.Here] {D : Drum W} (h : D.Good)

omit [W.Here] in
private lemma fares (D : Drum W) (pnt : LogDensity pWeight 1)
    {A B : Box} (l : B.ell ≤ A.ell) {ε : ℝ} (he : 0 ≤ ε)
    (wins : A.mass - ε < (A.ell - B.ell) * (A.h - B.h)) :
    ∀ᶠ z in atTop, D.Fare A (B.translate z) ε := by
  by_cases light : A.mass ≤ ε
  · refine .of_forall (fun z => ⟨he,∅,fun _ => 0,by simp,by simp,?_⟩)
    rw [Finset.sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr light) (by positivity)
  have high : B.h ≤ A.h := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) (sub_nonpos.mpr bad.le)
    linarith
  have cf : ∀ᶠ p in cofinite, p ∈ D.primes := D.primes.cofinite
  filter_upwards [A.eventually_window_right B
      (cf.and ((eventually_cofinite_ne D.p).and (eventually_cofinite_ne D.q))),
    (A.tendsto_windowDepth_right B pnt l).eventually (le_mem_nhds wins)]
    with z good depth
  have high' : (B.translate z).h ≤ A.h := high
  exact ⟨he,_,_,good,
    fun p hp => ⟨Box.windowDepth_nonneg high' _, Box.cross_window high' hp⟩,
    (le_div_iff₀ (by positivity)).mp depth⟩

omit [W.Here] in
private lemma shape (D : Drum W) (A : Box) (K : ℝ) {w δ ε : ℝ}
    (hw : 0 < w) (he : 0 < ε) (hed : ε < δ) :
    ∃ (n : ℕ) (B : Box),
      n * B.mass = w ∧ 0 < B.mass ∧ B.mass ≤ 2 ∧ B.ell ≤ A.ell ∧
      A.mass - ε < (A.ell - B.ell) * (A.h - B.h) ∧
      Real.exp B.ell * (w + K * B.allowance) < w - D.waste B ε + δ := by
  have stay {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (l : f 0 < g 0) : ∀ᶠ x in 𝓝 0, f x < g x :=
    (isOpen_lt hf hg).mem_nhds l
  have sq : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      0 < x ∧ x ≤ A.ell ∧ A.mass - ε < (A.ell - x) * A.h ∧
      Real.exp x * w < w - ε + δ := by
    refine (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds ?_)
    refine (ge_mem_nhds A.ell_pos).and (.and ?_ ?_)
    · apply stay (by fun_prop) (by fun_prop); unfold Box.mass; nlinarith
    apply stay (by fun_prop) (by fun_prop); rw [Real.exp_zero]; linarith
  obtain ⟨x,hx,xl,c,e⟩ := sq.exists
  have nice : ∀ᶠ y in 𝓝 (0 : ℝ),
      y * x < 2 ∧ A.mass - ε < (A.ell - x) * (A.h - y) ∧
      Real.exp x * (w + K * (y * Real.log (2 / x))) <
        w - (ε + y * (logPrime D.p + logPrime D.q)) + δ := by
    refine .and ?_ (.and ?_ ?_)
    · apply stay (by fun_prop) (by fun_prop); norm_num
    · apply stay (by fun_prop) (by fun_prop); rwa [sub_zero]
    apply stay (by fun_prop) (by fun_prop); simpa using e
  obtain ⟨n,hn,j⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (w/x)).eventually nice)).exists
  let B : Box := ⟨⟨0,x,hx,by simpa using xl.trans A.ell_le⟩,w/x/n,by positivity⟩
  have eq : B.ell = x := sub_zero _
  refine ⟨n,B,?_⟩
  unfold Box.mass Box.allowance
  rw [eq]
  refine ⟨?_, mul_pos (show 0 < w/x/n by positivity) hx, j.1.le, xl, j.2⟩
  change ↑n * (w/x/n*x) = _
  field_simp

include h

private lemma affordable {B : Box} {w δ ε K : ℝ}
    (hw : 0 < w) (b : D.Y.Bound K) (hm : 0 < B.mass)
    (success : Real.exp B.ell * (w + |K| * B.allowance) < w - D.waste B ε + δ)
    (toll : ℝ) :
    ∀ᶠ z in atTop,
      let C := B.translate z
      W.d (D.S C w) + toll ≤ C.nuLo * ((w - D.waste C ε + δ) * (D.ρ * C.mass)) := by
  have high : Tendsto (fun z => (B.translate z).nuLo) atTop atTop := by
    simpa only [Box.band_translate, Band.nuLo_translate] using
      Real.tendsto_exp_atTop.const_mul_atTop B.nuLo_pos
  filter_upwards [(high.atTop_mul_const
    (mul_pos (sub_pos.mpr success) (mul_pos h.pos hm))).eventually (eventually_ge_atTop toll)]
    with z hz
  intro C
  have d : W.d (D.S C w) ≤ D.ρ * (C.nuHi * C.mass) * (w + |K| * C.allowance) := calc
    _ ≤ D.ρ * C.vol * (w + K * C.allowance) := b C w
    _ ≤ D.ρ * C.vol * (w + |K| * C.allowance) := by
      have := C.vol_nonneg; have := h.pos; have := C.allowance_nonneg
      gcongr; exact le_abs_self _
    _ ≤ _ := by
      have := h.pos; have := C.allowance_nonneg
      gcongr; exact C.vol_le
  rw [Band.nuHi_eq] at d
  unfold C waste at *
  simp only [Box.allowance_translate, Box.mass_translate, Box.h_translate,
    Box.band_translate, Band.ell_translate] at d hz ⊢
  linear_combination d + hz

lemma schedule (pnt : LogDensity pWeight 1)
    (A : Box) {w δ : ℝ} (hw : 0 < w) (hd : 0 < δ) (toll : ℝ) :
    ∃ (n : ℕ) (B : Fin n → Box),
      (Pairwise fun i j => (B i).band.Disj (B j).band) ∧
      (∑ i, (B i).mass) = w ∧
      ∀ i, (B i).mass ≤ 2 ∧ D.Fare A (B i) (δ/2) ∧
        W.d (D.S (B i) w) + toll ≤
          (B i).nuLo * ((w - D.waste (B i) (δ/2) + δ) * (D.ρ * (B i).mass)) := by
  obtain ⟨K,b⟩ := h.rf.bound
  obtain ⟨n,B,total,m,t,l,wins,s⟩ := shape D A |K| hw (half_pos hd) (half_lt_self hd)
  obtain ⟨z,hz⟩ := eventually_atTop.mp
    ((fares D pnt l (half_pos hd).le wins).and (h.affordable hw b m s toll))
  refine ⟨n,fun i => B.translate (z + i.val),?_,?_,fun i =>
    ⟨by simpa using t, hz _ (by simp)⟩⟩
  · have sep {i j : Fin n} (l : i < j) :
        (B.translate (z+i.val)).hi ≤ (B.translate (z+j.val)).lo := by
      have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from l)
      simp only [Box.band_translate, Band.hi_translate, Band.lo_translate]
      linarith [B.small]
    exact fun i j ne => (lt_or_gt_of_ne ne).imp sep sep
  simpa using total

end OAI.NumberTheory.BSD.RADCOM.C14.Drum.Good
