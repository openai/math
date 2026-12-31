module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PairDefiniteTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Definiteness of the wall pairing (proof)

Sparse Fourier support lets us use the invariant mean for a
positive-definite pairing despite possible hyperfinite dimension.
A rather crude maximum argument gives quantitative control on the
paired spaces actually used; one can in particular **test** analytic
dependence by this pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PairWork

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

section Box

variable [Zoom] [GenericTheory] [IntegrationTheory]

lemma box_nonneg {f : K → K} (hf : Lifts f) (h0 : ∀ t, 0 ≤ f t) {a b : K} (h : a ≤ b) :
    0 ≤ ∫ᶻ t in a..b, f t := by
  have : (boxZ a b).Pos := boxZ_pos_of_le fun _ => h
  exact integralZ_nonneg (hf.restrict _ |>.integrableZ) fun _ _ => h0 _

lemma box_lower {f : K → K} (hf : Lifts f) (h0 : ∀ t, 0 ≤ f t) {a b t : K} {p : ℝ} {u : K}
    (ha : 2 ≤ b-a) (ht : t ∈ Set.Icc a b) (hp : 0 < p)
    (low : ∀ y ∈ Set.Icc a b, Price p (y-t) → u ≤ f y) :
    mon p * u ≤ ∫ᶻ t in a..b, f t := by
  let d : K := mon p
  have hd : 0 ≤ d := (mon_pos p).le
  have hd' : d ≤ 1 := by
    simpa only [abs_of_pos (mon_pos p), mon_zero] using ((Price.mon p).high hp).abs_lt_mon.le
  obtain ⟨c, hac, hcb, hct, htc⟩ : ∃ c, a ≤ c ∧ c+d ≤ b ∧ c ≤ t ∧ t ≤ c+d :=
    ⟨max a (t-d), le_max_left ..,
      by rw [← le_sub_iff_add_le]; exact max_le (by linarith only [ha, hd']) (sub_le_sub_right ht.2 _),
      max_le ht.1 (sub_le_self _ hd), sub_le_iff_le_add.mp (le_max_right ..)⟩
  rw [← boxZ_add_k (b := c) (hf.restrict _), ← boxZ_add_k (a := c) (b := c+d) (hf.restrict _)]
  apply le_add_of_nonneg_of_le (box_nonneg hf h0 hac)
  apply le_add_of_le_of_nonneg _ (box_nonneg hf h0 hcb)
  have hcd := le_add_of_nonneg_right (a := c) hd
  have : (boxZ c (c+d)).Pos := boxZ_pos_of_le fun _ => hcd
  calc
    mon p * u = ∫ᶻ _ in c..c+d, u := by
      rw [integralZ_const, boxZ_mass_k, add_sub_cancel_left, smul_eq_mul]
    _ ≤ _ := integralZ_mono (LiftsOn.const _ |>.integrableZ) (hf.restrict _ |>.integrableZ) <| by
        rw [boxZ_set_k, Set.uIcc_of_le hcd]
        rintro y ⟨hcy, hyd⟩
        apply low y ⟨hac.trans hcy, hyd.trans hcb⟩
        apply Price.of_mon
        change _ ≤ d
        exact abs_le.mpr ⟨by linarith only [hcy, htc], by linarith only [hyd, hct]⟩

end Box

section Longitude

variable [Zoom]

lemma price_sqrt_sub {p : ℝ} {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Price p (x-y)) :
    Price (p/2) (K.sqrt x - K.sqrt y) := by
  have hsq : (K.sqrt x - K.sqrt y)^2 ≤ |x-y| := by
    let a := K.sqrt x; let b := K.sqrt y
    have hab : |a-b| ≤ |a+b| := by
      rw [abs_of_nonneg (add_nonneg (K.sqrt_nonneg x) (K.sqrt_nonneg y) : 0 ≤ a+b)]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (K.sqrt_nonneg x : 0 ≤ a),
        abs_of_nonneg (K.sqrt_nonneg y : 0 ≤ b)])
    calc
      (a-b)^2 = |a-b| * |a-b| := by rw [← sq, sq_abs]
      _ ≤ |a+b| * |a-b| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
      _ = |x-y| := by rw [← abs_mul, ← sq_sub_sq]; simp only [a, b, K.sq_sqrt hx, K.sq_sqrt hy]
  have g := (h.abs.of_le (sq_nonneg _) hsq).sqrt
  rwa [K.sqrt_sq_eq_abs, price_abs_iff] at g

open KS2 in
lemma longitude_holder {p : ℝ} (hp : 0 < p) {θ φ y z : K} (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (dφ : Price p (θ-φ)) (dz : Price (2*p) (y-z)) :
    Price p ((longitude θ y).1 - (longitude φ z).1) := by
  have py : Price 0 y := .of_mon (mon_zero.symm ▸ hy)
  have pz : Price 0 z := .of_mon (mon_zero.symm ▸ hz)
  have ok {x : K} (hx : |x| ≤ 1) : 0 ≤ 1-x^2 :=
    sub_nonneg.mpr (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2)
  have g := dz.mul (py.add pz)
  rw [mul_comm (y-z), ← sq_sub_sq, add_zero] at g
  have hsq : Price p (K.sqrt (1-y^2) - K.sqrt (1-z^2)) :=
    (price_sqrt_sub (ok hy) (ok hz) (p := 2*p) (by rw [sub_sub_sub_cancel_left]; exact g.sub_symm)).mono
      (by linarith)
  have hz' : Price 0 (K.sqrt (1-z^2)) := by
    have hs := pz.pow 2
    rw [mul_zero] at hs
    simpa only [zero_div] using (Price.one.sub hs).sqrt
  -- As for the equatorial Lipschitz bound.
  have aux {c d : K} (hc : Price 0 c) (hd : Price p (c-d)) :
      Price p (K.sqrt (1-y^2)*c - K.sqrt (1-z^2)*d) := by
    apply Price.sub_trans (b := K.sqrt (1-z^2)*c)
    · rw [← sub_mul]
      exact (hsq.mul hc).mono (add_zero p).ge
    · rw [← mul_sub]
      exact (hz'.mul hd).mono (zero_add p).ge
  rw [longitude_val _ _ hy, longitude_val _ _ hz]
  intro i
  fin_cases i
  · exact aux (.cos _) dφ.cos_sub
  · exact aux (.sin _) dφ.sin_sub
  · exact dz.mono (by linarith)

local notation "τ" => (2*K.pi)

lemma tau_pos : 0 < τ := mul_pos zero_lt_two K.pi_pos

lemma tau_lower : 2 ≤ τ - 0 := by
  have h := K.real_strictMono (one_lt_two.trans_le Real.two_le_pi)
  rw [map_one] at h
  change 1 < K.pi at h
  linarith

lemma wind (x : K) : ∃ j, IntK j ∧ (x+j*τ) ∈ Set.Icc 0 τ := by
  obtain ⟨j, hj, h, h'⟩ := IntK.exists_floor (x / τ)
  rw [le_div_iff₀ tau_pos] at h
  rw [div_lt_iff₀ tau_pos] at h'
  exact ⟨-j, hj.neg, by linarith, by linarith⟩

lemma lift_lng : Lifts (Function.uncurry KS2.longitude) :=
  ⟨fun p => S2.longitude p.1 p.2, fun _ _ _ h => h.fst.longitude h.snd⟩

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory]

lemma area_lower {f : KS2 → K} (hf : Lifts f) (h0 : ∀ x, 0 ≤ f x) (x : KS2)
    {p : ℝ} (hp : 0 < p) {u : K}
    (low : ∀ y : KS2, Price p (y.1-x.1) → u ≤ f y) :
    mon (2*p) * (mon p * u) ≤ ∫ᶻ y, f y ∂kArea2 := by
  rw [kArea2_longitude hf]
  have ln {X R : Type} [Reps X R] {a b : X → K} (ha : Lifts a) (hb : Lifts b) :
      Lifts (fun w => f (KS2.longitude (a w) (b w))) :=
    ((ha.pair hb).post lift_lng).post hf
  have hz : |x.1 2| ≤ 1 := KSph.abs_le_one x 2
  apply box_lower _ (fun z => box_nonneg (ln .id (.const _)) (fun _ => h0 _) tau_pos.le)
    (by norm_num) (show x.1 2 ∈ Set.Icc (-1) 1 from abs_le.mp hz) (by positivity)
  · intro y hy dy
    obtain ⟨φ, e⟩ := KS2.exists_longitude x
    obtain ⟨j, hj, hφ⟩ := wind φ
    apply box_lower (ln .id (.const _)) (fun _ => h0 _) tau_lower hφ hp
    intro θ _ dθ
    apply low
    have h := longitude_holder hp (abs_le.mpr hy) hz dθ dy
    rwa [KS2.longitude_int _ _ hj, e] at h
  · exact LiftsOn.integralZ_finite ((ln (.snd .id) (.fst .id)).restrict _)

end Longitude

section Max

variable [Zoom] {f : KCyl → K} {p q r : ℝ}

local notation "τ" => (2*K.pi)

lemma tiny [KmanTheory] [ArcTheory] (hh : ∀ x, Hol f (kBall r x)) (hp : ∀ x, Price p (f x))
    (hr : 0 ≤ r) (x y : KCyl) (ht : High r (y.1-x.1)) (hv : High r (y.2.1-x.2.1)) :
    High p (f y - f x) := by
  have ha : Hol (fun t => f (t, x.2)) (disc r x.1) :=
    (hh x).comp (.pair .id (.const _)) fun _ hz => mem_kBall_prod.mpr ⟨hz, mem_kBall⟩
  have hb : Hol (fun v => f (y.1, v)) (kBall r x.2) :=
    (hh (y.1, x.2)).comp (.pair (.const _) .id) fun _ hz => mem_kBall_prod.mpr ⟨mem_kBall, hz⟩
  apply High.sub_trans (b := f (y.1, x.2))
  · simpa only [KSph.toSph_val_self, add_sub_cancel_right] using
      (hb.pull_ksph hr).high_sub_disc (fun _ _ => hp _) hv mem_disc_self hv
  · simpa only [add_sub_cancel_right] using ha.high_sub_disc (fun _ _ => hp _) ht mem_disc_self ht

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory]

lemma maximum (hl : Lifts f) (per : ∀ t x j, IntK j → f (t+j*τ, x) = f (t, x)) :
    ∃ x, x.1 ∈ Set.Icc 0 τ ∧ ∀ y, f y ≤ f x := by
  have c : CompactZ (boxZ 0 τ).set := MeasureZ.Finite.compact_set (μ := boxZ 0 τ)
  rw [boxZ_set_k, Set.uIcc_of_le tau_pos.le] at c
  have s : CompactZ (Set.univ : Set KS2) := MeasureZ.Finite.compact_set (μ := kArea2)
  obtain ⟨x, hx, h⟩ := (c.prod s).exists_isMaxOn
    ((Set.nonempty_Icc.mpr tau_pos.le).prod ⟨KS2.longitude 0 0, trivial⟩) (hl.restrict _)
  refine ⟨x, hx.1, ?_⟩
  rintro ⟨t, y⟩
  obtain ⟨j, hj, ht⟩ := wind t
  rw [← per _ _ j hj]
  exact h ⟨ht, trivial⟩

lemma price_wall [ArcTheory] [KmanTheory] (hl : Lifts f) (hh : ∀ x, Hol f (kBall r x))
    (per : ∀ t x j, IntK j → f (t+j*τ, x) = f (t, x)) (h0 : ∀ x, 0 ≤ f x)
    (h : Price p (∫ᶻ t in 0..τ, ∫ᶻ v, f (t, v) ∂kArea2)) (hr : 0 ≤ r) (hq : r < q)
    (y : KCyl) : Price (p - 4*q) (f y) := by
  obtain ⟨x, hx, m⟩ := maximum hl per
  apply Price.of_le _ (h0 y) (m y)
  by_cases he : f x = 0
  · rw [he]; exact .zero
  obtain ⟨d, e⟩ := exists_exact he
  have hd z := e.price.of_le (h0 z) (m z)
  have h2 : Low d (f x / 2) :=
    (e.low.div (Price.ofNat 2) (by norm_num)).mono (sub_zero _).le
  have h2' : 0 ≤ f x / 2 := div_nonneg (h0 x) zero_le_two
  have hf (t) : Lifts (fun v => f (t, v)) := (LiftsOn.pair (.const _) .id).post hl
  have harea (t) : 0 ≤ ∫ᶻ v, f (t, v) ∂kArea2 :=
    integralZ_nonneg (hf t |>.restrict _ |>.integrableZ) fun _ _ => h0 _
  have g : Price p (mon q * (mon (2*q) * (mon q * (f x / 2)))) := by
    apply h.of_le (mul_nonneg (mon_pos _).le
      (mul_nonneg (mon_pos _).le (mul_nonneg (mon_pos _).le h2')))
    refine box_lower ?_ harea tau_lower hx (hr.trans_lt hq) ?_
    · exact LiftsOn.integralZ_finite (hl.restrict _)
    intro t _ ht
    apply area_lower (hf t) (fun _ => h0 _) x.2 (hr.trans_lt hq)
    intro v hv
    have i := (tiny hh hd hr x (t, v) (ht.high hq) (hv.high hq)).abs_lt h2
    rw [abs_of_nonneg h2'] at i
    linarith only [(abs_lt.mp i).1]
  have i := g.le ((ExactPrice.mon _).low.mul
    ((ExactPrice.mon _).low.mul ((ExactPrice.mon _).low.mul h2)))
  exact e.price.mono (by linarith only [i])

end Max

local notation "τ" => (2*K.pi)

variable [Request] [Design] [Block] [Loom]
section

variable {p r q : ℝ} {g : WField K}

lemma lifts_phase (h : Lifts (Function.uncurry g)) (x) : Lifts (fun θ => g θ x) :=
  (LiftsOn.pair .id (.const _)).post h

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory] [TorusTheory]

lemma whole_swap (h : Lifts (Function.uncurry g)) :
    wholeW g = ∫ᶻ t in 0..τ, ∫ᶻ v, (∫ᶻ θ, g θ (t, v) ∂Phase.haar) ∂kArea2 := by
  rw [wholeW, integralZ_swap_finite]
  · refine congrArg (integralZ _) (funext fun t => ?_)
    refine integralZ_swap_finite ?_
    exact (LiftsOn.pair (.fst .id) (.pair (.const _) (.snd .id))).post h
  · change LiftsOn (fun p : Phase × K => ∫ᶻ v, g p.1 (p.2, v) ∂kArea2) _
    apply LiftsOn.integralZ_finite
    exact (LiftsOn.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))).post h

variable [KmanTheory] [ArcTheory]

lemma price_haar (h : RegularZ r (Function.uncurry g) Set.univ) (hg : PerW g)
    (h0 : ∀ θ x, 0 ≤ g θ x) (hp : Price p (wholeW g)) (hr : 0 ≤ r) (hq : r < q)
    (x : KCyl) : Price (p - 4*q) (∫ᶻ θ, g θ x ∂Phase.haar) := by
  rw [whole_swap h.liftsOn] at hp
  apply price_wall (f := fun x => ∫ᶻ θ, g θ x ∂Phase.haar) _ _ _ _ hp hr hq
  · exact LiftsOn.integralZ_finite ((LiftsOn.pair (.snd .id) (.fst .id)).post h.liftsOn)
  · intro y c hc hm
    refine arc_integralZ_finite (fun θ _ => ?_)
      (fun _ _ => (lifts_phase h.liftsOn _).restrict _)
    exact h.hol (θ, y) trivial (.pair (.const _) hc)
      (fun _ hz => mem_kBall_prod.mpr ⟨mem_kBall, hm hz⟩)
  · intro t v j hj
    rw [mul_comm j]
    exact congrArg (integralZ _) (funext fun _ => hg.time _ _ _ _ hj)
  · intro y
    exact integralZ_nonneg (lifts_phase h.liftsOn y |>.restrict _ |>.integrableZ) fun θ _ => h0 θ y

lemma definite_scalar (h : RegularZ r (Function.uncurry g) Set.univ) (hg : PerW g)
    (h0 : ∀ θ x, 0 ≤ g θ x) (hs : ∀ x, Phase.Spectral (fun θ => g θ x))
    (hp : wholeW g = 0) (θ x) : g θ x = 0 := by
  apply Phase.zero_of_haar_zero (lifts_phase h.liftsOn x) (hg.phase x) (hs x) (fun _ => h0 _ _)
  apply zero_of_price
  intro p
  obtain ⟨q, hq⟩ := exists_gt (max r 0)
  have a := price_haar (h.weaken (le_max_left r 0)) hg h0
    (show Price (p+4*q) (wholeW g) from hp.symm ▸ Price.zero) (le_max_right ..) hq x
  rwa [add_sub_cancel_right] at a

end

section

variable [GenericTheory] [TorusTheory] {p : ℝ}

lemma coeff_bound {f : Phase → K} (hf : Lifts f) (h0 : ∀ θ, 0 ≤ f θ)
    (hp : Price p (∫ᶻ θ, f θ ∂Phase.haar)) (ν) :
    Price p (Phase.coeff (fun θ => (f θ : KC)) ν) := by
  apply price_norm_iff.mp
  apply hp.of_le (KC.abs_nonneg _)
  simp only [Phase.coeff, smul_eq_mul]
  apply le_trans (norm_integralZ_le_integralZ_norm _)
  · simp only [KC.abs_mul, Phase.abs_wave, one_mul, KC.abs_ofK, abs_of_nonneg (h0 _), le_refl]
  · have hw : Lifts (fun θ => (-ν).wave θ) := (LiftsOn.pair (.const _) .id).post Phase.lifts_wave
    exact ((hw.mul hf.ofK).restrict _).integrableZ

variable [KBridgeTheory] [IntegrationTheory] [ArcTheory] [KmanTheory]
  [PhasePaletteTheory]

lemma price_scalar {g : WField K} {P : Plan} {k : ℝ} (hP : P.Valid k) (hg : P.Face k g)
    (h0 : ∀ θ x, 0 ≤ g θ x) (hp : Price p (wholeW g)) (θ x) :
    Price (p - 32*k) (g θ x) := by
  have hj : 0 < Jj := Nat.cast_pos.mpr (c_pos (by decide))
  have hk : 0 < k := by linarith only [hj, hP.lower]
  have ha := price_haar hg.regularZ hg.perW h0 hp (by positivity) (q := 3*k) (by linarith) x
  have hl := lifts_phase hg.regularZ.liftsOn x
  have ho := (hg.order x).map (algebraMap K KC)
  have i := Phase.price_of_coeff hl.ofK
    (fun z ν h => congrArg _ (hg.perW.phase x z ν h)) ho
    (fun ν hν hn i => (hg.short hP hν (Phase.signal_k.mpr hn) i).price)
    (fun ν _ => coeff_bound hl (fun _ => h0 _ _) ha ν) θ
  simp only [Nat.cast_ofNat] at i
  exact (price_ofK_iff.mp i).mono (by linarith only [hj, hP.lower])

end

section Frobenius

@[expose] def test : KMat 3 3 →ₗ[K] KMat 3 3 →ₗ[K] K :=
  .mk₂ K (fun a b => (aᵀ * b).trace)
    (by intros; rw [Matrix.transpose_add, add_mul, Matrix.trace_add])
    (by intros; rw [Matrix.transpose_smul, smul_mul_assoc, Matrix.trace_smul])
    (by intros; rw [mul_add, Matrix.trace_add])
    (by intros; rw [mul_smul_comm, Matrix.trace_smul])

omit [Loom]

lemma test_lower (a : KMat 3 3) (i j) : (a i j)^2 ≤ test a a := by
  have e : test a a = ∑ j, ∑ i, (a i j)^2 := by
    simp only [sq]; rfl
  rw [e]
  apply le_trans _ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (fun i _ => sq_nonneg (a i j)) (Finset.mem_univ i)

lemma test_nonneg (a : KMat 3 3) : 0 ≤ test a a := (sq_nonneg _).trans (test_lower a 0 0)

end Frobenius

section

variable [GenericTheory] [IntegrationTheory] [ArcTheory]
  [KBridgeTheory] [KmanTheory] [TorusTheory]

lemma definite {f : WallTen} {r : ℝ} (hp : PerW f)
    (hr : RegularZ r (Function.uncurry f) Set.univ)
    (hs : ∀ x, Phase.Spectral (fun θ => f θ x)) (he : pairW f f = 0) : f = 0 := by
  funext θ x
  have h : test (f θ x) (f θ x) = 0 := by
    apply definite_scalar (g := fun θ x => test (f θ x) (f θ x))
      (hr.bilinear hr test) _ (fun _ _ => test_nonneg _) _ he
    · exact ⟨fun x θ ν h => congrArg (fun a => test a a) (hp.phase x θ ν h),
        fun θ t x j h => congrArg (fun a => test a a) (hp.time θ t x j h)⟩
    · intro x
      obtain ⟨n, h⟩ := hs x
      exact ⟨_, h.bilinear h test⟩
  exact Matrix.ext fun i j =>
    sq_eq_zero_iff.mp (le_antisymm ((test_lower _ i j).trans h.le) (sq_nonneg _))

variable [PhasePaletteTheory] {P : Plan} {k : ℝ}

lemma price {f : WallTen} {v : ℝ} (hP : P.Valid k) (hf : P.Face k f)
    (h : Price v (pairW f f)) (θ x) : Price (v/2 - 16*k) (f θ x) := by
  have hp := price_scalar hP (hf.bilinear hf hP test) (fun _ _ => test_nonneg _) h θ x
  intro i j
  have g := (hp.of_le (sq_nonneg _) (test_lower _ i j)).sqrt
  rw [K.sqrt_sq_eq_abs, price_abs_iff] at g
  exact g.mono (by linarith)

end

lemma pw_comm (f g : WallTen) : pairW f g = pairW g f := by
  apply congrArg wholeW
  funext θ x
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma pw_zero (f : WallTen) : pairW f 0 = 0 := by
  simp only [pairW, wholeW, Pi.zero_apply, mul_zero, Matrix.trace_zero, integralZ_zero]

lemma pw_zero' (f : WallTen) : pairW 0 f = 0 := by rw [pw_comm, pw_zero]

lemma pw_sub (f g h : WallTen) : pairW f (g - h) = pairW f g - pairW f h := by
  simp only [pairW, wholeW, Pi.sub_apply, mul_sub, Matrix.trace_sub, integralZ_sub]

lemma pw_sub' (f g h : WallTen) : pairW (f - g) h = pairW f h - pairW g h := by
  rw [pw_comm, pw_sub, pw_comm h, pw_comm h]

lemma pw_smul (f g : WallTen) (c : K) : pairW f (c • g) = c • pairW f g := by
  simp only [pairW, wholeW, Pi.smul_apply, mul_smul_comm, Matrix.trace_smul, integralZ_smul]

lemma pw_smul' (f g : WallTen) (c : K) : pairW (c • f) g = c • pairW f g := by
  rw [pw_comm, pw_smul, pw_comm]

lemma on_error {n : ℕ} (f g : WallTen) (u : Fin n → WallTen) (c : Fin n → K) :
    pairW f (fun θ x => g θ x - ∑ i, c i • u i θ x) =
    pairW f g - ∑ i, c i • pairW f (u i) := by
  simp only [pairW, wholeW, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.trace_sub,
    Matrix.trace_sum, Matrix.trace_smul, integralZ_sub, integralZ_sum, integralZ_smul]

variable [GenericTheory] [IntegrationTheory] [ArcTheory]
  [KBridgeTheory] [KmanTheory] [TorusTheory] [PhasePaletteTheory]

lemma arc {P : Plan} {k : ℝ} {f : K → WallTen}
    (hP : P.Valid k) (hf : ∀ t ∈ delta, P.Face k (f t))
    (ha : ∀ s ∈ delta, Arc (fun t => pairW (f s) (f t))) (θ x) :
    Arc (fun t => f t θ x) := by
  apply arc_of_approx
  intro r hr p
  -- Uniform interpolation of the paired arcs. Uniform bound needed
  -- on the index set of tests: follows by symmetry.
  let I := {s : K // Price r s}
  have h (s : I) := ha s.val (s.property.high hr)
  have b (t) (ht : t ∈ delta) : ∃ p, ∀ s : I, Price p (pairW (f s.val) (f t)) := by
    obtain ⟨q, hq⟩ := (ha t ht).exists_price hr
    exact ⟨q, fun s => by rw [pw_comm]; exact hq _ s.property⟩
  let q := 2*(p + 16*k)
  obtain ⟨n, u, A, hu, hA, herr⟩ := arc_interp h b hr q
  refine ⟨fun t => ∑ i, (A i).eval t • f (u i) θ x,
    .sum fun _ _ => (.smul (.poly _) (.const _)), ?_⟩
  intro t ht
  let a (i) := (A i).eval t
  let e : WallTen := fun α y => f t α y - ∑ i, a i • f (u i) α y
  have he : P.Face k e :=
    (hf t (ht.high hr)).sub (.sum
      (fun i _ => (hf (u i) ((hu i).high hr)).const_smul (a i)))
  have he' (s : K) (hs : Price r s) : Price q (pairW e (f s)) := by
    rw [pw_comm, on_error]
    exact herr ⟨s, hs⟩ t ht
  have small : Price q (pairW e e) := by
    rw [on_error e (f t) (fun i => f (u i)) a]
    exact (he' t ht).sub (.sum fun i _ =>
      ((hA i t ht).smul (he' _ (hu i))).mono (zero_add _).ge)
  exact (price hP he small θ x).mono (by dsimp only [q]; linarith)

theorem theory : PairDefiniteTheory where
  definite := definite
  price := price
  arc hP hf _ := arc hP hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.PairWork.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PairWork
