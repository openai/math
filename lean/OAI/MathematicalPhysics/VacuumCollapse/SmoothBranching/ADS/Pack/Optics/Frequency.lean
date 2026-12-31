module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APICrossOpt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics.Crest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Weak.Infusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure

/-!
# Optical spectrum

Characteristic methods for optical potentials in ADS qpack.
Here we allow the probe twistor anywhere, not assuming horizontality
unless specifically indicated.

* `wing` on two complex channels is the full Weyl characteristic
  `kite` evaluated at `kick` frequencies. The density `rate` is in
  a radius, after angular averaging. The identity
  `opticCut_via_wing` is exact at every cutoff.
* This density has a good bound per log measure, using `price_haze`
  to handle the singularity and transverse derivatives. The wings
  themselves are controlled by phase-space support against rank.
  Even with just axis rank (at nonzero probe), tails decay. This
  gives global convergence `optic_settles`.
* `Screen.lip` treats states even of high bandwidth, expressing the
  price bounds in physical variables. In horizontal probes we also
  get the variance bound, without bandwidth control on one state.
* Invariances and the broad through field `crossOpt` are developed;
  in particular spin phase descent uses both degree-two homogeneity
  and phase invariance. Evenness uses the flip and inversion.
* `Fades` will package the inverse-square bounds needed for
  `WingDecay` on transverse probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics

set_option autoImplicit false

-- Section lemmas can assume the relevant group of contracts, as in Crest.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped FastAdd

open scoped RealArith

open scoped Quick
open KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [FourierTheory] [LinChangeTheory] [KIPTheory] [PhaseTheory] [RotateTheory]
variable [SpinTheory] [InstallTheory] [PlaneTheory] [PlaneSpinTheory]

open Plane

/-! ## From feather to radial wave -/

lemma feather_cloud (Z W : Zond) :
    cloud (fun r => feather r Z W) = fun t s =>
      ((J (t*(twX Z W).abs) * J (s*(twY Z W).abs) : K) : KC) := by
  funext t s
  have e (s : K) (x : KC) : conj (s • x) = s • conj x := by
    rw [KC.smul_def, KC.smul_def, map_mul, KC.conj_ofK]
  simp only [cloud, feather, e, smul_mul_assoc, KC.add_re, KC.smul_re,
    KC.phase_add, integralZ_const_mul_c, integralZ_mul_const_c, KC.ofK_mul, J_eq_exp]

lemma motion {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {a : K → A} {x : A} {p : ℝ} (h : Set.MapsTo a delta (disc p x))
    (t : K) (ht : t ∈ delta) : High p (a t - a 0) :=
  mem_disc.mp ((disc_eq (h zero_mem_delta)).symm.subset (h ht))

lemma hol_J {p : ℝ} {x : K} (h : Price (-p) x) :
    Hol (fun t => J (t*x)) (disc p (0 : K)) := by
  intro a ha hm
  refine (arc_J ha.ofK (fun t ht => ?_) h).congr ?_
  · rw [← KC.ofK_sub]
    exact (motion hm _ ht).price.ofK
  · intro t _
    beta_reduce
    rw [KC.abs_ofK, mul_comm _ x]
    rcases abs_cases (a t) with h | h
    · rw [h.1]
    · rw [h.1, mul_neg, J_neg]

lemma fog_J (x y t : K) :
    fog (fun t s => ((J (t*x) * J (s*y) : K) : KC)) t =
      ((J (t*x) * (y^2 - 4*(1 - J (t*y))/t^2)/t : K) : KC) := by
  obtain ⟨p, hy⟩ := exists_price y
  have h := hol_J (p := -p) (x := y) (by rwa [neg_neg])
  let L : K →ₗ[K] KC := LinearMap.toSpanSingleton _ _ (J (t*x))
  have el (s) : L s = ((J (t*x)*s : K) : KC) := by
    rw [mul_comm, KC.ofK_mul]
    exact KC.smul_def ..
  have d : iterZ 2 (fun s => ((J (t*x)*J (s*y) : K) : KC)) 0 1 =
      ((J (t*x) * (-(y^2)/2) : K) : KC) := by
    simp only [← el, ← iterZ_two_J y]
    refine (difZ_congr ?_ 1).trans
      ((((h.at_disc mem_disc_self).holAt_difZ_const 1).difZ_linear L 1))
    filter_upwards [mem_nhdsZ.mpr (NearZ.disc (-p) (0 : K))] with s hs
    exact (h.at_disc hs).difZ_linear L 1
  rw [fog, d, zero_mul, J_zero]
  simp only [KC.smul_def, ← KC.ofK_mul, ← KC.ofK_sub]
  congr 1
  ring

lemma feather_haze (Z W : Zond) (t : K) :
    haze (cloud (fun r => feather r Z W)) t =
      ((fWave (twX Z W).abs (twY Z W).abs t / 2 : K) : KC) := by
  rw [feather_cloud, haze]
  generalize (twX Z W).abs = x, (twY Z W).abs = y
  rw [fog_J]
  unfold Function.swap
  simp only [mul_comm (J (_ * x)), fog_J, KC.smul_def, ← KC.ofK_add, ← KC.ofK_mul]
  congr 1
  rw [fWave]
  ring

lemma feather_eq (r : Drum) (Z W : Zond) :
    feather r Z W = KC.phase (pairZ r (channels Z W)) := by
  simp only [feather, KC.add_re, ← kip_kc, kip_re, channels, pairZ_prod]

lemma feather_hol {p : ℝ} {Z W : Zond} (h : Price (-p) (channels Z W)) (b : Drum) :
    Hol (fun r => feather r Z W) (disc p b) := by
  simp only [feather_eq]
  intro a ha hm
  refine Arc.phase (ha.linear
    { toFun := fun r => pairZ r (channels Z W)
      map_add' := fun _ _ => pairZ_add_left ..
      map_smul' := fun _ _ => pairZ_smul_left .. }) ?_
  intro t ht
  change Price _ (pairZ .. - pairZ ..)
  rw [← pairZ_sub_left]
  exact ((motion hm _ ht).price.pairZ h).mono (by rarith)

lemma tint {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) :
    ∃ p, Weak.Tint p (kwig a b) := by
  obtain ⟨d, h⟩ := (ha.kwig hb).bands.exists
  obtain ⟨e, g⟩ := (ha.kwig hb).exists_price
  refine ⟨max d (-e), h.lifts, ?_, ?_⟩
  · exact fun W => (g W).mono (neg_le.mp (le_max_right ..))
  · exact fun W hw => (h.support W hw).mono (neg_le_neg (le_max_left ..))

def wave (t : K) (Z W : Zond) : KC :=
  (fWave (twX Z W).abs (twY Z W).abs t / 2 : K)

/-- Spectral density, to be integrated up to a radius. -/
def rate (s : K) (a b : WallOsc) (Z : Zond) (t : K) : KC :=
  haze (cloud (wing s a b Z)) t

variable {a b : WallOsc}

lemma rate_eq (ha : SoftZ a) (hb : SoftZ b) (s : K) (Z : Zond) (t : K) :
    rate s a b Z t = Weak.scan (kwig a b) (fun W => wave t Z (K.sqrt s • W)) := by
  obtain ⟨p, h⟩ := tint ha hb
  obtain ⟨d, pZ⟩ := exists_price Z
  obtain ⟨e, ps⟩ := exists_price (K.sqrt s)
  have e' : wing s a b Z =
      fun r => Weak.scan (kwig a b) (fun W => feather r Z (K.sqrt s • W)) := by
    funext r
    simp only [wing, Weak.scan, mul_comm (feather ..)]
  rw [rate, e', h.haze_cloud_scan (g := p-e-d)]
  · simp only [feather_haze, wave]
  · simp only [feather_eq]
    exact (LiftsOn.id.snd.pairZ (channels_free.lifts (.const _)
      ((LiftsOn.const _).smul LiftsOn.id.fst))).phase
  · exact fun W hw =>
      feather_hol ((channels_free.price pZ (ps.smul (h.narrow W hw))).mono (by rarith))

lemma lifts_wave {X R : Type} [Reps X R] {t : X → K} {Z W : X → Zond}
    (lt : Lifts t) (lz : Lifts Z) (lw : Lifts W) :
    Lifts (fun x => wave (t x) (Z x) (W x)) := by
  simp only [wave, div_eq_mul_inv]
  exact ((((free_twX.lifts lz lw).norm.pair
    ((free_twY.lifts lz lw).norm.pair lt)).post lifts_fWave).mul (.const _)).ofK

lemma lifts_haze_wing {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (s : K) :
    Lifts (fun (p : Zond × K) => haze (cloud (wing s a b p.1)) p.2) := by
  change Lifts (fun p : Zond × K => rate s a b p.1 p.2)
  simp only [rate_eq ha hb]
  obtain ⟨_, h⟩ := tint ha hb
  exact h.lifts_scan (lifts_wave LiftsOn.id.fst.snd LiftsOn.id.fst.fst
    ((LiftsOn.const _).smul LiftsOn.id.snd))

lemma wave_total (T : K) (Z W : Zond) :
    (∫ᶻ t in 0..T, wave t Z W) = symbolCut T Z W := by
  have e (x : K) : (x : KC) = x • (1 : KC) := by rw [KC.smul_def, mul_one]
  simp only [wave, e, symbolCut, fCut, div_eq_mul_inv, integralZ_smul_const,
    integralZ_mul_const]

lemma opticCut_via_wing {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b)
    {s T : K} (hs : 0 < s) (_hT : 0 < T) (Z : Zond) :
    s • opticCut (T * K.sqrt s) a b Z =
      ∫ᶻ t in 0..T, haze (cloud (wing s a b Z)) t := by
  change _ = ∫ᶻ t in 0..T, rate s a b Z t
  simp only [rate_eq ha hb]
  obtain ⟨_, h⟩ := tint ha hb
  rw [h.scan_integral (lifts_wave LiftsOn.id.fst (.const _)
    ((LiftsOn.const _).smul LiftsOn.id.snd))]
  simp only [Weak.scan, wave_total, symbol_scale_right, K.sq_sqrt hs.le,
    abs_of_nonneg (K.sqrt_nonneg s), mul_comm (kwig ..), ← KC.smul_def, mul_smul,
    integralZ_smul, opticCut]

/-- Physical characteristic on full phase space. -/
def kite (s : K) (a b : WallOsc) (v : Zond) : KC :=
  kwin b a (K.sqrt s • v)

lemma wing_eq (ha : SoftZ a) (hb : SoftZ b) (s : K) (Z : Zond) (r : Drum) :
    wing s a b Z r = kite s a b (kick Z r) := by
  simp only [kite, wing, feather_eq, ← ps_kick, psPair_smul_right,
    hb.kwin_eq_integralZ_kwig ha, psPair_smul_left]

lemma lifts_wing {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (s : K) :
    Lifts (Function.uncurry (wing s a b)) := by
  change Lifts (fun p : Zond × Drum => wing s a b p.1 p.2)
  simp only [wing_eq ha hb, kite]
  exact ((LiftsOn.const _).smul
    (kick_free.lifts LiftsOn.id.fst LiftsOn.id.snd)).post (hb.kwin ha).lifts

lemma lifts_restrict (ha : SoftZ a) (hb : SoftZ b) (s : K) (Z : Zond) :
    Lifts (wing s a b Z) ∧ Lifts (rate s a b Z) :=
  ⟨((LiftsOn.const Z).pair LiftsOn.id).post (lifts_wing ha hb s),
    ((LiftsOn.const Z).pair LiftsOn.id).post (lifts_haze_wing ha hb s)⟩

/-! ## Radial estimates -/

variable {Z Z' : Zond} {s t : K} {p c : ℝ}

section

open Weak (clear_cloud price_whirl lifts_beat low_beat beat cloud_neg_right cloud_neg_left)

lemma haze_sub {f g : Drum → KC} (hf : Weak.Clear p (cloud f))
    (hg : Weak.Clear p (cloud g)) (t : K) :
    haze (cloud f) t - haze (cloud g) t = haze (cloud (fun r => f r - g r)) t := by
  have e : cloud (fun r => f r - g r) = fun t s => cloud f t s - cloud g t s := by
    funext t s
    simp only [cloud, integralZ_sub]
  rw [haze, haze, haze, e, ← smul_sub, add_sub_add_comm, ← fog_sub (hf.1 t) (hg.1 t),
    ← fog_sub (hf.2 t) (hg.2 t)]

/-- Haze costs two derivatives near the axis, plus a cone contribution.
Here v is the exponent of the radius; as the radius gets large (very
negative v) we can afford growth of f at cone points. -/
lemma price_haze {v : ℝ} {f : Drum → KC} (lf : Lifts f) (hf : ∀ r, Hol f (disc p r))
    (ht : ExactPrice v t)
    (axis : ∀ r : Drum, Low v r → Price p r.1 ∨ Price p r.2 → Price (c+2*p) (f r))
    (cone : v ≤ p → ∀ r, Price v r → Price (c+2*v) (f r)) :
    Price c (t • haze (cloud f) t) := by
  have pay {q : ℝ} {x : K} (h : Price q x) (φ : K) : Price q (x • KC.phase φ) := by
    zprice [h]
  have diagonal (l : Low p t) : Price c ((t^2)⁻¹ • cloud f t t) :=
    ((ht.low.pow 2).inv.smul (price_whirl (lifts_beat lf t t) (fun φ ψ =>
      cone (ht.price.le l) _ ⟨pay ht.price φ, pay ht.price ψ⟩))).mono
      (by rw [Nat.cast_ofNat]; rarith)
  have narrow {s : K} (h : s ∈ disc p 0) : Price p s := by
    rw [mem_disc, sub_zero] at h
    exact h.price
  obtain ⟨right, left⟩ := clear_cloud lf hf
  have e : c ≤ c + 2*p - 2*p := by rarith
  have r := price_t_fog (right t) (fun s h => price_whirl (lifts_beat lf t s)
    (fun φ ψ => axis _ (low_beat (.inl ht.low) φ ψ) (.inr (pay (narrow h) ψ))))
    e (fun _ => cloud_neg_right lf t t) diagonal
  have l := price_t_fog (left t) (fun s h => price_whirl (lifts_beat lf s t)
    (fun φ ψ => axis _ (low_beat (.inr ht.low) φ ψ) (.inl (pay (narrow h) φ))))
    e (fun _ => cloud_neg_left lf t t) diagonal
  rw [haze, smul_comm, smul_add t]
  zprice [r, l]

end

lemma price_rate (ha : SoftZ a) (hb : SoftZ b)
    (h : ∀ r, Hol (wing s a b Z) (disc p r))
    (g : Price c (kite s a b)) (t : K) :
    Price (c-2*p) (t • rate s a b Z t) := by
  by_cases e : t = 0
  · rw [e, zero_smul]; exact .zero
  obtain ⟨_, ht⟩ := exists_exact e
  have f r : Price c (wing s a b Z r) := by
    rw [wing_eq ha hb]
    exact g _
  exact price_haze (lifts_restrict ha hb s Z).1 h ht (fun r _ _ => (f r).mono (by rarith))
    (fun l r _ => (f r).mono (by rarith [l]))

lemma tail_integral {d : ℝ} {f : K → KC} (lf : Lifts f)
    (pf : ∀ t, Low d t → Price c (t • f t))
    {T S : K} (pt : 0 < T) (lt : Low d T) (ps : 0 < S) (ls : Low d S) :
    Price c ((∫ᶻ t in 0..S, f t) - ∫ᶻ t in 0..T, f t) := by
  rw [← boxZ_add_k (b := T) (lf.restrict _), add_sub_cancel_left]
  apply price_logMeasure pt.le ps.le (lf.restrict _)
  intro t h
  rcases Set.mem_uIcc.mp h with h | h
  · exact pf t (low_larger pt.le lt h.1)
  · exact pf t (low_larger ps.le ls h.1)

/-- Hypotheses for our two-sided estimates. Width √s controls the
total bandwidth; in physical variables this means costing little for
regularity of the characteristic, more for its support. -/
structure Screen (p U c : ℝ) (s : K) (a b : WallOsc) : Prop where
  pos : 0 < p
  narrow : Narrow 0 U s
  a_band : Band (U/2+p) a
  b_band : Band (U/2+p) b
  cost : Price c (kite s a b)

/-- Support estimate on the characteristic. -/
def Windowed (M : Zond → Zond) (d : ℝ) (s : K) (a b : WallOsc) : Prop :=
  ∀ v, kite s a b v ≠ 0 → Window M d v

variable {U d g k : ℝ}

lemma pay_kite (ha : SoftZ a) (hb : SoftZ b) (pa : Price c (knorm2 a))
    (pb : Price d (knorm2 b)) (s : K) :
    Price (d+c) (kite s a b) :=
  fun _ => hb.price_kwin ha pb pa _

namespace Screen

variable (h : Screen p U c s a b)

include h

lemma ha : SoftZ a := h.a_band.softZ
lemma hb : SoftZ b := h.b_band.softZ

lemma root : ExactPrice (U/2) (K.sqrt s) := h.narrow.exactPrice.sqrt h.narrow.pos.le

lemma pay (Z : Zond) (r : Drum) : Price c (wing s a b Z r) := by
  rw [wing_eq h.ha h.hb]
  exact h.cost _

lemma window : Windowed id (U+p) s a b := by
  intro v hv k W g
  have l := (h.b_band.kwin h.a_band).support _ hv
  have f := h.root.inv.price.smul l
  rw [inv_smul_smul₀ h.root.ne_zero] at f
  exact (price_ps f g).mono (by rarith)

lemma hol (v : Zond) : Hol (kite s a b) (disc p v) := by
  refine ((h.b_band.kwin h.a_band).hol (K.sqrt s • v)).comp (.smul (.const _) .id) ?_
  intro w hw
  rw [mem_disc, ← smul_sub]
  exact h.root.price.smul_high (mem_disc.mp hw)

lemma regular (z : Price (-p) Z) (r : Drum) :
    Hol (wing s a b Z) (disc (3*p) r) := by
  rw [funext (wing_eq h.ha h.hb s Z)]
  refine (h.hol (kick Z r)).comp (f := kick Z) (fun _ hx _ => kick_free.arc (.const _) hx) ?_
  intro r' g
  rw [mem_disc, ← kick_free.sub_right]
  exact (kick_free.price z (mem_disc.mp g).price).high (by rarith [h.pos])

lemma lip_wing (i : Price k (Z - Z')) {r : Drum} (f : Price g r) :
    Price (c + (k+g) - p) (wing s a b Z r - wing s a b Z' r) := by
  rcases le_or_gt (k+g) p with l|l
  · exact ((h.pay _ _).sub (h.pay _ _)).mono (by rarith [l])
  rw [wing_eq h.ha h.hb, wing_eq h.ha h.hb]
  have j : Price (k+g) (kick Z r - kick Z' r) := by
    rw [← kick_free.sub_left]
    exact kick_free.price i f
  exact (h.hol _).price_sub_disc (fun v _ => h.cost v)
    (mem_disc.mpr (j.high l)) mem_disc_self j

variable {M : Zond → Zond}

lemma axis (w : Windowed M d s a b) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (z : Price (-p) Z) (hz : Axes M g Z)
    {r : Drum} (f : Price (3*p) r.1 ∨ Price (3*p) r.2) (nz : wing s a b Z r ≠ 0) :
    Price (-(d+g)) r := by
  rw [wing_eq h.ha h.hb] at nz
  exact (w _ nz).axes hz h.pos.le hd hg z
    (f.imp (·.mono (by rarith [h.pos])) (·.mono (by rarith [h.pos])))

/-- Beyond the axis frequency window, only the cone is active.
Its inverse-square weight yields integrable decay. -/
lemma beyond (z : Price (-p) Z) (hg : 0 ≤ g) (hz : Low g Z)
    (l : Low d t) (hd : d < -(U+p+g)) :
    Price (c - 2*d) (t • rate s a b Z t) := by
  obtain ⟨v, ht⟩ := exists_exact l.ne_zero
  have vd := ht.price.le l
  apply price_haze (lifts_restrict h.ha h.hb s Z).1 (h.regular z) ht
  · intro r lr f
    have e : wing s a b Z r = 0 := by
      by_contra n
      have := (h.axis h.window (add_nonneg h.narrow.width h.pos.le) hg z (axes_id hz) f n).le lr
      exact hd.not_ge (this.trans vd)
    rw [e]
    exact .zero
  · exact fun _ r _ => (h.pay _ r).mono (by rarith [vd])

/-- Perturbing the probe costs the window size in the axis terms;
for the cone the radial weight pays instead. -/
lemma lip_rate (w : Windowed M d s a b) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (z : Price (-p) Z) (z' : Price (-p) Z') (hz : Axes M g Z) (hz' : Axes M g Z')
    (i : Price k (Z - Z')) (t : K) :
    Price (c + k - d - g - 7*p) (t • (rate s a b Z t - rate s a b Z' t)) := by
  by_cases e : t = 0
  · rw [e, zero_smul]; exact .zero
  obtain ⟨_, ht⟩ := exists_exact e
  have l := (lifts_restrict h.ha h.hb s Z).1
  have l' := (lifts_restrict h.ha h.hb s Z').1
  rw [rate, rate, haze_sub (Weak.clear_cloud l (h.regular z))
    (Weak.clear_cloud l' (h.regular z'))]
  refine price_haze (l.sub l') (fun r => (h.regular z r).sub (h.regular z' r)) ht ?_ ?_
  · intro r _ f
    by_cases pr : Price (-(d+g)) r
    · exact (h.lip_wing i pr).mono (by rarith)
    · rw [not_ne_iff.mp (mt (h.axis w hd hg z hz f) pr),
        not_ne_iff.mp (mt (h.axis w hd hg z' hz' f) pr), sub_self]
      exact .zero
  · exact fun v _ f => (h.lip_wing i f).mono (by rarith [v, hd, hg, h.pos])

end Screen

/-! ## Global convergence -/

open Filter

lemma optic_settles : Settles KC (fun T _ => symbolCut T) where
  lifts {T} _ := ((LiftsOn.const T).pair LiftsOn.id.snd).post lifts_symbol
  tail {p} hp d := by
    obtain ⟨g, h⟩ := exists_gt (max (10*p) (d+12*p))
    obtain ⟨gp, gd⟩ := max_lt_iff.mp h
    refine ⟨2*g, ?_⟩
    intro a b ha hb pa pb _ Z _ pz T T' t e l
    have t' := t.trans_le e
    change Price _ (opticCut T a b Z - opticCut T' a b Z)
    by_cases hz : High g Z
    · exact ((price_opticCut ha hb pa pb hz.price t).sub
        (price_opticCut ha hb pa pb hz.price t')).mono (by rarith [gp, gd, hp])
    have H : Screen p 0 (-p + -p) 1 a b :=
      ⟨hp, ⟨one_pos, .one, le_rfl⟩, by rwa [zero_div, zero_add], by rwa [zero_div, zero_add],
        pay_kite ha.softZ hb.softZ pa pb 1⟩
    have via (S : K) (s : 0 < S) :
        opticCut S a b Z = ∫ᶻ x in 0..S, rate 1 a b Z x := by
      simpa only [rate, one_smul, K.sqrt_one, mul_one] using opticCut_via_wing H.ha H.hb one_pos s Z
    rw [via T t, via T' t']
    exact (tail_integral (lifts_restrict H.ha H.hb 1 Z).2
      (fun _ ll => H.beyond pz (by rarith [gp, hp]) hz ll (by rarith [gp, hp]))
      t' (low_larger t.le l e) t l).mono (by rarith [gp, gd, hp])

lemma optic_lim {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    LimZ Filter.atTop (fun T => opticCut T a b Z) (optic a b Z) :=
  optic_settles.lim ha hb 0 Z

lemma optic_lin {b : WallOsc} (hb : SoftZ b) (Z : Zond) :
    CLinOn SoftZ (fun a => optic a b Z) :=
  optic_settles.lin hb 0 Z

lemma optic_anti {a : WallOsc} (ha : SoftZ a) (Z : Zond) :
    CAntiOn SoftZ (fun b => optic a b Z) :=
  optic_settles.anti ha 0 Z

lemma optic_conj {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    conj (optic a b Z) = optic b a Z :=
  optic_settles.herm ha hb 0 Z

lemma optic_hom {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (t : K) (Z : Zond) :
    optic a b (t • Z) = (t^2) • optic a b Z :=
  optic_settles.scale ha hb 0 Z t (fun T _ => symbol_scale T t Z)

lemma lifts_optic {X R : Type} [Reps X R] {s : Set X} {a b : X → WallOsc}
    {p : ℝ} (ha : ∀ x ∈ s, Band p (a x)) (hb : ∀ x ∈ s, Band p (b x))
    (la : LiftPacket a s) (lb : LiftPacket b s)
    {Z : X → Zond} (lZ : LiftsOn Z s) :
    LiftsOn (fun x => optic (a x) (b x) (Z x)) s :=
  optic_settles.lifts_drop ha hb la lb (.const 0) lZ

lemma arc_optic {a b : K → WallOsc} {p : ℝ}
    (ha : ∀ t ∈ delta, Band p (a t)) (hb : ∀ t ∈ delta, Band p (b t))
    (aa : Arc a) (ab : Arc b) (Z : Zond) :
    Arc (fun t => optic (a t) (b t) Z) :=
  optic_settles.arc (L := fun _ => 0) (Z := fun _ => Z) ha hb aa ab (fun _ _ _ _ => .const _)

lemma optic_integralZ_left {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
    {a : X → WallOsc} {b : WallOsc}
    {p : ℝ} (ha : ∀ t ∈ μ.set, Band p (a t)) (la : LiftPacket a μ.set)
    (hb : SoftZ b) (Z : Zond) :
    optic (fun z => ∫ᶻ t, a t z ∂μ) b Z = ∫ᶻ t, optic (a t) b Z ∂μ :=
  optic_settles.mean ha la hb 0 Z

lemma optic_integralZ_right {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
    {a : WallOsc} {b : X → WallOsc}
    (ha : SoftZ a) {p : ℝ} (hb : ∀ t ∈ μ.set, Band p (b t)) (lb : LiftPacket b μ.set)
    (Z : Zond) :
    optic a (fun z => ∫ᶻ t, b t z ∂μ) Z = ∫ᶻ t, optic a (b t) Z ∂μ :=
  optic_settles.mean_right ha hb lb 0 Z

lemma price_optic {p α β : ℝ} {a b : WallOsc}
    (hp : 0 < p) (ha : Band p a) (hb : Band p b) (pa : Price α a) (pb : Price β b)
    {Z : Zond} (hZ : Price (-p) Z) :
    Price (α+β - 10^4*p) (optic a b Z) := by
  apply (optic_lim ha.softZ hb.softZ _).price
  exact (eventually_gt_atTop 0).mono fun _ t =>
    (price_opticCut ha hb (pay_l2 ha pa) (pay_l2 hb pb) hZ t).mono (by rarith [hp])

lemma approx_optic {p : ℝ} (hp : 0 < p) (c d : ℝ) :
    ∃ r : ℝ, ∀ {a b : WallOsc}, Band p a → Band p b → Price c a → Price c b →
      ∀ {Z : Zond}, Price (-p) Z → ∀ {T : K}, 0 < T → Low (-r) T →
      Price d (opticCut T a b Z - optic a b Z) := by
  obtain ⟨q, h⟩ := exists_gt (max p (2*p-c))
  obtain ⟨qp, qc⟩ := max_lt_iff.mp h
  obtain ⟨r, H⟩ := optic_settles.approx (hp.trans qp) d
  refine ⟨r, ?_⟩
  intro a b ha hb pa pb Z pz T t l
  have e : -q ≤ c-2*p := by rarith [qc]
  exact H (ha.mono qp.le qp.le) (hb.mono qp.le qp.le)
    ((pay_l2 ha pa).mono e) ((pay_l2 hb pb).mono e) .zero
    (pz.mono (neg_le_neg qp.le)) t l

/-! ## Integrated rates -/

lemma lim_rate (ha : SoftZ a) (hb : SoftZ b) (spos : 0 < s) (Z : Zond) :
    LimZ atTop (fun T => ∫ᶻ t in 0..T, rate s a b Z t) (s • optic a b Z) :=
  (((optic_lim ha hb Z).comp (tendsto_id.atTop_mul_const (K.sqrt_pos.mpr spos))).const_smul s).congr
    ((eventually_gt_atTop 0).mono (fun _ t => opticCut_via_wing ha hb spos t Z))

lemma via_rate (ha : SoftZ a) (hb : SoftZ b) (spos : 0 < s)
    (h : ∀ r, Hol (wing s a b Z) (disc p r))
    (g : Price c (kite s a b)) :
    Price (c-2*p) (s • optic a b Z) :=
  (lim_rate ha hb spos Z).price ((eventually_gt_atTop 0).mono fun _ t =>
    price_logMeasure le_rfl t.le ((lifts_restrict ha hb s Z).2.restrict _)
      (fun _ _ => price_rate ha hb h g _))

namespace Screen

variable (h : Screen p U c s a b)

include h

lemma price (z : Price (-p) Z) :
    Price (c - 6*p) (s • optic a b Z) :=
  (via_rate h.ha h.hb h.narrow.pos (h.regular z) h.cost).mono (by rarith)

lemma lip_window {M : Zond → Zond} (w : Windowed M d s a b) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (z : Price (-p) Z) (z' : Price (-p) Z') (hz : Axes M g Z) (hz' : Axes M g Z')
    (i : Price k (Z - Z')) :
    Price (c + k - d - g - 7*p) (s • optic a b Z - s • optic a b Z') := by
  have l := lim_rate h.ha h.hb h.narrow.pos
  apply ((l Z).sub (l Z')).price
  filter_upwards [eventually_gt_atTop 0] with T t
  rw [← integralZ_sub]
  exact price_logMeasure le_rfl t.le
    (((lifts_restrict h.ha h.hb s Z).2.sub (lifts_restrict h.ha h.hb s Z').2).restrict _)
    (fun _ _ => h.lip_rate w hd hg z z' hz hz' i _)

lemma lip_unit (z : Price (-p) Z) (z' : Price (-p) Z') (i : Price k (Z - Z'))
    (l : 0 < k → Low 0 Z) :
    Price (c + k - U - 8*p) (s • optic a b Z - s • optic a b Z') := by
  rcases le_or_gt k 0 with e|e
  · exact ((h.price z).sub (h.price z')).mono (by rarith [h.pos, h.narrow.width, e])
  have l' : Low 0 Z' := by
    intro f
    apply l e
    simpa only [sub_add_cancel] using (i.high e).add f
  exact (h.lip_window h.window (add_nonneg h.narrow.width h.pos.le) le_rfl
    z z' (axes_id (l e)) (axes_id l') i).mono (by rarith)

/-- Global Lipschitz bound. Normalize to a non-small probe to use
axis rank without losing on the tiny-probe region. -/
lemma lip (z : Price (-p) Z) (z' : Price (-p) Z') (i : Price k (Z - Z')) :
    Price (c + k - U - 8*p) (s • optic a b Z - s • optic a b Z') := by
  by_cases w : 0 < k → Low 0 Z
  · exact h.lip_unit z z' i w
  obtain ⟨pos, m⟩ := Classical.not_imp.mp w
  have tiny : High 0 Z := not_not.mp m
  obtain ⟨e, ep, ek, q, l⟩ : ∃ e, 0 < e ∧ e ≤ k ∧ Price e Z ∧ (e < k → Low e Z) := by
    by_cases b : Price k Z
    · exact ⟨k, pos, le_rfl, b, by simp⟩
    obtain ⟨v, f⟩ := exists_exact (show Z ≠ 0 from fun ez => b (ez.symm ▸ Price.zero))
    exact ⟨v, tiny.lt f.low, (not_le.mp (mt f.price.mono b)).le, f.price, fun _ => f.low⟩
  have q' : Price e Z' := by simpa only [sub_sub_cancel] using q.sub (i.mono ek)
  have n := (ExactPrice.mon e).inv
  have f := h.lip_unit ((n.price.smul q).mono (by rarith [h.pos]))
    ((n.price.smul q').mono (by rarith [h.pos])) (by rw [← smul_sub]; exact n.price.smul i)
    (fun b => by simpa only [neg_add_cancel] using n.low.smul (l (by rarith [b])))
  rw [optic_hom h.ha h.hb, optic_hom h.ha h.hb, ← smul_sub, ← smul_sub, smul_comm] at f
  have g := (n.pow 2).inv.price.smul f
  rw [inv_smul_smul₀ (n.pow 2).ne_zero, smul_sub, Nat.cast_ofNat] at g
  exact g.mono (by rarith [ep])

end Screen

/-! ## One-sided estimate

For a horizontal probe, kick frequencies commute. We can put an
infinitesimal change in frequency entirely on the installed input,
without needing the test wave to be installed. The same analytic
width and hence price bound follow for such a pairing. -/

lemma regular_horizontal (hp : 0 < p) (hs : Narrow 0 U s)
    (ha : Band (U/2+p) a) (hb : SoftZ b)
    (z : Price (-p) Z) (hz : twHorizontal Z) (r : Drum) :
    Hol (wing s a b Z) (disc (3*p) r) := by
  intro f af hf
  let e := K.sqrt s
  let v (t : K) := e • kick Z (f 0 - f t)
  have av : Arc v :=
    (Arc.const _).smul (kick_free.arc (.const _) ((Arc.const _).sub af))
  have pv (t) (ht : t ∈ delta) : Price (U/2+p) (v t) :=
    ((hs.exactPrice.sqrt hs.pos.le).price.smul
      (kick_free.price z (motion hf t ht).price.sub_symm)).mono (by rarith [hp])
  have pw := arc_weylShift av (.const _) (fun _ _ => ha)
    (fun t ht => (pv t ht).mono (by rarith [hp, hs.width]))
    (fun t ht => (pv t ht).sub (pv 0 zero_mem_delta))
  refine ((arc_kwin (.const _) pw (fun _ _ => hb)
    (fun _ _ => ha.softZ.weylShift _)).apply (e • kick Z (f 0))).congr ?_
  intro t _
  simp only [hb.kwin_weylShift_right ha.softZ, v, psPair_smul_left, psPair_smul_right,
    isotropic hz, mul_zero, zero_div, KC.phase_zero, one_mul, ← smul_sub,
    ← kick_free.sub_right, sub_sub_cancel, wing_eq ha.softZ hb, kite, e]

/-- Size and frequency about a chart; no helicity or annulus needed. -/
structure Budget (p : ℝ) (x : Rad) : Prop where
  band : Band p x
  pay : Price (-p) x

lemma budget {x : Rad} (hx : RadSmall p x) : Budget p x :=
  ⟨hx.band, hx.price⟩

lemma Budget.norm {x : Rad} (hx : Budget p x) : Price (-3*p) (knorm2 x) :=
  (pay_l2 hx.band hx.pay).mono (by rarith)

lemma Budget.placed {x : Rad} (hx : Budget p x) (q : K) (h : 0 < s) :
    Price (-3*p) (knorm2 (inst q s x)) := by
  refine Price.of_le ?_ (knorm2_nonneg _) ((install q h).norm_le hx.band.softZ)
  zprice [hx.norm]

lemma placed_band {x : Rad} (hp : 0 < p) (hs : Narrow 0 U s) (hx : Band p x) (q : K) :
    Band (U/2+p) (inst q s x) := by
  have := (install q hs.pos).band hp.le hs.exactPrice hx
  rwa [abs_of_nonneg hs.width, add_comm] at this

lemma price_optic_variance {p U : ℝ} {x : Rad} {u : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hx : RadSmall p x)
    {b : WallOsc} (hb : SoftZ b) (pb : Price 0 (knorm2 b))
    {Z : Zond} (pZ : Price (-p) Z) (hZ : twHorizontal Z) (q : K) :
    Price (-(10^7*p)) (u • optic (inst q u x) b Z) := by
  have n : Narrow 0 U u := hu.mono (by rarith [hp])
  have ha := placed_band hp n hx.band q
  exact (via_rate ha.softZ hb hu.pos (regular_horizontal hp n ha hb pZ hZ)
    (pay_kite ha.softZ hb ((budget hx).placed q hu.pos) pb u)).mono (by rarith [hp])

/-! ## First installed bounds -/

lemma placed_screen {x y : Rad} (hp : 0 < p) (hs : Narrow 0 U s)
    (hx : Budget p x) (hy : Budget p y) (q : K) :
    Screen p U (-6*p) s (inst q s x) (inst q s y) := by
  have ha := placed_band hp hs hx.band q
  have hb := placed_band hp hs hy.band q
  exact ⟨hp, hs, ha, hb, (pay_kite ha.softZ hb.softZ
    (hx.placed q hs.pos) (hy.placed q hs.pos) s).mono (by rarith)⟩

lemma price_optic_self {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
    {Z : Zond} (pZ : Price (-p) Z) (q : K) :
    Price (-(10^7*p)) (u • optic (inst q u x) (inst q u y) Z) :=
  ((placed_screen hp (hu.mono (by rarith [hp])) (budget hx) (budget hy) q).price pZ).mono
    (by rarith [hp])

lemma lip_optic_self {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
    {Z Z' : Zond} (pZ : Price (-p) Z) (pZ' : Price (-p) Z')
    {d : ℝ} (h : Price d (Z - Z')) (q : K) :
    Price (d - U - 10^7*p)
      (u • (optic (inst q u x) (inst q u y) Z - optic (inst q u x) (inst q u y) Z')) := by
  rw [smul_sub]
  exact ((placed_screen hp (hu.mono (by rarith [hp])) (budget hx)
    (budget hy) q).lip pZ pZ' h).mono (by rarith [hp])

/-! ## Invariances -/

lemma optic_twPhase {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (t : K) (Z : Zond) :
    optic a b (twPhase t Z) = optic a b Z := by
  apply (optic_lim ha hb _).uniq
  refine (optic_lim ha hb Z).congr (.of_forall fun T => ?_)
  simp only [opticCut, symbolCut, twPhase_eq, twX_twC_left, twY_twC_left,
    KC.abs_mul, KC.abs_conj, KC.abs_phase, one_mul]

lemma optic_twFlip {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    optic a b (twFlip Z) = optic a b Z := by
  apply (optic_lim ha hb _).uniq
  refine (optic_lim ha hb Z).congr (.of_forall fun T => ?_)
  simp only [opticCut, symbolCut, twY_eq, twFlip_twFlip, fCut_symm]

lemma optic_cov {e : Zond → Zond} (he : KSympl e) (ha : SoftZ a) (hb : SoftZ b)
    {a' b' : WallOsc} (ha' : SoftZ a') (hb' : SoftZ b')
    (hk : ∀ T W, symbolCut T Z (e W) = symbolCut T Z' W)
    (g : ∀ W, kwig a b (e W) = kwig a' b' W) :
    optic a b Z = optic a' b' Z' :=
  optic_settles.cov he ha hb ha' hb' (L := 0) hk g

lemma soft_flip (ha : SoftZ a) : SoftZ (wflip a) :=
  soft_comp kOrth_flip ha

lemma optic_wflip {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    optic (wflip a) (wflip b) Z = optic a b Z := by
  symm
  refine optic_cov kSympl_twFlip ha hb (soft_flip ha) (soft_flip hb)
    (fun T W => ?_) (fun W => (kwig_wflip ha hb W).symm)
  rw [symbolCut, symbolCut, twX_twFlip_right, twY_twFlip_right,
    KC.abs_conj, KC.abs_conj, fCut_symm]

lemma symbol_move (q T : K) (Z W : Zond) :
    symbolCut T (twMove q Z) (twMove q W) =
      fCut T (twX Z W).abs (KC.I * (spdet Z.1 W.1 + spdet Z.2 W.2)/2).abs / 2 := by
  rw [symbolCut, twX_twMove, twY_twMove]

lemma wall_move (Z : Zond) : twWall Z = twMove 0 Z := by
  rw [twMove_eq_twRot, twRot_zero]

lemma symbol_rot (q T : K) (Z W : Zond) :
    symbolCut T (twRot q Z) (twRot q W) = symbolCut T Z W := by
  rw [← twWall_twCenter Z, ← twWall_twCenter W, ← twMove_eq_twRot, ← twMove_eq_twRot,
    wall_move, wall_move, symbol_move, symbol_move]

lemma optic_wtime {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (t : K) (Z : Zond) :
    optic (wtime t a) (wtime t b) (twRot t Z) = optic a b Z :=
  optic_cov (kSympl_twRot t) (ha.wtime t) (hb.wtime t) ha hb
    (fun T W => symbol_rot t T Z W) (kwig_wtime ha hb t)

lemma optic_jump {e : Zond → Zond} (he : KUnitary e) (ha : SoftZ a) (hb : SoftZ b)
    (Z : Zond) (f : ∀ T W, symbolCut T (e Z) (e W) = symbolCut T Z W) :
    optic (kJump e a) (kJump e b) (e Z) = optic a b Z := by
  rw [kJump_eq]
  exact optic_cov he.sympl (ha.kRotate he) (hb.kRotate he) ha hb f
    (ha.kwig_kRotate hb he)

lemma optic_winvert {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    optic (winvert a) (winvert b) (twRot K.pi Z) = optic a b Z :=
  optic_jump (kUnitary_twRot _) ha hb Z (fun T W => symbol_rot _ T Z W)

lemma optic_wspin {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (r : KS3) (Z : Zond) :
    optic (wspin r a) (wspin r b) (twWall (twSpin r (twCenter Z))) = optic a b Z := by
  have g : KUnitary (twWall ∘ twSpin r ∘ twCenter) :=
    KUnitary.comp ⟨kOrth_twWall, kSympl_twWall⟩
      (KUnitary.comp ⟨kOrth_twSpin _, kSympl_twSpin _⟩ ⟨kOrth_twCenter, kSympl_twCenter⟩)
  refine optic_jump g ha hb Z (fun T W => ?_)
  conv_rhs => rw [← twWall_twCenter Z, ← twWall_twCenter W]
  simp only [Function.comp_apply, wall_move, symbol_move, twX_twSpin]
  simp only [twSpin, spdet_spin]

/-! ## Spin descent -/

lemma orb {z : Sp} (h : z ⬝ᵥ z = 1) : erg ((2 : K) • z) = 1 := by
  rw [erg, smul_dotProduct, dotProduct_smul, h]
  norm_num

lemma turn (θ q : K) (z : Sp) :
    twPhase θ (twBroad q z) = twBroad q (phase θ z) := by
  simp only [twBroad, twPhase_twMove]
  simp only [twPhase, (kOrth_phase θ).linear.map_zero]

lemma normalize_phase (z : Sp) :
    ∃ θ, phase θ (K.sqrt (erg z) • (2 : K) • momUnit (dir z)) = z := by
  by_cases e : z = 0
  · subst z
    exact ⟨0, by simp [phase_zero, erg]⟩
  apply exists_sp_phase
  · have h (t : K) (w : Sp) : erg (t • w) = t^2 * erg w := by
      simp only [erg, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [h, K.sq_sqrt (erg_nonneg z), orb (momUnit_spec _).2, mul_one]
  · rw [dir_smul (K.sqrt_pos.mpr (erg_pos.mpr e)).ne', dir_smul two_ne_zero,
      (momUnit_spec _).1]

lemma optic_broad {y y' : Rad} (hy : SoftZ y) (hy' : SoftZ y')
    {v : K} (hv : 0 < v) (q q' : K) (z : Sp) :
    v • optic (inst q' v y) (inst q' v y') (twBroad q z) =
      erg z • crossOpt q q' v y y' (dir z) := by
  have ha := (install q' hv).soft hy
  have hb := (install q' hv).soft hy'
  obtain ⟨θ, h⟩ := normalize_phase z
  conv_lhs => rw [← h]
  rw [← turn, optic_twPhase ha hb, (broad_free q).smul, optic_hom ha hb,
    K.sq_sqrt (erg_nonneg z), crossOpt, smul_comm]

lemma crossOpt_conj {y y' : Rad} (hy : SoftZ y) (hy' : SoftZ y')
    {v : K} (hv : 0 < v) (q q' : K) (n : KS2) :
    conj (crossOpt q q' v y y' n) = crossOpt q q' v y' y n := by
  simp only [crossOpt, ← optic_conj ((install q' hv).soft hy) ((install q' hv).soft hy')]
  exact map_smul (starLinearEquiv K) _ _

lemma reverse (q : K) (z : Sp) :
    twFlip (twRot K.pi (twBroad q z)) = twBroad q (-spK (KSpin.flip z)) := by
  rw [twBroad, twRot_eq_phaseRot, (kOrth_twMove q).phaseRot (kSympl_twMove q),
    twFlip_twMove]
  simp only [phaseRot, K.cos_pi_div_two, K.sin_pi_div_two, zero_smul, one_smul,
    sub_zero, add_zero, kOrth_flip.linear.map_zero, kOrth_spK.linear.map_zero, twBroad]

lemma crossOpt_even {y y' : Rad} (hy : ess y) (hy' : ess y')
    (ey : rflip y = y) (ey' : rflip y' = y')
    {v : K} (hv : 0 < v) (q q' : K) (n : KS2) :
    crossOpt q q' v y y' (-n) = crossOpt q q' v y y' n := by
  let z := (2 : K) • momUnit n
  have e := orb (momUnit_spec n).2
  let w := -spK (KSpin.flip z)
  have en : erg w = 1 := by
    rw [show erg w = erg (spK (KSpin.flip z)) by simp [w, erg],
      kOrth_spK.erg, kOrth_flip.erg, e]
  have d : dir w = -n := by
    have nz : z ≠ 0 := erg_pos.mp (by rw [e]; exact one_pos)
    simp only [w, spK_flip]
    rw [← neg_one_smul K, dir_smul (neg_ne_zero.mpr one_ne_zero), dir_phase,
      dir_antip nz, dir_smul two_ne_zero, (momUnit_spec n).1]
  have j := optic_broad hy.1 hy'.1 hv q q' w
  rw [d, en, one_smul] at j
  have g := install q' hv
  have i := optic_winvert (g.soft hy.1) (g.soft hy'.1) (twBroad q z)
  rw [← g.inst_rflip hy, ← g.inst_rflip hy', ey, ey'] at i
  rw [← j, ← reverse q z, optic_twFlip (g.soft hy.1) (g.soft hy'.1), i]
  rfl

lemma from_dir {q q' v : K} {y y' : Rad} (hy : SoftZ y) (hy' : SoftZ y')
    (hv : 0 < v) (z : KS3) :
    v • optic (inst q' v y) (inst q' v y') (twBroad q ((2 : K) • z.1)) =
      crossOpt q q' v y y' (dir z.1) := by
  rw [optic_broad hy hy' hv, orb z.2, one_smul, dir_smul two_ne_zero]

lemma price_crossOpt {p V : ℝ} {v : K} (hp : 0 < p) (hv : Narrow (10^17*p) V v)
    {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (q q' : K) :
    Price (-(10^7*p)) (crossOpt q q' v y y') := by
  intro n
  apply price_optic_self hp hv hy hy'
  have pay : Price 0 (momUnit n) := KSph.price_zero ⟨_, (momUnit_spec n).2⟩
  exact (broad_free q).price ((show Price 0 ((2 : K) • momUnit n) from by zprice [pay]).mono
    (neg_nonpos.mpr hp.le))

/-! ## Lifts with changing bandwidth -/

section
open scoped ZoomCalc.ZMove

variable {X R : Type} [Reps X R] {D : Set X}
variable {q v : X → K} {x y : X → Rad} {z : X → Zond}

lemma lifts_inst_optic
    (hv : ∀ t ∈ D, 0 < v t) (lq : LiftsOn q D) (lv : LiftsOn v D)
    (hx : ∀ t ∈ D, Band p (x t)) (hy : ∀ t ∈ D, Band p (y t))
    (lx : LiftPacket x D) (ly : LiftPacket y D) (lz : LiftsOn z D) :
    LiftsOn (fun t => optic (inst (q t) (v t) (x t)) (inst (q t) (v t) (y t)) (z t)) D := by
  refine lifts_bounded (lv.pair (lv.inv (fun t h => (hv t h).ne'))) (max p 0) fun m mm => ?_
  obtain ⟨pm, hm⟩ := max_lt_iff.mp mm
  let C := {t | t ∈ D ∧ Price (-m) (v t, (v t)⁻¹)}
  have i : C ⊆ D := fun _ h => h.1
  have pack {x : X → Rad} (h : ∀ t ∈ D, Band p (x t)) (l : LiftPacket x D) :
      LiftPacket (fun t => inst (q t) (v t) (x t)) C :=
    lifts_inst (U := m) (fun t g => ⟨hv t g.1, g.2⟩) (fun t g => h t g.1)
      (lq.mono i) (lv.mono i) (l.mono fun _ g => i g)
  have b {x : X → Rad} (h : ∀ t ∈ D, Band p (x t)) (t) (g : t ∈ C) :
      Band (2*m) (inst (q t) (v t) (x t)) := by
    obtain ⟨V, e⟩ := exists_exact (hv t g.1).ne'
    have f : |V| ≤ m := abs_le.mpr
      ⟨g.2.1.le e.low, neg_le_neg_iff.mp (g.2.2.le e.inv.low)⟩
    have u : m + |V|/2 ≤ 2*m := by rarith [hm, f]
    exact ((install _ (hv t g.1)).band hm.le e ((h _ g.1).mono pm.le pm.le)).mono u u
  exact lifts_optic (b hx) (b hy) (pack hx lx) (pack hy ly) (lz.mono i)

lemma lifts_move (lq : LiftsOn q D) (lz : LiftsOn z D) :
    LiftsOn (fun t => twMove (q t) (z t)) D := by
  simp only [twMove, Function.comp_apply, twRot_eq_phaseRot]
  refine LiftsOn.linear ?_ (kOrth_twWall.linear.mk' _)
  simp only [phaseRot]
  zmove [lq, lz]

lemma pack_comp {A R' : Type} [Reps A R'] {f : A → X} {S : Set A}
    (l : LiftPacket x D) (lf : LiftsOn f S) (m : Set.MapsTo f S D) :
    LiftPacket (fun t => x (f t)) S :=
  l.comp ((lf.comp LiftsOn.id.fst fun _ h => h).pair LiftsOn.id.snd) fun _ h => m h

end

lemma lifts_crossOpt {X R : Type} [Reps X R] {s : Set X} {y y' : X → Rad}
    {p : ℝ} (hy : ∀ t ∈ s, Band p (y t)) (hy' : ∀ t ∈ s, Band p (y' t))
    (ly : LiftPacket y s) (ly' : LiftPacket y' s)
    {q q' v : X → K} (hv : ∀ t ∈ s, 0 < v t)
    (lq : LiftsOn q s) (lq' : LiftsOn q' s) (lv : LiftsOn v s) :
    LiftPacket (fun t => crossOpt (q t) (q' t) (v t) (y t) (y' t)) s := by
  refine liftsOn_descend_dir LiftsOn.id.snd ?_
  let S := {x : (X × KS2) × KS3 | x.1.1 ∈ s ∧ dir x.2.1 = x.1.2}
  let f (x : (X × KS2) × KS3) := x.1.1
  have lf : LiftsOn f S := LiftsOn.id.fst.fst
  have m : Set.MapsTo f S s := fun _ h => h.1
  refine ((lv.comp lf m).smul (lifts_inst_optic
    (fun _ h => hv _ (m h)) (lq'.comp lf m) (lv.comp lf m)
    (fun _ h => hy _ (m h)) (fun _ h => hy' _ (m h))
    (pack_comp ly lf m) (pack_comp ly' lf m)
    (lifts_move (lq.comp lf m)
      (((LiftsOn.const (2 : K)).smul LiftsOn.id.snd.ksph_val).pair (.const 0))))).congr ?_
  rintro ⟨⟨t, n⟩, z⟩ ⟨h, e⟩
  change dir z.1 = n at e
  subst n
  exact from_dir (hy t h).softZ (hy' t h).softZ (hv t h) z

lemma keep_width {v w : K} {V : ℝ} (hv : 0 < v) (e : ExactPrice V v)
    (h : High 0 (w/v - 1)) : 0 < w ∧ ExactPrice V w := by
  constructor
  · apply (div_pos_iff_of_pos_right hv).mp
    by_contra! H
    exact low_larger zero_le_one ExactPrice.one.low
      (by rwa [neg_sub, le_sub_self_iff]) h.neg
  · simpa only [add_sub_cancel, div_mul_cancel₀ _ hv.ne', zero_add] using
      (ExactPrice.one.add h).mul e

lemma arc_place (hp : 0 ≤ p) {v : K → K} {x : K → Rad}
    (hv : 0 < v 0) (av : Arc v) (iv : ∀ t ∈ delta, High (2*p) (v t / v 0 - 1))
    (hx : ∀ t ∈ delta, Band p (x t)) (ax : Arc x) (q : K) :
    Arc (fun t => inst q (v t) (x t)) := by
  obtain ⟨_, e⟩ := exists_exact hv.ne'
  exact arc_inst hp hv e iv (fun _ _ => by rw [sub_self]; exact .zero) hx (.const _) av ax

lemma arc_placed (hp : 0 ≤ p) {v : K → K} {x y : K → Rad}
    (hv : 0 < v 0) (av : Arc v) (iv : ∀ t ∈ delta, High (2*p) (v t / v 0 - 1))
    (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
    (ax : Arc x) (ay : Arc y) (q : K) (Z : Zond) :
    Arc (fun t => optic (inst q (v t) (x t)) (inst q (v t) (y t)) Z) := by
  obtain ⟨_, e⟩ := exists_exact hv.ne'
  have h t g := keep_width hv e ((iv t g).mono (by rarith [hp]))
  exact arc_optic
    (fun t g => (install q (h t g).1).band hp (h t g).2 (hx t g))
    (fun t g => (install q (h t g).1).band hp (h t g).2 (hy t g))
    (arc_place hp hv av iv hx ax q) (arc_place hp hv av iv hy ay q) Z

lemma trivial_change {w : K} (h : 0 < w) (p : ℝ) :
    High p (w/w - 1) := by
  rw [div_self h.ne', sub_self]
  exact .zero

lemma arc_crossOpt {y y' : K → Rad} {p : ℝ}
    (hy : ∀ t ∈ delta, Band p (y t)) (hy' : ∀ t ∈ delta, Band p (y' t))
    (ay : Arc y) (ay' : Arc y') {v : K} (hv : 0 < v) (q q' : K) :
    Arc (fun t => crossOpt q q' v (y t) (y' t)) := by
  intro n
  have e := le_max_left p 0
  exact (Arc.const v).smul (arc_placed (le_max_right p 0) hv (.const _)
    (fun _ _ => trivial_change hv _) (fun t h => (hy t h).mono e e)
    (fun t h => (hy' t h).mono e e) ay ay' q' _)

/-! ## Upgrading joint rank to wing decay -/

/-- Inverse-square decay with cost d. -/
def Fades (d : ℝ) (s : K) (Z : Zond) (a b : WallOsc) : Prop :=
  ∀ ⦃v : ℝ⦄ ⦃r : Drum⦄, Low (-v) r → Price (2*v-d) (wing s a b Z r)

/-- If the wing is tested at too large a frequency, it vanishes by
phase-space support; if not, the characteristic bound suffices. -/
lemma Screen.fades (h : Screen p U c s a b)
    {M : Zond → Zond} (w : Windowed M k s a b)
    (hz : Fills g (channels Z ∘ M)) (he : 2*(k+g) - d ≤ c) :
    Fades d s Z a b := by
  intro v r hr
  rw [wing_eq h.ha h.hb]
  by_cases e : kite s a b (kick Z r) = 0
  · rw [e]; exact .zero
  exact (h.cost _).mono (by rarith [he, ((w _ e).joint hz).le hr])

lemma Fades.add_left {a' : WallOsc} (h : Fades d s Z a b) (g : Fades d s Z a' b) :
    Fades d s Z (a + a') b := by
  intro v r hr
  simp only [wing, kwig_add_left, Pi.add_apply, mul_add, integralZ_add]
  exact (h hr).add (g hr)

lemma Fades.add_right {b' : WallOsc} (h : Fades d s Z a b) (g : Fades d s Z a b') :
    Fades d s Z a (b + b') := by
  intro v r hr
  simp only [wing, kwig_add_right, Pi.add_apply, mul_add, integralZ_add]
  exact (h hr).add (g hr)

lemma Fades.flip_probe (h : Fades d s Z a b) : Fades d s (twFlip Z) a b := by
  intro v r hr
  have g := h (r := (r.2, r.1)) (v := v) (fun e => hr (e.snd.pair e.fst))
  simpa only [wing, feather, twY_eq, twFlip_twFlip, add_comm] using g

lemma feather_flip (Z W : Zond) (r : Drum) :
    feather r Z (twFlip W) = feather (conj r.2, conj r.1) Z W := by
  simp only [feather, twX_twFlip_right, twY_twFlip_right, ← map_mul, ← map_add,
    KC.conj_re, starRingEnd_self_apply]
  rw [add_comm]

lemma Fades.flip_both (h : Fades d s Z a b) (ha : SoftZ a) (hb : SoftZ b) :
    Fades d s Z (wflip a) (wflip b) := by
  intro v r hr
  let r' : Drum := (conj r.2, conj r.1)
  have l : Low (-v) r' := by
    intro e
    apply hr
    simpa only [r', starRingEnd_self_apply] using e.snd.conj.pair e.fst.conj
  obtain ⟨_, g⟩ := tint (soft_flip ha) (soft_flip hb)
  have i : IntegrableZ
      (fun W => kwig (wflip a) (wflip b) W * feather r Z (K.sqrt s • W)) volumeZ := by
    refine g.integrable ?_
    simp only [feather_eq]
    exact ((LiftsOn.const _).pairZ (channels_free.lifts (.const _)
      ((LiftsOn.const _).smul LiftsOn.id))).phase
  simp only [wing, mul_comm (feather ..)]
  rw [← kSympl_twFlip.integralZ_comp i]
  simp only [kwig_wflip ha hb, twFlip_twFlip, ← free_twFlip.smul, feather_flip,
    mul_comm (kwig ..)]
  exact h l

lemma Screen.decay (h : Screen p U (-6*p) s a b)
    (z : Price (-p) Z) (f : Fades (10^4*p) s Z a b) :
    WingDecay p s a b Z := by
  have g : Weak.Tenuous (10^4*p) (wing s a b Z) :=
    { pos := by rarith [h.pos]
      lifts := (lifts_restrict h.ha h.hb s Z).1
      hol r := (h.regular z r).mono (disc_anti (by rarith [h.pos]))
      price r := (h.pay Z r).mono (by rarith [h.pos])
      far {m _} hr := (f (v := -m) (by rwa [neg_neg])).mono (by rarith) }
  have pf {c : ℝ} {t : K} (l : Low (-c) t) :
      Price (2*c - 10^7*p) (t • rate s a b Z t) :=
    (g.price_haze (fun _ => l)).mono (by rarith [h.pos])
  refine
    { hol := g.hol
      price := fun r => (g.price r).mono (by rarith [h.pos])
      price_far hr := (f hr).mono (by rarith [h.pos])
      price_haze t :=
        (price_rate h.ha h.hb (h.regular z) h.cost t).mono (by rarith [h.pos])
      price_haze_far := pf
      approx_optic := ?_ }
  intro c T tp lt
  exact ((lim_rate h.ha h.hb h.narrow.pos Z).sub_price ((ev_big (-c)).mono fun _ ls =>
    tail_integral (lifts_restrict h.ha h.hb s Z).2 (fun _ => pf)
      tp lt ls.1 ls.2)).sub_symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics
