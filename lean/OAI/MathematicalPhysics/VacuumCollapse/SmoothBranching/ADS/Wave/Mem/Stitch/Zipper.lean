module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeKernels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# A slide identity

For ADS hmem, the weak patch expansion (small mixing). A way of
controlling frequency derivatives or phase tests in that calculation.

We need simultaneous variation of the ket and bra of a patch pair by
multiplication by a phase as a function of `t`. This can be sensitive
to factors ℓ⁻¹ because of differentiating the exponent. Here we prepare
an exact device to exploit cancellation. Insert the multiplier in
Fourier modes: a mode on the ket is the same as a slide (varying the
center frequency of the post) plus a bra correction. For slides where
the matrix element is well-behaved (analytic), this leads to an exact
integral formula `Stage.zip_ket`. This formula *doesn't* use the
Fourier transform of the multiplier anymore. For a phase pair one
gets just differences in the phases across very short distances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

/-! ## Small cutoffs -/

abbrev tin (p : ℝ) : MeasureZ K := boxZ (-mon p) (mon p)

variable {p q n : ℝ} {x : K}

private theorem tin_le (p : ℝ) : -mon p ≤ mon p :=
  neg_le_self (mon_pos p).le

theorem tin_set (p : ℝ) : (tin p).set = Set.Icc (-mon p) (mon p) :=
  (boxZ_set_k ..).trans (Set.uIcc_of_le (tin_le p))

theorem tin_price (hx : x ∈ (tin p).set) : Price p x := by
  rw [tin_set] at hx
  exact Price.of_abs_le (by zprice []) ((abs_le.mpr hx).trans (le_abs_self _))

theorem tin_mem (hx : High p x) : x ∈ (tin p).set := by
  rw [tin_set]
  apply abs_le.mp
  rw [← abs_of_pos (mon_pos p)]
  exact (hx.abs_lt (by zprice [])).le

theorem volume_tin [IntegrationTheory] {f : K → KC} (h : Lifts f)
    (h' : ∀ x, f x ≠ 0 → x ∈ (tin p).set) :
    integralZ volumeZ f = integralZ (tin p) f :=
  volumeZ_eq_boxZ h (fun _ => tin_le p) h'

def bell (x : K) : KC :=
  (K.smoothTransition (1-x) : KC) * (K.smoothTransition (1+x) : KC)

/-- Smooth cutoff at valuation `p`, one on higher valuations. -/
def cap (p : ℝ) : Taper := fun x => bell (x * mon (-p))

theorem cap_one (hx : High p x) : cap p x = 1 := by
  unfold cap bell
  rw [K.smoothTransition.one_of_small, K.smoothTransition.one_of_small]
  · simp
  · rw [sub_add_eq_sub_sub, sub_self, zero_sub]; zprice [hx]
  · rw [sub_sub_cancel]; zprice [hx]

private theorem bell_support (h : bell x ≠ 0) : Price 0 x := by
  apply (Price.one : Price 0 (1:K)).of_abs_le
  rw [abs_one, abs_le]
  constructor
  · by_contra! e
    apply h
    simp [bell, K.smoothTransition.zero_of_nonpos
      (show 1+x ≤ 0 by linarith only [e])]
  · by_contra! e
    apply h
    simp [bell, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e.le)]

theorem cap_support (h : cap p x ≠ 0) : Price p x := by
  unfold cap at h
  zprice [bell_support h]

theorem cap_price (p : ℝ) (x : K) : Price 0 (cap p x) := by
  let y := x * mon (-p)
  change Price 0 (bell y)
  unfold bell
  zprice [Price.smoothTransition (1-y), Price.smoothTransition (1+y)]

theorem cap_lifts (p : ℝ) : Lifts (cap p) := by
  have h : Lifts (fun x => x * mon (-p)) := .mul .id (.const _)
  unfold cap bell
  exact .mul (.ofK (.smoothTransition (.sub (.const _) h)))
    (.ofK (.smoothTransition (.add (.const _) h)))

theorem cap_band [ElemTheory] (p : ℝ) : PhaseBand (-p) p (cap p) where
  lifts := cap_lifts p
  support _ h := by rw [neg_neg]; exact cap_support h
  hol x u hu h := by
    let y := fun t => u t * mon (-p)
    have py (t : K) (ht : t ∈ delta) : Price 0 (y t - y 0) := by
      have : u t ∈ disc p (u 0) := by
        zprice [h ht, h zero_mem_delta, sub_sub_sub_cancel_right (u t) (u 0) x]
      unfold y
      rw [← sub_mul]
      zprice [this]
    have ay : Arc y := hu.mul (.const _)
    change Arc (fun t => bell (y t))
    unfold bell
    refine .mul (.ofK (.smoothTransition (.sub (.const _) ay) ?_))
      (.ofK (.smoothTransition (.add (.const _) ay) ?_))
    · intro t ht
      rw [sub_sub_sub_cancel_left, ← neg_sub]
      exact (py t ht).neg
    · intro t ht
      rw [add_sub_add_left_eq_sub]
      exact py t ht

/-- Extend a function known on a slightly larger box by smooth cutoff. -/
theorem band_cap_mul [ElemTheory] (hpq : p < q) {f : Taper}
    (hf : LiftsOn f (tin p).set) (ha : Hol f (tin p).set) :
    PhaseBand (-q) q (fun x => cap q x * f x) where
  support x h := by rw [neg_neg]; exact cap_support (left_ne_zero_of_mul h)
  lifts := by
    let c := fun x => max (-mon p) (min x (mon p))
    have hc : Lifts c := .max (.const _) (.min .id (.const _))
    have hm : Set.MapsTo c Set.univ (tin p).set := fun x _ => by
      rw [tin_set]
      exact ⟨le_max_left _ _, max_le (tin_le p) (min_le_right _ _)⟩
    refine ((cap_lifts q).mul (hf.comp hc hm)).congr ?_
    intro x _
    dsimp only
    by_cases h : cap q x = 0
    · rw [h, zero_mul, zero_mul]
    have hx := tin_mem ((cap_support h).high hpq)
    rw [tin_set] at hx
    rw [show c x = x from by unfold c; rw [min_eq_left hx.2, max_eq_right hx.1]]
  hol x g ag hg := by
    by_cases hx : Price q x
    · exact ((cap_band q).hol x ag hg).mul (ha ag fun _ ht =>
        tin_mem (by zprice [hpq, hx, hg ht]))
    refine (Arc.const 0).congr fun t ht => ?_
    have : cap q (g t) = 0 := by
      by_contra h
      apply hx
      zprice [hg ht, cap_support h]
    simp only [this, zero_mul]

/-! ## Fourier reproducer

`press n G` integrates the function `G(p,s)` of a dual variable
and a shift against
`const exp(-ips) χ(s)`, restricting both variables to suitable boxes.
Test on `exp(ipx) f(s)` to reproduce `f(x)`.
-/

def coeff (f : Taper) (ξ : K) : KC :=
  (fourierScale K : KC) * fourierZ f ξ

def mode (ξ t : K) : KC := KC.phase (t * ξ)

theorem lifts_coeff [FourierTheory] {f : Taper} (hf : PhaseBand p q f) :
    Lifts (coeff f) :=
  LiftsOn.mul (.const _) hf.fourierZ.lifts

theorem expand [IntegrationTheory] [FourierTheory] {f : Taper}
    (hf : PhaseBand p q f) (hn : q < n) (t : K) :
    f t = ∫ᶻ ξ, coeff f ξ * mode ξ t ∂(tin (-n)) := by
  have e := congrFun hf.softZ.fourierInvZ_fourierZ t
  rw [fourierInvZ_apply, KC.smul_def, ← integralZ_const_mul_c] at e
  calc
    f t = ∫ᶻ ξ, coeff f ξ * mode ξ t := by
      refine e.symm.trans (integralZ_congr' ?_)
      intro ξ _
      rw [pairZ_k, smul_eq_mul, mul_comm (KC.phase _), ← mul_assoc]
      rfl
    _ = _ := by
      refine volume_tin ((lifts_coeff hf).mul (.phase (.mul (.const _) .id))) ?_
      intro ξ h
      exact tin_mem ((hf.fourierZ.support _
        (right_ne_zero_of_mul (left_ne_zero_of_mul h))).high (neg_lt_neg hn))

abbrev Minibox := K × K

abbrev jaw (n : ℝ) : MeasureZ Minibox :=
  boxZ (-mon (-(3*n)), -mon n) (mon (-(3*n)), mon n)

theorem mem_jaw {b : Minibox} : b ∈ (jaw n).set ↔
    b.1 ∈ (tin (-(3*n))).set ∧ b.2 ∈ (tin n).set := by
  rw [jaw, boxZ_set_prod]
  rfl

theorem jaw_price {b : Minibox} (h : b ∈ (jaw n).set) :
    Price (-(3*n)) b.1 ∧ Price n b.2 :=
  ⟨tin_price (mem_jaw.mp h).1, tin_price (mem_jaw.mp h).2⟩

def nib (n : ℝ) (b : Minibox) : KC :=
  let c := (fourierScale K : KC)
  c*c * KC.phase (-(b.1 * b.2)) * cap (2*n) b.2

def press (n : ℝ) (F : Minibox → KC) : KC :=
  ∫ᶻ b, nib n b * F b ∂(jaw n)

theorem nib_lifts {U : Set Minibox} : LiftsOn (nib n) U := by
  unfold nib
  exact .mul (.mul (.const _) (.phase (.neg (.mul (.fst .id) (.snd .id)))))
    (LiftsOn.id.snd.post (cap_lifts _))

theorem nib_price (n : ℝ) (b : Minibox) : Price 0 (nib n b) := by
  have e : Nat.card (Cart.Index K) = 1 := (Nat.card_unique : Nat.card Unit = 1)
  have h : Price 0 (fourierScale K) := by
    rw [fourierScale, e, pow_one]
    zprice +sign [K.pi_pos]
  dsimp only [nib]
  zprice [h, cap_price (2*n) b.2]

variable {F G : Minibox → KC}

theorem press_congr (h : ∀ b ∈ (jaw n).set, F b = G b) : press n F = press n G :=
  integralZ_congr' fun _ hb => congrArg (_ * ·) (h _ hb)

theorem press_sub (n : ℝ) (F G : Minibox → KC) :
    press n (fun b => F b - G b) = press n F - press n G := by
  simp only [press, mul_sub, integralZ_sub]

theorem press_mul (n : ℝ) (c : KC) (F : Minibox → KC) :
    press n (fun b => c * F b) = c * press n F := by
  rw [press, press, ← integralZ_const_mul_c]
  exact integralZ_congr' fun _ _ => mul_left_comm _ _ _

theorem jaw_mass_price [IntegrationTheory] (n : ℝ) :
    Price (-2*n) (jaw n).mass := by
  have e : (jaw n).mass = (tin (-(3*n))).mass * (tin n).mass := by
    have h : LiftsOn (fun _ => (1:K)) (jaw n).set := .const _
    simpa only [integralZ_const, smul_eq_mul, mul_one] using boxZ_prod h
  rw [e, tin, tin, boxZ_mass_k, boxZ_mass_k]
  zprice []

theorem press_price [IntegrationTheory] [GenericTheory] (h : LiftsOn F (jaw n).set)
    (hp : ∀ b ∈ (jaw n).set, Price p (F b)) :
    Price (-2*n + p) (press n F) :=
  price_integralZ_finite (jaw_mass_price n) (nib_lifts.mul h) fun b hb => by
    simpa only [zero_add] using (nib_price n b).mul (hp _ hb)

variable {X R : Type} [Reps X R]

theorem press_lifts [IntegrationTheory] [GenericTheory] {U : Set X} {f : X → Minibox → KC}
    (h : LiftsOn (Function.uncurry f) (U ×ˢ (jaw n).set)) :
    LiftsOn (fun t => press n (f t)) U := by
  unfold press
  refine LiftsOn.integralZ_finite ((LiftsOn.id.snd.post nib_lifts).mul h)

theorem press_arc [IntegrationTheory] {f : K → Minibox → KC}
    (h : ∀ t ∈ delta, LiftsOn (f t) (jaw n).set)
    (a : ∀ b ∈ (jaw n).set, Arc (fun t => f t b)) :
    Arc (fun t => press n (f t)) := by
  unfold press
  apply arc_integralZ_finite
  · exact fun b hb => .mul (.const _) (a b hb)
  · exact fun t ht => nib_lifts.mul (h t ht)

theorem press_integral [IntegrationTheory] [GenericTheory] {μ : MeasureZ X} [μ.Finite] {f : Minibox → X → KC}
    (h : LiftsOn (Function.uncurry f) ((jaw n).set ×ˢ μ.set)) :
    press n (fun b => ∫ᶻ x, f b x ∂μ) = ∫ᶻ x, press n (fun b => f b x) ∂μ := by
  simp only [press, ← integralZ_const_mul_c]
  apply integralZ_swap_finite
  exact (LiftsOn.id.fst.post nib_lifts).mul h

theorem press_reproduce [ElemTheory] [IntegrationTheory] [FourierTheory]
    (hn : 0 < n) {f : Taper}
    (hf : LiftsOn f (tin n).set) (ha : Hol f (tin n).set) (hx : High (2*n) x) :
    press n (fun b => mode b.1 x * f b.2) = f x := by
  let g := fun s => cap (2*n) s * f s
  have hg : PhaseBand (-(2*n)) (2*n) g := band_cap_mul (by price [hn]) hf ha
  unfold press
  rw [boxZ_prod]
  swap
  · exact nib_lifts.mul ((LiftsOn.phase (.mul (.const _) (.fst .id))).mul
      (hf.comp (.snd .id) fun _ hb => (mem_jaw.mp hb).2))
  have e : g x = f x := by unfold g; rw [cap_one hx, one_mul]
  refine Eq.trans ?_ ((expand hg (n := 3*n) (by price [hn]) x).symm.trans e)
  apply integralZ_congr'
  intro ξ _
  simp only [coeff, fourierZ_apply, KC.smul_def, smul_eq_mul, pairZ_k]
  have h : Lifts (fun s => KC.phase (-(ξ*s)) * g s) :=
    .mul (.phase (.neg (.mul (.const _) .id))) hg.lifts
  rw [volume_tin (p := n) h (fun s ne => tin_mem
    ((hg.support s (right_ne_zero_of_mul ne)).high (by price [hn])))]
  rw [← integralZ_const_mul_c, ← integralZ_const_mul_c, ← integralZ_mul_const_c]
  apply integralZ_congr'
  intro s _
  dsimp only [nib, g]
  ac_rfl

theorem press_paste [ElemTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
    (hn : 0 < n) {μ : MeasureZ X} [μ.Finite] {d : X → K} {f : X → K → KC}
    (hd : LiftsOn d μ.set) (hp : ∀ x ∈ μ.set, High (2*n) (d x))
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ (tin n).set))
    (ha : ∀ x ∈ μ.set, Hol (f x) (tin n).set) :
    press n (fun b => ∫ᶻ x, mode b.1 (d x) * f x b.2 ∂μ)
      = ∫ᶻ x, f x (d x) ∂μ := by
  rw [press_integral]
  · refine integralZ_congr' fun x hx => press_reproduce hn ?_ (ha _ hx) (hp _ hx)
    exact hf.comp (.pair (.const x) .id) (fun _ hs => ⟨hx,hs⟩)
  · exact ((hd.comp (.snd .id) (fun _ h => h.2)).mul (.fst (.fst .id))).phase.mul
      (hf.comp (.pair (.snd .id) (.snd (.fst .id)))
        (fun _ h => ⟨h.2, (mem_jaw.mp h.1).2⟩))

/-! ## Packet families, superposition -/

abbrev Form := Rad → Rad → Rad → Rad → KC

/-- A liftable family of packets with uniform bandwidth. -/
structure Gang (u : X → Rad) (U : Set X) : Prop where
  lifts : LiftsOn (Function.uncurry u) (U ×ˢ Set.univ)
  band : ∃ p, ∀ x ∈ U, RadBand p (u x)

/-- Expansion as an integral of such a family. -/
structure Spray (μ : MeasureZ X) (u : X → Rad) (a : Rad) : Prop extends Gang u μ.set where
  result : RadNice a
  eqn (z : Sp) : a z = ∫ᶻ x, u x z ∂μ

variable {U : Set X} {a b c d : Rad} {u v w z : X → Rad} {A : Form}

theorem Gang.nice (h : Gang u U) {t : X} (ht : t ∈ U) : RadNice (u t) :=
  (h.band.choose_spec _ ht).nice

theorem Gang.liftPacket (h : Gang u U) : LiftPacket u U :=
  h.lifts.mono fun _ hx => ⟨hx, trivial⟩

theorem Gang.const (h : RadNice a) : Gang (fun _ => a) U where
  lifts := LiftsOn.id.snd.post h.ess.softZ.lifts
  band := ⟨_, fun _ _ => h.choose_spec⟩

theorem lifts_form (g : BoxCore A)
    (hu : Gang u U) (hv : Gang v U) (hw : Gang w U) (hz : Gang z U) :
    LiftsOn (fun x => A (u x) (v x) (w x) (z x)) U := by
  obtain ⟨i, hi⟩ := hu.band
  obtain ⟨j, hj⟩ := hv.band
  obtain ⟨k, hk⟩ := hw.band
  obtain ⟨l, hl⟩ := hz.band
  refine g.lifts (p := max (max i j) (max k l)) ?_ ?_ ?_ ?_
    hu.liftPacket hv.liftPacket hw.liftPacket hz.liftPacket
  · exact fun _ ht => (hi _ ht).mono (le_max_of_le_left (le_max_left _ _))
  · exact fun _ ht => (hj _ ht).mono (le_max_of_le_left (le_max_right _ _))
  · exact fun _ ht => (hk _ ht).mono (le_max_of_le_right (le_max_left _ _))
  · exact fun _ ht => (hl _ ht).mono (le_max_of_le_right (le_max_right _ _))

variable {μ : MeasureZ X} [μ.Finite]

section
variable [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem Spray.kip (h : Spray μ u a) (hb : Lifts b) :
    kip2 a b = ∫ᶻ x, kip2 (u x) b ∂μ := by
  obtain ⟨i, hi⟩ := h.band
  rw [← kip2_conj_symm, funext h.eqn, kip2_integralZ hb h.lifts, conj_integralZ]
  · simp only [kip2_conj_symm]
  · refine (supportFamilyZ_of_phaseBand (fun x hx => (hi x hx).band)).uncurry ?_
    exact ⟨μ.set, MeasureZ.Finite.compact_set, subset_rfl, fun _ _ _ hx _ => hx⟩

theorem Spray.three (h : Spray μ u c) (g : BoxCore A)
    (ha : RadNice a) (hb : RadNice b) (hd : RadNice d) :
    A a b c d = ∫ᶻ x, A a b (u x) d ∂μ := by
  obtain ⟨e, he, heq⟩ := g.dual ha hb hd
  rw [heq _ h.result, h.kip he]
  exact integralZ_congr' fun _ hx => (heq _ (h.nice hx)).symm

theorem Spray.one (h : Spray μ u a) (g : BoxCore A)
    (hb : RadNice b) (hc : RadNice c) (hd : RadNice d) :
    A a b c d = ∫ᶻ x, A (u x) b c d ∂μ := by
  rw [← g.herm hc hd h.result hb, h.three g hc hd hb, conj_integralZ]
  exact integralZ_congr' fun _ hx => g.herm hc hd (h.nice hx) hb

theorem Spray.two (h : Spray μ u b) (g : BoxCore A)
    (ha : RadNice a) (hc : RadNice c) (hd : RadNice d) :
    A a b c d = ∫ᶻ x, A a (u x) c d ∂μ := by
  rw [g.swap ha h.result hc hd, h.one g ha hd hc]
  exact integralZ_congr' fun _ hx => g.swap (h.nice hx) ha hd hc

theorem Spray.four (h : Spray μ u d) (g : BoxCore A)
    (ha : RadNice a) (hb : RadNice b) (hc : RadNice c) :
    A a b c d = ∫ᶻ x, A a b c (u x) ∂μ := by
  rw [g.swap ha hb hc h.result, h.three g hb ha hc]
  exact integralZ_congr' fun _ hx => g.swap hb ha (h.nice hx) hc

end

theorem lifts_single {f : X → KC} (h : LiftsOn f U) (j : Fin 2) :
    LiftsOn (fun x => (Pi.single j (f x) : Hel)) U := by
  refine .pi fun i => ?_
  obtain rfl | e := eq_or_ne i j
  · simpa only [Pi.single_eq_same] using h
  · simp only [Pi.single_eq_of_ne e]; exact .const _

/-- Ray/vector tools at a pitch. -/
structure Stage (r m : ℝ) (ℓ : K) : Prop extends Pitch r m ℓ where
  warp : WarpLaw r m ℓ
  posts : Hunt.PostLaws r m ℓ

variable {r m : ℝ} {ℓ : K}

namespace Stage

theorem get [WarpTheory] [DispatchTheory] (h : Pitch r m ℓ) (room : 10^9*m < r) :
    Stage r m ℓ :=
  ⟨h, WarpTheory.law ⟨h, by price [h.nonneg, room]⟩, DispatchTheory.postLaws h room⟩

variable (h : Stage r m ℓ)
include h
variable {P : Post} {i : Fin 2} {t : Tile}

theorem band (hp : P.Mild m) (ht : Band m t) :
    RadBand (r+10^8*m) (P.vector ℓ i t) :=
  h.posts.band (a := ⟨P,i,t⟩) ⟨hp,ht⟩

theorem nice (hp : P.Mild m) (ht : Band m t) :
    RadNice (P.vector ℓ i t) :=
  (h.band hp ht).nice

theorem gang {Q : X → Post} (hq : LiftsOn Q U) (hm : ∀ x ∈ U, (Q x).Mild m)
    {g : X → Tile} (hg : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ))
    (hb : ∀ x ∈ U, Band m (g x)) :
    Gang (fun x => (Q x).vector ℓ i (g x)) U :=
  ⟨lifts_single (h.warp.lifts_ray hq hm i hg hb) _, ⟨_, fun _ hx => h.band (hm _ hx) (hb _ hx)⟩⟩

theorem spray (hp : P.Mild m) (ht : Band m t)
    {g : X → Tile} (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ))
    (hb : ∀ x ∈ μ.set, Band m (g x)) (e : ∀ y, t y = ∫ᶻ x, g x y ∂μ) :
    Spray μ (fun x => P.vector ℓ i (g x)) (P.vector ℓ i t) := by
  refine ⟨h.gang (.const _) (fun _ _ => hp) hg hb, h.nice hp ht, fun z => ?_⟩
  funext j
  rw [integralZ_apply]
  obtain rfl | ne := eq_or_ne j i
  · simp only [Post.vector, Pi.single_eq_same]
    rw [funext e, h.warp.ray_integral hp _ hg hb]
  · simp only [Post.vector, Pi.single_eq_of_ne ne, integralZ_zero]

end Stage

/-! ## Slide calculus -/

/-- Adjust post by adding to angular frequency `g`. -/
def slide (P : Post) (s : K) : Post := { P with f := P.f + s/P.L.β }

variable {P : Post} {s ξ : K}

@[simp] theorem slide_zero (P : Post) : slide P 0 = P := by simp only [slide, zero_div, add_zero]

theorem slide_g (h : P.L.Valid) (s : K) :
    (slide P s).g = P.g + s := by
  simp only [Post.g, slide, mul_add, mul_div_cancel₀ _ h.radius.ne_zero]

theorem slide_mild (hp : P.Mild m) (hm : 0 ≤ m) (hs : High m s) :
    (slide P s).Mild m := by
  have h : High m (s/P.L.β) := by zprice [hs, hp.valid.radius]
  refine ⟨hp.valid, ?_⟩
  change Freq m (P.f + s/P.L.β)
  exact ⟨by zprice +sign [h, hp.freq.low, hp.freq.pos],
    by zprice [h, hm, hp.freq.price], by zprice [h, hp.freq.low]⟩

theorem slide_lifts {f : X → K} (h : LiftsOn f U) (P : Post) :
    LiftsOn (fun x => slide P (f x)) U := by
  unfold slide
  simp only [div_eq_mul_inv]
  refine liftsOn_post_iff.mpr ?_
  exact ⟨.const _, .const _, .add (.const _) (.mul h (.const _))⟩

/-- Longitude multiplier on a tile. -/
def dye (k : Taper) (t : Tile) : Tile := fun y => k y.1 * t y

structure Ink (m : ℝ) (k : Taper) : Prop where
  lifts : Lifts k
  hol (x : K) : Hol k (disc m x)

variable {i j : Fin 2} {k : Taper} {t : Tile}

theorem Ink.of_band (h : PhaseBand p q k) (hm : q ≤ m) : Ink m k :=
  ⟨h.lifts, (h.mono le_rfl hm).hol⟩

theorem Ink.dye_band (h : Ink m k) (ht : Band m t) : Band m (dye k t) where
  lifts := (LiftsOn.id.fst.post h.lifts).mul ht.lifts
  support x hx := ht.support x (right_ne_zero_of_mul hx)
  hol x _ ha hg := (h.hol x.1 ha.fst (fun _ hb => High.fst (hg hb))).mul (ht.hol x ha hg)

theorem arc_conj {f : K → KC} (h : Arc f) : Arc (fun t => conj (f t)) :=
  h.linear (starLinearEquiv K (A := KC)).toLinearMap

theorem Ink.hook (h : Ink m k) (s : K) : Ink m (fun t => conj (k (t+s))) where
  lifts := ((LiftsOn.id.add (.const s)).post h.lifts).conj
  hol x g ha hg := arc_conj (h.hol (x+s) (ha.add (.const s)) (by
    intro t ht
    simpa only [mem_disc, add_sub_add_right_eq_sub] using (hg ht)))

theorem mode_ink [ElemTheory] (h : Price (-m) ξ) : Ink m (mode ξ) where
  lifts := .phase (.mul .id (.const _))
  hol x g ha hg := by
    refine .phase (.mul ha (.const _)) (fun t ht => ?_)
    rw [← sub_mul]
    zprice [h, hg ht, hg zero_mem_delta, sub_sub_sub_cancel_right (g t) (g 0) x]

theorem conj_mode (ξ t : K) : conj (mode ξ t) = mode (-ξ) t := by
  rw [mode, mode, KC.conj_phase, mul_neg]

theorem vector_mode (hp : P.L.Valid) (hℓ : ℓ ≠ 0) (ξ : K) (i : Fin 2) (t : Tile) :
    P.vector ℓ i (dye (mode ξ) t) = (slide P (ℓ*ξ)).vector ℓ i t := by
  have e : P.wave ℓ (dye (mode ξ) t) = (slide P (ℓ*ξ)).wave ℓ t := by
    funext ψ y
    let x := P.tick ℓ ψ
    change KC.phase (P.g*x/ℓ) * (KC.phase (x*ξ) * _) =
      KC.phase ((slide P (ℓ*ξ)).g*x/ℓ) * t (x,y)
    rw [slide_g hp, ← mul_assoc, ← KC.phase_add, add_mul, add_div]
    rw [show ℓ*ξ*x = x*ξ*ℓ by ac_rfl, mul_div_cancel_right₀ _ hℓ]
  unfold Post.vector Post.ray
  rw [e]
  rfl

theorem vector_counter (hp : P.L.Valid) (hℓ : ℓ ≠ 0) (ξ : K) (i : Fin 2) (t : Tile) :
    (slide P (ℓ*ξ)).vector ℓ i (dye (mode (-ξ)) t) = P.vector ℓ i t := by
  rw [vector_mode (P := slide P (ℓ*ξ)) hp hℓ]
  simp only [slide, mul_neg, neg_div, add_neg_cancel_right]

theorem lifts_dye_mode {f : X → K} (hf : LiftsOn f U) (ht : Lifts t) :
    LiftsOn (Function.uncurry (fun x => dye (mode (f x)) t)) (U ×ˢ Set.univ) :=
  LiftsOn.mul (.phase (.mul (.fst (.snd .id))
    (hf.comp (.fst .id) (fun _ hx => hx.1)))) (LiftsOn.id.snd.post ht)

namespace Stage

variable [ElemTheory] (h : Stage r m ℓ)
include h

private theorem notes (hp : P.Mild m) (i : Fin 2) (ht : Band m t) (hk : Ink m k)
    {c : X → KC} {f : X → K} (hc : LiftsOn c μ.set) (hf : LiftsOn f μ.set)
    (hp' : ∀ x ∈ μ.set, Price (-m) (f x))
    (e : ∀ y, k y = ∫ᶻ x, c x * mode (f x) y ∂μ) :
    Spray μ (fun x => c x • P.vector ℓ i (dye (mode (f x)) t))
      (P.vector ℓ i (dye k t)) := by
  simp only [← Post.vector_smul]
  refine h.spray hp (hk.dye_band ht) ?_ ?_ ?_
  · exact (hc.comp (.fst .id) (fun _ hx => hx.1)).mul (lifts_dye_mode hf ht.lifts)
  · exact fun x hx => ((mode_ink (hp' x hx)).dye_band ht).const_smul (c x)
  · intro y
    simp only [Pi.smul_apply, smul_eq_mul, dye, e, ← mul_assoc]
    exact (integralZ_mul_const_c ..).symm

variable [IntegrationTheory] [GenericTheory] [FourierTheory] [KIPTheory]

private theorem ket_modes (g : BoxCore A) (hb : RadNice b) (hc : RadNice c)
    (hd : RadNice d) (hp : P.Mild m) (i : Fin 2) (ht : Band m t)
    (hk : PhaseBand p q k) (hm : q < m) :
    A (P.vector ℓ i (dye k t)) b c d =
      ∫ᶻ ξ, coeff k ξ * A (P.vector ℓ i (dye (mode ξ) t)) b c d ∂(tin (-m)) := by
  have hn := h.notes (μ := tin (-m)) hp i ht (.of_band hk hm.le)
    ((lifts_coeff hk).mono (Set.subset_univ _)) .id
    (fun _ hx => tin_price hx) (expand hk hm)
  refine (hn.one g hb hc hd).trans (integralZ_congr' fun ξ hx => ?_)
  exact (g.fst hb hc hd).smul (h.nice hp ((mode_ink (tin_price hx)).dye_band ht)) _

private theorem bra_modes (g : BoxCore A) (ha : RadNice a) (hb : RadNice b)
    (hd : RadNice d) (hp : P.Mild m) (i : Fin 2) (ht : Band m t)
    (hk : PhaseBand p q k) (hm : q < m) (s : K) :
    A a b (P.vector ℓ i (dye (fun x => conj (k (x+ℓ*s))) t)) d =
      ∫ᶻ ξ, mode s (ℓ*ξ) * (coeff k ξ *
        A a b (P.vector ℓ i (dye (mode (-ξ)) t)) d) ∂(tin (-m)) := by
  let D := fun ξ => conj (mode s (ℓ*ξ) * coeff k ξ)
  have lD : LiftsOn D (tin (-m)).set := .conj (.mul (.phase
    (.mul (.mul (.const _) .id) (.const _))) ((lifts_coeff hk).mono (Set.subset_univ _)))
  have eqn (y : K) : conj (k (y+ℓ*s)) =
      ∫ᶻ ξ, D ξ * mode (-ξ) y ∂(tin (-m)) := by
    rw [expand hk hm, conj_integralZ]
    apply integralZ_congr'
    intro ξ _
    rw [← conj_mode]
    dsimp only [D]
    rw [← map_mul, mode, add_mul, mul_right_comm ℓ, KC.phase_add, mode, mode]
    congr 1
    ac_rfl
  have hn := h.notes hp i ht ((Ink.of_band hk hm.le).hook (ℓ*s)) lD
    (.neg .id) (fun _ hx => (tin_price hx).neg) eqn
  refine (hn.three g ha hb hd).trans (integralZ_congr' fun ξ hx => ?_)
  rw [(g.third ha hb hd).smul
    (h.nice hp ((mode_ink (tin_price hx).neg).dye_band ht))]
  simp only [D, starRingEnd_self_apply, smul_eq_mul, mul_assoc]

/-- The slide (or zipper) identity, at one leg. The analytic hypothesis
controls slides on the box `tin n`: the post-frequency moves without needing
to move the tile. It is enough to have this control with a mode `-ξ` in one
tile, of bandwidth `m`.

Starting with an extra factor `k` on the ket, the identity moves it to
the bra, at a translated argument. In particular if there was already a
factor `k` on the bra too and this was mostly phases, the new combination
will involve only a *difference* in those phases. -/
theorem zip_ket (g : BoxCore A) (hb : RadNice b) (hd : RadNice d)
    (hp : P.Mild m) (ht : Band m t) {v : Tile} (hv : Band m v)
    (hk : PhaseBand p q k) (hm : q < m) (hn : m < n) (hr : 3*n ≤ r)
    (ha : ∀ ξ : K, Price (-m) ξ →
      Hol (fun s => A ((slide P s).vector ℓ i t) b
        ((slide P s).vector ℓ j (dye (mode (-ξ)) v)) d) (tin n).set) :
    A (P.vector ℓ i (dye k t)) b (P.vector ℓ j v) d =
    press n (fun e => A ((slide P e.2).vector ℓ i t) b
      ((slide P e.2).vector ℓ j (dye (fun x => conj (k (x+ℓ*e.1))) v)) d) := by
  let μ := tin (-m)
  let f := fun ξ s => coeff k ξ * A ((slide P s).vector ℓ i t) b
    ((slide P s).vector ℓ j (dye (mode (-ξ)) v)) d
  have good {s} (hs : s ∈ (tin n).set) : (slide P s).Mild m :=
    slide_mild hp h.nonneg ((tin_price hs).high hn)
  have hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ (tin n).set) := by
    have lp : LiftsOn (fun x => slide P x.2) (μ.set ×ˢ (tin n).set) :=
      slide_lifts (.snd .id) _
    refine (LiftsOn.id.fst.post (lifts_coeff hk)).mul
      (lifts_form g ?_ (.const hb) ?_ (.const hd))
    · exact h.gang lp (fun _ hx => good hx.2)
        (LiftsOn.id.snd.post ht.lifts) (fun _ _ => ht)
    · exact h.gang lp (fun _ hx => good hx.2)
        (lifts_dye_mode (.neg (.fst .id)) hv.lifts)
        (fun _ hx => (mode_ink (tin_price hx.1).neg).dye_band hv)
  symm
  calc
    _ = press n (fun e => ∫ᶻ ξ, mode e.1 (ℓ*ξ) * f ξ e.2 ∂μ) := by
      apply press_congr
      intro e he
      have he' := good (mem_jaw.mp he).2
      exact h.bra_modes g (h.nice he' ht) hb hd he' j hv hk hm e.1
    _ = ∫ᶻ ξ, f ξ (ℓ*ξ) ∂μ := by
      refine press_paste (h.nonneg.trans_lt hn) (.mul (.const _) .id) ?_ hf ?_
      · intro ξ hx
        zprice [hn, hr, h.price, tin_price hx]
      · intro ξ hx _ ay hy
        exact .mul (.const _) (ha ξ (tin_price hx) ay hy)
    _ = _ := by
      rw [h.ket_modes g hb (h.nice hp hv) hd hp i ht hk hm]
      apply integralZ_congr'
      intro ξ _
      dsimp only [f]
      rw [vector_mode hp.valid h.pos.ne' ξ i t, vector_counter hp.valid h.pos.ne']

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
