module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Packet

/-!
# Packet calculus

This file gives tools for working with a single test packet, including

* the price of a packet response, as a localized Fourier transform;
* Fubini and local calculus, with integration by parts moving derivatives
  onto the packet;
* a convenient symbol reading principle: freezing sufficiently slow
  coefficients and replacing derivatives by frequency multipliers are
  **exact** if reading to the leading price in packet responses.

These also give tools for ellipticity in the long-word estimate.

Then we prove price rules allowing packet refinement:

* pointwise detection by narrow packets;
* splitting both price and frequency **exactly** when seeing a
  product.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]
variable {N M w : ℝ} {X Y k k' v : X4} {a b f g : X4 → KC} {p q : ℝ}

/-! ## Basic calculus -/

namespace Screen

theorem of_uniform (hf : UniformZ N f) (X : X4) : Screen N f X :=
  ⟨hf.lifts.mono (subset_univ _), fun y _ => hf.hol y⟩

theorem plus (hf : Screen N f X) (hg : Screen N g X) :
    Screen N (fun x => f x + g x) X :=
  ⟨hf.lifts.add hg.lifts, fun x h => (hf.hol x h).add (hg.hol x h)⟩

theorem times (hf : Screen N f X) (hg : Screen N g X) :
    Screen N (fun x => f x * g x) X :=
  ⟨hf.lifts.mul hg.lifts, fun x h => (hf.hol x h).mul (hg.hol x h)⟩

theorem derivative [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : Screen N f X) (hn : 0 ≤ N) (v : X4) :
    Screen N (fun x => difZ f x v) X where
  lifts := by
    have hs (x : X4) (hx : x ∈ disc 0 X) : disc N x ⊆ disc 0 X := by
      rw [← disc_eq hx]
      exact disc_anti hn
    exact (hf.lifts.difZ_local (fun x hx => ⟨hs x hx, hf.hol x hx⟩)).comp
      (f := fun x => (x, v)) (.pair .id (.const _)) fun _ hx => ⟨hx, trivial⟩
  hol x hx := (hf.hol x hx).hol_difZ_const (.disc ..) _

end Screen

namespace Spot

theorem uniform (ha : Spot w Y a) : UniformZ w a := ⟨ha.lifts, ha.hol⟩

theorem inside (ha : Spot w Y a) (hy : Y ∈ disc 0 X) (hw : 0 < w)
    {x : X4} (hn : a x ≠ 0) : x ∈ disc 0 X := by
  rw [← disc_eq hy]
  exact ⟨_, hw, ha.support x hn⟩

theorem patch {A R : Type} [Reps A R] {U : Set A} {x : A → X4} {F : A → KC}
    (hx : LiftsOn x U) (hw : 0 < w) (hy : Y ∈ disc 0 X)
    (hl : LiftsOn F {u ∈ U | x u ∈ disc 0 X})
    (hs : ∀ u ∈ U, F u ≠ 0 → Price w (x u - Y)) :
    LiftsOn F U := by
  have h := hx.sub (.const Y)
  refine .glue₂ (.high h 0) (.not_price h w) ?_ ?_ ?_
  · intro u _
    exact (em _).imp_left (fun h => ⟨_, hw, h⟩)
  · exact hl.mono fun _ hu => ⟨hu.1, disc_eq hy ▸ (show x _ ∈ disc 0 Y from hu.2)⟩
  · exact (LiftsOn.const 0).congr fun u hu =>
      (not_ne_iff.mp (fun h => hu.2 (hs u hu.1 h))).symm

theorem window_lifts (ha : Spot w Y a) (hw : 0 < w) (hy : Y ∈ disc 0 X)
    (hf : LiftsOn f (disc 0 X)) :
    Lifts (fun x => a x * f x) :=
  patch .id hw hy
    ((ha.lifts.mono (subset_univ _)).mul (hf.mono (fun _ h => h.2)))
    fun _ _ h => ha.support _ (left_ne_zero_of_mul h)

theorem window (ha : Spot w Y a) (hw : 0 < w) (hy : Y ∈ disc 0 X)
    (hn : w ≤ N) (hf : Screen N f X) :
    UniformZ N (fun x => a x * f x) where
  lifts := ha.window_lifts hw hy hf.lifts
  hol x := by
    by_cases hx : x ∈ disc 0 X
    · exact ((ha.hol x).mono (disc_anti hn)).mul (hf.hol x hx)
    refine (Hol.const 0).congr fun z hz => ?_
    symm
    refine mul_eq_zero_of_left ?_ _
    by_contra h
    apply hx
    have hz' := ha.inside hy hw h
    rw [← disc_eq hz', disc_eq ((disc_anti (hw.le.trans hn)) hz)]
    exact mem_disc_self

theorem bounded {F : X4 → KC} (hs : ∀ x, F x ≠ 0 → Price w (x - Y)) :
    BoundSupportZ F := by
  obtain ⟨p, hp⟩ := exists_price Y
  refine ⟨min w p, fun x hx => ?_⟩
  simpa only [sub_add_cancel] using
    ((hs x hx).mono (min_le_left w p)).add (hp.mono (min_le_right _ _))

theorem window_bounded (ha : Spot w Y a) (f : X4 → KC) :
    BoundSupportZ (fun x => a x * f x) :=
  bounded fun x hx => ha.support x (left_ne_zero_of_mul hx)

end Spot

/-! ## Response price -/

theorem scale_price {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceSMul K A]
    {r : K} {x : A} (h : ExactPrice q r) :
    Price p (r • x) ↔ Price (p-q) x := by
  constructor
  · intro hx
    simpa only [inv_smul_smul₀ h.ne_zero, neg_add_eq_sub] using h.inv.price.smul hx
  · intro hx
    simpa only [add_sub_cancel] using h.price.smul hx

theorem pairZ_dot (v x : X4) : pairZ v x = v ⬝ᵥ x := by
  simp [pairZ_pi, dotProduct]

theorem card_X4 : Nat.card (Cart.Index X4) = 4 := by
  change Nat.card ((_:Fin 4) × Unit) = 4
  simp [Nat.card_eq_fintype_card]

theorem fourier_response (w : ℝ) (v : X4) (a f : X4 → KC) :
    fourierZ (fun x => a x * f x) v =
      fourierScale X4 • mon (4*w) • response w v a f := by
  rw [fourierZ_apply, response, mon_neg, smul_inv_smul₀ (ExactPrice.mon _).ne_zero]
  congr 1
  refine integralZ_congr fun x _ => ?_
  rw [pairZ_dot, smul_eq_mul, mul_left_comm, mul_assoc]

theorem price_fft_iff :
    Price p (fourierZ (fun x => a x * f x) v) ↔
      Price (p - 4*w) (response w v a f) := by
  rw [fourier_response w, scale_price (.fourierScale _), sub_zero, scale_price (.mon _)]

theorem fft_ne (hn : ¬Price p (response w v a f)) :
    fourierZ (fun x => a x * f x) v ≠ 0 := by
  intro h
  apply hn
  rw [← add_sub_cancel_right p (4*w), ← price_fft_iff, h]
  exact Price.zero

theorem volume_price [IntegrationTheory]
    (hl : Lifts f) (hp : Price p f)
    (hs : ∀ x, f x ≠ 0 → Price w (x - Y)) :
    Price (p + 4*w) (∫ᶻ x, f x) := by
  rw [← volumeZ_translate Y (integrableZ_volumeZ.mpr ⟨hl, Spot.bounded hs⟩)]
  have ht : Lifts (fun x => f (x + Y)) :=
    hl.comp (.add .id (.const _)) (mapsTo_univ ..)
  simpa only [card_X4, Nat.cast_ofNat] using
    price_volumeZ ht (fun x => hp (x+Y))
      (fun x h => by simpa only [add_sub_cancel_right] using hs (x+Y) h)

theorem response_price [IntegrationTheory]
    (ha : Spot w Y a) (hw : 0 < w) (hy : Y ∈ disc 0 X)
    (hl : LiftsOn f (disc 0 X))
    (hp : ∀ x, Price w (x - Y) → Price p (f x)) :
    Price p (response w v a f) := by
  rw [response, scale_price (.mon _), sub_neg_eq_add]
  simp_rw [show ∀ x, a x * KC.phase (-(v ⬝ᵥ x)) * f x =
      KC.phase (-pairZ v x) * (a x * f x) by intros; rw [pairZ_dot, mul_left_comm, mul_assoc]]
  refine volume_price ?_ ?_ (fun x h => ha.support x
    (left_ne_zero_of_mul (right_ne_zero_of_mul h)))
  · exact ((LiftsOn.const v).pairZ .id).neg.phase.mul (ha.window_lifts hw hy hl)
  · intro x
    dsimp only
    by_cases hn : a x = 0
    · rw [hn, zero_mul, mul_zero]
      exact Price.zero
    simpa only [zero_add] using (Price.phase (-pairZ v x)).mul
      ((ha.price x).mul (hp x (ha.support x hn)))

omit [Zoom] in
theorem rate_pos (h : w ∈ Ioo (N/2) N) : 0 < w := by linarith [h.1, h.2]

theorem point [IntegrationTheory]
    (h : Grab N f X k p) (sf : Screen N f X) :
    ∃ Y ∈ disc 0 X, ¬Price p (f Y) := by
  by_contra! hp
  obtain ⟨w, hw, Y, hy, _, _, _, ha, bad⟩ := h
  refine bad (response_price ha (rate_pos hw) hy sf.lifts (fun x hx => hp x ?_))
  rw [← disc_eq hy]
  exact ⟨_, rate_pos hw, hx⟩

theorem spot_freq [FourierTheory]
    (ha : Spot w Y a) (hw : 0 < w) (hy : Y ∈ disc 0 X)
    (hn : w ≤ N) (sf : Screen N f X)
    (h : ¬Price p (response w v a f)) :
    Price (-N) v :=
  let t := ha.window hw hy hn sf
  (hol_iff_fourierZ t.lifts (ha.window_bounded f)).mp t.hol v (fft_ne h)

theorem freq [FourierTheory]
    (h : Grab N f X k p) (sf : Screen N f X) : Price 0 k := by
  obtain ⟨w, hw, Y, hy, k', hk, _, ha, bad⟩ := h
  have h := spot_freq ha (rate_pos hw) hy hw.2.le sf bad
  rw [scale_price (.mon _), sub_self] at h
  simpa only [sub_sub_cancel] using h.sub (mem_disc.mp hk).price

theorem slow [FourierTheory]
    (h : Grab N f X k p) (sf : Screen M f X) (hm : M < N) : High 0 k := by
  obtain ⟨w, hw, Y, hy, k', hk, _, ha, bad⟩ := h
  have h := spot_freq ha (rate_pos hw) hy (le_max_left w M)
    (sf.mono (le_max_right _ _)) bad
  rw [scale_price (.mon _)] at h
  have hk' := h.high (sub_pos.mpr (neg_lt_neg (max_lt hw.2 hm)))
  simpa only [sub_sub_cancel] using hk'.sub (mem_disc.mp hk)

/-! ## Conjugation and Fubini -/

theorem via_star
    (h : Grab N (fun x => conj (f x)) X k p) : Grab N f X (-k) p := by
  obtain ⟨w, hw, Y, hy, l, hl, a, ha, bad⟩ := h
  let T : KC →ₗ[K] KC :=
    { toFun := conj
      map_add' := map_add _
      map_smul' := by intro r x; change star (r • x) = r • star x; rw [star_smul, star_trivial] }
  refine ⟨w, hw, Y, hy, -l, ?_, fun x => conj (a x), ?_, fun e => bad ?_⟩
  · rw [mem_disc, show -l - -k = -(l - k) by abel]
    exact (mem_disc.mp hl).neg
  · exact ⟨ha.lifts.conj, fun x => (ha.hol x).linear T, fun x => (ha.price x).conj,
      fun x hn => ha.support x (fun h => hn (by rw [h, map_zero]))⟩
  have t : Price p (T _) := e.conj
  rw [response, map_smul, map_integralZ] at t
  simpa only [response, show ∀ x, T x = conj x from fun _ => rfl, map_mul, smul_neg,
    neg_dotProduct, neg_neg, KC.conj_phase, starRingEnd_self_apply] using t

theorem mul_integral {A : Type} {μ : MeasureZ A} (c : KC) (f : A → KC) :
    c * (∫ᶻ i, f i ∂μ) = ∫ᶻ i, c * f i ∂μ :=
  map_integralZ μ f (LinearMap.mul K KC c)

theorem grab_integral [IntegrationTheory] [GenericTheory]
    {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] {F : A → X4 → KC}
    (h : Grab N (fun x => ∫ᶻ i, F i x ∂μ) X k p)
    (hl : LiftsOn (Function.uncurry F) (μ.set ×ˢ disc 0 X))
    (cost : Price q μ.mass) :
    ∃ i ∈ μ.set, Grab N (F i) X k (p-q) := by
  obtain ⟨w, hw, Y, hy, k', hk, a, ha, bad⟩ := h
  let v := mon (-N) • k'
  let G (i : A) (x : X4) := (a x * KC.phase (-(v ⬝ᵥ x))) * F i x
  have l : LiftsOn (Function.uncurry G) (μ.set ×ˢ volumeZ.set) := by
    refine Spot.patch LiftsOn.id.snd (rate_pos hw) hy ?_ fun x _ h => ha.support _
      (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    simp only [Function.uncurry_def, G, ← pairZ_dot]
    exact ((ha.lifts.comp LiftsOn.id.snd (mapsTo_univ ..)).mul
      ((LiftsOn.const v).pairZ LiftsOn.id.snd).neg.phase).mul (hl.mono fun _ hu => ⟨hu.1.1, hu.2⟩)
  have s : SupportZ (Function.uncurry G) (μ.set ×ˢ volumeZ.set) := by
    obtain ⟨U, hc, hs, haU⟩ := hasCompactSupportZ_iff_bound.mpr (Spot.bounded ha.support)
    have hcμ : CompactZ μ.set := MeasureZ.Finite.compact_set
    exact ⟨_, hcμ.prod hc, prod_mono_right hs, fun x hx h =>
      ⟨hx.1, haU _ hx.2 (left_ne_zero_of_mul (left_ne_zero_of_mul h))⟩⟩
  by_contra! hn
  apply bad
  simp_rw [response, mul_integral]
  change Price _ (_ • ∫ᶻ x, (∫ᶻ i, G i x ∂μ))
  rw [← integralZ_swap l s, ← integralZ_smul, ← add_sub_cancel q p]
  refine price_integralZ_finite cost ((LiftsOn.const _).smul (integrableZ_integralZ l s).lifts)
    fun i hi => ?_
  by_contra e
  exact hn i hi ⟨w, hw, Y, hy, k', hk, a, ha, e⟩

/-! ## Symbol reading

Fix a "pole": actual center, frequency and scale, hence also
the residue center and frequency. Take the entire signal of responses
(the family indexed by allowed spots). We can read the signal
at a uniform price; if nonzero and afforded a price, it has
an *optimal* one, even if this price isn't attained by any
one spot. At that price we can read off the symbol of an equation.
-/

structure Pole (N : ℝ) (X k : X4) where
  w : ℝ
  y : X4
  l : X4
  width : w ∈ Ioo (N/2) N
  center : y ∈ disc 0 X
  freq : l ∈ disc 0 k
  price : Price 0 k

namespace Pole

variable (P : Pole N X k)

def wave : X4 := mon (-N) • P.l

abbrev Index := {a // Spot P.w P.y a}

def signal (f : X4 → KC) (a : P.Index) : KC :=
  response P.w P.wave a f

/-- Read `f` as `z` at price `p`. Errors are High, as elements of
the function space. -/
structure Read (p : ℝ) (f : X4 → KC) (z : P.Index → KC) : Prop where
  screen : Screen N f X
  price : Price p (P.signal f)
  high : High p (P.signal f - z)

theorem wpos : 0 < P.w := rate_pos P.width
theorem wn : P.w < N := P.width.2
include P in
theorem pos : 0 < N := P.wpos.trans P.wn

theorem inside {x} (hx : Price P.w (x - P.y)) : x ∈ disc 0 X := by
  rw [← disc_eq P.center]
  exact ⟨_, P.wpos, hx⟩

theorem bounded [IntegrationTheory] [GenericTheory] (sf : Screen N f X) :
    ∃ r, Price r (P.signal f) := by
  obtain ⟨q, hq, hqw⟩ := exists_between P.wpos
  let d := mon q
  have hd : 0 < d := mon_pos _
  let μ := boxZ (fun i => P.y i - d) (fun i => P.y i + d)
  have mem (x : X4) : x ∈ μ.set ↔ ∀ i, |x i - P.y i| ≤ |d| := by
    refine mem_boxZ_set_pi.trans (forall_congr' fun i => ?_)
    rw [boxZ_set_k, uIcc_of_le (by linarith), mem_Icc, abs_of_pos hd, abs_le]
    exact and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)
  have sub : μ.set ⊆ disc 0 X := by
    rw [← disc_eq P.center]
    exact fun x hx => ⟨_, hq, fun i => (Price.mon q).of_abs_le ((mem x).mp hx i)⟩
  obtain ⟨r, hr⟩ := μ.compact_set.exists_price_image (sf.lifts.mono sub)
  refine ⟨r, fun a => response_price a.property P.wpos P.center sf.lifts (fun x hx =>
    hr x ((mem x).mpr fun i => ?_))⟩
  exact (((hx.apply i).high hqw).abs_lt (ExactPrice.mon _).low).le

theorem grab (h : ¬Price p (P.signal f)) : Grab N f X k p := by
  change ¬∀ a, Price p (P.signal f a) at h
  obtain ⟨a, ha⟩ := not_forall.mp h
  exact ⟨_, P.width, _, P.center, _, P.freq, _, a.property, ha⟩

theorem find [FourierTheory]
    (h : Grab N f X k p) (sf : Screen N f X) :
    ∃ P : Pole N X k, ¬Price p (P.signal f) := by
  have hp := WF.freq h sf
  obtain ⟨w, hw, y, hy, l, hl, a, ha, bad⟩ := h
  exact ⟨⟨w, y, l, hw, hy, hl, hp⟩, fun h => bad (h ⟨a, ha⟩)⟩

theorem leading [FourierTheory] [IntegrationTheory] [GenericTheory]
    (h : Grab N f X k p) (sf : Screen N f X) :
    ∃ (P : Pole N X k), ∃ q < p, ExactPrice q (P.signal f) := by
  obtain ⟨P, hP⟩ := find h sf
  obtain ⟨_, hb⟩ := P.bounded sf
  have low : Low p (P.signal f) := fun h => hP h.price
  obtain ⟨q, hq⟩ := between hb low
  exact ⟨P, q, lt_of_not_ge (fun h => hP (hq.price.mono h)), hq⟩

/-- Response linear in the field and amplitude. -/
theorem response_add :
    response w v a (fun x => f x + g x) = response w v a f + response w v a g := by
  simp only [response, mul_add, integralZ_add, smul_add]

theorem response_mul (c : KC) :
    response w v a (fun x => c * f x) = c * response w v a f := by
  unfold response
  rw [mul_smul_comm, mul_integral]
  exact congrArg (_ • ·) (integralZ_congr fun _ _ => mul_left_comm _ _ _)

theorem response_scale (r : K) :
    response w v a (fun x => r • f x) = r • response w v a f := by
  simp_rw [Algebra.smul_def]
  exact response_mul _

theorem response_swap (g : X4 → KC) :
    response w v a (fun x => g x * f x) =
      response w v (fun x => g x * a x) f :=
  congrArg (_ • ·) (integralZ_congr fun _ _ => by
    rw [mul_left_comm, mul_assoc, mul_assoc, mul_assoc])

theorem signal_add :
    P.signal (fun x => f x + g x) = P.signal f + P.signal g :=
  funext fun _ => response_add

theorem signal_mul (c : KC) :
    P.signal (fun x => c * f x) = c • P.signal f :=
  funext fun _ => response_mul _

theorem signal_scale (r : K) :
    P.signal (fun x => r • f x) = r • P.signal f :=
  funext fun _ => response_scale _

theorem signal_congr (e : EqOn f g (disc 0 X)) : P.signal f = P.signal g := by
  funext a
  refine congrArg (_ • ·) (integralZ_congr fun x _ => ?_)
  by_cases hx : a.val x = 0
  · rw [hx, zero_mul, zero_mul, zero_mul]
  rw [e (P.inside (a.property.support x hx))]

theorem signal_zero : P.signal (fun _ => 0) = 0 := by
  simpa only [zero_mul, zero_smul] using P.signal_mul (f := fun _ => 0) 0

theorem read (sf : Screen N f X) (hp : Price p (P.signal f)) :
    P.Read p f (P.signal f) :=
  ⟨sf, hp, by rw [sub_self]; exact High.zero⟩

namespace Read

variable {P} {z z' : P.Index → KC}

theorem zero : P.Read p (fun _ => 0) 0 := by
  rw [← P.signal_zero]
  exact P.read (Screen.of_uniform (.const _) _) (P.signal_zero.symm ▸ Price.zero)

theorem add (hf : P.Read p f z) (hg : P.Read p g z') :
    P.Read p (fun x => f x + g x) (z + z') where
  screen := hf.screen.plus hg.screen
  price := by rw [signal_add]; exact hf.price.add hg.price
  high := by rw [signal_add, add_sub_add_comm]; exact hf.high.add hg.high

theorem value_price (hf : P.Read p f z) : Price p z := by
  simpa only [sub_sub_cancel] using hf.price.sub hf.high.price

theorem value_high (hf : P.Read p f z) (h : High p (P.signal f)) : High p z := by
  simpa only [sub_sub_cancel] using h.sub hf.high

theorem congr (hf : P.Read p f z) (h : High p (z - z')) : P.Read p f z' :=
  ⟨hf.screen, hf.price, by simpa only [sub_add_sub_cancel] using hf.high.add h⟩

theorem of_high (sf : Screen N f X) (hz : Price p z)
    (h : High p (P.signal f - z)) : P.Read p f z :=
  ⟨sf, by simpa only [sub_add_cancel] using h.price.add hz, h⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X4 → KC} {z : ι → P.Index → KC}
    (h : ∀ i ∈ s, P.Read p (f i) (z i)) :
    P.Read p (fun x => ∑ i ∈ s, f i x) (fun a => ∑ i ∈ s, z i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Read

/-! ### Slow multipliers -/

variable {P}

/-- Multiplication in a window. -/
theorem spot_mul {a} (ha : Spot P.w P.y a)
    (sg : Screen P.w g X) (hp : ∀ x, Price P.w (x - P.y) → Price 0 (g x)) :
    Spot P.w P.y (fun x => g x * a x) := by
  simp_rw [mul_comm (g _)]
  have u := ha.window P.wpos P.center le_rfl sg
  refine ⟨u.lifts, u.hol, fun x => ?_, fun x h => ha.support _ (left_ne_zero_of_mul h)⟩
  dsimp
  by_cases h : a x = 0
  · rw [h, zero_mul]; exact Price.zero
  simpa only [zero_add] using (ha.price x).mul (hp _ (ha.support x h))

theorem price_mul (h : Price p (P.signal f)) (sg : Screen P.w g X)
    (hp : ∀ x, Price P.w (x - P.y) → Price q (g x)) :
    Price (q+p) (P.signal (fun x => g x * f x)) := by
  intro a
  have s : Screen P.w (fun x => mon (-q) • g x) X := by
    simp_rw [Algebra.smul_def]
    exact (Screen.of_uniform (.const _) _).times sg
  have b := spot_mul a.property s (fun x hx => by
    rw [scale_price (.mon _), zero_sub, neg_neg]; exact hp x hx)
  have e := h.apply ⟨_, b⟩
  simp only [signal, ← response_swap (fun x => mon (-q) • g x)] at e
  simp only [smul_mul_assoc, response_scale] at e
  rw [scale_price (.mon _), sub_neg_eq_add, add_comm] at e
  exact e

variable {z : P.Index → KC}

/-- Freeze at a constant if the error is uniformly higher on the
spot. -/
theorem Read.freeze (hf : P.Read p f z)
    (sg : Screen P.w g X) {c : KC} (pc : Price 0 c)
    (hq : 0 < q)
    (err : ∀ x, Price P.w (x - P.y) → Price q (g x - c)) :
    P.Read p (fun x => g x * f x) (c • z) := by
  refine of_high ((sg.mono P.wn.le).times hf.screen)
    (by simpa only [zero_add] using pc.smul hf.value_price) ?_
  have e := price_mul hf.price (g := fun x => g x - c)
    (by simp_rw [sub_eq_add_neg]; exact sg.plus (Screen.of_uniform (.const _) _)) err
  simp only [sub_eq_add_neg, add_mul, signal_add, signal_mul, neg_smul] at e
  simp only [← sub_eq_add_neg] at e
  simpa only [smul_sub, zero_add, sub_add_sub_cancel] using
    (e.high (show 0+p < _ by rw [zero_add]; exact lt_add_of_pos_left _ hq)).add (pc.smul_high hf.high)

/-- Freeze at the actual center. -/
theorem Read.mul [ArcTheory] (hf : P.Read p f z)
    (sg : Screen M g X) (hn : 0 ≤ M) (hw : M < P.w)
    (pg : ∀ x ∈ disc 0 X, Price 0 (g x)) :
    P.Read p (fun x => g x * f x) (g P.y • z) := by
  refine hf.freeze (sg.mono hw.le) (pg _ P.center) (sub_pos.mpr hw) (fun x hx => ?_)
  have sub : disc M P.y ⊆ disc 0 X := by
    rw [← disc_eq P.center]
    exact disc_anti hn
  simpa only [zero_add] using (sg.hol _ P.center).price_sub_disc
    (fun y hy => pg y (sub hy)) (hx.high hw) mem_disc_self hx

theorem Read.const_mul (hf : P.Read p f z) {c : KC} (hc : Price 0 c) :
    P.Read p (fun x => c * f x) (c • z) :=
  hf.freeze (Screen.of_uniform (.const _) _) hc P.wpos
    fun _ _ => by rw [sub_self]; exact Price.zero

end Pole

/-! ### The derivative rule -/

theorem outside (hs : ∀ x, f x ≠ 0 → Price w (x - Y))
    {x} (hx : ¬Price w (x - Y)) (v : X4) :
    f x = 0 ∧ difZ f x v = 0 := by
  refine ⟨not_ne_iff.mp fun h => hx (hs _ h), ?_⟩
  rw [← difZ_const (0 : KC) x v]
  apply difZ_congr
  filter_upwards [disc_mem_nhdsZ w] with z hz
  by_contra h
  exact hx (by simpa using (hs z h).sub (mem_disc.mp hz).price)

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Spot.diff (ha : Spot w Y a) (hv : Price 0 v) :
    Spot w Y (fun x => mon w • difZ a x v) := by
  have h : UniformZ w (fun x => mon w • difZ a x v) := by
    simp_rw [Algebra.smul_def]
    have t := ha.uniform.difZ_dir v
    exact ⟨(LiftsOn.const _).mul t.lifts, fun x => (Hol.const _).mul (t.hol x)⟩
  refine ⟨h.lifts, h.hol, fun x => ?_, fun x hn => ?_⟩
  · simpa using (Price.mon w).smul (ha.uniform.price_difZ ha.price hv x)
  · by_contra hx
    apply hn
    rw [(outside ha.support hx v).2, smul_zero]

variable [FourierTheory]

theorem parts
    (ha : Spot w Y a) (hw : 0 < w) (hw' : w ≤ N)
    (hy : Y ∈ disc 0 X) (sf : Screen N f X) (k v : X4) :
    response w k (fun x => difZ a x v) f +
      response w k a (fun x => difZ f x v) =
    (KC.I * ((k ⬝ᵥ v : K) : KC)) * response w k a f := by
  have u := ha.window hw hy hw' sf
  have eq : (fun x => difZ (fun z => a z * f z) x v) =
      fun x => difZ a x v * f x + a x * difZ f x v := by
    funext x
    by_cases hx : Price w (x - Y)
    · have h : x ∈ disc 0 X := by rw [← disc_eq hy]; exact ⟨_, hw, hx⟩
      exact ((ArcTheory.hasDifZ ((ha.hol _).atZ (disc_mem_nhdsZ _)) v).mul
        (ArcTheory.hasDifZ ((sf.hol x h).atZ (disc_mem_nhdsZ _)) v)).difZ
    · obtain ⟨h, d⟩ := outside ha.support hx v
      rw [d, h, zero_mul, zero_mul, zero_add]
      exact (outside (fun _ hn => ha.support _ (left_ne_zero_of_mul hn)) hx v).2
  have e := fourierZ_of_hasDifZ u.lifts (ha.window_bounded _)
    (u.difZ_dir v).lifts
    (fun x => ArcTheory.hasDifZ ((u.hol x).atZ (disc_mem_nhdsZ _)) v) k
  rw [eq, fourierZ_add, fourier_response w, fourier_response w, fourier_response w,
    pairZ_dot, ← smul_add, ← smul_add, smul_eq_mul (α:=KC), mul_smul_comm,
    mul_smul_comm, smul_right_inj (ExactPrice.fourierScale _).ne_zero,
    smul_right_inj (ExactPrice.mon _).ne_zero] at e
  exact e

namespace Pole

variable {P : Pole N X k} {z : P.Index → KC}

theorem diff_cost
    (sf : Screen N f X) (hp : Price p (P.signal f)) (hv : Price 0 v) :
    Price (p + N - P.w) (P.signal (fun x => mon N • difZ f x v) -
      (KC.I * ((P.l ⬝ᵥ v : K) : KC)) • P.signal f) := by
  intro a
  have h := hp.apply ⟨_, a.property.diff hv⟩
  have S (w : ℝ) (r : K) (b : X4 → KC) :
      response w P.wave (fun x => r • b x) f =
        r • response w P.wave b f := by
    unfold response
    rw [smul_comm r]
    simp only [smul_mul_assoc, integralZ_smul]
  simp only [signal, S] at h
  rw [scale_price (.mon _)] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, signal, response_scale]
  have e := congrArg (mon N • ·) (parts a.property P.wpos P.wn.le P.center sf P.wave v)
  rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm] at e
  have scale : mon N • ((P.wave ⬝ᵥ v : K) : KC) = ((P.l ⬝ᵥ v : K) : KC) := by
    change mon N • (algebraMap K KC _) = algebraMap K KC _
    rw [Algebra.smul_def, ← map_mul, wave, smul_dotProduct, smul_eq_mul,
      mon_neg, mul_inv_cancel_left₀ (ExactPrice.mon _).ne_zero]
  rw [scale] at e
  rw [← e, sub_add_eq_sub_sub_swap, sub_self, zero_sub,
    show p + N - P.w = N + (p - P.w) by abel]
  exact ((Price.mon N).smul h).neg

theorem Read.der (h : P.Read p f z) (hv : Price 0 v) :
    P.Read p (fun x => mon N • difZ f x v) ((KC.I * ((k ⬝ᵥ v : K) : KC)) • z) := by
  have hs : Screen N (fun x => mon N • difZ f x v) X := by
    simp_rw [Algebra.smul_def]
    exact (Screen.of_uniform (.const _) _).times (h.screen.derivative P.pos.le v)
  have hp : Price 0 (KC.I * ((k ⬝ᵥ v : K) : KC)) := by
    simpa only [zero_add, pairZ_dot] using Price.I.mul (P.price.pairZ hv).ofK
  have he : High 0 ((P.l - k) ⬝ᵥ v) := by
    obtain ⟨q, hq, pq⟩ := mem_disc.mp P.freq
    exact ⟨_, hq, by simpa only [pairZ_dot, add_zero] using pq.pairZ hv⟩
  have he' : High 0 (KC.I * ((P.l ⬝ᵥ v : K) : KC) - KC.I * ((k ⬝ᵥ v : K) : KC)) := by
    simpa [sub_dotProduct, mul_sub] using Price.I.mul_high he.ofK
  refine of_high hs (by simpa only [zero_add] using hp.smul h.value_price) ?_
  simpa only [zero_add, sub_smul, smul_sub, sub_add_sub_cancel] using
    (((diff_cost h.screen h.price hv).high (show 0+p < _ by linarith [P.wn])).add
      (he'.smul_price h.price)).add (hp.smul_high h.high)

end Pole

theorem grab_der
    (h : Grab N (fun x => difZ f x v) X k p) (sf : Screen N f X) (hv : Price 0 v) :
    Grab N f X k (p+N) := by
  have hn : 0 < N := by obtain ⟨_, hw, _⟩ := h; exact (rate_pos hw).trans hw.2
  obtain ⟨P, bad⟩ := Pole.find h (sf.derivative hn.le _)
  refine P.grab fun hp => bad ?_
  have t := ((P.read sf hp).der hv).price
  rwa [Pole.signal_scale, scale_price (.mon _), add_sub_cancel_right] at t

/-- Read out a first-order characteristic equation. -/
theorem tangent [IntegrationTheory] [GenericTheory]
    {c : K} (h : Grab N f X k p) (sf : Screen N f X) (hv : Price 0 v)
    (eqn : ∀ y ∈ disc 0 X, difZ f y v = c • (KC.I * f y)) :
    High 0 ((k ⬝ᵥ v) - mon N * c) := by
  obtain ⟨P, q, _, hq⟩ := Pole.leading h sf
  have e := ((P.read sf hq.price).der hv).high.neg
  have eq : EqOn (fun x => mon N • difZ f x v)
      (fun x => (KC.I * ((mon N * c : K) : KC)) * f x) (disc 0 X) := by
    intro x hx
    dsimp
    rw [eqn x hx, smul_smul, Algebra.smul_def, ← mul_assoc,
      mul_comm _ KC.I]
    rfl
  rw [neg_sub, P.signal_congr eq, Pole.signal_mul, ← sub_smul, ← mul_sub] at e
  by_contra lo
  have l := ExactPrice.I.low.mul (Low.ofK lo)
  rw [zero_add, KC.ofK_sub] at l
  exact hq.low (by simpa only [neg_zero, zero_add, inv_smul_smul₀ l.ne_zero]
    using l.inv.smul_high e)

end

section
open ZoomCalc Set

variable [Zoom]
variable {N M w : ℝ} {X Y k k' v : X4} {a b f g : X4 → KC} {p q : ℝ}

/-! ## Refining packets -/

theorem spot_exists [ElemTheory] (w : ℝ) (Y : X4) :
    ∃ a, Spot w Y a ∧ a Y = 1 := by
  let t (i : Fin 4) (x : X4) := mon (-w) * (x i - Y i)
  let c (u : K) := (1-u).smoothTransition * (1+u).smoothTransition
  refine ⟨fun x => ((∏ i, c (t i x) : K) : KC), ⟨?_, ?_, ?_, ?_⟩, by simp [t, c]⟩
  · apply LiftsOn.ofK
    generalize (Finset.univ : Finset (Fin 4)) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const _
    | insert i s hn ih =>
      have h : Lifts (t i) := .mul (.const _) ((LiftsOn.id.apply i).sub (.const _))
      simp only [Finset.prod_insert hn]
      exact (((LiftsOn.const 1).sub h).smoothTransition.mul
        ((LiftsOn.const 1).add h).smoothTransition).mul ih
  · intro x
    refine Hol.linear ?_ (Algebra.linearMap K KC)
    generalize (Finset.univ : Finset (Fin 4)) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const _
    | insert i s hn ih =>
      have h : Hol (t i) (disc w x) := .mul (.const _) ((Hol.id.apply i).sub (.const _))
      have high (y : X4) (hy : y ∈ disc w x) : High 0 (t i y - t i x) := by
        dsimp [t]
        rw [← mul_sub, sub_sub_sub_cancel_right]
        simpa only [neg_add_cancel, Pi.sub_apply] using (Price.mon (-w)).mul_high ((mem_disc.mp hy).apply i)
      simp only [Finset.prod_insert hn]
      refine (((hol_smoothTransition (1-t i x)).comp ((Hol.const 1).sub h) ?_).mul
        ((hol_smoothTransition (1+t i x)).comp ((Hol.const 1).add h) ?_)).mul ih
      · intro y hy
        rw [mem_disc, sub_sub_sub_cancel_left, ← neg_sub (t i y)]
        exact (high y hy).neg
      · intro y hy
        rw [mem_disc, add_sub_add_left_eq_sub]
        exact high y hy
  · intro x
    apply Price.ofK
    have h (v : K) : Price 0 (c v) := by
      simpa [c] using (Price.smoothTransition (1-v)).mul (Price.smoothTransition (1+v))
    simpa using Price.prod (fun i (_ : i ∈ Finset.univ) => h (t i x))
  · intro x hx i
    have h : c (t i x) ≠ 0 := by
      intro e
      apply hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) e]
      simp
    have ht : Price 0 (t i x) := by
      refine Price.one.of_abs_le ?_
      rw [abs_one, abs_le]
      dsimp [c] at h
      constructor
      · by_contra! n
        exact right_ne_zero_of_mul h (K.smoothTransition.zero_of_nonpos (by linarith))
      · by_contra! n
        exact left_ne_zero_of_mul h (K.smoothTransition.zero_of_nonpos (by linarith))
    change Price 0 (mon (-w) • (x i - Y i)) at ht
    rwa [scale_price (.mon _), zero_sub, neg_neg] at ht

variable [FourierTheory]

/-- If bounded in Fourier space then bounded in position space,
losing just the frequency volume. -/
theorem price_if_fft
    (sf : UniformZ N f) (hs : BoundSupportZ f) (hp : Price p (fourierZ f)) :
    Price (p + 4*(-N)) f := by
  have t := (hol_iff_fourierZ sf.lifts hs).mp sf.hol
  rw [← fourierInvZ_fourierZ sf.lifts hs ⟨_, t⟩]
  intro x
  simpa only [fourierInvZ, card_X4, Nat.cast_ofNat] using
    price_fourierZ (lifts_fourierZ sf.lifts hs) t hp (-x)

theorem see [ElemTheory] (sf : Screen N f X) (hn : 0 < N) (bad : ¬Price p (f X)) :
    ∃ k, Grab N f X k p := by
  obtain ⟨q, hq, hb⟩ : ∃ q < p, ¬Price q (f X) := by
    obtain ⟨r, hr, lr⟩ := not_price_iff.mp bad
    obtain ⟨q, hrq, hq⟩ := exists_between hr
    exact ⟨q, hq, fun h => lr (h.high hrq)⟩
  obtain ⟨w, hw, hw'⟩ := exists_between
    (show max (N/2) (N-(p-q)/4) < N from max_lt (by linarith) (by linarith))
  obtain ⟨a, ha, ha1⟩ := spot_exists w X
  rw [max_lt_iff] at hw
  by_contra! hh
  have hp : Price (p+4*w) (fourierZ (fun x => a x * f x)) := by
    intro v
    rw [price_fft_iff (w := w), add_sub_cancel_right]
    by_contra nh
    refine hh (mon N • v) ⟨w, ⟨hw.1, hw'⟩, X, mem_disc_self, _, mem_disc_self, a, ha, ?_⟩
    rwa [mon_neg, inv_smul_smul₀ (ExactPrice.mon _).ne_zero]
  have t := price_if_fft (ha.window (by linarith) mem_disc_self hw'.le sf)
    (ha.window_bounded f) hp X
  simp only [ha1, one_mul] at t
  exact hb (t.mono (by linarith))

end

section
open ZoomCalc Set

variable [Zoom]
variable {N M w : ℝ} {X Y k k' v : X4} {a b f g : X4 → KC} {p q : ℝ}

theorem Spot.mul (ha : Spot w X a) (hb : Spot M Y b) (h : M ≤ w) :
    Spot w X (fun x => a x * b x) :=
  ⟨ha.lifts.mul hb.lifts, fun x => (ha.hol x).mul ((hb.hol x).mono (disc_anti h)),
    fun x => by simpa only [zero_add] using (ha.price x).mul (hb.price x),
    fun x hx => ha.support x (left_ne_zero_of_mul hx)⟩

theorem Spot.move (ha : Spot w 0 a) (Y : X4) :
    Spot w Y (fun x => a (x - Y)) :=
  ⟨ha.lifts.comp (.sub .id (.const _)) (mapsTo_univ ..), fun x =>
    (ha.hol (x-Y)).comp (.sub .id (.const _)) fun _ hx => by
      rw [mem_disc, sub_sub_sub_cancel_right]; exact hx,
    fun x => ha.price _, fun _ hn => by simpa only [sub_zero] using ha.support _ hn⟩

theorem Spot.modulate [ElemTheory] (ha : Spot w X a) (hv : Price (-w) v) :
    Spot w X (fun x => KC.phase (-pairZ v x) * a x) := by
  refine ⟨((LiftsOn.const v).pairZ .id).neg.phase.mul ha.lifts, fun x => Hol.mul ?_ (ha.hol x),
    fun x => by simpa only [zero_add] using (Price.phase _).mul (ha.price x),
    fun x hn => ha.support x (right_ne_zero_of_mul hn)⟩
  let L : X4 →ₗ[K] K := {
    toFun := fun y => pairZ v y
    map_add' := by simp [pairZ_dot, dotProduct_add]
    map_smul' := by simp [pairZ_dot, dotProduct_smul] }
  refine (hol_phase (-L x)).comp ((Hol.id.linear L).neg) ?_
  intro y hy
  change -L y ∈ disc 0 (-L x)
  rw [mem_disc, show -L y - -L x = -(L (y-x)) by rw [map_sub]; abel]
  obtain ⟨q, hq, h⟩ := mem_disc.mp hy
  exact ((hv.pairZ h).high (by linarith)).neg

/-- A window with mean as close to unit price as desired.
Moreover we get it as the product of two windows. -/
theorem double_spot [FourierTheory] [ElemTheory] (w : ℝ) (hq : 4*w < q) :
    ∃ a b, Spot w 0 a ∧ Spot w 0 b ∧ Low q (∫ᶻ x, b x * a x) := by
  obtain ⟨a, ha, ha1⟩ := spot_exists w 0
  let f := fun x => a x * a x
  have s : Spot w 0 f := ha.mul ha le_rfl
  have hs := Spot.bounded s.support
  have : ∃ v, ¬Price q (fourierZ f v) := by
    by_contra! h
    have t := price_if_fft s.uniform hs h 0
    simp only [f, ha1, one_mul] at t
    exact ExactPrice.one.low (t.high (by linarith))
  obtain ⟨v, hv⟩ := this
  have hp := (hol_iff_fourierZ s.lifts hs).mp s.hol v (by
    intro h; apply hv; rw [h]; exact Price.zero)
  refine ⟨_, _, ha, ha.modulate hp, fun h => hv ?_⟩
  rw [fourierZ_apply, scale_price (.fourierScale _), sub_zero]
  simpa only [f, smul_eq_mul, mul_assoc] using h.price

variable [IntegrationTheory] [GenericTheory]

/-- Resolve a window into finer windows. -/
theorem focus
    (hl : Lifts f) (hs : ∀ x, f x ≠ 0 → Price w (x - Y))
    (hw : w ≤ M)
    (ha : Spot M 0 a)
    (bad : ¬Price (p + 4*w) ((∫ᶻ x, a x) * ∫ᶻ x, f x)) :
    ∃ z, Price w (z - Y) ∧ ¬Price p (∫ᶻ x, a (x-z) * f x) := by
  let F := fun z x => a (x-z) * f x
  have bound {z x} (h : F z x ≠ 0) : Price w (z - Y) ∧ Price w (x - Y) := by
    have hf := hs x (right_ne_zero_of_mul h)
    have ht := ha.support (x-z) (left_ne_zero_of_mul h)
    rw [sub_zero] at ht
    exact ⟨by rw [show z - Y = (x-Y)-(x-z) by abel]; exact hf.sub (ht.mono hw), hf⟩
  have s : SupportZ (Function.uncurry F) (volumeZ.set ×ˢ volumeZ.set) := by
    change SupportZ _ (univ ×ˢ univ)
    rw [univ_prod_univ]
    apply hasCompactSupportZ_iff_bound.mpr
    obtain ⟨q, hq⟩ := exists_price (Y, Y)
    refine ⟨min w q, fun x hx => ?_⟩
    have t : Price w (x - (Y, Y)) := bound hx
    simpa only [sub_add_cancel] using
      ((t.mono (min_le_left w q)).add (hq.mono (min_le_right _ _)))
  have l : LiftsOn (Function.uncurry F) (volumeZ.set ×ˢ volumeZ.set) :=
    (ha.lifts.comp (LiftsOn.id.snd.sub LiftsOn.id.fst) (mapsTo_univ ..)).mul
      (hl.comp LiftsOn.id.snd (mapsTo_univ ..))
  have inner (x) : (∫ᶻ z, F z x) = (∫ᶻ z, a z) * f x := by
    have hx := ha.move (-x)
    have int := hx.lifts.integrable_volumeZ (Spot.bounded hx.support)
    simp only [sub_neg_eq_add] at int
    rw [← volumeZ_translate x (ha.lifts.integrable_volumeZ (Spot.bounded ha.support)),
      ← volumeZ_neg int, mul_comm, mul_integral]
    exact integralZ_congr fun z _ => by dsimp [F]; rw [mul_comm, neg_add_eq_sub]
  have out {z} (h : ¬Price w (z-Y)) : (∫ᶻ x, F z x) = 0 := by
    have e (x) : F z x = 0 := not_ne_iff.mp fun hn => h (bound hn).1
    simp only [e, integralZ_zero]
  by_contra! h
  apply bad
  rw [mul_integral]
  simp_rw [← inner]
  rw [← integralZ_swap l s]
  refine volume_price (integrableZ_integralZ l s).lifts (fun z => ?_) (Y := Y) ?_
  · by_cases hz : Price w (z-Y)
    · exact h z hz
    · dsimp only
      rw [out hz]
      exact Price.zero
  · exact fun z hn => by_contra fun h => hn (out h)

variable [FourierTheory] [ElemTheory]

/-- Focus a product; the occupied width can be made arbitrarily narrow,
leaving spare price for the frequency convolution. -/
theorem focused
    (h : Grab N (fun x => f x * g x) X k p)
    (hl : LiftsOn (fun x => f x * g x) (disc 0 X)) :
    ∃ M ∈ Ioo (N/2) N, ∃ z ∈ disc 0 X, ∃ l ∈ disc 0 k, ∃ a b,
      Spot M z a ∧ Spot M z b ∧
      ¬Price (p + 8*M - 4*N)
        (fourierZ (fun x => a x * f x * (b x * g x)) (mon (-N) • l)) := by
  obtain ⟨w, hw, Y, hy, l, lk, c, hc, h⟩ := h
  obtain ⟨p', lt, lo⟩ := not_price_iff.mp h
  obtain ⟨M, M1, M2⟩ := exists_between
    (show max w (N-(p-p')/4) < N from max_lt hw.2 (by linarith))
  obtain ⟨wm, gap⟩ := max_lt_iff.mp M1
  obtain ⟨q, q1, q2⟩ := exists_between
    (show 4*M < p + 8*M - 4*N - p' by linarith)
  obtain ⟨a, b, ha, hb, hq⟩ := double_spot M q1
  let v := mon (-N) • l
  let F := fun x => (c x * KC.phase (-(v ⬝ᵥ x))) * (f x * g x)
  have lif : Lifts F := by
    simp_rw [F, ← pairZ_dot, mul_assoc, mul_left_comm (c _ ) (KC.phase _)]
    exact ((LiftsOn.const v).pairZ .id).neg.phase.mul (hc.window_lifts (rate_pos hw) hy hl)
  have hs : ∀ x, F x ≠ 0 → Price w (x - Y) :=
    fun x h => hc.support x (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have bad : ¬Price (p+8*M-4*N+4*w) ((∫ᶻ x, b x * a x) * ∫ᶻ x, F x) := by
    intro hp
    apply hq.mul lo
    rw [response, mul_smul_comm]
    exact ((Price.mon _).smul hp).high (by linarith)
  obtain ⟨z, hz, hn⟩ := focus lif hs wm.le (hb.mul ha le_rfl) bad
  refine ⟨M, ⟨hw.1.trans wm, M2⟩, z, ?_, l, lk, _, _, (ha.move z).mul hc wm.le, hb.move z,
    fun hp => hn ?_⟩
  · rw [← disc_eq hy]
    exact ⟨_, rate_pos hw, hz⟩
  · rw [fourierZ_apply, scale_price (.fourierScale _), sub_zero] at hp
    convert hp using 1
    refine integralZ_congr fun x _ => ?_
    simp only [F, v, pairZ_dot, smul_eq_mul]
    ac_rfl

omit [GenericTheory] [ElemTheory] in
theorem split_fft
    (sf : UniformZ N f) (bf : BoundSupportZ f)
    (lg : Lifts g) (bg : BoundSupportZ g)
    (bad : ¬Price (p - 4*N) (fourierZ (fun x => f x * g x) v)) :
    ∃ u q, ¬Price q (fourierZ f u) ∧ ¬Price (p-q) (fourierZ g (v-u)) := by
  let F := fun u => fourierZ f u * fourierZ g (v-u)
  have lf : Lifts F :=
    (lifts_fourierZ sf.lifts bf).mul ((lifts_fourierZ lg bg).comp
      (.sub (.const v) .id) (mapsTo_univ ..))
  have s (u) (h : F u ≠ 0) :=
    (hol_iff_fourierZ sf.lifts bf).mp sf.hol u (left_ne_zero_of_mul h)
  have e : fourierZ (fun x => f x * g x) v = fourierScale X4 • ∫ᶻ u, F u :=
    fourierZ_bilin (LinearMap.mul KC KC) sf.lifts bf lg bg v ⟨_, s⟩
  rw [e, scale_price (.fourierScale _), sub_zero] at bad
  have : ∃ u, ¬Price p (F u) := by
    by_contra! h
    exact bad (by simpa [card_X4, sub_eq_add_neg] using price_volumeZ lf h s)
  obtain ⟨u, hu⟩ := this
  have hn : F u ≠ 0 := fun h => hu (h.symm ▸ Price.zero)
  obtain ⟨r, hr⟩ := exists_exact (left_ne_zero_of_mul hn)
  obtain ⟨t, ht⟩ := exists_exact (right_ne_zero_of_mul hn)
  have lt : r+t < p := lt_of_not_ge fun h => hu ((hr.price.mul ht.price).mono h)
  obtain ⟨q, hq, hq'⟩ := exists_between (show r < p-t by linarith)
  exact ⟨u, q, fun h => hr.low (h.high hq), fun h => ht.low (h.high (by linarith))⟩

theorem split_product
    (h : Grab N (fun x => f x * g x) X k p)
    (sf : Screen N f X) (sg : Screen N g X) :
    ∃ k₁ k₂ p₁ p₂, k₁ + k₂ = k ∧ p₁ + p₂ = p ∧
      Grab N f X k₁ p₁ ∧ Grab N g X k₂ p₂ := by
  obtain ⟨w, hw, z, hz, l, hl, a, b, ha, hb, bad⟩ := focused h (sf.lifts.mul sg.lifts)
  obtain ⟨u, q, hf, hg⟩ := split_fft (ha.window (rate_pos hw) hz hw.2.le sf)
    (ha.window_bounded _) (hb.window_lifts (rate_pos hw) hz sg.lifts)
    (hb.window_bounded _) bad
  rw [price_fft_iff (w := w)] at hf hg
  refine ⟨mon N • u, k - mon N • u, q-4*w, p+8*w-q-4*w, by abel, ?_,
    ⟨w, hw, z, hz, _, mem_disc_self, a, ha, ?_⟩,
    ⟨w, hw, z, hz, l - mon N • u, ?_, b, hb, ?_⟩⟩
  · ring
  · rwa [mon_neg, inv_smul_smul₀ (ExactPrice.mon _).ne_zero]
  · rwa [mem_disc, sub_sub_sub_cancel_right]
  · rwa [smul_sub, mon_neg, inv_smul_smul₀ (ExactPrice.mon _).ne_zero,
      ← mon_neg]

end

section
open ZoomCalc

theorem packetTheory
    [ArcTheory] [FilterTheory] [TransferTheory] [ElemTheory]
    [GenericTheory] [IntegrationTheory] [FourierTheory] :
    PacketTheory where
  freq := freq
  point := point
  see := see
  mul := split_product
  der := grab_der
  star := via_star
  slow := slow
  tangent := tangent
  integral := grab_integral
  screen_const _ _ _ := Screen.of_uniform (.const _) _
  screen_add := Screen.plus
  screen_mul := Screen.times
  screen_der := Screen.derivative

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.packetTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
