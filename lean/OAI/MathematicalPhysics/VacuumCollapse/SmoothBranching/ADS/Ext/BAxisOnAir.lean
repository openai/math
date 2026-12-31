module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Passport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Oscillator response along one clock

Proofs of `ClockTheory` (Fourier analysis in a clock) and `Axis.Theory`
(one WKB axis; see ADS bchirp).

First we set up the Fourier calculus on profiles:

* Counting weights. Sets of interest need not be internal; we can use liftable
  majorants and the lattice integral all the same. For weights of images use a
  little nonnegative kernel to push forward the majorant: joint integration then
  gives the cost, even though testing exact membership of a lattice point in
  the image might not lift.
* Wrapper around exact Fourier calculus to handle a profile depending jointly
  on spatial variables and clock. Arc-regularity at a given scale is equivalent
  to a bandwidth condition plus arc-regularity of all modes at that scale.
* Commuting the spatial operators with mode readout: indeed, by modulation we
  can reuse the averaging lemmas.

Then we assemble the single-axis solver kernel estimates, using the
oscillator windows. See in particular "Local contraction" (the fine weight
and its extension), and "Recovery by tested components."
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Clock Raw ZoomCalc

namespace Weigh

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]

/-! ## Counting weights -/

section

variable {i : Type} [Finite i] {s t : Set (Clock i)} {w : ℝ}

theorem weight_bounded [IntegrationTheory] (h : Weight s w) : Bounded s := by
  obtain ⟨f, hf, _, fs, _⟩ := h _ (lt_add_one _)
  obtain ⟨p, hp⟩ := hf.grid_bound
  exact ⟨p, fun x hx hxi => hp x hxi (zero_lt_one.trans_le (fs x hx hxi)).ne'⟩

variable [GenericTheory]

theorem weight_empty (w : ℝ) : Weight (∅ : Set (Clock i)) w := by
  intro u _
  refine ⟨_, IntegrableZ.zero _, fun _ _ => le_rfl, fun _ hk => hk.elim, ?_⟩
  rw [integralZ_zero]
  exact .zero

theorem weight_union (hs : Weight s w) (ht : Weight t w) : Weight (s ∪ t) w := by
  intro u hu
  obtain ⟨f, hf, hf0, hf1, pf⟩ := hs u hu
  obtain ⟨g, hg, hg0, hg1, pg⟩ := ht u hu
  refine ⟨_, hf.add hg, fun k h => add_nonneg (hf0 k h) (hg0 k h), ?_, ?_⟩
  · rintro k (h|h) hi
    · exact le_add_of_le_of_nonneg (hf1 k h hi) (hg0 k hi)
    · exact le_add_of_nonneg_of_le (hf0 k hi) (hg1 k h hi)
  · rw [integralZ_add]
    exact pf.add pg

end

/-! ### A little kernel -/

section Kernel

variable {i : Type} [Finite i]

/-- Hat with a flat part on a box of radii `r`. -/
def hat (r x : Clock i) : K :=
  max 0 (1 - Cart.size (fun j => max 0 (|x j| - r j)))

theorem hat_nonneg (r x : Clock i) : 0 ≤ hat r x :=
  le_max_left ..

variable [GenericTheory]

theorem hat_le_one (r x : Clock i) : hat r x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (Cart.size_nonneg _))

theorem lifts_hat (r : Clock i) : Lifts (hat r) := by
  have h : Lifts (fun x : Clock i => fun j => max 0 (|x j| - r j)) :=
    .pi fun j => .max (.const _) ((LiftsOn.id.apply j).abs.sub (.const _))
  exact .max (.const _) (.sub (.const _) (h.post Cart.lifts_size))

theorem lifts_shift (r c : Clock i) : Lifts (fun x => hat r (x - c)) :=
  (LiftsOn.id.sub (.const c)).post (lifts_hat r)

theorem hat_one {r x : Clock i} (h : ∀ j, |x j| ≤ r j) : hat r x = 1 := by
  have e : (fun j => max 0 (|x j| - r j)) = 0 :=
    funext fun j => max_eq_left (sub_nonpos.mpr (h j))
  rw [hat, e, Cart.size_zero, sub_zero, max_eq_right zero_le_one]

theorem hat_support {r x : Clock i} (h : hat r x ≠ 0) (j : i) : |x j| ≤ 1 + r j := by
  let y := fun j => max 0 (|x j| - r j)
  apply sub_le_iff_le_add.mp
  calc |x j| - r j ≤ y j := le_max_right ..
       _ ≤ |y j| := le_abs_self _
       _ ≤ Cart.size y := by
          have hy := Cart.abs_coord_le_size y (⟨j, ()⟩ : Cart.Index (Clock i))
          exact hy
       _ ≤ 1 := le_of_not_ge fun hy => h (max_eq_left (sub_nonpos.mpr hy))

theorem hat_grid {r c x : Clock i} (hx : CartInt x) (h : hat r (x - c) ≠ 0) :
    x ∈ (gridBoxZ (c - (1 + r)) (c + (1 + r))).set := by
  refine ⟨hx, fun ⟨j,_⟩ => ?_, fun ⟨j,_⟩ => ?_⟩
  · change c j - _ ≤ x j
    apply sub_le_comm.mp
    apply le_trans (le_abs_self _)
    rw [abs_sub_comm]
    exact hat_support h j
  · change x j ≤ c j + _
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hat_support h j))

theorem integrable_hat [IntegrationTheory] (r c : Clock i) :
    IntegrableZ (fun x => hat r (x - c)) gridZ :=
  ⟨(lifts_shift r c).restrict _, _,
    MeasureZ.compact_set (gridBoxZ (c - (1 + r)) (c + (1 + r))),
    fun _ h => h.1, fun _ => hat_grid⟩

end Kernel

section Mass

variable {i : Type} [Fintype i]

def charge (r : Clock i) : K := ∏ j, (1 + r j + (1 + r j) + 1)

theorem price_charge {p : i → ℝ} {r : Clock i} (hp : ∀ j, p j ≤ 0)
    (h : ∀ j, Price (p j) (r j)) : Price (∑ j, p j) (charge r) := by
  refine .prod fun j _ => ?_
  have h1 : Price (p j) (1 : K) := Price.one.mono (hp j)
  have h2 := h1.add (h j)
  exact (h2.add h2).add h1

variable [IntegrationTheory]

theorem mass_bound (r c : Clock i) (hr : ∀ j, 0 ≤ r j) :
    (gridBoxZ (c - (1 + r)) (c + (1 + r))).mass ≤ charge r := by
  let e : i ≃ Cart.Index (Clock i) :=
    ⟨fun j => ⟨j, ()⟩, fun h => h.1, fun _ => rfl, fun _ => rfl⟩
  let := Fintype.ofFinite (Cart.Index (Clock i))
  rw [gridBoxZ_mass, ← e.prod_comp]
  refine Finset.prod_le_prod₀ (fun _ _ => le_max_left ..) (fun j _ => max_le ?_ ?_)
  · have := hr j
    positivity
  · refine (add_le_add_left (add_le_add (K.floor_le _) (K.floor_le _)) _).trans ?_
    change c j + (1 + r j) + -(c j - (1 + r j)) + _ ≤ _
    apply le_of_eq
    abel

variable [GenericTheory]

theorem hat_bound (r c : Clock i) (hr : ∀ j, 0 ≤ r j) :
    (∫ᶻ x, hat r (x - c) ∂gridZ) ≤ charge r := by
  rw [gridZ_eq_gridBoxZ ((lifts_shift r c).restrict _) (fun _ => hat_grid)]
  apply le_trans _ (mass_bound r c hr)
  exact integralZ_mono ((lifts_shift r c).integrableZ _) (.const _ (1 : K))
    (fun _ _ => hat_le_one ..)

theorem weight_box (c : Clock i) (u : i → ℝ) :
    Weight {k : Clock i | ∀ j, Price (-u j) (k j - c j)} (∑ j, max (u j) 0) := by
  intro v hv
  -- Spend a tiny bit on each radius so that its order interval covers the full price ball.
  let n : ℝ := Fintype.card i
  have hn : 0 < n + 1 := by unfold n; positivity
  let ε := (v - ∑ j, max (u j) 0) / (n + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hv) hn
  let p (j) := -max (u j) 0 - ε
  have hp (j) : p j < -max (u j) 0 := sub_lt_self _ hε
  let r (j) := mon (p j)
  have hit := integrable_hat r c
  refine ⟨_, hit, fun _ _ => hat_nonneg .., fun k hk _ => ?_, ?_⟩
  · exact (hat_one fun j =>
      ((hk j).high ((hp j).trans_le (neg_le_neg (le_max_left ..)))).abs_lt_mon.le).ge
  · have h := price_charge (r := r)
      (fun j => (hp j).le.trans (neg_nonpos.mpr (le_max_right ..))) (fun _ => .mon _)
    apply Price.of_le _ (gridZ_nonneg hit (fun _ _ => hat_nonneg ..))
      (hat_bound r c fun _ => (mon_pos _).le)
    apply h.mono
    simp only [p, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have e : ε * (n + 1) = _ := div_mul_cancel₀ _ hn.ne'
    unfold n at e
    linarith only [hε, e]

end Mass

/-! ### Pushforward -/

section Push

variable {i j : Type} [Finite i] [Finite j] [IntegrationTheory] [GenericTheory]

/-- Transport mass on one lattice to a neighbourhood of the image.
For Fubini we check joint compact support (relative to lattices). -/
theorem transport_support {f : Clock i → Clock j} {m : Clock i → K}
    (hf : LiftsOn f gridZ.set) (hm : IntegrableZ m gridZ) :
    IntegrableZ (fun z : Clock j × Clock i => m z.2 * hat 0 (z.1 - f z.2)) gridZ := by
  refine integrableZ_gridZ.mpr ⟨?_, ?_⟩
  · rw [gridZ_set_prod]
    refine (hm.lifts.comp (.snd .id) (fun _ h => h.2)).mul ?_
    exact (LiftsOn.id.fst.sub (hf.comp (.snd .id) (fun _ h => h.2))).post (lifts_hat 0)
  obtain ⟨S, hc, hS, hsupp⟩ := hm.support
  obtain ⟨p, hp⟩ := hc.exists_price_image ((LiftsOn.id.pair hf).mono hS)
  refine ⟨min p 0, ?_⟩
  rintro ⟨y,x⟩ h ne
  obtain ⟨nne, hy⟩ := mul_ne_zero_iff.mp ne
  have bound := (hp x (hsupp x ((cartInt_prod.mp h).2) nne)).mono (min_le_left p 0)
  have dy : Price 0 (y - f x) := fun k =>
    Price.one.of_abs_le (by simpa using hat_support hy k)
  exact Price.pair (by
    rw [← sub_add_cancel y (f x)]
    exact (dy.mono (min_le_right ..)).add bound.snd) bound.fst

theorem weight_image {s : Set (Clock i)} {w} (hs : Weight s w)
    {f : Clock i → Clock j} (hf : LiftsOn f (lattice i)) :
    Weight (f '' (s ∩ lattice i)) w := by
  let := Fintype.ofFinite j
  intro u hu
  obtain ⟨m, hm, hm0, hm1, pm⟩ := hs u hu
  let g (y) (x) := m x * hat 0 (y - f x)
  have hsupp := transport_support hf hm
  have hl : LiftsOn (Function.uncurry g) (gridZ.set ×ˢ gridZ.set) :=
    by rw [← gridZ_set_prod]; exact hsupp.lifts
  have hc : SupportZ (Function.uncurry g) (gridZ.set ×ˢ gridZ.set) :=
    by rw [← gridZ_set_prod]; exact hsupp.support
  have gi : IntegrableZ (fun y => integralZ gridZ (g y)) gridZ := integrableZ_integralZ hl hc
  have slice (y) : IntegrableZ (g y) gridZ :=
    hm.mul_right (((LiftsOn.const y).sub hf).post (lifts_hat 0))
  have g0 (y x) (hx : CartInt x) : 0 ≤ g y x := mul_nonneg (hm0 x hx) (hat_nonneg ..)
  have gi0 (y) (_ : CartInt y) := gridZ_nonneg (slice y) (g0 y)
  refine ⟨_, gi, gi0, ?_, ?_⟩
  · rintro _ ⟨x, ⟨hxs, hx⟩, rfl⟩ _
    apply le_trans _ (le_gridZ (slice _) (g0 _) hx)
    simpa [g, hat_one (r := (0 : Clock j)) (x := 0) (by simp)] using hm1 x hxs hx
  · let c := charge (0 : Clock j)
    have pc : Price 0 c := by
      simpa using price_charge (r := (0 : Clock j)) (p := fun _ => 0)
        (fun _ => le_rfl) (fun _ => .zero)
    have p : Price (-u) (∫ᶻ x, m x * c ∂gridZ) := by
      rw [integralZ_mul_const]
      simpa using pm.mul pc
    refine p.of_le (gridZ_nonneg gi gi0) ?_
    rw [integralZ_swap hl hc]
    have hc' : SupportZ (Function.uncurry (fun x y => g y x)) (gridZ.set ×ˢ gridZ.set) :=
      hc.family_swap.uncurry hc.family
    have gi' := integrableZ_integralZ (μ := gridZ) (ν := gridZ)
      (f := fun x y => g y x) (hl.comp (.pair (.snd .id) (.fst .id)) (fun _ h => ⟨h.2, h.1⟩)) hc'
    apply integralZ_mono gi' (hm.mul_right (.const c))
    intro x hx
    simp only [g, integralZ_const_mul]
    exact mul_le_mul_of_nonneg_left (hat_bound _ _ (fun _ => le_rfl)) (hm0 x hx)

end Push

variable {i : Type} [Finite i] {X R : Type} [Reps X R] {B S : Type} [Reps B S]

omit [Finite i] in
theorem slice_lifts {f : Clock i × X → B} (hf : Lifts f) (x : X) :
    Lifts (fun t => f (t,x)) := (LiftsOn.id.pair (.const x)).post hf

theorem lifts_seq {f : Clock i → X → B} (hf : LiftsSeq f)
    {k} (hk : CartInt k) : Lifts (f k) :=
  hf.comp ((LiftsOn.const k).pair .id) (fun _ _ => hk)

theorem grid_slice {f : Clock i → X → B} (hf : LiftsSeq f) (x : X) :
    LiftsOn (fun k => f k x) gridZ.set :=
  hf.comp (LiftsOn.id.pair (.const x)) (fun _ h => h)

/-! ### Price loss for a lattice sum -/

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  {s : Set (Clock i)} {w p : ℝ}

theorem weight_price_grid [GenericTheory] [IntegrationTheory]
    (hw : Weight s w) {f : Clock i → B} (hf : LiftsOn f gridZ.set)
    (h : ∀ k, CartInt k → f k ≠ 0 → k ∈ s ∧ Price p (f k)) :
    Price (p - w) (integralZ gridZ f) := by
  obtain ⟨b,hb⟩ := weight_bounded hw
  have fi := hf.integrable_gridZ ⟨b, fun k hk ne => hb k (h k hk ne).1 hk⟩
  apply Price.close
  intro r hr
  obtain ⟨u,hu,hu'⟩ := exists_between (show w < p - r from by linarith)
  obtain ⟨m,hm,h0,h1,pm⟩ := hw _ hu
  have mass : Price r (∫ᶻ k, mon (u+r) * m k ∂gridZ) := by
    rw [integralZ_const_mul]
    exact ((Price.mon _).mul pm).mono (by linarith only)
  refine Cart.price_size.mp (mass.of_le (Cart.size_nonneg _) ?_)
  refine (size_integralZ_le_integralZ_size fi).trans ?_
  apply integralZ_mono (fi.comp Cart.lifts_size Cart.size_zero) (hm.mul_left (.const _))
  intro k hk
  by_cases ne : f k = 0
  · rw [ne, Cart.size_zero]
    exact mul_nonneg (mon_pos _).le (h0 k hk)
  have e := (Cart.price_size.mpr (h k hk ne).2).high (show u+r < p from by linarith)
  exact (le_abs_self _).trans (e.abs_lt_mon.le.trans
    (le_mul_of_one_le_right (mon_pos _).le (h1 k (h k hk ne).1 hk)))

variable [Module KC B] [IsScalarTower K KC B]

theorem lifts_action {T : Set X} {f : X → B} {z : X → KC}
    (hz : LiftsOn z T) (hf : LiftsOn f T) : LiftsOn (fun x => z x • f x) T := by
  have hi := hf.linear (((LinearMap.lsmul KC B) KC.I).restrictScalars K)
  refine ((hz.re.smul hf).add (hz.im.smul hi)).congr (fun x _ => ?_)
  have a (u : K) (b : B) : u • b = KC.ofK u • b := (algebraMap_smul KC u b).symm
  change (z x).re • f x + (z x).im • KC.I • f x = _
  rw [a, a, ← mul_smul, ← add_smul, KC.re_add_im]

theorem price_paint [IntegrationTheory] [GenericTheory] [PriceSMul KC B]
    {f : Clock i → X → B} {x : X} (hf : LiftsSeq f) (hw : Weight s w)
    (hs : ∀ k, CartInt k → k ∉ s → f k x = 0)
    (hp : ∀ k ∈ s, CartInt k → Price p (f k x))
    (t : Clock i) : Price (p - w) (paint f (t, x)) := by
  rw [paint_apply, synthZ_apply]
  apply weight_price_grid hw
  · exact lifts_action (LiftsOn.id.pairZ (.const t)).wave (grid_slice hf x)
  · intro k hk ne
    have hks : k ∈ s := by
      by_contra h
      exact ne (by rw [hs k hk h, smul_zero])
    exact ⟨hks, ((Price.waveZ _ _).smul (hp k hks hk)).mono (by simp)⟩

/-! ## Modes and synthesis -/

section

variable [FourierTheory] {f g : Clock i × X → B} {a : Clock i → X → B}

theorem price_mode [PriceSMul KC B] {x : X} (hf : Lifts f)
    (hp : ∀ t, Price p (f (t, x))) (k : Clock i) : Price p (mode f k x) :=
  price_fourierCoeffZ ((slice_lifts hf x).restrict _) (fun t _ => hp t) k

theorem lifts_modes (hf : Lifts f) : Lifts (Function.uncurry (mode f)) := by
  apply liftsOn_fourierCoeffZ (f := fun z t => f (t,z.2)) (k := Prod.fst)
  · exact (LiftsOn.id.snd.pair (.snd (.fst .id))).post hf
  · exact .fst .id

theorem lifts_mode (hf : Lifts f) (k) : Lifts (mode f k) :=
  ((LiftsOn.const k).pair .id).post (lifts_modes hf)

theorem lifts_mode_seq (hf : Lifts f) : LiftsSeq (mode f) :=
  (lifts_modes hf).restrict _

theorem mode_paint (ha : LiftsSeq a) (hb : Bounded s) (hs : Supported s a)
    {k} (hk : CartInt k) : mode (paint a) k = a k := by
  funext x
  apply fourierCoeffZ_synthZ (grid_slice ha x) _ hk
  obtain ⟨q,hq⟩ := hb
  refine ⟨q, fun j hj ne => hq j ?_ hj⟩
  by_contra h
  exact ne (congrFun (hs j hj h) x)

theorem band_paint (ha : LiftsSeq a) (hb : Bounded s) (hs : Supported s a) :
    Band s (paint a) := by
  refine ⟨?_, periodic_paint _, fun k hk ne =>
    (mode_paint ha hb hs hk).trans (hs k hk ne)⟩
  apply liftsOn_synthZ (g := fun z k => a k z.2) (x := Prod.fst)
  · exact ha.comp (LiftsOn.id.snd.pair (.snd (.fst .id))) (fun _ h => h.2)
  · obtain ⟨q,hq⟩ := hb
    refine ⟨q, fun z _ j hj ne => hq j ?_ hj⟩
    by_contra h
    exact ne (congrFun (hs j hj h) z.2)
  · exact .fst .id

theorem ext_mode (hf : Lifts f) (pf : Periodic f) (hg : Lifts g) (pg : Periodic g)
    (h : ∀ k, CartInt k → mode f k = mode g k) : f = g := by
  funext ⟨t,x⟩
  exact congrFun (fourierCoeffZ_inj (slice_lifts hf x) (pf x)
    (slice_lifts hg x) (pg x) (fun k hk => congrFun (h k hk) x)) t

theorem paint_mode_at {x : X} (hf : Lifts f) (pf : Periodic f) (hb : Bounded s)
    (hs : ∀ k, CartInt k → k ∉ s → mode f k x = 0) (t : Clock i) :
    paint (mode f) (t,x) = f (t,x) := by
  refine congrFun (synthZ_fourierCoeffZ (slice_lifts hf x) (pf x) ?_) t
  obtain ⟨q,hq⟩ := hb
  refine ⟨q, fun k hk ne => hq k ?_ hk⟩
  by_contra h
  exact ne (hs k hk h)

theorem paint_mode (hf : Band s f) (hb : Bounded s) : paint (mode f) = f := by
  funext ⟨t,x⟩
  exact paint_mode_at hf.lifts hf.periodic hb
    (fun k hk ne => congrFun (hf.spectrum k hk ne) x) t

theorem price_of_mode [PriceSMul KC B] [IntegrationTheory] [GenericTheory]
    {x : X} (hf : Lifts f) (pf : Periodic f) (hw : Weight s w)
    (hs : ∀ k, CartInt k → k ∉ s → mode f k x = 0)
    (hp : ∀ k ∈ s, CartInt k → Price p (mode f k x)) (t) :
    Price (p - w) (f (t,x)) := by
  rw [← paint_mode_at hf pf (weight_bounded hw) hs]
  exact price_paint (lifts_mode_seq hf) hw hs hp t

end

/-! ## Testing regularity on modes -/

omit [Reps X R] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [IsScalarTower K KC B] in
theorem mode_formula (f : Clock i × X → B) (k) :
    mode f k = fun x => ∫ᶻ t, waveZ (-k) t • f (t,x) ∂unitZ :=
  funext fun _ => fourierCoeffZ_apply _ _

theorem lifts_shadow {f : Clock i × X → B} (hf : Lifts f) (k : Clock i) (x : X) :
    Lifts (fun t => waveZ (-k) t • f (t,x)) :=
  lifts_action ((LiftsOn.const (-k)).pairZ .id).wave (slice_lifts hf x)

variable [Arcs X] {f : Clock i × X → B} {D : Set X}

theorem hol_mode [IntegrationTheory] (hf : Lifts f) (h : ∀ t, Hol (freeze f t) D) (k) :
    Hol (mode f k) D := by
  rw [mode_formula]
  apply hol_integralZ (μ := unitZ) (f := fun x t => waveZ (-k) t • f (t,x))
  · intro t _
    have hh := (h t).linear (((LinearMap.lsmul KC B) (waveZ (-k) t)).restrictScalars K)
    exact hh
  · exact fun x _ => (lifts_shadow hf k x).integrableZ _

theorem hol_of_hol_mode [FourierTheory] (hf : Lifts f) (pf : Periodic f)
    (h : ∀ k, CartInt k → Hol (mode f k) D) (t) : Hol (freeze f t) D := by
  intro g hg d
  have h' := arc_iff_fourierCoeffZ (fun s _ => slice_lifts hf (g s))
    (fun s _ => pf (g s))
  exact h'.mpr (fun k hk => h k hk hg d) t

variable [AddCommGroup X] [Prices X]

theorem band_of_uniform [PriceGroup X] [FourierTheory]
    (h : UniformZ w f) (pf : Periodic f) : Band {k | Price (-w) k} f := by
  refine ⟨h.lifts, pf, fun k hk ne => ?_⟩
  funext x
  have hz := h.fix_snd x
  by_contra d
  exact ne ((hol_iff_fourierCoeffZ hz.lifts (pf x)).mp hz.hol k hk d)

theorem uniform_of_band [FourierTheory] [ArcTheory]
    (h : Band {k | Price (-w) k} f)
    (hm : ∀ k, CartInt k → ∀ x, Hol (mode f k) (disc w x)) :
    UniformZ w f := by
  refine ⟨h.lifts, ?_⟩
  intro z
  rw [disc_prod]
  apply hol_prod
  · exact fun t _ => hol_of_hol_mode h.lifts h.periodic (fun k hk => hm k hk _) t
  · intro x _
    refine (hol_iff_fourierCoeffZ (slice_lifts h.lifts x) (h.periodic x)).mpr ?_ _
    intro k hk ne
    by_contra d
    exact ne (congrFun (h.spectrum k hk d) x)

variable [IntegrationTheory]

theorem uniform_mode [FourierTheory] (h : UniformZ w f) (k) : UniformZ w (mode f k) :=
  ⟨lifts_mode h.lifts _, fun x => hol_mode h.lifts (fun t => (h.fix_fst t).hol x) _⟩

/-! ## Commutation -/

variable [ArcTheory]

theorem difZ_mode [Module K X] [Cart X] {x : X}
    (hf : Lifts f) (h : ∀ t, Hol (freeze f t) (disc w x)) (k) (v : X) :
    difZ (mode f k) x v = mode (fun z => difZ (freeze f z.1) z.2 v) k x := by
  rw [mode_formula, mode_formula]
  let l (t) := ((LinearMap.lsmul KC B) (waveZ (-k) t)).restrictScalars K
  have hd := hasDifZ_integralZ_finite_hol (μ := unitZ) (f := fun y t => l t (f (t,y)))
    (fun t _ => (h t).linear (l t)) (fun y _ => (lifts_shadow hf k y).restrict _)
    (.disc w x) v
  refine hd.difZ.trans (integralZ_congr' (fun t _ => ?_))
  have e := ((h t).atZ (.disc w x)).difZ_linear (l t) v
  exact e

theorem mode_dx {f : Clock i × K4 → B} (h : UniformZ w f) (j k) :
    mode (dx j f) k = fun x => difZ (mode f k) x (Pi.single j 1) :=
  funext fun x =>
    (difZ_mode h.lifts (fun t => (h.fix_fst t).hol x) _ _).symm

open Raw.Passport
variable [ElemTheory]

omit [ArcTheory] [IntegrationTheory] in
theorem wave_uniform {k : Clock i} (hk : Price (-w) k) :
    UniformZ w (fun z : Clock i × K4 => waveZ k z.1) := by
  refine ⟨((LiftsOn.const k).pairZ (.fst .id)).wave, fun z => ?_⟩
  refine (hol_wave (pairZ k z.1)).comp (Hol.id.fst.linear (pairZLinear k)) ?_
  intro y hy
  rw [disc_prod] at hy
  simp only [mem_disc, ← pairZ_sub_right]
  simpa using hk.pairZ_high (mem_disc.mp hy.1)

variable [GenericTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory]

omit [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] [IsScalarTower K KC B] in
theorem mode_wire {P : MF → K4 → B}
    (hp : Wire P) (hl : EE.Spot.LocalLinear P)
    {Y : MP i} (hY : UniformZ w Y) (k) :
    mode (run P Y) k = P (mode Y k) := by
  obtain ⟨p,pr⟩ := exists_price (-k)
  have hw := wave_uniform (w := max w (-p)) (pr.mono (neg_le.mp (le_max_right ..)))
  let F := fun z => waveZ (-k) z.1 • Y z
  have hf : UniformZ _ F := hw.smul (hY.mono' (le_max_left ..))
  rw [mode_formula Y]
  change _ = P (Clock.mean F)
  rw [← hp hf, mode_formula]
  funext x
  apply integralZ_congr'
  intro t _
  exact (hl.smul _ (nice_of_uniform (hY.fix_fst t) x)).symm

theorem mode_lin {Y : MP i} (hY : UniformZ w Y) (Λ g k) :
    mode (lin Λ g Y) k = L Λ g (mode Y k) := by
  have e := mode_wire (L_wire Λ g) (L_linear Λ g) hY k
  exact e

theorem mode_divergence {F : MP i} (h : UniformZ w F) (g k) :
    mode (divergence g F) k = Raw.div g (mode F k) := by
  have e := mode_wire (div_wire g) (div_linear g) h k
  exact e

end Weigh

/-! ## Assembly -/

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

theorem provideClockTheory [ArcTheory] [IntegrationTheory] [GenericTheory]
    [ElemTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory] [FourierTheory] :
    ClockTheory where
  weight_bounded := Weigh.weight_bounded
  weight_empty := Weigh.weight_empty
  weight_union := Weigh.weight_union
  weight_box := Weigh.weight_box
  weight_image := Weigh.weight_image
  lifts_modes := Weigh.lifts_modes
  lifts_mode := Weigh.lifts_mode
  lifts_mode_seq := Weigh.lifts_mode_seq
  lifts_seq := Weigh.lifts_seq
  price_mode := Weigh.price_mode
  price_paint := Weigh.price_paint
  price_of_mode := Weigh.price_of_mode
  band_paint := Weigh.band_paint
  mode_paint := Weigh.mode_paint
  paint_mode := Weigh.paint_mode
  ext_mode := Weigh.ext_mode
  uniform_mode := Weigh.uniform_mode
  band_of_uniform := Weigh.band_of_uniform
  uniform_of_band := Weigh.uniform_of_band
  hol_mode := Weigh.hol_mode
  difZ_mode := Weigh.difZ_mode
  mode_dx := Weigh.mode_dx
  mode_lin := Weigh.mode_lin
  mode_divergence := Weigh.mode_divergence
  hol_mode_iff h pf := ⟨Weigh.hol_of_hol_mode h pf, fun hh k _ => Weigh.hol_mode h hh k⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.provideClockTheory

section
namespace Axis

open ZoomCalc Clock Raw

namespace OnAir

variable [Zoom] {i : Type} [Finite i]

/-! ## Operators by modes -/

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

theorem kernel_localOp {b : Clock i → K4 → KM → KM}
    (hb : LiftsOn (fun z : Clock i × K4 × KM => b z.1 z.2.1 z.2.2)
      (Prod.fst ⁻¹' lattice i)) (h : ∀ k, CartInt k → ∀ x, IsLinearMap KC (b k x)) :
    (Kernel.localOp b).Good where
  linear k hk :=
    ⟨fun _ _ => funext fun x => (h k hk x).map_add ..,
     fun _ _ => funext fun x => (h k hk x).map_smul ..⟩
  lifts hf := hb.comp (.pair (.fst .id) (.pair (.snd .id) hf)) (fun _ hx => hx)

theorem kernel_path [IntegrationTheory] [GenericTheory]
    {move : Clock i → K4 → K → K4} {b : Clock i → K4 → K → KM → KM}
    (hmv : LiftsOn (fun z : Clock i × K4 × K => move z.1 z.2.1 z.2.2)
      (Prod.fst ⁻¹' lattice i))
    (hb : LiftsOn (fun z : Clock i × K4 × K × KM => b z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Prod.fst ⁻¹' lattice i))
    (h : ∀ k, CartInt k → ∀ x t, IsLinearMap KC (b k x t)) :
    (Kernel.path move b).Good where
  linear k hk := by
    constructor
    · intro f g
      funext x
      rw [Pi.add_apply, Kernel.path, Kernel.path, Kernel.path, ← integralZ_add]
      exact integralZ_congr' fun t _ => (h k hk x t).map_add ..
    · intro a f
      funext x
      rw [Pi.smul_apply, Kernel.path, Kernel.path]
      simp only [Pi.smul_apply, (h _ hk _ _).map_smul]
      exact (map_integralZ _ _ (((LinearMap.lsmul KC KM) a).restrictScalars K)).symm
  lifts hf := by
    apply LiftsOn.integralZ_finite
    refine hb.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id))
      (.pair (.snd .id) ?_))) (fun _ hx => hx.1)
    exact hf.comp (.pair (.fst (.fst .id)) (hmv.comp (.pair (.fst (.fst .id))
      (.pair (.snd (.fst .id)) (.snd .id))) (fun _ hx => hx.1))) (fun _ hx => hx.1)

variable {m : Plan i} {u : Kernel i} {k : Clock i} {f f' y : MP i}
  {g : MF} {h : Horn i} {w : Window}

theorem supported (hu : m.Safe u) (hf : m.Basic f) :
    Supported m.range (fun k => u k (mode f k)) := by
  intro k hk ne
  dsimp only
  rw [hf.spectrum k hk ne]
  exact (hu.linear k hk).map_zero

section
variable [ClockTheory]

theorem good_safe (hu : u.Good) : m.Safe u where
  linear := hu.linear
  lifts hf := hu.lifts (lifts_mode_seq hf.lifts)

theorem band_play (hb : Bounded m.range) (hu : m.Safe u) (hf : m.Basic f) :
    Band m.range (u.play f) :=
  band_paint (hu.lifts hf) hb (supported hu hf)

theorem mode_play (hb : Bounded m.range) (hu : m.Safe u) (hf : m.Basic f)
    (hk : CartInt k) : mode (u.play f) k = u k (mode f k) :=
  mode_paint (hu.lifts hf) hb (supported hu hf) hk

end

/-! ## Admissions -/

open Filter

theorem fineM_basic (hf : m.FineM f) : m.Basic f where
  toBand := band_matrix.mpr (fun a b => (hf a b).band)
  face k hk x hx := by
    have H : ∀ᶠ y in nhdsZ x, ∀ a b, mode (fun z => f z a b) k y = 0 :=
      eventually_all.mpr fun a => eventually_all.mpr fun b => (hf a b).face k hk x hx
    exact H.mono fun y hy => Matrix.ext fun a b => (mode_entry f k y a b).trans (hy a b)

theorem fineM_regular (hf : m.FineM f) : ∃ t, UniformZ t f := by
  suffices ∀ᶠ t in atTop, ∀ a b, UniformZ t (fun z => f z a b) by
    obtain ⟨t,ht⟩ := this.exists
    exact ⟨_, .matrix ht⟩
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  obtain ⟨t,ht⟩ := (hf a b).regular
  exact (eventually_ge_atTop t).mono fun _ => ht.mono'

theorem softM (hf : m.FineM f) (hk : m.Has k) (hw : w ∈ m.windows k) :
    w.SoftM (mode f k) := by
  intro a b
  simp only [mode_entry]
  exact (hf a b).soft k hk w hw

section

variable {a b : Clock i × K4 → KC}

theorem fine_zero (hc : m.Calibrated h) : m.Fine 0 where
  band := band_zero
  face _ _ := by rw [mode_zero]; exact .zero
  regular := ⟨0, .const _⟩
  soft _ _ w _ := by
    rw [mode_zero]
    intro z _
    simp only [Pi.zero_apply, mul_zero]
    exact .const _
  extra := hc.extra_zero

theorem fine_sub (hc : m.Calibrated h) (ha : m.Fine a) (hb : m.Fine b) :
    m.Fine (a - b) where
  band := ha.band.sub hb.band
  face k hk := by rw [mode_sub]; exact (ha.face k hk).sub (hb.face k hk)
  regular := by
    obtain ⟨r,hr⟩ := ha.regular
    obtain ⟨s,hs⟩ := hb.regular
    exact ⟨max r s, (hr.mono' (le_max_left ..)).sub' (hs.mono' (le_max_right ..))⟩
  soft k hk w hw := by
    rw [mode_sub]
    intro z hz
    simp only [Pi.sub_apply, mul_sub]
    exact (ha.soft k hk w hw z hz).sub (hb.soft k hk w hw z hz)
  extra := hc.extra_sub ha hb

theorem fineM_zero (hc : m.Calibrated h) : m.FineM 0 := fun _ _ => fine_zero hc

theorem fineM_sub (hc : m.Calibrated h) (hf : m.FineM f) (hf' : m.FineM f') :
    m.FineM (f - f') := fun a b => fine_sub hc (hf a b) (hf' a b)

/-- Rescaling preserves the basic band/face conditions. -/
theorem band_smul {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module KC B] [IsScalarTower K KC B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {g : Clock i × K4 → B} (hg : Band m.range g)
    (hf : ∀ k, m.Has k → m.OnFace k (mode g k)) (c : KC) :
    Band m.range (c • g) ∧ ∀ k, m.Has k → m.OnFace k (mode (c • g) k) := by
  refine ⟨⟨Weigh.lifts_action (.const c) hg.lifts, ?_, ?_⟩, ?_⟩
  · exact fun x t k hk => congrArg (c • ·) (hg.periodic x t k hk)
  · intro k hk ne
    rw [mode_smul, Pi.smul_apply, hg.spectrum k hk ne, smul_zero]
  · intro k hk x hx
    refine (hf k hk x hx).mono (fun y hy => ?_)
    rw [Set.mem_ofPred_eq] at hy ⊢
    rw [mode_smul, Pi.smul_apply, Pi.smul_apply, hy, smul_zero]

theorem basic_smul (hf : m.Basic f) (c : KC) : m.Basic (c • f) :=
  let ⟨hb,hs⟩ := band_smul hf.toBand hf.face c
  ⟨hb,hs⟩

theorem fine_smul (he : ∀ f, m.Fine f → ∀ c : KC, m.extra (c • f))
    (ha : m.Fine a) (c : KC) : m.Fine (c • a) := by
  obtain ⟨hb,hs⟩ := band_smul ha.band ha.face c
  obtain ⟨r,hr⟩ := ha.regular
  refine ⟨hb, hs, ⟨_, (UniformZ.const c).smul hr⟩, ?_, he a ha c⟩
  intro k hk w hw z hz
  simp only [mode_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact (Hol.const c).mul (ha.soft k hk w hw z hz)

end

theorem sliced_smul (hf : m.Sliced f) (c : KC) : m.Sliced (c • f) := by
  intro k hk w hw z hz
  rw [mode_smul, Pi.smul_apply, w.lin_Y.map_smul, Pi.smul_apply]
  exact (hf k hk w hw z hz).smul c

open scoped Matrix

theorem sliced_limit [ClockTheory] {yn : ℕ → MP i}
    (hn : ∀ n, Lifts (yn n)) (hy : Lifts y) (hs : ∀ n, m.Sliced (yn n)) (hl : Convs yn y) :
    m.Sliced y := by
  have hm : LimZ atTop (fun n => mode (yn n)) (mode y) := convs_modes hn hy hl
  intro k hk w hw z hz
  have hY : LimZ atTop (fun n => w.Y (mode (yn n) k) z) (w.Y (mode y k) z) := by
    unfold Window.Y Window.metric
    exact .smul (.const _) (.smul (.const _) (.mul (.mul (.const _) ((hm.apply k).apply _))
      (.const _)))
  constructor
  · have e := hY.linear (Matrix.transposeLinearEquiv _ _ K _).toLinearMap
    exact (e.congr (.of_forall fun n => (hs n k hk w hw z hz).1)).uniq hY
  · have e := hY.linear ((Matrix.mulVecBilin K K).flip (w.v z))
    exact (e.congr (.of_forall fun n => (hs n k hk w hw z hz).2)).uniq (.const _)

/-! ## Slices and responses -/

theorem y_symm (hw : w.Good) {a : MF} (hs : w.Sliced a)
    {z} (hz : z ∈ w.S) : (a (w.chart z)).IsSymm := by
  have he := (hs z hz).1.eq
  simp only [Window.Y, Window.metric, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← mul_assoc] at he
  have he := smul_right_injective _ hw.scale
    (smul_right_injective _ (inv_ne_zero (hw.e z hz)) he)
  have hj := isUnit_iff_ne_zero.mpr (hw.jac_good z hz)
  have hi := (Matrix.isUnit_iff_isUnit_det (w.jac z)).mpr hj
  have hit := (Matrix.isUnit_iff_isUnit_det (w.jac z)ᵀ).mpr (by rwa [Matrix.det_transpose])
  exact hit.mul_right_inj.mp (hi.mul_left_inj.mp he)

theorem mode_symm (hc : m.Calibrated h) (hy : m.Basic y)
    (hs : m.Sliced y) (hk : CartInt k) (x) : (mode y k x).IsSymm := by
  by_cases hx : k ∈ m.here x
  · obtain ⟨w,hw,z,hz,rfl⟩ := hc.cover k hx.1 x hx.2
    exact y_symm (hc.good k hx.1 w hw) (hs k hx.1 w hw) hz
  rw [hy.away hk hx]
  exact Matrix.isSymm_zero

theorem sliced_symm [ClockTheory] (hc : m.Calibrated h) (hy : m.Basic y)
    (hs : m.Sliced y) (z) : (y z).IsSymm := by
  rw [← paint_mode hy.toBand hc.bounded]
  exact isSymm_paint (fun _ hk => mode_symm hc hy hs hk) _

theorem linear_C (hc : m.Calibrated h) : IsLinearMap KC h.ops.C :=
  Kernel.play_linear hc.C_safe.linear

theorem linear_T (hc : m.Calibrated h) : IsLinearMap KC h.ops.T :=
  Kernel.play_linear hc.T_safe.linear

theorem linear (hc : m.Calibrated h) : h.ops.IsLinear m.zone where
  zeroY := ⟨fineM_zero hc, .zero⟩
  zeroF := Plan.Basic.zero
  subY a b := ⟨fineM_sub hc a.1 b.1, a.2.sub b.2⟩
  subF := Plan.Basic.sub
  C_sub _ _ := (linear_C hc).map_sub ..
  T_sub _ _ := (linear_T hc).map_sub ..

section
variable [ClockTheory]

theorem reply (hc : m.Calibrated h) (hy : m.Basic y) (hf : m.Basic f)
    (hk : m.Has k) :
    let a := mode (h.ops.C y - h.ops.T f) k
    m.OnFace k a ∧
    ∀ w ∈ m.windows k, w.Answers (mode y k) (mode f k) a := by
  have h1 : mode (h.ops.C y) k = _ := mode_play hc.bounded hc.C_safe hy hk.int
  have h2 : mode (h.ops.T f) k = _ := mode_play hc.bounded hc.T_safe hf hk.int
  simp only [mode_sub, Pi.sub_apply, h1, h2]
  have y1 := hy.face k hk
  have y2 := lifts_mode hy.lifts k
  have f1 := hf.face k hk
  have f2 := lifts_mode hf.lifts k
  exact ⟨(hc.respects k hk y1 y2).1.sub (hc.respects k hk f1 f2).2,
    hc.answers k hk y1 y2 f1 f2⟩

variable [Booster]

theorem response (hc : m.Calibrated h) (hy : m.Basic y) (hf : m.Basic f) :
    m.Basic (h.ops.C y - h.ops.T f) ∧ m.Sliced (h.ops.C y - h.ops.T f) := by
  refine ⟨⟨?_, fun _ hk => (reply hc hy hf hk).1⟩, fun k hk w hw =>
    Booster.sliced (hc.good k hk w hw) ((reply hc hy hf hk).2 w hw)⟩
  exact (band_play hc.bounded hc.C_safe hy).sub (band_play hc.bounded hc.T_safe hf)

theorem C_response (hc : m.Calibrated h) (hy : m.Basic y) :
    m.Basic (h.ops.C y) ∧ m.Sliced (h.ops.C y) := by
  simpa only [(linear_T hc).map_zero, sub_zero] using response hc hy .zero

theorem T_response (hc : m.Calibrated h) (hf : m.Basic f) :
    m.Basic (h.ops.T f) ∧ m.Sliced (h.ops.T f) := by
  simpa only [(linear_C hc).map_zero, (linear_T hc).map_neg, zero_sub, neg_neg]
    using response hc .zero hf.neg

end

/-! ## Linear curvature preserves admission -/

theorem bg (hg : m.Background g) : Regular g where
  regular := hg.regular
  symm := hg.symm
  det x h := (hg.negative x).ne (by simp [h])

def liftRel (i : Type) : EE.Rel KC (Clock i × K4 → KC) where
  r _ _ f := Lifts f
  mono h _ := h
  add := LiftsOn.add
  mul := LiftsOn.mul
  neg := LiftsOn.neg
  zero := LiftsOn.const _
  one := LiftsOn.const _
  half := LiftsOn.const _

omit [Finite i] in
theorem lift_mat {a : MP i} (ha : Lifts a) : (liftRel i).mat_pi 0 (0 : KM) a :=
  fun i j => ha.entry i j

open Raw.Passport

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [Cal.ZoomTheory]

theorem lifts_lin (hg : m.Background g) {r} (hy : UniformZ r y) (Λ) :
    Lifts (lin Λ g y) := by
  obtain ⟨s,hs⟩ := hg.regular
  let a : MP i := fun z => g z.2
  have ha : UniformZ s a := by
    refine hs.comp (f := Prod.snd) (.snd .id) (fun x z hz => ?_)
    rw [disc_prod] at hz
    exact hz.2
  have hi : Lifts (fun z => (a z)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (ha.det.lifts.inv fun _ _ => (bg hg).det _).smul ha.adjugate.lifts
  have hv : Lifts (fun z : Clock i × K4 => vol g z.2) :=
    ha.det.lifts.neg.csqrt fun z _ => by simpa using hg.negative z.2
  have h := (liftRel i).linDensity_pi (Λ := 0) (μ := 0)
    (Λ' := fun _ => Λ) (μ' := fun z => vol g z.2)
    (dg := 0) (ddg := 0) (dh := 0) (ddh := 0)
    (dg' := run EE.Spot.dm a) (ddg' := run EE.Spot.ddm a)
    (dh' := run EE.Spot.dm y) (ddh' := run EE.Spot.ddm y)
    (LiftsOn.const _) hv (lift_mat ha.lifts) (lift_mat hi)
    (fun j => lift_mat ((dm_uniform ha).lifts.apply j))
    (fun j k => lift_mat (((ddm_uniform ha).lifts.apply j).apply k))
    (lift_mat hy.lifts)
    (fun j => lift_mat ((dm_uniform hy).lifts.apply j))
    (fun j k => lift_mat (((ddm_uniform hy).lifts.apply j).apply k))
  exact .matrix fun j k => h j k

theorem basic_lin [ClockTheory] (hy : m.Basic y) {r} (hu : UniformZ r y)
    (hg : m.Background g) (Λ) : m.Basic (lin Λ g y) where
  lifts := lifts_lin hg hu Λ
  periodic := hy.periodic.lin Λ g
  spectrum k hk ne := by
    rw [mode_lin hu, hy.spectrum k hk ne]
    exact L_zero Λ g
  face k hk := by
    rw [mode_lin hu]
    intro x hx
    obtain ⟨p,hp⟩ := hy.face k hk x hx
    refine ⟨p, fun z hz => ?_⟩
    have e : mode y k =ᶠ[Cal.hood z] 0 := by
      rw [Cal.hood_zoom]
      exact ⟨p, (disc_subset hz).trans hp⟩
    rw [Set.mem_ofPred_eq]
    exact ((L_linear Λ g).congr (nice_of_uniform (uniform_mode hu k) z) e).trans
      (congrFun (L_zero Λ g) z)

end

/-! ## Local contraction

Fix a stable region. Mode-by-mode calibration uses the windows *in that region*
(the plan might provide other windows, but those costs needn't fit the current
budget). To return to ordinary price we only pay entropy of modes that can
actually appear at the point in question, by the face condition.

We also justify that adding an expensive error to extend the weight to a
global valuation-like predicate is harmless: on basic admissions the error
is itself basic, so its price transfers into the window weights.
-/

variable {U : Set K4} {r : Region i} {c ε p q : ℝ}
open Plan (ReadsWeight)

theorem wt_error (hp : Above U (p + 300*c) y) : m.wtOn U r c p y :=
  ⟨0, .zero, fun _ _ _ _ => by rw [mode_zero]; exact .zero, by rwa [sub_zero]⟩

theorem wt_reads (hy : m.Basic y) (hw : ReadsWeight r (p + 110*c) y) :
    m.wtOn U r c p y :=
  ⟨y, hy, hw, by rw [sub_self]; exact .zero⟩

theorem wt_mono (hy : m.wtOn U r c p y) (hp : q ≤ p) : m.wtOn U r c q y := by
  obtain ⟨x,hx,hr,he⟩ := hy
  exact ⟨x, hx, fun k w D h => (hr k w D h).mono (by gcongr), he.mono (by gcongr)⟩

theorem reads_add (hf : ReadsWeight r p f) (hy : ReadsWeight r p y) :
    ReadsWeight r p (f+y) := by
  intro k w D h
  rw [mode_add]
  exact (hf k w D h).add (hy k w D h)

theorem wt_add (hf : m.wtOn U r c p f) (hy : m.wtOn U r c p y) : m.wtOn U r c p (f+y) := by
  obtain ⟨a,ha,ra,ea⟩ := hf
  obtain ⟨b,hb,rb,eb⟩ := hy
  refine ⟨_, ha.add hb, reads_add ra rb, ?_⟩
  rw [add_sub_add_comm]
  exact ea.add eb

theorem wt_neg (hy : m.wtOn U r c p y) : m.wtOn U r c p (-y) := by
  obtain ⟨x,hx,hr,he⟩ := hy
  refine ⟨_, hx.neg, ?_, ?_⟩
  · intro k w D h
    rw [mode_neg]
    exact (hr k w D h).neg
  · rw [← neg_sub' y x]
    exact he.neg

variable [ClockTheory]

theorem via_entropy (hf : m.Basic f)
    (entropy : ∀ x ∈ U, Weight (m.here x) c)
    (hp : ∀ x ∈ U, ∀ k ∈ m.here x, Price (p+c) (mode f k x)) :
    Above U p f := by
  rintro ⟨t,x⟩ hx
  rw [← add_sub_cancel_right p c]
  exact price_of_mode hf.lifts hf.periodic (entropy x hx) (fun _ => hf.away)
    (fun k hk _ => hp x hx k hk) t

variable [Booster]

section
variable (hc : m.Calibrated h) (hs : m.Stable U r c ε)
include hc hs

omit [ClockTheory] [Booster] in
theorem good {D} (hr : r k w D) : w.Good :=
  hc.good k (hs.has _ _ _ hr) w (hs.window _ _ _ hr)

omit hc [Booster] in
theorem in_price (hf : m.Basic f) (hp : Above U (p + 300*c) f)
    {D} (hr : r k w D) :
    PriceOn D (p + 110*c + 100*c) (fun z => mode f k (w.chart z)) :=
  fun _ hz => (priceOn_mode hf.lifts hp k _ (hs.maps _ _ _ hr hz)).mono
    (by linarith only [hs.cost])

theorem wtOn_iff (hy : m.Basic y) :
    m.wtOn U r c p y ↔ ReadsWeight r (p + 110*c) y := by
  refine ⟨?_, wt_reads hy⟩
  rintro ⟨x,hx,rw,he⟩
  rw [← sub_add_cancel y x]
  refine reads_add ?_ rw
  intro k w D hr
  exact Booster.weight_in (good hc hs hr) (hs.bounds _ _ _ hr) (hs.subset _ _ _ hr)
    (in_price hs (hy.sub hx) he hr)

theorem wt_pay (hy : m.wtOn U r c p y) : Above U p y := by
  obtain ⟨x,hx,rw,he⟩ := hy
  rw [← sub_add_cancel y x]
  refine (he.mono (by linarith only [hs.cost])).add (via_entropy hx hs.entropy ?_)
  intro z hz k hk
  obtain ⟨w,D,hr,u,hu,rfl⟩ := hs.cover z hz k hk
  exact (Booster.weight_out (good hc hs hr) (hs.bounds _ _ _ hr) (hs.subset _ _ _ hr)
    (rw k w D hr) u hu).mono (by linarith only [hs.cost])

theorem wt_T (hf : m.Basic f) (hp : Above U (p + 300*c) f) :
    m.wtOn U r c p (h.ops.T f) := by
  apply wt_reads (T_response hc hf).1
  intro k w D hr
  have ans := (reply hc Plan.Basic.zero hf (hs.has _ _ _ hr)).2 w (hs.window _ _ _ hr)
  rw [mode_zero, (linear_C hc).map_zero, zero_sub, mode_neg] at ans
  have hgood := good hc hs hr
  have hsub := hs.subset _ _ _ hr
  rw [← neg_neg (mode _ _)]
  exact (Booster.bound hgood hsub (hs.closed _ _ _ hr) ans (lifts_mode hf.lifts k)
    (Booster.price_F hgood (hs.bounds _ _ _ hr) hsub (in_price hs hf hp hr))).neg

end

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [Cal.ZoomTheory]

theorem wt_contract (hc : m.Calibrated h) (hs : m.Stable U r c ε)
    {Λ} (hΛ : Λ ∈ m.Λ) (hg : m.Background g)
    (hf : m.FineM y) (hsl : m.Sliced y) (hp : m.wtOn U r c p y) :
    m.wtOn U r c (p + ε) (h.ops.C y - h.ops.T (lin Λ g y)) := by
  have hy := fineM_basic hf
  obtain ⟨t,hu⟩ := fineM_regular hf
  have hl := basic_lin hy hu hg Λ
  have rw := (wtOn_iff hc hs hy).mp hp
  apply wt_reads (response hc hy hl).1
  intro k w D hr
  have hk := hs.has _ _ _ hr
  have hw := hs.window _ _ _ hr
  have ans := (reply hc hy hl hk).2 w hw
  have lift := lifts_mode hl.lifts k
  rw [mode_lin hu] at ans lift
  have step := Booster.contract (good hc hs hr) (bg hg) (hg.fits k hk w hw Λ hΛ)
    (hs.subset _ _ _ hr) (hs.wide _ _ _ hr) (hs.closed _ _ _ hr)
    ans lift (uniform_mode hu k) (mode_symm hc hy hsl hk.int)
    (softM hf hk hw) (hsl k hk w hw)
    (rw k w D hr) (hs.tracks hf hsl rw k w D hr)
  exact step.mono (by linarith only [hs.fee _ _ _ hr])

theorem contractsOn (hc : m.Calibrated h) (hs : m.Stable U r c ε) (Λ) (hΛ : Λ ∈ m.Λ) :
    h.ops.ContractsOn m.zone Λ U (300*c) ε (m.wtOn U r c) where
  linear := linear hc
  cost_nonneg := mul_nonneg (by norm_num) hs.cost
  gain_pos := hs.gain
  mono := wt_mono
  add := wt_add
  sub a b := by rw [sub_eq_add_neg]; exact wt_add a (wt_neg b)
  of_pay := wt_error
  pay := wt_pay hc hs
  sane hg hy :=
    let ⟨_,hu⟩ := fineM_regular hy.1
    basic_lin (fineM_basic hy.1) hu hg Λ
  T := wt_T hc hs
  contract hg hy := wt_contract hc hs hΛ hg hy.1 hy.2

end

/-! ## Recovery by tested components

Now we need no movement closure. The fixed-point identity gives the
test on each suitable window by the calibration formula. Even if we
only have approximate tests directly, the window estimate (using stripped
rates) recovers the entire mode; we can then use entropy to sum.
-/

variable {seed : MP i}

/-! ### Local tests from an exact fixed point -/

omit [Booster] [ClockTheory] in
theorem eq_modes (he : y = seed + h.ops.C y - h.ops.T f) (k) :
    mode y k = mode seed k + mode (h.ops.C y - h.ops.T f) k := by
  rw [add_sub_assoc] at he
  rw [← Pi.add_apply, ← mode_add, ← he]

theorem tested_zero (hc : m.Calibrated h)
    (hy : m.Basic y) (hf : m.Basic f) (hs : m.Sliced y)
    (he : y = seed + h.ops.C y - h.ops.T f)
    (hk : m.Has k) (hw : w ∈ m.windows k) {z} (hz : z ∈ w.S)
    (hclear : w.Clear z (mode seed k)) : w.tested (mode f k) z = 0 :=
  Booster.tested_zero (hc.good k hk w hw) ((reply hc hy hf hk).2 w hw)
    (hs k hk w hw) (lifts_mode hf.lifts k) (eq_modes he k) hz hclear

theorem tested_of_pale (hc : m.Calibrated h)
    (hy : m.Basic y) (hf : m.Basic f) (hs : m.Sliced y)
    (he : y = seed + h.ops.C y - h.ops.T f)
    (hp : m.Pale U c seed f p) : m.Tested U c f p where
  cost := hp.cost
  entropy := hp.entropy
  cover x hx k hk ne := by
    obtain ⟨w,hw,b,D,s,d,a,e,t⟩ := hp.cover x hx k hk ne
    exact ⟨w,hw,b,D,s,d,a,e, fun z hz nz =>
      Booster.tested_small (hc.good k hk.1 w hw) ((reply hc hy hf hk.1).2 w hw)
        (hs k hk.1 w hw) (lifts_mode hf.lifts k) (eq_modes he k) (s hz) (t z hz nz)⟩

omit [ClockTheory] [Booster] in
theorem tested_vanish (w : Window) {z} {a : MF} (h : a (w.chart z) = 0) :
    w.tested a z = 0 := by
  rw [Window.tested, Window.F, h, mul_zero, zero_mul, smul_zero]
  exact (SW.lin_test _ _).map_zero

variable [ArcTheory] [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [Cal.ZoomTheory]

theorem recover_tested (hc : m.Calibrated h)
    (hg : m.Background g) (hf : m.FineM f) (hs : ∀ z, (f z).IsSymm)
    (rough : ∃ q, Above U q f)
    (ht : m.Tested U c f p) (hd : Above U p (divergence g f)) :
    Above U (p - 300*c) f := by
  obtain ⟨_,hu⟩ := fineM_regular hf
  obtain ⟨_,hg'⟩ := hg.regular
  have ld := lifts_div hu hg' (bg hg).det
  obtain ⟨q,hq⟩ := rough
  have hb := fineM_basic hf
  apply via_entropy hb ht.entropy
  intro x hx k hk
  by_cases ne : mode f k x = 0
  · rw [ne]
    exact .zero
  obtain ⟨w,hw,hbnd,D,hsub,hmap,hwide,⟨z,hz,rfl⟩,hp⟩ := ht.cover x hx k hk ne
  obtain ⟨Λ,hΛ⟩ := hc.nonempty
  have tp : PriceOn D p (w.tested (mode f k)) := by
    intro u hDu
    by_cases e : mode f k (w.chart u) = 0
    · rw [tested_vanish w e]
      exact .zero
    exact hp u hDu e
  have dp : PriceOn D p (fun z => Raw.div g (mode f k) (w.chart z)) := by
    rw [← mode_divergence hu]
    exact fun _ hz' => priceOn_mode ld hd k _ (hmap hz')
  exact (Booster.recover (hc.good k hk.1 w hw) (bg hg) (hg.fits k hk.1 w hw Λ hΛ)
    hbnd hsub hwide (uniform_mode hu k) (isSymm_mode hs k) (softM hf hk.1 hw)
    ⟨q, fun _ hz' => priceOn_mode hb.lifts hq k _ (hmap hz')⟩ tp dp z hz).mono
    (by linarith only [ht.cost])

theorem recover_pale (hc : m.Calibrated h) (hg : m.Background g) (hy : m.Basic y)
    (hf : m.FineM f) (hsl : m.Sliced y) (hs : ∀ z, (f z).IsSymm)
    (rough : ∃ q, Above U q f)
    (he : y = seed + h.ops.C y - h.ops.T f) {p}
    (hp : m.Pale U c seed f p) (hd : Above U p (divergence g f)) :
    Above U (p - 300*c) f :=
  recover_tested hc hg hf hs rough
    (tested_of_pale hc hy (fineM_basic hf) hsl he hp) hd

end OnAir

theorem provideTheory [ClockTheory] [Booster] [ArcTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] [Cal.ZoomTheory] : Theory where
  kernel_localOp := OnAir.kernel_localOp
  kernel_path := OnAir.kernel_path
  good_safe := OnAir.good_safe
  band_play hb _ hu _ hf := OnAir.band_play hb hu hf
  mode_play hb _ hu _ hf _ hk := OnAir.mode_play hb hu hf hk
  fineM_basic := OnAir.fineM_basic
  fineM_regular := OnAir.fineM_regular
  fineM_zero := OnAir.fineM_zero
  fineM_sub hc _ _ hf hg := OnAir.fineM_sub hc hf hg
  basic_smul := OnAir.basic_smul
  fine_smul he _ hf := OnAir.fine_smul he hf
  sliced_smul := OnAir.sliced_smul
  sliced_limit := OnAir.sliced_limit
  basic_lin hy _ hu _ hg := OnAir.basic_lin hy hu hg
  sliced_symm hc _ hy := OnAir.sliced_symm hc hy
  T_response hc _ hf := OnAir.T_response hc hf
  C_response hc _ hy := OnAir.C_response hc hy
  linear := OnAir.linear
  contractsOn hc _ _ _ _ hs := OnAir.contractsOn hc hs
  wtOn_iff hc _ _ _ _ hs _ _ hy := OnAir.wtOn_iff hc hs hy
  tested_zero hc _ _ _ hy hf hs he _ hk _ hw := OnAir.tested_zero hc hy hf hs he hk hw
  recover_pale hc _ _ _ _ _ _ hg := OnAir.recover_pale hc hg
  recover_tested hc _ _ _ _ hg hf hs hq _ ht := OnAir.recover_tested hc hg hf hs hq ht
  contracts hc _ _ hs Λ hΛ := Ops.contractsOn_univ_iff.mp (OnAir.contractsOn hc hs Λ hΛ)
  recover hc _ _ _ _ _ _ hg hy hf hsl hs rough he hclear _ hd :=
    OnAir.recover_pale hc hg hy hf hsl hs rough he (hclear.pale _) hd

end Axis
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Axis.provideTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
