module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandSlowBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Shape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Paying for an extra harmonic

Nonarchimedean analogue of the mask factorization for the cutting operation
(F.D10, cutoff control). This is used to design the actual launches, meeting
the budgets on visible legs and giving an exact full-product identity in the
mask variable. Only one player needs to know the message (or its frequency
coefficient, when combined with a pocket letter). The other waves can be
launched ahead of time at fixed, potentially high frequencies.

In this setting we can use hard satellite localization, not estimates on
decaying tails. We use a plateau `fringe` from smooth transitions, equal to
one on the support after synthesis, to give unmarked payers their own (weak)
satellite localization. Multiplying the plateau against the message then
leaves the message unchanged. Localizing those payers is important to
keep labels everywhere subject to an appropriate satellite condition, via a
twisted slow-shift test, without requiring that all the tags be
visible. (This takes the place of assigning weights.) We use some slack between
the strong and weak widths.

The coefficients of the plateau are `nib`. In `nib_strip` we assemble one
Fourier factor for each tag (here an arbitrary finite index set), all plateau
copies except a single message; integrating the tag modes with prescribed
total exactly recovers that message at the total mode. `Paint` is this scheme
with the tags assigned to their actual owners and the pool phase paid.
Additionally we make all players use only bounded tag frequencies by veiling
even visible off-owner digits with a sufficiently wide taper. Exact reading is
in `Paint.read`, the test for slow shifts in `Paint.slide`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

variable [Zoom] {ι : Type} [Fintype ι]

lemma lifts_prod {A R : Type} [Reps A R] {s : Set A} (f : A → ι → KC)
    (h : ∀ i, LiftsOn (fun x => f x i) s) :
    LiftsOn (fun x => ∏ i, f x i) s := by
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction with
  | empty => simpa using (LiftsOn.const (1 : KC) (U := s))
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

section
variable [IntegrationTheory]

lemma grid_pi_int {g : ι → K → KC} (hg : ∀ i, IntegrableZ (g i) gridZ) :
    IntegrableZ (fun k : ι → K => ∏ i, g i (k i)) gridZ := by
  apply (lifts_prod _ (fun i => (hg i).lifts.comp (LiftsOn.id.apply i)
    (fun _ hk => cartInt_pi.mp hk i))).integrable_gridZ
  choose p hp using fun i => (hg i).grid_bound
  obtain ⟨b,hb⟩ := (Set.finite_range p).bddBelow
  exact ⟨b, fun k hk hn i => (hp i (k i) (cartInt_pi.mp hk i)
    (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))).mono (hb (Set.mem_range_self i))⟩

private lemma grid_tensor_int {f : K → KC} {g : (ι → K) → KC}
    (hf : IntegrableZ f gridZ) (hg : IntegrableZ g gridZ) :
    IntegrableZ (fun x : K × (ι → K) => f x.1 * g x.2) gridZ := by
  apply LiftsOn.integrable_gridZ
  · exact (hf.lifts.comp LiftsOn.id.fst (fun _ h => (cartInt_prod.mp h).1)).mul
      (hg.lifts.comp LiftsOn.id.snd (fun _ h => (cartInt_prod.mp h).2))
  obtain ⟨p,hp⟩ := hf.grid_bound
  obtain ⟨q,hq⟩ := hg.grid_bound
  refine ⟨min p q, fun x h hn => ?_⟩
  exact ⟨(hp _ (cartInt_prod.mp h).1 (mul_ne_zero_iff.mp hn).1).mono (min_le_left ..),
    (hq _ (cartInt_prod.mp h).2 (mul_ne_zero_iff.mp hn).2).mono (min_le_right ..)⟩

omit [IntegrationTheory] in
private lemma peel (i : ι) :
    Cart.Reindex (fun k : ι → K => (k i, fun j : {j // j ≠ i} => k j.1)) := by
  classical
  let σ : Sum Unit (Σ _ : {j // j ≠ i}, Unit) ≃ (Σ _ : ι, Unit) :=
    { toFun := Sum.elim (fun _ => ⟨i,()⟩) fun j => ⟨j.1.1,()⟩
      invFun := fun j => if h : j.1 = i then .inl () else .inr ⟨⟨j.1,h⟩,()⟩
      left_inv := by rintro (_|⟨⟨j,h⟩,_⟩); simp; simp [h]
      right_inv := by rintro ⟨j,_⟩; by_cases h : j = i <;> simp [h] }
  exact ⟨σ, by rintro _ (_|_) <;> rfl⟩

lemma grid_pi {g : ι → K → KC} (hg : ∀ i, IntegrableZ (g i) gridZ) :
    (∫ᶻ k : ι → K, ∏ i, g i (k i) ∂gridZ) = ∏ i, (∫ᶻ j, g i j ∂gridZ) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with hempty|⟨⟨i⟩⟩
    · rw [gridZ_eq_single CartInt.zero]
      · simp
      · intro y _ hyn
        exact (hyn (Subsingleton.elim ..)).elim
    let f (k : {j // j ≠ i} → K) := ∏ j, g j.1 (k j)
    have hf : IntegrableZ f gridZ := grid_pi_int fun _ => hg _
    have hs : (∫ᶻ k, f k ∂gridZ) = ∏ j : {j // j ≠ i}, (∫ᶻ z, g j.1 z ∂gridZ) :=
      ih _ (by rw [← hn]; exact Fintype.card_subtype_lt (x := i) (by simp))
        (fun _ => hg _) rfl
    convert gridZ_reindex (peel i) (grid_tensor_int (hg i) hf) using 1
    · exact integralZ_congr (fun {_} _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
    rw [gridZ_prod (grid_tensor_int (hg i) hf)]
    simp only [integralZ_const_mul_c, integralZ_mul_const_c, hs]
    exact Fintype.prod_eq_mul_prod_subtype_ne _ i

omit [IntegrationTheory] in
lemma waveZ_sum (x : ι → K) (t : K) : waveZ (∑ i, x i) t = ∏ i, waveZ (x i) t := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, waveZ_add_left, ih]

lemma diagonal_synth {g : ι → K → KC} (hg : ∀ i, IntegrableZ (g i) gridZ) (t : K) :
    (∏ i, synthZ (g i) t) =
    ∫ᶻ k : ι → K, waveZ (∑ i, k i) t * ∏ i, g i (k i) ∂gridZ := by
  have h (i) : IntegrableZ (fun j => waveZ j t * g i j) gridZ :=
    (hg i).mul_left (by simp only [waveZ, pairZ_k]; exact (LiftsOn.id.mul (.const _)).wave)
  simp only [synthZ_apply, smul_eq_mul]
  rw [← grid_pi h]
  simp only [waveZ_sum, Finset.prod_mul_distrib]

variable [GenericTheory] [FourierTheory]

lemma diagonal_coeff {g : ι → K → KC} (hg : ∀ i, IntegrableZ (g i) gridZ) {j : K} (hj : IntK j) :
    (∫ᶻ k : ι → K, (if ∑ i, k i = j then ∏ i, g i (k i) else 0) ∂gridZ) =
      fourierCoeffZ (fun t => ∏ i, synthZ (g i) t) j := by
  have hg' := grid_pi_int hg
  symm
  simp only [fourierCoeffZ_apply, diagonal_synth hg, smul_eq_mul, ← integralZ_const_mul_c]
  rw [integralZ_swap]
  · apply integralZ_congr
    intro k hk
    have hi : CartInt (∑ i, k i) := cartInt_k.mpr <|
      Finset.sum_induction _ _ (fun _ _ => IntK.add) IntK.zero fun i _ => hk ⟨i,()⟩
    simpa only [fourierCoeffZ_apply, smul_eq_mul, eq_comm (a := j)] using
      fourierCoeffZ_waveZ_smul (∏ i, g i (k i)) hi (cartInt_k.mpr hj)
  · simp only [waveZ, pairZ_k]
    exact ((LiftsOn.const _).mul LiftsOn.id.fst).wave.mul <|
      ((LiftsOn.sum fun i _ => LiftsOn.id.snd.apply i).mul LiftsOn.id.fst).wave.mul
        (hg'.lifts.comp LiftsOn.id.snd (fun _ h => h.2))
  · apply SupportFamilyZ.uncurry_of_compact _ (MeasureZ.compact_set unitZ)
    obtain ⟨s,hc,hs,hu⟩ := hg'.support
    exact ⟨s,hc,hs,fun _ _ k hk ne => hu k hk (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ne).2).2⟩

lemma diagonal_single {g : ι → K → KC} (hg : ∀ i, IntegrableZ (g i) gridZ)
    (i : ι) (h : ∀ t, synthZ (g i) t ≠ 0 → ∀ u, u ≠ i → synthZ (g u) t = 1)
    {j : K} (hj : IntK j) :
    (∫ᶻ k : ι → K, (if ∑ i, k i = j then ∏ i, g i (k i) else 0) ∂gridZ) = g i j := by
  rw [diagonal_coeff hg hj]
  have : (fun t => ∏ i, synthZ (g i) t) = synthZ (g i) := by
    funext t
    classical
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    by_cases e : synthZ (g i) t = 0
    · rw [e, zero_mul]
    rw [Finset.prod_eq_one fun (u : {u // u ≠ i}) _ => h t e u.1 u.2, mul_one]
  rw [this]
  exact fourierCoeffZ_synthZ (hg i).lifts (hg i).grid_bound (cartInt_k.mpr hj)

end

/-! ## Tapers -/

def taper (v : K) : KC :=
  ↑((2+v).smoothTransition * (2-v).smoothTransition)

variable {A R : Type} [Reps A R] {s : Set A}

lemma lifts_taper {f : A → K} (hf : LiftsOn f s) :
    LiftsOn (fun x => taper (f x)) s :=
  (((LiftsOn.const _).add hf).smoothTransition.mul
    ((LiftsOn.const _).sub hf).smoothTransition).ofK

lemma taper_price (v : K) : Price 0 (taper v) := by
  unfold taper
  simpa using ((Price.smoothTransition (2+v)).mul (Price.smoothTransition (2-v))).ofK

lemma taper_bound {v : K} (hv : taper v ≠ 0) : |v| ≤ 2 := by
  by_contra! he
  apply hv
  rcases lt_abs.mp he with h|h
  · rw [taper, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero]
    exact KC.ofK_zero
  · rw [taper, K.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_mul]
    exact KC.ofK_zero

lemma taper_one {v : K} (hv : |v| ≤ 1) : taper v = 1 := by
  obtain ⟨l,r⟩ := abs_le.mp hv
  rw [taper, K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith), one_mul]
  exact KC.ofK_one

lemma arc_taper [ElemTheory] {f : K → K} (hf : Arc f)
    (h : ∀ t ∈ delta, Price 0 (f t - f 0)) : Arc (fun t => taper (f t)) := by
  refine (.ofK (.mul (((Arc.const _).add hf).smoothTransition ?_)
    (((Arc.const _).sub hf).smoothTransition ?_)))
  · intro t ht; simpa only [add_sub_add_left_eq_sub] using h t ht
  · intro t ht; simpa using (h t ht).neg

lemma taper_support {p : ℝ} {v : K} (hv : taper (mon (-p) * v) ≠ 0) : Price p v := by
  have h : Price 0 (mon (-p) * v) :=
    (Price.ofNat 2).of_abs_le ((taper_bound hv).trans (le_abs_self _))
  have h' := (Price.mon p).mul h
  rwa [← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul, add_zero] at h'

lemma taper_high {p : ℝ} {v : K} (hv : High p v) : taper (mon (-p) * v) = 1 := by
  apply taper_one
  simpa only [neg_add_cancel, mon_zero] using ((Price.mon (-p)).mul_high hv).abs_lt_mon.le

/-- Ordinary taper may move along a shear by slope of bounded price. -/
lemma slow_taper [ElemTheory] {p : ℝ} {a : K} (c : K) (ha : Price p a) :
    Slow p (fun t => taper (c+t*a)) := by
  apply Slow.of_hol
  intro g hg h
  apply arc_taper ((Arc.const _).add (hg.mul (.const _)))
  intro t ht
  rw [add_sub_add_left_eq_sub, ← sub_mul]
  have hd (u) (hu : u ∈ delta) : Price (-p) (g u) := by
    have : High (-p) (g u - 0) := h hu
    simpa using this.price
  simpa using ((hd t ht).sub (hd _ zero_mem_delta)).mul ha

/-! ## Foil kernels -/

def twin (ℓ : ℝ) (z : KC) : KC :=
  taper (mon (-ℓ)*z.re) * taper (mon (-ℓ)*z.im)

def fringe (ℓ : ℝ) (a u : K) : K → KC :=
  fun x => twin ℓ (KC.wave (a*x-u) - 1)

def nib (ℓ : ℝ) (a u : K) := fourierCoeffZ (fringe ℓ a u)

variable {ℓ : ℝ} {a : K}

lemma arc_twin [ElemTheory] {f : K → KC} (hf : Arc f)
    (h : ∀ t ∈ delta, Price ℓ (f t - f 0)) :
    Arc (fun t => twin ℓ (f t)) := by
  apply Arc.mul
  · apply arc_taper ((Arc.const _).mul hf.re)
    intro t ht
    rw [← mul_sub]
    simpa using (Price.mon (-ℓ)).mul (h t ht).re
  · apply arc_taper ((Arc.const _).mul hf.im)
    intro t ht
    rw [← mul_sub]
    simpa using (Price.mon (-ℓ)).mul (h t ht).im

lemma fringe_hol [ElemTheory] (hℓ : 0 < ℓ) (ha : Price 0 a) (u x : K) :
    Hol (fringe ℓ a u) (disc ℓ x) := by
  intro g hg h
  have hd (t) (ht : t ∈ delta) : Price ℓ (a*g t - u - (a*g 0-u)) := by
    rw [sub_sub_sub_cancel_right, ← mul_sub, ← sub_sub_sub_cancel_right (g t) (g 0) x]
    have hd (t) (ht : t ∈ delta) : High ℓ (g t - x) := h ht
    simpa using ha.mul ((hd t ht).price.sub (hd 0 zero_mem_delta).price)
  refine arc_twin ((((Arc.const _).mul hg).sub (.const _)).wave
    (fun t ht => (hd t ht).mono hℓ.le)|>.sub (.const _)) ?_
  intro t ht
  rw [sub_sub_sub_cancel_right]
  have hp : Price ℓ (KC.wave (a*g t - u - (a*g 0-u)) - 1) :=
    price_wave_sub_one_iff.mpr ⟨0,.zero, by rw [sub_zero]; exact hd t ht⟩
  have hm := hp.mul (Price.wave (a*g 0-u))
  rwa [sub_mul, ← KC.wave_add, sub_add_cancel, one_mul, add_zero] at hm

lemma lifts_fringe (ℓ : ℝ) {a u x : A → K}
    (ha : LiftsOn a s) (hu : LiftsOn u s) (hx : LiftsOn x s) :
    LiftsOn (fun t => fringe ℓ (a t) (u t) (x t)) s :=
  let hz := ((ha.mul hx).sub hu).wave.sub (.const 1)
  (lifts_taper ((LiftsOn.const _).mul hz.re)).mul (lifts_taper ((LiftsOn.const _).mul hz.im))

lemma fringe_lifts (ℓ : ℝ) (a u : K) :
    Lifts (fringe ℓ a u) :=
  lifts_fringe ℓ (.const _) (.const _) .id

lemma fringe_periodic (ha : IntK a) (u : K) : PeriodicZ (fringe ℓ a u) := by
  intro x y hy
  rw [fringe, fringe, mul_add, add_sub_right_comm, KC.wave_add,
    (ha.mul (cartInt_k.mp hy)).wave_eq_one, mul_one]

section
variable [FourierTheory]

lemma lifts_nib (ℓ : ℝ) {a u j : A → K}
    (ha : LiftsOn a s) (hu : LiftsOn u s) (hj : LiftsOn j s) :
    LiftsOn (fun t => nib ℓ (a t) (u t) (j t)) s :=
  liftsOn_fourierCoeffZ
    (lifts_fringe ℓ (ha.comp LiftsOn.id.fst (fun _ h => h.1))
      (hu.comp LiftsOn.id.fst (fun _ h => h.1)) LiftsOn.id.snd) hj

lemma nib_lifts (ℓ : ℝ) (a u : K) : Lifts (nib ℓ a u) :=
  lifts_nib ℓ (.const _) (.const _) .id

lemma nib_price (ℓ : ℝ) (a u j : K) : Price 0 (nib ℓ a u j) := by
  apply price_fourierCoeffZ ((fringe_lifts ..).mono (Set.subset_univ _))
  intro x _
  unfold fringe twin
  simpa using (taper_price _).mul (taper_price _)

variable [ElemTheory]
variable (hℓ : 0 < ℓ) (ha : IntK a) (hap : Price 0 a)
include hℓ ha hap

lemma nib_bound (u : K) {j} (hj : IntK j) (ne : nib ℓ a u j ≠ 0) : Price (-ℓ) j :=
  (hol_iff_fourierCoeffZ (fringe_lifts ..) (fringe_periodic ha u)).mp
    (fringe_hol hℓ hap u) _ (cartInt_k.mpr hj) ne

lemma nib_support (u : K) : GridSupportZ (nib ℓ a u) :=
  ⟨-ℓ, fun _ hj => nib_bound hℓ ha hap u (cartInt_k.mp hj)⟩

lemma nib_synth (u : K) : synthZ (nib ℓ a u) = fringe ℓ a u :=
  synthZ_fourierCoeffZ (fringe_lifts ..) (fringe_periodic ha u) (nib_support hℓ ha hap u)

lemma nib_one {u x} (h : High ℓ (KC.wave (a*x-u) - 1)) :
    synthZ (nib ℓ a u) x = 1 := by
  rw [nib_synth hℓ ha hap, fringe, twin, taper_high h.re, taper_high h.im, one_mul]

variable [IntegrationTheory]

lemma nib_integrable (u : K) : IntegrableZ (nib ℓ a u) gridZ :=
  ((nib_lifts ..).mono (Set.subset_univ _)).integrable_gridZ (nib_support hℓ ha hap u)

variable [ArcTheory] [GenericTheory]

lemma nib_slow (u : K) {j} (hj : IntK j) :
    Slow ℓ (fun t => KC.wave (t*u) * nib ℓ a u (j+t*a)) := by
  apply (slow_shift_iff hℓ ((nib_lifts ..).mono (Set.subset_univ _))
    (nib_support hℓ ha hap u) (cartInt_k.mpr ha)).mpr _ j (cartInt_k.mpr hj)
  intro x hx
  rw [pairZ_k]
  rw [nib_synth hℓ ha hap, fringe, twin] at hx
  obtain ⟨hr,hi⟩ := mul_ne_zero_iff.mp hx
  exact price_kc_iff.mpr ⟨taper_support hr,taper_support hi⟩

lemma nib_strip [DecidableEq ι] {ℓ' : ℝ} (hlt : ℓ < ℓ') {u : K}
    (i : ι) {f : K → KC} (hf : IntegrableZ f gridZ)
    (h : ∀ j, IntK j → Slow ℓ' (fun t => KC.wave (t*u) * f (j+t*a)))
    {j} (hj : IntK j) :
    (∫ᶻ k : ι → K, (if ∑ i, k i = j then
        ∏ r, (if r = i then f (k r) else nib ℓ a u (k r)) else 0) ∂gridZ) = f j := by
  let g (r : ι) (k : K) := if r = i then f k else nib ℓ a u k
  have gi : g i = f := funext fun _ => ite_eq_left rfl
  have gn {r} (ne : r ≠ i) : g r = nib ℓ a u := funext fun _ => ite_eq_right ne
  have hg (r) : IntegrableZ (g r) gridZ := by
    by_cases e : r = i
    · rw [e,gi]; exact hf
    rw [gn e]; exact nib_integrable hℓ ha hap u
  refine (diagonal_single hg i ?_ hj).trans (congrFun gi j)
  rw [gi]
  intro x hx r ne
  rw [gn ne]
  apply nib_one hℓ ha hap
  rw [← pairZ_k a x]
  exact ((slow_shift_iff (hℓ.trans hlt) hf.lifts hf.grid_bound (cartInt_k.mpr ha)).mp
    (fun _ hj => h _ (cartInt_k.mp hj)) x hx).high hlt

end

/-! ## Summing on a fiber -/

section
open Function
variable [GenericTheory] [IntegrationTheory]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

lemma grid_embed {e : A → B} {f : A → KC} {g : B → KC}
    (he : LiftsOn e gridZ.set)
    (hi : Injective e)
    (mem : ∀ x, CartInt x → CartInt (e x))
    (hf : IntegrableZ f gridZ)
    (eq : ∀ x, CartInt x → f x = g (e x))
    (off : ∀ y, CartInt y → g y ≠ 0 → ∃ x, CartInt x ∧ e x = y) :
    integralZ gridZ g = integralZ gridZ f := by
  classical
  let p (x y) := if e x = y then f x else 0
  have le : LiftsOn (fun t => e t.1) (gridZ.set ×ˢ (gridZ : MeasureZ B).set) :=
    he.comp LiftsOn.id.fst (fun _ h => h.1)
  have hp : LiftsOn (uncurry p) (gridZ.set ×ˢ gridZ.set) :=
    (le.eq_cartInt LiftsOn.id.snd (fun _ h => mem _ h.1)
      (fun _ h => h.2)).if_then_else
        (hf.lifts.comp LiftsOn.id.fst (fun _ h => h.1)) (.const _)
  have hs : SupportZ (uncurry p) (gridZ.set ×ˢ gridZ.set) := by
    obtain ⟨s,hc,hs,hu⟩ := hf.support
    refine ⟨s ×ˢ (e '' s), hc.prod (hc.image (he.mono hs)),
      Set.prod_mono hs (by rintro _ ⟨x,hx,rfl⟩; exact mem _ (hs hx)), ?_⟩
    rintro ⟨x,y⟩ ⟨hx,_⟩ hn
    change (if e x = y then _ else _) ≠ 0 at hn
    split at hn
    · exact ⟨hu _ hx hn, x, hu _ hx hn, by assumption⟩
    · exact (hn rfl).elim
  symm
  refine (integralZ_congr ?_).trans ((integralZ_swap hp hs).trans (integralZ_congr ?_))
  · intro x hx
    dsimp only [p]
    rw [gridZ_eq_single (mem x hx) (fun _ _ ne => ite_eq_right (Ne.symm ne))]
    exact (ite_eq_left rfl).symm
  · intro y hy
    by_cases h : ∃ x, CartInt x ∧ e x = y
    · obtain ⟨x,hx,rfl⟩ := h
      dsimp only [p]
      rw [gridZ_eq_single hx (fun _ _ ne => ite_eq_right (hi.ne ne))]
      exact (ite_eq_left rfl).trans (eq _ hx)
    · have hz : g y = 0 := by_contra fun hz => h (off _ hy hz)
      rw [hz]
      refine (integralZ_congr ?_).trans (integralZ_zero _)
      exact fun x hx => ite_eq_right (fun heq => h ⟨x,hx,heq⟩)
end

/-! ## Coat of tag payers -/

open Place

structure Paint where
  /-- Price width of the satellites used on unmarked legs. -/
  fee : ℝ
  /-- (Negative price) budget for copied foil digits. -/
  screen : ℝ
  /-- Knot. -/
  a : K
  /-- Tick / mesh. -/
  b : K
  /-- Pool. -/
  center : K

namespace Paint

variable (q : Paint)

def u := q.a * q.center + q.b

def veil (j : K) := taper (mon q.screen * j)

def bill (j : K) := KC.wave (q.center * j)

def dot (j : K) := nib q.fee q.a q.u j

variable (d : Dim)

def part (γ : d.Tag) (j : K) : KC :=
  q.bill j * (if γ = d.stamp then 1 else q.dot j)

/-- Factor on a leg beyond the public tapers and main letter. A player
veils all its foil digits, and pays for any tag it owns. -/
def coat (i : d.Part) (y : d.Tag → K) : KC :=
  (∏ γ, q.veil (y γ)) * ∏ γ, if i = d.badge γ then q.part d γ (y γ) else 1

/-- Factor including the marker letter. -/
def colorize (f : K → KC) (i : d.Part) (y : d.Tag → K) : KC :=
  q.coat d i y * if i = d.mark then f (y d.stamp) else 1

def fill (f : K → KC) (γ : d.Tag) (j : K) : KC :=
  q.bill j * (if γ = d.stamp then f j else q.dot j)

structure Valid : Prop where
  pos : 0 < q.fee
  le : q.fee < q.screen
  int : IntK q.a
  price : Price 0 q.a

lemma colorize_fill (f : K → KC) (i : d.Part) (y : d.Tag → K) :
    q.colorize d f i y =
      (∏ γ, q.veil (y γ)) * ∏ γ, if i = d.badge γ then q.fill d f γ (y γ) else 1 := by
  rw [colorize, coat, mul_assoc]
  apply congrArg (_ * ·)
  conv_lhs => lhs; rw [Fintype.prod_eq_mul_prod_subtype_ne _ d.stamp]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ d.stamp]
  rw [mul_right_comm]
  apply congrArg₂ (· * ·)
  · by_cases h : i = d.badge d.stamp <;> simp [part, fill, Dim.mark, h]
  · refine Finset.prod_congr rfl fun γ _ => ?_
    rw [part, fill, ite_eq_right γ.2, ite_eq_right γ.2]

lemma coat_owned {i : d.Part} (y : d.Tag → K)
    (hne : q.coat d i y ≠ 0) {γ : d.Tag} (ho : i = d.badge γ) (hs : γ ≠ d.stamp) :
    q.dot (y γ) ≠ 0 := by
  have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).2 γ (Finset.mem_univ _)
  rw [ite_eq_left ho, part, ite_eq_right hs] at h
  exact (mul_ne_zero_iff.mp h).2

lemma coat_bound {i : d.Part} {y : d.Tag → K} (hne : q.coat d i y ≠ 0) (γ : d.Tag) :
    Price (-q.screen) (y γ) :=
  taper_support (by
    rw [neg_neg]
    exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1 γ (Finset.mem_univ _))

variable [FourierTheory]

omit [FourierTheory] in
private lemma price_prod_zero {f : ι → KC} (h : ∀ i, Price 0 (f i)) :
    Price 0 (∏ i, f i) := by
  simpa using Price.prod (s := Finset.univ) (fun i _ => h i)

lemma coat_price (i : d.Part) (y : d.Tag → K) :
    Price 0 (q.coat d i y) := by
  unfold coat
  rw [← zero_add (0:ℝ)]
  refine Price.mul (price_prod_zero fun _ => taper_price _) (price_prod_zero fun γ => ?_)
  split
  · rw [← zero_add (0:ℝ)]
    unfold part
    refine Price.mul (.wave _) ?_
    split
    · exact .one
    · exact nib_price ..
  · exact .one

lemma lifts_coat (i : d.Part) {a b : A → K} {y : A → d.Tag → K}
    (ha : LiftsOn a s) (hb : LiftsOn b s) (hy : LiftsOn y s)
    (fee screen : ℝ) (center : K) :
    LiftsOn (fun x => (Paint.mk fee screen (a x) (b x) center).coat d i (y x)) s := by
  dsimp only [coat, veil, part, bill, dot, u]
  apply LiftsOn.mul
  · apply lifts_prod
    intro γ
    exact lifts_taper ((LiftsOn.const _).mul (hy.apply γ))
  · apply lifts_prod
    intro γ
    by_cases he : i = d.badge γ
    · simp only [ite_eq_left he]
      apply LiftsOn.mul (((LiftsOn.const _).mul (hy.apply γ)).wave)
      by_cases h : γ = d.stamp
      · simp only [ite_eq_left h]; exact .const _
      · simp only [ite_eq_right h]
        exact lifts_nib _ ha ((ha.mul (.const _)).add hb) (hy.apply γ)
    · simp only [ite_eq_right he]; exact .const _

variable [ElemTheory]

lemma owned_price (hq : q.Valid) {i y} (hne : q.coat d i y ≠ 0) {γ} (ho : i = d.badge γ)
    (hs : γ ≠ d.stamp) (hi : IntK (y γ)) : Price (-q.fee) (y γ) :=
  nib_bound hq.pos hq.int hq.price _ hi (q.coat_owned d y hne ho hs)

/-- A tag vector, cut down to what this player sees. -/
def sees (v : d.Tag → K) (i : d.Part) (γ : d.Tag) : K :=
  if d.sees i γ then v γ else 0

lemma gather (hq : q.Valid) {f : K → KC}
    (hs : ∀ j, IntK j → f j ≠ 0 → High (-q.screen) j)
    {v : d.Tag → K} (hv : ∀ γ, IntK (v γ)) :
    ∏ i, q.colorize d f i (sees d v i) = ∏ γ, q.fill d f γ (v γ) := by
  have he (γ : d.Tag) :
      (∏ i, if i = d.badge γ then q.fill d f γ (sees d v i γ) else 1) =
      q.fill d f γ (v γ) := by simp [sees, d.sees_badge]
  simp only [colorize_fill, Finset.prod_mul_distrib]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun i γ => if i = d.badge γ then _ else _)]
  simp only [he]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun γ _ => ?_
  by_cases hz : q.fill d f γ (v γ) = 0
  · rw [hz, mul_zero]
  have hγ : High (-q.screen) (v γ) := by
    rw [fill] at hz
    have hn := (mul_ne_zero_iff.mp hz).2
    split at hn
    · exact hs _ (hv γ) hn
    · exact (nib_bound hq.pos hq.int hq.price _ (hv γ) hn).high (neg_lt_neg hq.le)
  rw [Finset.prod_eq_one, one_mul]
  intro i _
  rw [veil, ← neg_neg q.screen]
  apply taper_high
  rw [sees]
  split
  · exact hγ
  · exact .zero

variable [IntegrationTheory] [ArcTheory] [GenericTheory]

lemma read (hq : q.Valid) {f : K → KC} (hf : IntegrableZ f gridZ)
    (hs : ∀ j, IntK j → f j ≠ 0 → High (-q.screen) j)
    {ℓ} (hlt : q.fee < ℓ)
    (h : ∀ j, IntK j → Slow ℓ (fun n => KC.wave (n*q.u) * f (j+n*q.a)))
    {j} (hj : IntK j) :
    (∫ᶻ v : d.Tag → K, (if ∑ γ, v γ = j then
      ∏ i, q.colorize d f i (sees d v i) else 0) ∂gridZ) = q.bill j * f j := by
  rw [← nib_strip hq.pos hq.int hq.price hlt d.stamp hf h hj, ← integralZ_const_mul_c]
  apply integralZ_congr
  intro v hv
  dsimp only
  split
  · next he =>
    rw [q.gather d hq hs (v := v) (fun γ => hv ⟨γ,()⟩)]
    simp only [fill, Finset.prod_mul_distrib]
    have hh : ∏ γ, q.bill (v γ) = q.bill j := by
      have hw (x : K) : q.bill x = waveZ x q.center := by rw [bill, waveZ, pairZ_k, mul_comm]
      simp only [hw, ← waveZ_sum, he]
    rw [hh]
    rfl
  · exact (mul_zero _).symm

lemma slide (hq : q.Valid) (γ : d.Tag) {r : ℝ} (hr : r ≤ q.screen)
    (he : γ ≠ d.stamp → r ≤ q.fee)
    (i : d.Part) (y : d.Tag → K) (hy : IntK (y γ))
    (f : K → KC)
    (hf : γ = d.stamp → i = d.mark →
      Slow r (fun n => KC.wave (n*q.u) * f (y γ + n*q.a))) :
    Slow r (fun n =>
      KC.wave (n * (if i = d.badge γ then q.b else 0)) *
      q.colorize d f i (Function.update y γ (y γ + n*q.a))) := by
  have h (n) := q.colorize_fill d f i (Function.update y γ (y γ + n*q.a))
  simp only [h, Fintype.prod_eq_mul_prod_subtype_ne _ γ, Function.update_self,
    (show ∀ (z : K) (δ : {δ // δ ≠ γ}), Function.update y γ z δ.val = y δ.val from
      fun _ δ => Function.update_of_ne δ.property _ _)]
  conv =>
    arg 2; ext
    rw [mul_left_comm, ← mul_assoc (KC.wave _)]
  refine ((?_ : Slow r (fun n => q.veil (y γ+n*q.a))).mul (.const _)).mul
    (.mul ?_ (.const _))
  · unfold veil
    simp only [mul_add, mul_left_comm (mon _) _ q.a]
    apply slow_taper
    apply Price.mono _ hr
    simpa using (Price.mon q.screen).mul hq.price
  · by_cases hi : i = d.badge γ
    · simp only [ite_eq_left hi, fill, bill, ← mul_assoc, ← KC.wave_add]
      have e (n : K) :
          n*q.b + q.center * (y γ + n*q.a) = q.center * y γ + n*q.u := by unfold u; ring
      conv =>
        arg 2; ext
        rw [e, KC.wave_add, mul_assoc]
      refine (Slow.const _).mul ?_
      by_cases hγ : γ = d.stamp
      · simp only [ite_eq_left hγ]
        exact hf hγ (hi.trans (congrArg d.badge hγ))
      · simp only [ite_eq_right hγ]
        exact (nib_slow hq.pos hq.int hq.price _ hy).mono (he hγ)
    · simp only [ite_eq_right hi, mul_zero]
      exact .const _

end Paint

lemma slow_rescale {ℓ : ℝ} {f : K → KC} {a : K}
    (hf : Slow ℓ f) (ha : IntK a) (hp : Price 0 a) :
    Slow ℓ (fun n => f (n*a)) := by
  have h : ∀ n : K, High (-ℓ) n → High (-ℓ) (n*a) := by
    intro n hn
    simpa using hn.mul_price hp
  obtain ⟨g,hg,e⟩ := hf
  refine ⟨fun n => g (n*a), ?_, fun n hn => e ⟨hn.1.mul ha, h n hn.2⟩⟩
  intro v hv hd
  refine hg (hv.mul (.const _)) ?_
  intro t ht
  have ht' := hd ht
  simp only [mem_disc, sub_zero] at ht' ⊢
  exact h _ ht'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter
