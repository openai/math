module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveEchoBoxChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Proof of the box wavefront calculus

Implementation of `LocalTheory`. We're working on the tile, the ball
of price zero. This is where the box frequency calculus is done after
rescaling.

* Cutoffs (`Test` functions) as needed, rules for liftability when
  cutting off.
* To do Fourier insertion even without synthesis: smear a
  **translate**, look for nonvanishing transform in the translation
  parameter.
* Now wavefront rules for pullbacks, etc., work even on inputs which
  just lift.
* Also, what wavefront says about regularity, by using the global
  theorem with a cutoff.
* Differentiation doesn't create frequencies: use an arc of tiny
  translations.
* Slicing, and rescaling via a joint function (large-tile and
  small-tile variables).
* Room: pullback estimates for maps which extend to a larger scale,
  giving covariance in a frequency band.

Here `A B` denote Cartesian shapes, `S T` raw counterparts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace OnTile

open ZoomCalc
open scoped ComplexConjugate

-- For build speed on abstract shapes

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]
variable {A B X R S T : Type} {p q : ℝ}

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-! ## Tile duality and buffer -/

theorem pair_repr (L : A →ₗ[K] K) : ∃ ξ, ∀ x, pairZ ξ x = L x := by
  let := Fintype.ofFinite (Cart.Index A)
  refine ⟨Cart.coord.symm fun i => L (Cart.unit i), fun x => ?_⟩
  rw [pairZ_comm, pairZ_eq, LinearEquiv.apply_symm_apply]
  have h := congrArg L (Cart.sum_coord x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h

theorem price_of_pair {ξ : A} (h : ∀ x ∈ tile A, Price p (pairZ ξ x)) : Price p ξ :=
  Cart.price_iff.mpr fun i => pairZ_unit_right ξ i ▸ h _ (Cart.price_unit i)

theorem pair_price {ξ x : A} (hξ : Price p ξ) (hx : Price 0 x) : Price p (pairZ ξ x) :=
  add_zero p ▸ hξ.pairZ hx

theorem tile_thick : ∃ p, kThick p (tile A) ⊆ tile A := by
  use 0
  rintro x ⟨y, hy, h⟩
  change High 0 (x - y) at h
  exact mem_tile.mpr (by simpa using h.price.add hy)

/-! ## Bumps -/

/-- A radial bump; we'll use threshold `r` of price zero. -/
def bump (r : K) (x : A) : K := K.smoothTransition (r - pairZ x x)

theorem bump_support {r} {x : A} (h : bump r x ≠ 0) : pairZ x x ≤ r :=
  le_of_not_gt fun h' => h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'.le))

theorem hol_bump [ElemTheory] (r) : Hol (bump r) (tile A) := by
  intro f hf hm
  refine ((Arc.const r).sub (hf.bilinear hf pairZLinear)).smoothTransition ?_
  have h t (ht : t ∈ delta) : Price 0 (pairZ (f t) (f t)) :=
    pair_price (hm ht) (hm ht)
  intro t ht
  rw [sub_sub_sub_cancel_left]
  exact (h _ zero_mem_delta).sub (h t ht)

/-- The box and ball pictures are interchangeable. -/
theorem box_of_radius {r : K} (h : Price 0 r) (hr : 0 ≤ r) :
    ∃ a b : A, Cart.LE a b ∧ (boxZ a b).set ⊆ tile A ∧
      ∀ x, pairZ x x ≤ r → x ∈ (boxZ a b).set := by
  let b : A := Cart.coord.symm (fun _ => r + 1)
  have hb i : Cart.coord b i = r + 1 := congrFun (Cart.coord.apply_symm_apply _) i
  have e i : Cart.coord (-b) i = -(r + 1) := by rw [map_neg, Pi.neg_apply, hb]
  have le : Cart.LE (-b) b := by
    intro i
    rw [e, hb]
    linarith
  refine ⟨-b, b, le, fun x hx => Cart.price_iff.mpr fun i => ?_, fun x hx i => ?_⟩
  · have g := hx i
    rw [Set.uIcc_of_le (le i), e, hb] at g
    exact (h.add Price.one).of_abs_le ((abs_le.mpr g).trans (le_abs_self _))
  · rw [Set.uIcc_of_le (le i), e, hb]
    have h' := (mul_self_le_pairZ x i).trans hx
    constructor <;> nlinarith

variable [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem lifts_bump (r) : Lifts (bump r : A → K) :=
  ((LiftsOn.const r).sub (LiftsOn.id.pairZ .id)).smoothTransition

theorem packed_bump [IntegrationTheory] {r} (h : Price 0 r) (hr : 0 ≤ r) :
    PackedZ (bump r) (tile A) := by
  obtain ⟨a, b, _, htile, h⟩ := box_of_radius (A := A) h hr
  exact ⟨_, (boxZ a b).compact_set, htile, fun x hx => h x (bump_support hx)⟩

private theorem radius_of_compact [GenericAPI.CompactTheory] {s : Set A}
    (hs : CompactZ s) (ht : s ⊆ tile A) :
    ∃ r : K, Price 0 r ∧ 0 ≤ r ∧ ∀ x ∈ s, pairZ x x ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨0, .zero, le_rfl, fun _ hx => hx.elim⟩
  obtain ⟨x, hx, h⟩ := hs.exists_isMaxOn hn (LiftsOn.id.pairZ .id)
  exact ⟨_, pair_price (ht hx) (ht hx), pairZ_self_nonneg x, fun _ hy => h hy⟩

theorem plateau [GenericTheory] [IntegrationTheory] [ElemTheory] {s : Set A}
    (hs : CompactZ s) (ht : s ⊆ tile A) :
    ∃ χ : A → KC, Test χ ∧ ∀ x ∈ s, χ x = 1 := by
  obtain ⟨r, h, hr, hs⟩ := radius_of_compact hs ht
  refine ⟨fun x => KC.ofK (bump (r + 1) x),
    ⟨(lifts_bump _).ofK, fun _ hf hm => (hol_bump _ hf hm).ofK, ?_⟩, fun x hx => ?_⟩
  · exact (packed_bump (h.add Price.one) (by linarith)).of_support fun _ e =>
      by rw [e, KC.ofK_zero]
  · change KC.ofK (bump (r + 1) x) = 1
    rw [bump, K.smoothTransition.one_of_one_le (by linarith [hs x hx]), KC.ofK_one]

/-- Can truncate volume to integrate within the tile, on a given compact set. -/
theorem truncate [GenericTheory] [IntegrationTheory] {s : Set A}
    (hs : CompactZ s) (ht : s ⊆ tile A) :
    ∃ μ : MeasureZ A, μ.Finite ∧ μ.set ⊆ tile A ∧ ∀ f : A → KC,
      Lifts f → (∀ x, f x ≠ 0 → x ∈ s) → integralZ volumeZ f = integralZ μ f := by
  obtain ⟨r, h, hr, hs⟩ := radius_of_compact hs ht
  obtain ⟨a, b, le, htile, h⟩ := box_of_radius (A := A) h hr
  exact ⟨boxZ a b, inferInstance, htile, fun _ hf supp =>
    volumeZ_eq_boxZ hf le fun x hx => h x (hs x (supp x hx))⟩

theorem compact_disc_zero [GenericTheory] [IntegrationTheory] {x : A} (hx : Price 0 x) :
    ∃ s, CompactZ s ∧ s ⊆ tile A ∧ disc 0 x ⊆ s := by
  obtain ⟨a, b, _, ht, h⟩ := box_of_radius (A := A) Price.one zero_le_one
  refine ⟨_, (boxZ a b).compact_set.image (LiftsOn.id.add (.const x)),
    Set.image_subset_iff.mpr fun _ hy => Price.add (ht hy) hx, fun y hy => ?_⟩
  change High 0 (y - x) at hy
  have hb := (hy.pairZ hy.price).abs_lt_mon
  rw [add_zero, mon_zero] at hb
  exact ⟨_, h _ ((le_abs_self _).trans hb.le), sub_add_cancel y x⟩

/-! ## Cutting off -/

variable [GenericTheory]

theorem cut {D : Type} [Reps X R] [Reps B D] [Zero B] {U : Set X} {g : X → A}
    {f : X → B} {s : Set A}
    (hg : LiftsOn g U) (hf : LiftsOn f {x | x ∈ U ∧ g x ∈ tile A})
    (hs : CompactZ s) (ht : s ⊆ tile A) (h : ∀ x ∈ U, f x ≠ 0 → g x ∈ s) :
    LiftsOn f U :=
  hg.unpack hf tile_thick hs ht h

variable {χ f : A → KC}

omit [GenericTheory] [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S] in
theorem packed (hχ : Test χ) (f : A → KC) : PackedZ (fun x => χ x * f x) (tile A) :=
  PackedZ.of_support hχ.support fun _ e => by rw [e, zero_mul]

theorem cut_mul (hχ : Test χ) (hf : LiftsOn f (tile A)) : Lifts (fun x => χ x * f x) :=
  (packed hχ f).lifts tile_thick ((hχ.lifts.mono (Set.subset_univ _)).mul hf)

theorem cut_quiet (hχ : Test χ) (hf : Quiet f) : Test (fun x => χ x * f x) :=
  ⟨cut_mul hχ hf.lifts, hχ.hol.mul hf.hol, packed hχ _⟩

/-! ## Smearing translates -/

variable [IntegrationTheory]
variable [Reps X R] {μ : MeasureZ X}

theorem fourier_integralZ [μ.Local] {f : A → X → KC}
    (hf : LiftsOn (Function.uncurry f) (Set.univ ×ˢ μ.set))
    (hs : SupportZ (Function.uncurry f) (Set.univ ×ˢ μ.set)) (ξ : A) :
    fourierZ (fun z => ∫ᶻ x, f z x ∂μ) ξ = ∫ᶻ x, fourierZ (fun z => f z x) ξ ∂μ := by
  simp only [fourierZ_apply, smul_eq_mul, integralZ_smul, ← integralZ_const_mul_c]
  congr 1
  apply integralZ_swap
  · exact ((LiftsOn.const ξ).pairZ (.fst .id)).neg.phase.mul hf
  · exact hs.of_support fun _ _ e => mul_eq_zero_of_right _ e

variable [FourierTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem exists_fourier_ne (hf : Lifts f) (hs : BoundSupportZ f) {x : A} (h : f x ≠ 0) :
    ∃ ξ, fourierZ f ξ ≠ 0 := by
  by_contra! g
  refine h (congrFun (fourierZ_inj hf hs (.const 0) ⟨0, fun _ hn => (hn rfl).elim⟩ ?_) x)
  exact funext fun ξ => by rw [g, fourierZ_zero]

variable [μ.Finite] {g : X → A} {w : X → KC}

/-- We can test translates of `f` against some kernel. This makes another
liftable compactly supported function. Fourier formula separates `f` and
kernel, even with no bounded spectral support assumption. -/
theorem smear (hf : Lifts f) (hs : BoundSupportZ f)
    (hg : LiftsOn g μ.set) (hw : LiftsOn w μ.set) :
    let H := fun z => ∫ᶻ x, w x * f (z + g x) ∂μ
    Lifts H ∧ BoundSupportZ H ∧ ∀ ξ,
      fourierZ H ξ =
        (∫ᶻ x, w x * KC.phase (pairZ ξ (g x)) ∂μ) * fourierZ f ξ := by
  let j z x := w x * f (z + g x)
  have hl : LiftsOn (Function.uncurry j) (Set.univ ×ˢ μ.set) :=
    (hw.comp (.snd .id) (fun _ h => h.2)).mul
      ((LiftsOn.id.fst.add (hg.comp (.snd .id) (fun _ h => h.2))).post hf)
  have hp : SupportZ (Function.uncurry j) (Set.univ ×ˢ μ.set) := by
    obtain ⟨s, hc, _, h⟩ := hasCompactSupportZ_iff_bound.mpr hs
    have hc' := (hc.prod (μ.compact_set.image hg)).image
      (LiftsOn.id.fst.sub LiftsOn.id.snd)
    refine ⟨_, hc'.prod μ.compact_set, fun _ h => ⟨trivial, h.2⟩, ?_⟩
    rintro ⟨z, x⟩ ⟨-, hx⟩ hn
    exact ⟨⟨(z + g x, g x),
      ⟨h _ trivial fun e => hn (mul_eq_zero_of_right _ e), x, hx, rfl⟩,
      add_sub_cancel_right ..⟩, hx⟩
  have hi := integrableZ_volumeZ.mp (integrableZ_integralZ (μ := volumeZ) hl hp)
  refine ⟨hi.1, hi.2, fun ξ => (fourier_integralZ hl hp ξ).trans ?_⟩
  rw [← integralZ_mul_const_c]
  refine integralZ_congr fun x _ => ?_
  exact (fourierZ_smul (w x) (fun z => f (z + g x)) ξ).trans (by
    rw [fourierZ_translate hf hs, smul_eq_mul, smul_eq_mul, ← mul_assoc])

omit [GenericTheory] [FourierTheory] in
theorem bounded (hχ : Test χ) (f : A → KC) : BoundSupportZ (fun z => χ z * f z) :=
  hasCompactSupportZ_iff_bound.mp (packed hχ f).compact

variable [ElemTheory]

/-- Fourier insertion: detect a frequency in the wavefront of the input
also seen by the testing kernel. -/
theorem insertion (hf : LiftsOn f (tile A)) (hg : LiftsOn g μ.set)
    (hm : Set.MapsTo g μ.set (tile A)) (hw : LiftsOn w μ.set)
    (h : (∫ᶻ x, w x * f (g x) ∂μ) ≠ 0) :
    ∃ ξ, WF f ξ ∧ (∫ᶻ x, w x * KC.phase (pairZ ξ (g x)) ∂μ) ≠ 0 := by
  obtain ⟨χ, hχ, he⟩ := plateau (μ.compact_set.image hg) hm.image_subset
  let H z := ∫ᶻ x, w x * (χ (z + g x) * f (z + g x)) ∂μ
  obtain ⟨hl, hs, eq⟩ := smear (cut_mul hχ hf) (bounded hχ _) hg hw
  have h' : H 0 ≠ 0 := by
    refine ne_of_eq_of_ne (integralZ_congr ?_) h
    intro x hx
    simp only [zero_add, he _ ⟨_, hx, rfl⟩, one_mul]
  obtain ⟨ξ, hξ⟩ := exists_fourier_ne hl hs h'
  rw [eq, mul_ne_zero_iff] at hξ
  exact ⟨ξ, ⟨χ, hχ, hξ.2⟩, hξ.1⟩

/-! ## A witness as a functional -/

variable {ξ η : A}

omit [FourierTheory] [ElemTheory] in
/-- To use a wavefront frequency, we can take an integral over a finite
measure in the tile witnessing that frequency. -/
theorem functional (h : WF f ξ) (hf : LiftsOn f (tile A)) :
    ∃ (μ : MeasureZ A) (w : A → KC),
      μ.Finite ∧ μ.set ⊆ tile A ∧ LiftsOn w μ.set ∧ (∫ᶻ x, w x * f x ∂μ) ≠ 0 ∧
      ∀ g, LiftsOn g (tile A) → (∫ᶻ x, w x * g x ∂μ) ≠ 0 → WF g ξ := by
  obtain ⟨χ, hχ, h⟩ := h
  obtain ⟨s, hs, ht, hs'⟩ := hχ.support
  obtain ⟨μ, hfin, hm, eq⟩ := truncate hs ht
  let c x := KC.phase (-pairZ ξ x)
  have lc : Lifts c := ((LiftsOn.const ξ).pairZ .id).neg.phase
  let w x := c x * χ x
  have e (g : A → KC) (hg : LiftsOn g (tile A)) :
      fourierZ (fun x => χ x * g x) ξ ≠ 0 ↔ (∫ᶻ x, w x * g x ∂μ) ≠ 0 := by
    have e := eq _ (lc.mul (cut_mul hχ hg)) (fun x hx => hs' x fun h' => hx (by
      rw [h', zero_mul, mul_zero]))
    simp only [fourierZ_apply, smul_ne_zero_iff, and_iff_right (fourierScale_pos A).ne',
      smul_eq_mul, w, mul_assoc]
    exact not_congr (eq_iff_eq_cancel_right.mpr e)
  exact ⟨μ, w, hfin, hm, (lc.mul hχ.lifts).mono (Set.subset_univ _), (e _ hf).mp h,
    fun _ hg h => ⟨χ, hχ, (e _ hg).mpr h⟩⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]

theorem insert_comp {f : B → KC} {g : A → B} (h : WF (fun x => f (g x)) ξ)
    (hf : LiftsOn f (tile B)) (hg : LiftsOn g (tile A)) (hm : Set.MapsTo g (tile A) (tile B)) :
    ∃ η, WF f η ∧ WF (fun x => KC.phase (pairZ η (g x))) ξ := by
  obtain ⟨μ, w, i, ht, lw, h, k⟩ := functional h (hf.comp hg hm)
  obtain ⟨η, hη, e⟩ := insertion hf (hg.mono ht) (hm.mono_left ht) lw h
  exact ⟨η, hη, k _ ((LiftsOn.const η).pairZ hg).phase e⟩

theorem insert_mul {g : A → KC} (h : WF (fun x => f x * g x) ξ)
    (hf : LiftsOn f (tile A)) (hg : LiftsOn g (tile A)) :
    ∃ α β, WF f α ∧ WF g β ∧ α + β = ξ := by
  obtain ⟨μ, w, i, ht, lw, h, k⟩ := functional h (hf.mul hg)
  simp only [← mul_assoc] at h
  obtain ⟨η, hη, e⟩ := insertion hg .id ht (lw.mul (hf.mono ht)) h
  refine ⟨ξ - η, η, (wf_modulate_iff η).mp
    (k _ (((LiftsOn.const η).pairZ .id).phase.mul hf) ?_), hη, sub_add_cancel ..⟩
  simpa only [mul_assoc, mul_comm (f _)] using e

omit [FourierTheory] [ElemTheory] in
theorem insert_integral {f : X → A → KC} (h : WF (fun x => ∫ᶻ y, f y x ∂μ) ξ)
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ tile A)) :
    ∃ y ∈ μ.set, WF (f y) ξ := by
  have hf' : LiftsOn (Function.uncurry fun x y => f y x) (tile A ×ˢ μ.set) :=
    hf.comp (LiftsOn.id.snd.pair (.fst .id)) (fun _ h => ⟨h.2, h.1⟩)
  obtain ⟨ν, w, i, ht, lw, h, k⟩ := functional h hf'.integralZ_finite
  by_contra! hh
  apply h
  simp only [← integralZ_const_mul_c]
  rw [integralZ_swap_finite]
  · refine (integralZ_congr fun y hy => ?_).trans (integralZ_zero _)
    have hl : LiftsOn (f y) (tile A) :=
      hf.comp ((LiftsOn.const y).pair .id) fun _ hx => ⟨hy, hx⟩
    exact not_ne_iff.mp fun hn => hh y hy (k _ hl hn)
  · exact (lw.comp (.fst .id) (fun _ h => h.1)).mul (hf'.mono fun _ h => ⟨ht h.1, h.2⟩)

omit [FourierTheory] [ElemTheory] in
theorem insert_approx {P : (A → KC) → Prop}
    (h : WF f ξ) (hf : LiftsOn f (tile A))
    (ha : ∀ s, CompactZ s → s ⊆ tile A → ∀ p,
      ∃ g, P g ∧ LiftsOn g (tile A) ∧ ∀ x ∈ s, Price p (g x - f x)) :
    ∃ g, P g ∧ WF g ξ := by
  obtain ⟨μ, w, i, ht, lw, h, k⟩ := functional h hf
  obtain ⟨a, hμ⟩ := exists_price μ.mass
  obtain ⟨b, hw⟩ := (μ.compact_set.image lw).exists_price
  by_contra! hh
  refine h (zero_of_price fun p => ?_)
  obtain ⟨g, hp, hg, he⟩ := ha _ μ.compact_set ht (p - (a + b))
  have e : (∫ᶻ x, w x * g x ∂μ) = 0 :=
    not_ne_iff.mp fun hn => hh g hp (k _ hg hn)
  have hl := price_integralZ_finite hμ (lw.mul ((hg.sub hf).mono ht))
    (fun x hx => (hw _ ⟨x, hx, rfl⟩).mul (he x hx))
  simp only [mul_sub, integralZ_sub, e, zero_sub, ← add_assoc, add_sub_cancel] at hl
  simpa only [neg_neg] using hl.neg

/-! ## Existence, conjugation and saturation -/

theorem wf_exists {x : A} (hf : LiftsOn f (tile A)) (hx : x ∈ tile A) (h : f x ≠ 0) :
    ∃ ξ, WF f ξ := by
  obtain ⟨χ, hχ, he⟩ := plateau (.singleton x) (Set.singleton_subset_iff.mpr hx)
  have hn : χ x * f x ≠ 0 := by rwa [he x rfl, one_mul]
  obtain ⟨ξ, hξ⟩ := exists_fourier_ne (cut_mul hχ hf) (bounded hχ _) hn
  exact ⟨ξ, χ, hχ, hξ⟩

section
omit [IntegrationTheory] [FourierTheory] [ElemTheory] [GenericTheory]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S]

private theorem wf_conj_neg (h : WF f ξ) : WF (fun x => conj (f x)) (-ξ) := by
  obtain ⟨χ, hχ, h⟩ := h
  refine ⟨fun x => conj (χ x), ⟨hχ.lifts.conj,
    hχ.hol.linear (starLinearEquiv K (A := KC)).toLinearMap,
    PackedZ.of_support hχ.support fun _ e => by rw [e, map_zero]⟩, ?_⟩
  simp only [← map_mul, ← conj_fourierZ]
  exact (map_ne_zero _).mpr h

theorem wf_conj : WF (fun x => conj (f x)) ξ ↔ WF f (-ξ) :=
  ⟨fun h => by simpa using wf_conj_neg h,
   fun h => by simpa only [neg_neg] using wf_conj_neg h⟩

end

section
omit [IntegrationTheory] [FourierTheory]

omit [ElemTheory] in
theorem quiet_mul {g : A → KC} (h : WF (fun x => f x * g x) ξ)
    (hf : Quiet f) : WF g ξ := by
  obtain ⟨χ, hχ, h⟩ := h
  simp only [← mul_assoc] at h
  exact ⟨_, cut_quiet hχ hf, h⟩

omit [GenericTheory] in
theorem phase_hol {D : Type} [Arcs D] {U : Set D} {φ : D → K}
    (h : Hol φ U) (hp : ∀ x ∈ U, ∀ y ∈ U, Price 0 (φ x - φ y)) :
    Hol (fun x => KC.phase (φ x)) U :=
  fun _ hf hm => (h hf hm).phase fun _ ht => hp _ (hm ht) _ (hm zero_mem_delta)

theorem saturated (h : WF f ξ) (he : Price 0 (η - ξ)) : WF f η := by
  have h' : WF (fun x => KC.phase (pairZ (η - ξ) x) * f x) η :=
    (wf_modulate_iff _).mpr (by rwa [sub_sub_cancel])
  exact quiet_mul h' ⟨((LiftsOn.const _).pairZ .id).phase,
    phase_hol (Hol.id.linear (pairZLinear _))
      (fun _ hx _ hy => (pair_price he hx).sub (pair_price he hy))⟩

end

/-! ## Reading regularity from wavefront -/

section
omit [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory]

theorem tile_iff {x y : A} (h : Price 0 (y - x)) : y ∈ tile A ↔ x ∈ tile A := by
  simp only [mem_tile]
  exact ⟨fun hy => by simpa using hy.sub h, fun hx => by simpa using h.add hx⟩

theorem disc_tile (hp : 0 ≤ p) {x : A} (hx : x ∈ tile A) : disc p x ⊆ tile A :=
  fun _ hy => (tile_iff ((mem_disc.mp hy).price.mono hp)).mpr hx

end

section
omit [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory]

private theorem arc_cut (hχ : Test χ) (hp : 0 ≤ p) {x : A} {g : K → A}
    (hg : Arc g) (hm : Set.MapsTo g delta (disc p x))
    (hf : x ∈ tile A → Arc (fun t => f (g t))) :
    Arc (fun t => χ (g t) * f (g t)) := by
  by_cases hx : x ∈ tile A
  · exact (hχ.hol hg (fun _ ht => disc_tile hp hx (hm ht))).mul (hf hx)
  · refine (Arc.const 0).congr fun t ht => ?_
    have e : χ (g t) = 0 := not_ne_iff.mp fun hn => hx
      ((tile_iff ((mem_disc.mp (hm ht)).price.mono hp)).mp (hχ.mem_of_ne hn))
    exact (mul_eq_zero_of_left e _).symm

end

omit [FourierTheory] in
private theorem plateau_disc (hp : 0 ≤ p) {x : A} (hx : x ∈ tile A) :
    ∃ χ, Test χ ∧ Set.EqOn (fun x => χ x * f x) f (disc p x) := by
  obtain ⟨s, hs, ht, h⟩ := compact_disc_zero hx
  obtain ⟨χ, hχ, he⟩ := plateau hs ht
  exact ⟨χ, hχ, fun _ hy => by simp only [he _ (h ((mem_disc.mp hy).mono hp)), one_mul]⟩

theorem arc_iff (hf : LiftsOn f (tile A)) {v : A} (hv : Price 0 v) :
    (∀ x ∈ tile A, Arc (fun t => f (x + t • v))) ↔
      ∀ ξ, WF f ξ → Price 0 (pairZ ξ v) := by
  have k χ (hc : Test χ) :=
    arc_line_iff_fourierZ (cut_mul hc hf) (bounded hc _) (v := v)
  constructor
  · rintro h ξ ⟨χ, hc, hξ⟩
    exact (k χ hc).mp (fun x => arc_cut hc le_rfl
      ((Arc.const x).add (Arc.id.smul (.const v))) (mapsTo_line_disc x hv) (h x)) ξ hξ
  · intro h x hx
    obtain ⟨χ, hc, e⟩ := plateau_disc (f := f) le_rfl hx
    exact ((k χ hc).mpr (fun ξ hξ => h ξ ⟨χ, hc, hξ⟩) x).congr
      fun _ ht => e (mapsTo_line_disc x hv ht)

theorem hol_iff (hf : LiftsOn f (tile A)) (hp : 0 ≤ p) :
    (∀ x ∈ tile A, Hol f (disc p x)) ↔ ∀ ξ, WF f ξ → Price (-p) ξ := by
  have k χ (hc : Test χ) := hol_iff_fourierZ (cut_mul hc hf) (bounded hc _) (q := p)
  constructor
  · rintro h ξ ⟨χ, hc, hξ⟩
    exact (k χ hc).mp (fun x _ hg hm => arc_cut hc hp hg hm
      fun hx => h x hx hg hm) ξ hξ
  · intro h x hx
    obtain ⟨χ, hc, e⟩ := plateau_disc (f := f) hp hx
    exact ((k χ hc).mpr (fun ξ hξ => h ξ ⟨χ, hc, hξ⟩) x).congr e

variable [ArcTheory]

theorem hol_tile_iff (hf : LiftsOn f (tile A)) :
    Hol f (tile A) ↔ ∀ ξ, WF f ξ → Price 0 ξ := by
  have h := hol_iff hf le_rfl
  rw [neg_zero] at h
  refine Iff.trans ?_ h
  exact ⟨fun h _ hx => h.mono (disc_tile le_rfl hx), fun h _ hg hm =>
    h _ (hm zero_mem_delta) hg (fun _ ht => hg.high_sub hm ht zero_mem_delta)⟩

/-! ## Differentiation -/

omit [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory] in
theorem arc_zero_pos {f : K → A} (hf : Arc f) (h : ∀ t ∈ delta, 0 < t → f t = 0) :
    ∀ t ∈ delta, f t = 0 := by
  have ha : High 0 (mon 1) := (Price.mon 1).high zero_lt_one
  have hg := hf.comp (Arc.id.add (.const (mon 1))) (fun _ ht => High.add ht ha)
  have e : Set.EqOn (fun t => f (t + mon 1)) (fun _ => 0) delta := by
    refine hg.eqOn_of_eventuallyEq (.const 0)
      (eventually_nhdsZ_iff.mpr ⟨2, fun t ht => ?_⟩)
    rw [sub_zero] at ht
    exact h _ ((ht.high (by norm_num)).add ha)
      (by linarith [(abs_lt.mp (ht.high (by norm_num : (1:ℝ) < 2)).abs_lt_mon).1])
  intro t ht
  simpa using e (High.sub ht ha)

omit [FourierTheory] [ElemTheory] in
theorem insert_arc_dif {f : K → A → KC} {v : K}
    (h : WF (fun x => difZ (fun t => f t x) 0 v) ξ)
    (ha : ∀ x ∈ tile A, Arc (fun t => f t x)) (hf : ∀ t ∈ delta, LiftsOn (f t) (tile A)) :
    ∃ t ∈ delta, 0 < t ∧ WF (f t) ξ := by
  obtain ⟨χ, hc, h⟩ := h
  let c x := KC.phase (-pairZ ξ x)
  let G t x := c x * (χ x * f t x)
  have ga x (_ : x ∈ volumeZ.set) : Arc (fun t => G t x) := by
    refine (Arc.const _).mul ?_
    by_cases e : χ x = 0
    · simp only [e, zero_mul]
      exact Arc.const _
    exact (Arc.const _).mul (ha x (hc.mem_of_ne e))
  have gi t (ht : t ∈ delta) : IntegrableZ (G t) volumeZ :=
    (integrableZ_volumeZ.mpr ⟨cut_mul hc (hf t ht), bounded hc _⟩).mul_left
      (((LiftsOn.const ξ).pairZ .id).neg.phase)
  by_contra! k
  have e : ∀ t ∈ delta, (∫ᶻ x, G t x) = 0 := by
    refine arc_zero_pos (arc_integralZ ga gi) fun t ht ht' =>
      not_ne_iff.mp fun hn => k t ht ht' ⟨χ, hc, ?_⟩
    rw [fourierZ_apply, smul_ne_zero_iff]
    exact ⟨(fourierScale_pos A).ne', hn⟩
  have hd := hasDifZ_integralZ_arc v ga gi zero_mem_delta
  have hz : (∫ᶻ x, difZ (fun t => G t x) 0 v) = 0 := by
    refine (hd.congr ?_).uniq (.const 0)
    refine eventually_nhdsZ_iff.mpr ⟨1, fun x hx => e x ?_⟩
    rw [sub_zero] at hx
    exact hx.high zero_lt_one
  rw [fourierZ_apply, smul_ne_zero_iff] at h
  refine h.2 ((integralZ_congr ?_).trans hz)
  intro x _
  change c x * (χ x * difZ _ 0 v) = difZ (fun t => c x * (χ x * f t x)) 0 v
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul, mul_zero]
    exact (HasDifZ.const 0).difZ.symm
  have d := (ha x (hc.mem_of_ne hx)).hasDifZ zero_mem_delta v
  exact ((d.linear (LinearMap.mul K KC (χ x))).linear (LinearMap.mul K KC (c x))).difZ.symm

/-! ## Products -/

section
omit [ArcTheory]

section
omit [IntegrationTheory] [ElemTheory] [FourierTheory]
  [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [AddCommGroup B] [Module K B] [Cart B] [AddCommGroup T] [Module ℝ T] [RepsCart B T]

theorem test_prod {ψ : B → KC} (hc : Test χ) (hd : Test ψ) :
    Test (fun z : A × B => χ z.1 * ψ z.2) where
  lifts := (LiftsOn.id.fst.post hc.lifts).mul (LiftsOn.id.snd.post hd.lifts)
  hol := (hc.hol.comp (Hol.id.fst) (fun _ h => h.1)).mul
    (hd.hol.comp (Hol.id.snd) (fun _ h => h.2))
  support := by
    obtain ⟨_, hs, hs', hs''⟩ := hc.support
    obtain ⟨_, ht, ht', ht''⟩ := hd.support
    exact ⟨_, hs.prod ht, Set.prod_mono hs' ht', fun _ h =>
      ⟨hs'' _ (left_ne_zero_of_mul h), ht'' _ (right_ne_zero_of_mul h)⟩⟩

private theorem test_section (hc : Test χ) {i : B → A} {g : A → B}
    (hi : Lifts i) (hh : Hol i (tile B)) (hm : Set.MapsTo i (tile B) (tile A))
    (hg : Lifts g) (hk : Set.MapsTo g (tile A) (tile B)) (e : Function.LeftInverse g i) :
    Test (fun y => χ (i y)) :=
  ⟨hi.post hc.lifts, hc.hol.comp hh hm,
    PackedZ.transport hc.support (hg.mono (Set.subset_univ _)) hk
      (fun y hy => ⟨i y, hy, e y⟩)⟩

end

omit [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory] in
private theorem of_fourier_ne (h : fourierZ f ξ ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! hh
  exact h (by rw [funext hh, fourierZ_zero])

variable {F : A × B → KC} {ζ : A × B}

omit [ElemTheory] in
theorem slice_fst (h : WF F ζ) (hf : LiftsOn F (tile (A × B))) :
    ∃ y ∈ tile B, WF (fun x => F (x, y)) ζ.1 := by
  obtain ⟨χ, hc, h⟩ := h
  rw [fourierZ_prod' (cut_mul hc hf) (bounded hc _)] at h
  obtain ⟨y, h⟩ := of_fourier_ne h
  obtain ⟨x, hn⟩ := of_fourier_ne h
  have hy := (hc.mem_of_ne (left_ne_zero_of_mul hn)).2
  exact ⟨y, hy, fun x => χ (x, y), test_section hc (LiftsOn.id.pair (.const y))
    (Hol.id.pair (.const y)) (fun _ hx => ⟨hx, hy⟩) (.fst .id) (fun _ h => h.1)
    (fun _ => rfl), h⟩

omit [ElemTheory] in
theorem slice_snd (h : WF F ζ) (hf : LiftsOn F (tile (A × B))) :
    ∃ x ∈ tile A, WF (fun y => F (x, y)) ζ.2 := by
  obtain ⟨χ, hc, h⟩ := h
  rw [fourierZ_prod (cut_mul hc hf) (bounded hc _)] at h
  obtain ⟨x, h⟩ := of_fourier_ne h
  obtain ⟨y, hn⟩ := of_fourier_ne h
  have hx := (hc.mem_of_ne (left_ne_zero_of_mul hn)).1
  exact ⟨x, hx, fun y => χ (x, y), test_section hc ((LiftsOn.const x).pair .id)
    ((Hol.const x).pair .id) (fun _ hy => ⟨hx, hy⟩) (.snd .id) (fun _ h => h.2)
    (fun _ => rfl), h⟩

theorem volume {s : Set B}
    (h : WF (fun x => ∫ᶻ y, F (x, y)) ξ) (hf : LiftsOn F (tile (A × B)))
    (hs : CompactZ s) (ht : s ⊆ tile B)
    (hp : ∀ x ∈ tile A, ∀ y, F (x, y) ≠ 0 → y ∈ s) :
    WF F (ξ, 0) := by
  obtain ⟨χ, hc, h⟩ := h
  obtain ⟨ψ, hd, he⟩ := plateau hs ht
  have k := test_prod hc hd
  refine ⟨_, k, ?_⟩
  rw [fourierZ_prod (cut_mul k hf) (bounded k _)]
  have e x : fourierZ (fun y => χ x * ψ y * F (x, y)) 0 =
      KC.ofK (fourierScale B) • (χ x * ∫ᶻ y, F (x, y)) := by
    rw [fourierZ_apply]
    simp only [pairZ_zero_left, neg_zero, KC.phase_zero, one_smul]
    rw [KC.smul_def, smul_eq_mul, ← integralZ_const_mul_c _ (χ x)]
    refine congrArg _ (integralZ_congr ?_)
    intro y _
    by_cases hx : χ x = 0
    · simp [hx]
    by_cases hy : F (x, y) = 0
    · simp [hy]
    simp [he y (hp x (hc.mem_of_ne hx) y hy)]
  simp only [e, fourierZ_smul]
  exact smul_ne_zero (by simpa using (fourierScale_pos B).ne') h

end

/-! ## Pullbacks, phase localization -/

/-- A hol phase which has variation of price p contributes at most
frequencies of price p, for nonpositive p. -/
private theorem residual {R : A → K} (hh : Quiet R) (hp : p ≤ 0)
    (hb : ∀ x ∈ tile A, Price p (R x - R 0))
    (h : WF (fun x => KC.phase (R x)) ξ) : Price p ξ := by
  have h0 := neg_nonneg.mpr hp
  rw [← neg_neg p]
  refine (hol_iff hh.lifts.phase h0).mp (fun x hx => ?_) ξ h
  refine phase_hol (hh.hol.mono (disc_tile h0 hx)) fun y hy z hz => ?_
  have sub := disc_tile le_rfl hx
  have dyz : Price (-p) (y - z) := by
    simpa using ((mem_disc.mp hy).sub (mem_disc.mp hz)).price
  have a := ((hh.hol.sub (.const (R 0))).mono sub).price_sub_disc
    (fun _ hu => hb _ (sub hu))
    ((mem_disc.mp hy).mono h0) ((mem_disc.mp hz).mono h0) dyz
  simpa using a

theorem phase (L : A →ₗ[K] K) {φ : A → K}
    (h : WF (fun x => KC.phase (φ x)) ξ) (hh : Quiet φ)
    (hb : ∀ x ∈ tile A, Price p (φ x - φ 0 - L x)) :
    ∀ x ∈ tile A, Price (min 0 p) (pairZ ξ x - L x) := by
  obtain ⟨η, e⟩ := pair_repr L
  let R x := φ x - L x
  have h' : WF (fun x => KC.phase (R x)) (ξ - η) := by
    rw [← wf_modulate_iff]
    simpa only [R, e, ← KC.phase_add, add_sub_cancel]
  have hR : Quiet R :=
    ⟨hh.lifts.sub (LiftsOn.id.linear _), hh.hol.sub (Hol.id.linear _)⟩
  have hp x (hx : x ∈ tile A) : Price (min 0 p) (R x - R 0) := by
    have k := (hb x hx).mono (min_le_right 0 p)
    rw [sub_right_comm] at k
    simpa [R] using k
  intro x hx
  rw [← e, ← pairZ_sub_left]
  exact pair_price (residual hR (min_le_left ..) hp h') hx

omit [AddCommGroup A] [Module K A] [Cart A] [Module ℝ S] [AddCommGroup S] [RepsCart A S]
  [GenericTheory] [FourierTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
private theorem quiet_pair {g : A → B} (hg : Quiet g) (η : B) :
    Quiet (fun x => pairZ η (g x)) :=
  ⟨hg.lifts.linear (pairZLinear η), hg.hol.linear (pairZLinear η)⟩

theorem affine {f : B → KC} {L : A →ₗ[K] B} {y}
    (h : WF (fun x => f (y + L x)) ξ) (hf : LiftsOn f (tile B))
    (hm : Set.MapsTo L (tile A) (tile B)) (hy : y ∈ tile B) :
    ∃ η, WF f η ∧ ∀ x ∈ tile A, Price 0 (pairZ ξ x - pairZ η (L x)) := by
  have hg : Quiet (fun x => y + L x) :=
    ⟨(LiftsOn.const y).add (LiftsOn.id.linear L),
     (Hol.const y).add (Hol.id.linear L)⟩
  obtain ⟨η, he, h⟩ := insert_comp h hf hg.lifts (fun _ hx => Price.add hy (hm hx))
  refine ⟨η, he, ?_⟩
  have k := phase ((pairZLinear η).comp L) (p := 0) h (quiet_pair hg η)
  rw [min_self] at k
  refine k fun x _ => ?_
  simp only [pairZ_add_right, map_zero, add_zero, add_sub_cancel_left,
    LinearMap.comp_apply, pairZLinear_apply, sub_self]
  exact .zero

theorem translate {x} (h : WF (fun y => f (x + y)) ξ)
    (hf : LiftsOn f (tile A)) (hx : x ∈ tile A) : WF f ξ := by
  obtain ⟨η, hη, hp⟩ := affine (L := .id) h hf (fun _ hy => hy) hx
  refine saturated hη (price_of_pair ?_)
  simpa only [pairZ_sub_left]

/-- Derivative doesn't add wavefront (use infinitesimal translations). -/
theorem insert_dif {v} (h : WF (fun x => difZ f x v) ξ) (hf : LiftsOn f (tile A))
    (hh : ∀ x ∈ tile A, Hol f (disc p x)) : WF f ξ := by
  obtain ⟨q, hv⟩ := exists_price v
  let a := mon (max p 0 - q)
  let w := a • v
  have hw : Price (max p 0) w := by
    simpa using (Price.mon (max p 0 - q)).smul hv
  let F (t : K) x := f (t • w + x)
  have ht t (ht : t ∈ delta) : Price 0 (t • w) := by
    simpa using (mem_delta.mp ht).price.smul (hw.mono (le_max_right ..))
  have ha x (hx : x ∈ tile A) : Arc (fun t => F t x) := by
    simp only [F, add_comm _ x]
    exact hh x hx (.line x w) (mapsTo_line_disc x (hw.mono (le_max_left ..)))
  have e x : difZ (fun t => F t x) 0 a⁻¹ = difZ f x v := by
    rw [← difZ_line, ← difZ_line (f := f)]
    simp only [F, zero_add, smul_eq_mul, w, mul_smul,
      inv_smul_smul₀ (show a ≠ 0 from (mon_pos _).ne'), add_comm _ x]
  obtain ⟨t, ht', _, h'⟩ := insert_arc_dif (f := F) (v := a⁻¹)
    (h.congr fun _ _ => (e _).symm) ha
    (fun t ht' => hf.comp ((LiftsOn.const _).add .id) fun _ hx => (ht t ht').add hx)
  exact translate h' hf (ht t ht')

/-! ## More on slices -/

variable {F : A × B → KC}

theorem extend_fst {y} (h : WF (fun x => F (x, y)) ξ)
    (hf : LiftsOn F (tile (A × B))) (hy : y ∈ tile B) : ∃ η, WF F (ξ, η) := by
  let L := LinearMap.inl K A B
  have h' : WF (fun x => F ((0, y) + L x)) ξ :=
    h.congr fun x _ => by simp [L]
  obtain ⟨η, hη, hp⟩ := affine h' hf
    (fun _ hx => ⟨hx, Price.zero⟩) ⟨Price.zero, hy⟩
  refine ⟨η.2, saturated hη ⟨price_of_pair ?_, by simp⟩⟩
  simpa [L, pairZ_prod, pairZ_sub_left] using hp

theorem extend_snd {x} {η : B} (h : WF (fun y => F (x, y)) η)
    (hf : LiftsOn F (tile (A × B))) (hx : x ∈ tile A) : ∃ ξ, WF F (ξ, η) := by
  let L := LinearMap.inr K A B
  have h' : WF (fun y => F ((x, 0) + L y)) η :=
    h.congr fun y _ => by simp [L]
  obtain ⟨ξ, hξ, hp⟩ := affine h' hf
    (fun _ hy => ⟨Price.zero, hy⟩) ⟨hx, Price.zero⟩
  refine ⟨ξ.1, saturated hξ ⟨by simp, price_of_pair ?_⟩⟩
  simpa [L, pairZ_prod, pairZ_sub_left] using hp

theorem eval {g : A → B} (h : WF (fun x => F (x, g x)) ξ)
    (hf : LiftsOn F (tile (A × B)))
    (hh : ∀ x ∈ tile A, Hol (fun y => F (x, y)) (tile B))
    (hg : Quiet g) (hm : Set.MapsTo g (tile A) (tile B)) :
    ∃ y ∈ tile B, WF (fun x => F (x, y)) ξ := by
  have q : Quiet (fun x => (x, g x)) := ⟨LiftsOn.id.pair hg.lifts, Hol.id.pair hg.hol⟩
  obtain ⟨η, hη, k⟩ := insert_comp h hf q.lifts (fun _ hx => ⟨hx, hm hx⟩)
  obtain ⟨x, hx, he⟩ := slice_snd hη hf
  have low := (hol_tile_iff
    (hf.comp ((LiftsOn.const x).pair .id) (fun _ hy => ⟨hx, hy⟩))).mp (hh x hx) _ he
  obtain ⟨y, hy, hw⟩ := slice_fst hη hf
  refine ⟨y, hy, saturated hw (price_of_pair ?_)⟩
  have e := phase (pairZLinear η.1) (p := 0) k (quiet_pair q η)
  rw [min_self] at e
  simp only [pairZ_sub_left]
  refine e fun x hx => ?_
  simp only [pairZ_prod, pairZ_zero_right, zero_add, pairZLinear_apply]
  rw [sub_right_comm, add_sub_cancel_left]
  exact (pair_price low (hm hx)).sub (pair_price low (hm Price.zero))

/-- A finer tile somewhere detects a given frequency after rescaling.
Look on the product of tiles (large-tile translation, small-tile variable):
the full pair of frequencies is determined modulo price zero from the
large-tile frequency. -/
theorem zoom {c : K} (h : WF f ξ) (hf : LiftsOn f (tile A)) (hc : Price 0 c) :
    ∃ x ∈ tile A, WF (fun y => f (x + c • y)) (c • ξ) := by
  let L := LinearMap.fst K A A + c • LinearMap.snd K A A
  have hs {x : A} (hx : Price 0 x) : Price 0 (c • x) := by simpa using hc.smul hx
  have hm : Set.MapsTo L (tile (A × A)) (tile A) := fun _ hz => Price.add hz.1 (hs hz.2)
  have hl := hf.comp (LiftsOn.id.linear L) hm
  have hw : WF (fun x => f (L (x, 0))) ξ := h.congr fun x _ => by simp [L]
  obtain ⟨η, hη⟩ := extend_fst hw hl Price.zero
  obtain ⟨_, _, hp⟩ := affine (y := 0) (ξ := (ξ, η)) (by simpa using hη) hf hm Price.zero
  obtain ⟨x, hx, h'⟩ := slice_snd hη hl
  refine ⟨x, hx, saturated h' (price_of_pair fun y hy => ?_)⟩
  have e := hp (c • y, -y) ⟨hs hy, Price.neg hy⟩
  simpa [L, pairZ_prod, pairZ_smul_left, pairZ_smul_right, pairZ_sub_left, ← sub_eq_add_neg]
    using e

/-! ## Absorbing small errors, near identity -/

omit [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [IntegrationTheory] [FourierTheory] [ArcTheory] [GenericTheory] [ElemTheory] in
theorem absorb (hp : 0 < p) (hξ : Price (-p) ξ)
    (h : ∀ q, Price q η → Price (min 0 (p + q)) (ξ - η)) :
    Price 0 (ξ - η) := by
  suffices hη : Price (-p) η by simpa using h _ hη
  by_cases e : η = 0
  · rw [e]; exact .zero
  obtain ⟨q, he⟩ := exists_exact e
  have h' := (hξ.mono (min_le_left (-p) (p + q))).sub
    ((h q he.price).mono (min_le_min_right _ (neg_nonpos.mpr hp.le)))
  rw [sub_sub_cancel, he.price_iff, min_le_iff] at h'
  exact he.price.mono (h'.resolve_right (by linarith))

/-- Error formula for a phase generated by a near-affine pullback. -/
theorem phase_pair {g : A → B} {η : B} (L : A →ₗ[K] B)
    (h : WF (fun x => KC.phase (pairZ η (g x))) ξ)
    (hg : Quiet g) (hr : ∀ x ∈ tile A, Price p (g x - g 0 - L x)) (he : Price q η) :
    ∀ x ∈ tile A, Price (min 0 (p + q)) (pairZ ξ x - pairZ η (L x)) :=
  phase ((pairZLinear η).comp L) h (quiet_pair hg η) fun x hx => by
    have k := he.pairZ (hr x hx)
    rwa [pairZ_sub_right, pairZ_sub_right, add_comm] at k

theorem near_id {g : A → A} (h : WF (fun x => f (g x)) ξ)
    (hf : LiftsOn f (tile A)) (hg : Quiet g) (h0 : g 0 ∈ tile A)
    (hr : ∀ x ∈ tile A, Price p (g x - g 0 - x)) (hp : 0 < p)
    (hξ : Price (-p) ξ) : WF f ξ := by
  have hm : Set.MapsTo g (tile A) (tile A) := by
    intro x hx
    have k := (((hr x hx).mono hp.le).add hx).add h0
    simpa only [sub_add_cancel, mem_tile] using k
  obtain ⟨η, hη, h⟩ := insert_comp h hf hg.lifts hm
  refine saturated hη (absorb hp hξ fun q he => price_of_pair fun x hx => ?_)
  rw [pairZ_sub_left]
  exact phase_pair .id h hg hr he x hx

/-! ## Rooms

We look at a map which extends to a larger disc about the tile;
there, in larger units, it has unit-scale regularity and size.
We have Taylor estimates by the arc theory.
-/

variable {g : A → B} {x y : A}

section
omit [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [AddCommGroup T] [Module ℝ T] [RepsCart B T]

omit [Reps A S] in
theorem arc_remainder {f : K → A} (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    {t : K} (ht : t ∈ delta) (hq : Price q t) :
    Price (q + (q + p)) (f t - f 0 - t • difZ f 0 1) := by
  have k := h.shift.price_shift (h.price_shift hp) _ ht
  have e : shiftZ f 0 = difZ f 0 1 := slopeZ_zero ..
  have a := hq.smul (hq.smul k)
  rwa [smul_shiftZ, smul_sub, smul_shiftZ, e] at a

omit [Reps A S] [Reps B T] in
theorem disc_remainder {r : ℝ} {c : A}
    (h : Hol g (disc r c)) (hp : ∀ z ∈ disc r c, Price p (g z))
    (hx : x ∈ disc r c) (hy : y ∈ disc r c) (hq : Price q (y - x)) :
    Price (p + 2 * (q - r)) (g y - g x - difZ g x (y - x)) := by
  rcases le_or_gt q r with hqr | hqr
  · exact ((h.price_sub_disc hp hy hx hq).sub (h.price_difZ_disc hp hx hq)).mono
      (by linarith)
  let v := mon (-(q - r)) • (y - x)
  have hv : Price r v := ((Price.mon _).smul hq).mono (by linarith)
  have hm : Set.MapsTo (fun t => x + t • v) delta (disc r c) :=
    fun _ ht => disc_subset hx (mapsTo_line_disc x hv ht)
  have e : mon (q - r) • v = y - x := by
    unfold v
    rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne']
  have ha := h (.line x v) hm
  have k := arc_remainder ha (fun _ ht => hp _ (hm ht))
    ((Price.mon _).high (sub_pos.mpr hqr)) (Price.mon _)
  rw [difZ_line, ← ((hasDifZ_of_arc ha).dir_smul (mon (q - r))).difZ, e, add_sub_cancel,
    zero_smul, add_zero] at k
  exact k.mono (by linarith)

omit [Reps A S] [ArcTheory] [Zoom] [Module K A] [Arcs A] [Cart A] in
theorem tile_sub (hp : 0 < p) : tile A ⊆ disc (-p) 0 := by
  intro x hx
  rw [mem_disc, sub_zero]
  exact Price.high hx (neg_lt_zero.mpr hp)

omit [ArcTheory] [Module K A] [Cart A] [Module K B] [Cart B] in
private theorem size_room (h : Room p g) (x) (hx : x ∈ disc (-p) 0) :
    Price (-p) (g x) := by
  simpa using (mem_disc.mp (h.maps hx)).price

theorem lip (h : Room p g) (hx : x ∈ disc (-p) 0) (hy : y ∈ disc (-p) 0)
    (hq : Price q (x - y)) : Price q (g x - g y) :=
  (h.hol.price_sub_disc (size_room h) hx hy hq).mono (by linarith)

theorem price_dif (h : Room p g) (hx : x ∈ disc (-p) 0) {v} (hv : Price q v) :
    Price q (difZ g x v) :=
  (h.hol.price_difZ_disc (size_room h) hx hv).mono (by linarith)

theorem remainder (h : Room p g) (hx : x ∈ disc (-p) 0) (hy : y ∈ disc (-p) 0)
    (hq : Price q (y - x)) : Price (p + 2 * q) (g y - g x - difZ g x (y - x)) :=
  (disc_remainder h.hol (size_room h) hx hy hq).mono (by linarith)

omit [ArcTheory] [Module K A] [Cart A] [Module K B] [Cart B] in
theorem quiet (h : Room p g) : Quiet g :=
  ⟨h.lifts.mono (tile_sub h.pos), h.hol.mono (tile_sub h.pos)⟩

theorem maps_tile (h : Room p g) (h0 : g 0 ∈ tile B) :
    Set.MapsTo g (tile A) (tile B) := by
  intro x hx
  have k := lip h (tile_sub h.pos hx) mem_disc_self (q := 0) (by rw [sub_zero]; exact hx)
  exact (tile_iff k).mpr h0

omit [Reps A S] [ArcTheory] in
theorem tile_near (hx : x ∈ tile A) : NearZ x (tile A) := ⟨_, disc_tile le_rfl hx⟩

omit [Reps A S] [Reps B T] in
theorem dif_left_inv {h : B → A} {s}
    (hg : HolAt g x) (hh : HolAt h (g x)) (hi : Set.LeftInvOn h g s)
    (hx : NearZ x s) (v) :
    difZ h (g x) (difZ g x v) = v := by
  rw [← hh.difZ_comp hg]
  exact (difZ_congr (Filter.eventually_of_mem (mem_nhdsZ.mpr hx)
    fun _ hy => hi hy) v).trans (difZ_id ..)

/-- Single tangent linear part controls variation on the tile. -/
theorem remainder_tile (h : Room p g) (hx : x ∈ tile A) (hy : y ∈ tile A) :
    Price p (g y - g 0 - difZ g x y) := by
  let L := ((quiet h).hol.atZ (tile_near hx)).difZLinear
  have r z (hz : z ∈ tile A) : Price p (g z - g x - L (z - x)) := by
    have a := remainder h (tile_sub h.pos hx) (tile_sub h.pos hz) (Price.sub hz hx)
    rw [mul_zero, add_zero] at a
    exact a
  have a := (r y hy).sub (r 0 Price.zero)
  rwa [sub_sub_sub_comm, ← map_sub, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right, sub_zero] at a

end

theorem room {f : B → KC} (h : WF (fun x => f (g x)) ξ)
    (hf : LiftsOn f (tile B)) (hg : Room p g) (h0 : g 0 ∈ tile B) :
    ∃ η, WF f η ∧ ∀ q, Price q η →
      ∀ x ∈ tile A, ∀ v ∈ tile A,
      Price (min 0 (p + q)) (pairZ ξ v - pairZ η (difZ g x v)) := by
  obtain ⟨η, hη, h⟩ := insert_comp h hf (quiet hg).lifts (maps_tile hg h0)
  exact ⟨η, hη, fun _ he _ hx =>
    phase_pair ((quiet hg).hol.atZ (tile_near hx)).difZLinear h (quiet hg)
      (fun _ => remainder_tile hg hx) he⟩

theorem iso {f : B → KC} {h : B → A} (hw : WF (fun x => f (g x)) ξ)
    (hf : LiftsOn f (tile B)) (hg : Room p g) (h0 : g 0 ∈ tile B)
    (hh : Room p h) (hl : Set.LeftInvOn h g (tile A)) (hr : Set.LeftInvOn g h (tile B))
    (hξ : Price (-p) ξ) (hx : x ∈ tile A) :
    ∃ η, WF f η ∧ Price (-p) η ∧ ∀ v, pairZ ξ v = pairZ η (difZ g x v) := by
  have hy := maps_tile hg h0 hx
  have ga := (quiet hg).hol.atZ (tile_near hx)
  have ha := (quiet hh).hol.atZ (tile_near hy)
  -- Take the candidate determined by the exact relation
  obtain ⟨ζ, e⟩ := pair_repr ((pairZLinear ξ).comp ha.difZLinear)
  simp only [LinearMap.comp_apply, HolAt.difZLinear_apply, pairZLinear_apply] at e
  have k w (hw : w ∈ tile B) : Price 0 (difZ h (g x) w) :=
    price_dif hh (tile_sub hh.pos hy) hw
  have hζ : Price (-p) ζ := price_of_pair fun w hw => by
    rw [e]
    exact pair_price hξ (k w hw)
  refine ⟨ζ, ?_, hζ, fun v => by rw [e, dif_left_inv ga ha hl (tile_near hx)]⟩
  -- Compare with what wavefront insertion gives us
  obtain ⟨η, hη, hp⟩ := room hw hf hg h0
  refine saturated hη (absorb hg.pos hζ fun q he => price_of_pair fun w hw => ?_)
  have eq := dif_left_inv ha (by rwa [hl hx]) hr (tile_near hy) w
  rw [hl hx] at eq
  have a := hp q he x hx _ (k w hw)
  rw [pairZ_sub_left, e]
  rwa [eq] at a

end OnTile
end

/-! ## Providing local wavefront calculus -/

section

open ZoomCalc

theorem provideLocal [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    [FourierTheory] : LocalTheory where
  exists_plateau := OnTile.plateau
  lifts_cut := OnTile.cut
  lifts_mul := OnTile.cut_mul
  mul_quiet := OnTile.cut_quiet
  mul_prod := OnTile.test_prod
  exists_wf := OnTile.wf_exists
  saturate := OnTile.saturated
  wf_conj_iff := OnTile.wf_conj
  of_quiet_mul := OnTile.quiet_mul
  arc_iff_wf := fun hf => OnTile.arc_iff hf
  hol_iff_wf := OnTile.hol_iff
  hol_tile_iff_wf := OnTile.hol_tile_iff
  of_approx := OnTile.insert_approx
  of_arc_difZ := OnTile.insert_arc_dif
  of_difZ := OnTile.insert_dif
  insert_wf := OnTile.insertion
  of_integralZ := OnTile.insert_integral
  of_mul := OnTile.insert_mul
  of_comp := OnTile.insert_comp
  fst := OnTile.slice_fst
  snd := OnTile.slice_snd
  of_fst := OnTile.extend_fst
  of_snd := OnTile.extend_snd
  of_eval := OnTile.eval
  of_volumeZ := OnTile.volume
  of_phase := fun L _ => OnTile.phase L
  of_near_id := OnTile.near_id
  of_affine := OnTile.affine
  of_translate := OnTile.translate
  zoom_in := OnTile.zoom
  quiet := OnTile.quiet
  lip := fun h => OnTile.lip h
  price_dif := fun h _ _ _ hx => OnTile.price_dif h hx
  remainder := fun h => OnTile.remainder h
  maps_tile := OnTile.maps_tile
  of_room := OnTile.room
  of_iso := OnTile.iso

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.provideLocal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
