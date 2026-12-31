module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OrbitBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Changing profile representatives in the aperture law

The Borel-profile result applies also with completed-measurable
representatives. For orbitwise conditions (e.g. a thin leg) one can
arrange agreement simultaneously on whole orbits: discard a Borel
saturated null set across *all* finite places for countably many
tests. Slots depend only on a.e. class already; and here we give
invariance for the overlap integral.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.MeasureTheory
open scoped BigOperators NNReal

set_option autoImplicit false

open Set Filter TimeGroup Multiplicative

variable {K : Type} [Field K] [NumberField K] {ι : Type*}
local notation "G" => Gal(K/ℚ)

/-- Horizontal saturation even for label changes not in the inertia orbit. -/
def PitchStable (s : Set (TimeGroup G)) : Prop :=
  ∀ (p : Nat.Primes) (j : ℤ) {x y : TimeGroup G},
    y.1.toAdd = x.1.toAdd + j * logPrime p → x ∈ s → y ∈ s

private theorem saturated {r : TimeGroup G → Prop} (hr : ∀ᵐ x ∂kappa G, r x) :
    ∃ s : Set (TimeGroup G),
      MeasurableSet s ∧ (∀ᵐ x ∂kappa G, x ∈ s) ∧
        (∀ x ∈ s, r x) ∧ PitchStable s := by
  obtain ⟨t, hsub, ht, hm⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  let move (i : Nat.Primes × ℤ × G) : TimeGroup G :=
    (ofAdd (i.2.1 * logPrime i.1), i.2.2)
  refine ⟨⋂ l : List _, (· * (l.map move).prod) ⁻¹' tᶜ, ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.iInter (fun _ => ht.compl.preimage (measurable_mul_const _))
  · simp only [mem_iInter, mem_preimage, ae_all_iff]
    have ha : ∀ᵐ x ∂kappa G, x ∈ tᶜ := by simpa [ae_iff]
    exact fun l => (measurePreserving_mul_right (kappa G) (l.map move).prod).quasiMeasurePreserving.ae ha
  · intro x hx
    have hy : x ∈ tᶜ := by simpa using mem_iInter.mp hx []
    exact not_not.mp (fun h => hy (hsub h))
  · intro p j x y he hx
    let i := (p, j, x.2⁻¹ * y.2)
    have hy : x * move i = y :=
      Prod.ext (toAdd.injective he.symm) (mul_inv_cancel_left ..)
    rw [← hy]
    exact mem_iInter.mpr (fun l => by
      simpa [mem_preimage, mul_assoc] using mem_iInter.mp hx (i::l))

/-- Simultaneously reshape a family to Borel profiles; discard a common null
set, saturated even under all pitch shifts. -/
structure Reshape (f : ι → TimeGroup G → ℝ) (s : Set (TimeGroup G))
    (P : ι → Profile G) : Prop where
  measurable : MeasurableSet s
  conull : ∀ᵐ x ∂kappa G, x ∈ s
  pitch : PitchStable s
  eq (i) {x} (hx : x ∈ s) : P i x = f i x
  zero (i) {x} (hx : x ∉ s) : P i x = 0

variable {f : ι → TimeGroup Gal(K/ℚ) → ℝ}

/-- Use with `Profile.of_aemeasurable`. The extra condition r lets the
orbitwise hypotheses be imposed almost everywhere. -/
theorem exists_reshape [Countable ι]
    (hf : ∀ i, ∃ q : Profile G, f i =ᵐ[kappa G] q)
    {r : TimeGroup G → Prop} (hr : ∀ᵐ x ∂kappa G, r x) :
    ∃ s P, Reshape f s P ∧ ∀ x ∈ s, r x := by
  choose q hq using hf
  obtain ⟨s,hms,ha,hg,hp⟩ := saturated (hr.and (ae_all_iff.mpr hq))
  exact ⟨s, fun i => (q i).restrict hms, ⟨hms,ha,hp, fun i _ hx =>
    (indicator_of_mem hx (q i)).trans ((hg _ hx).2 i).symm,
    fun _ _ hx => indicator_of_notMem hx _⟩,
    fun x hx => (hg x hx).1⟩

namespace Reshape

variable {s : Set (TimeGroup Gal(K/ℚ))} {P : ι → Profile Gal(K/ℚ)}
  (h : Reshape f s P) {i : ι}
include h

theorem ae_eq (i) : (P i : TimeGroup G → ℝ) =ᵐ[kappa G] f i :=
  h.conull.mono fun _ hx => h.eq i hx

theorem at_support {x} (hx : P i x ≠ 0) : x ∈ s ∧ f i x ≠ 0 := by
  have hx' : x ∈ s := not_not.mp (fun h' => hx (h.zero _ h'))
  exact ⟨hx', h.eq i hx' ▸ hx⟩

variable [IsGalois ℚ K] {v : FinPlace K}

theorem orbit {x y} (ho : Orbit v x y) : x ∈ s → y ∈ s :=
  let ⟨j, hj, _⟩ := ho
  h.pitch _ j hj

theorem formula (v : FinPlace K) (i j : ι) :
    let g : TimeGroup G → ℝ := fun x => f i x * ∑' y, f j y * contact v x y
    (∀ᵐ x ∂kappa G, {y | f j y * contact v x y ≠ 0}.Finite) ∧
    Integrable g (kappa G) ∧
    overlap v (P i) (P j) = ∫ x, g x ∂kappa G := by
  intro g
  refine ⟨?_, ?_⟩
  · obtain ⟨_,hn⟩ := orbit_cover v (P j)
    refine h.conull.mono (fun x hx => ?_)
    obtain ⟨t,_,ht⟩ := hn x
    refine t.finite_toSet.subset ?_
    intro y hy
    obtain ⟨hf,hc⟩ := mul_ne_zero_iff.mp (show f j y * contact v x y ≠ 0 from hy)
    have ho := not_not.mp (mt contact_off hc)
    exact ht y ho ((h.eq j (h.orbit ho hx)).trans_ne hf)
  · have e : (fun x => P i x * potential v (P j) x) =ᵐ[kappa G] g := by
      refine h.conull.mono (fun x hx => congrArg₂ (·*·) (h.eq i hx) (tsum_congr ?_))
      intro y
      by_cases ho : Orbit v x y
      · rw [h.eq j (h.orbit ho hx)]
      · rw [contact_off ho, mul_zero, mul_zero]
    exact ⟨(integrable_overlap ..).congr e, integral_congr_ae e⟩

variable {j : ι}

/-- Bound with the advertised dependencies (one may of course use
common bounds for both increments). Take n,m=1 for legs. -/
theorem depth {a b c : ℝ} {n m : ℕ}
    (hp : 0 ≤ (a + b) * c)
    (ha : ∀ x ∈ s, f i x ≠ 0 → f i x ≤ a)
    (hb : ∀ y ∈ s, f j y ≠ 0 → f j y ≤ b)
    (hc : ∀ x ∈ s, ∀ y ∈ s, Orbit v x y → f i x ≠ 0 → f j y ≠ 0 → contact v x y ≤ c)
    (hn : ∀ z (u : Finset (TimeGroup G)),
      (∀ x ∈ u, x ∈ s ∧ Orbit v z x ∧ f i x ≠ 0) → u.card ≤ n)
    (hm : ∀ z (u : Finset (TimeGroup G)),
      (∀ y ∈ u, y ∈ s ∧ Orbit v z y ∧ f j y ≠ 0) → u.card ≤ m) :
    DepthBound v (P i) (P j) (n * (m * ((a + b) * c))) := by
  intro z u t hx hy
  have hu : (u.card : ℝ) ≤ n := by
    exact_mod_cast hn z u fun x hxu =>
      let hxu' := h.at_support (hx x hxu).2
      ⟨hxu'.1,(hx x hxu).1,hxu'.2⟩
  have ht : (t.card : ℝ) ≤ m := by
    exact_mod_cast hm z t fun y hyt =>
      let hyt' := h.at_support (hy y hyt).2
      ⟨hyt'.1,(hy y hyt).1,hyt'.2⟩
  apply le_trans (b := ∑ _ ∈ u, ∑ _ ∈ t, (a + b) * c)
  · refine Finset.sum_le_sum fun x hxu => Finset.sum_le_sum fun y hyt => ?_
    obtain ⟨hxs,hx'⟩ := h.at_support (hx x hxu).2
    obtain ⟨hys,hy'⟩ := h.at_support (hy y hyt).2
    have hab := add_le_add ((h.eq i hxs).trans_le (ha x hxs hx'))
      ((h.eq j hys).trans_le (hb y hys hy'))
    exact mul_le_mul hab
      (hc x hxs y hys ((hx x hxu).1.symm.trans (hy y hyt).1) hx' hy')
      (contact_nonneg ..)
      ((add_nonneg ((P i).nonneg _) ((P j).nonneg _)).trans hab)
  · simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul hu (mul_le_mul_of_nonneg_right ht hp) (by positivity) (by positivity)

theorem thin
    (ht : ∀ x ∈ s, ∀ y ∈ s, Orbit v x y → f i x ≠ 0 → f i y ≠ 0 → x = y) :
    ThinOrbits v (P i) := by
  intro x y ho hx hy
  obtain ⟨xs,hx'⟩ := h.at_support hx
  obtain ⟨ys,hy'⟩ := h.at_support hy
  exact ht x xs y ys ho hx' hy'

theorem depth_legs {a b c : ℝ}
    (hp : 0 ≤ (a + b) * c)
    (hi : ThinOrbits v (P i)) (hj : ThinOrbits v (P j))
    (hc : ∀ x ∈ s, ∀ y ∈ s, Orbit v x y → f i x ≠ 0 → f j y ≠ 0 →
      f i x = a ∧ f j y = b ∧ contact v x y ≤ c) :
    DepthBound v (P i) (P j) ((a + b) * c) := by
  refine depthBound_of_thin hi hj hp (fun x y ho hx hy => ?_)
  obtain ⟨xs,hx'⟩ := h.at_support hx
  obtain ⟨ys,hy'⟩ := h.at_support hy
  obtain ⟨hxa,hyb,hc'⟩ := hc x xs y ys ho hx' hy'
  rw [← (h.eq i xs).trans hxa, ← (h.eq j ys).trans hyb]
  exact mul_le_mul_of_nonneg_left hc' (add_nonneg ((P i).nonneg _) ((P j).nonneg _))

theorem matched {D : ℝ}
    (hD : ∀ x ∈ s, f i x ≠ 0 → ∃ y, D ≤ (f j y - f i x) * contact v x y) :
    MatchedThrough v (P i) (P j) D := by
  intro x hx
  obtain ⟨xs,hx'⟩ := h.at_support hx
  obtain ⟨y,hy⟩ := hD x xs hx'
  refine ⟨y, ?_⟩
  by_cases ho : Orbit v x y
  · simpa [h.eq j (h.orbit ho xs), h.eq i xs]
  · simpa [contact_off ho] using hy

theorem through_legs {a b c D : ℝ} (hd : D ≤ max (b-a) 0 * c)
    (hc : a < b → ∀ x ∈ s, f i x ≠ 0 → ∃ y, f i x = a ∧ f j y = b ∧ c ≤ contact v x y) :
    MatchedThrough v (P i) (P j) D := by
  refine h.matched (fun x xs hx => ?_)
  rcases lt_or_ge 0 (b-a) with hl|hl
  · obtain ⟨y,hxa,hyb,hy⟩ := hc (sub_pos.mp hl) x xs hx
    refine ⟨y, hd.trans ?_⟩
    rw [max_eq_left hl.le,hxa,hyb]
    exact mul_le_mul_of_nonneg_left hy hl.le
  · exact ⟨x, hd.trans (by rw [contact_self,max_eq_right hl,mul_zero,zero_mul])⟩

end Reshape

variable [IsGalois ℚ K] {v : FinPlace K}

/-- Comparison for a part of a fundamental domain (time in a single
period and a single representative per label coset) and its translates.
The two translated points are in the same orbit iff the domain parameters
are equal. -/
theorem orbit_fundamental
    {x y z t : TimeGroup G} (hx : Orbit v x z) (hy : Orbit v y t)
    (px : x.1.toAdd ∈ Ico 0 (logPrime v.p))
    (py : y.1.toAdd ∈ Ico 0 (logPrime v.p))
    (section_eval : x.1 = y.1 → x.2⁻¹ * y.2 ∈ v.inertia ℚ → x.2 = y.2) :
    Orbit v z t ↔ x = y := by
  constructor
  · intro ho
    obtain ⟨he,hi⟩ := ((hx.trans ho).trans hy.symm).close
      (abs_lt.mpr ⟨by linarith [px.2,py.1],by linarith [px.1,py.2]⟩)
    exact Prod.ext he (section_eval he hi)
  · rintro rfl
    exact hx.symm.trans hy

/-- Every orbit reaches the fundamental domain. -/
theorem orbit_basepoint {s : Set G}
    (h : ∀ g, ∃ r ∈ s, r⁻¹ * g ∈ v.inertia ℚ)
    (z : TimeGroup G) :
    ∃ x, Orbit v x z ∧ x.1.toAdd ∈ Ico 0 (logPrime v.p) ∧ x.2 ∈ s := by
  obtain ⟨j, hj, _⟩ := existsUnique_sub_zsmul_mem_Ico (logPrime_pos v.p) z.1.toAdd 0
  rw [zsmul_eq_mul, zero_add] at hj
  obtain ⟨r, hr, hi⟩ := h (z.2 * (v.arFrob ℚ ^ j)⁻¹)
  refine ⟨(ofAdd (z.1.toAdd - j * logPrime v.p), r), ⟨j, ?_, ?_⟩, hj, hr⟩
  · exact (sub_add_cancel ..).symm
  · rwa [Matched, mul_assoc]

omit [IsGalois ℚ K] in
/-- Can choose such representatives. -/
theorem exists_orbit_reps (v : FinPlace K) :
    ∃ s : Set G, (∀ g, ∃ r ∈ s, r⁻¹ * g ∈ v.inertia ℚ) ∧
      ∀ r ∈ s, ∀ t ∈ s, r⁻¹ * t ∈ v.inertia ℚ → r = t := by
  refine ⟨range fun g : G ⧸ v.inertia ℚ => Quotient.out g, ?_, ?_⟩
  · intro g
    exact ⟨_, mem_range_self _, QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk g))⟩
  · rintro - ⟨x, rfl⟩ - ⟨y, rfl⟩ h
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h
    rw [h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
