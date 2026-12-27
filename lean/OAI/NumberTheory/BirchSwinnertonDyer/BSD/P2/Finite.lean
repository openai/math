module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI

/-!
# Displacements at finite places

Explicit atoms, compatibility with the deck-radius kernel, inversion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Set Displacement Guard
open scoped ENNReal

variable {F : Level}

variable (w : FPlace F)

namespace Displacement

@[simp] lemma atom_t (j g) : (atom w j g).t = j * Real.log w.p := rfl
@[simp] lemma atom_g (j g) : (atom w j g).g = g := rfl

@[simp] lemma atom_zero_one : atom w 0 1 = 1 := TimeType.ext (by simp) rfl

lemma log_pos : 0 < Real.log w.p := period_pos w

lemma atom_inj {j k g h} : atom w j g = atom w k h ↔ j = k ∧ g = h := by
  rw [TimeType.ext_iff, atom_t, atom_t, atom_g, atom_g, mul_left_inj' (log_pos w).ne',
    Int.cast_inj]

lemma weight_nonneg (j g) : 0 ≤ weight w j g := by
  unfold weight
  split
  · split
    · exact le_rfl
    · exact mul_nonneg (period_pos w).le (integral_nonneg fun _ => Common.Law.nonneg ..)
  · exact mul_nonneg (mul_nonneg (period_pos w).le (by positivity)) (Common.Law.nonneg ..)

@[simp] lemma weight_zero_one : weight w 0 1 = 0 := by simp [weight]

lemma weight_eq_zero {j g} (h : g ∉ w.frobCoset ℚ j) : weight w j g = 0 := by
  classical
  by_cases hj : j = 0
  · subst j
    have he (u : ℝ) : w.ramDist ℚ u g = 0 := by
      simp [FPlace.ramDist_apply, show g ∉ w.upper ℚ u from
        fun hh => h (by simpa using w.upper_le ℚ u hh)]
    simp [weight, he]
  · simp [weight, hj, FPlace.frobDist_apply, h]

open Classical in
private lemma ofReal_ramDist (g : F.G) (u : ℝ) :
    ENNReal.ofReal (w.ramDist ℚ u g) = if g ∈ w.upper ℚ u then density w u else 0 := by
  rw [FPlace.ramDist_apply]
  split
  · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast]
    rfl
  · simp

lemma measurable_ramDist (g : F.G) : Measurable fun u ↦ w.ramDist ℚ u g := by
  classical
  have hm : Measurable fun u ↦ ENNReal.ofReal (w.ramDist ℚ u g) := by
    simp_rw [ofReal_ramDist]
    refine Measurable.ite ?_ (measurable_density w) measurable_const
    apply OrdConnected.measurableSet
    apply IsLowerSet.ordConnected
    exact fun _ _ uv h => w.antitone_upper ℚ uv h
  simpa only [ENNReal.toReal_ofReal (Common.Law.nonneg ..)] using hm.ennreal_toReal

lemma integrableOn_ramDist {g : F.G} (hg : g ≠ 1) :
    IntegrableOn (fun u ↦ w.ramDist ℚ u g) (Ioi (-1 : ℝ)) := by
  classical
  have h : Integrable ((Ioc (-1 : ℝ) (w.breakBound ℚ)).indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  refine h.integrableOn.mono' (measurable_ramDist w g).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (Common.Law.nonneg ..)]
  rcases le_or_gt u (w.breakBound ℚ) with hu' | hu'
  · rw [indicator_of_mem (show u ∈ Ioc (-1) (w.breakBound ℚ) from ⟨hu, hu'⟩), ← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ofReal_ramDist, ENNReal.ofReal_one]
    split
    · exact density_le_one ..
    · simp
  · rw [indicator_of_notMem (show u ∉ Ioc (-1) (w.breakBound ℚ) from fun h => hu'.not_ge h.2), FPlace.ramDist_apply,
      _root_.ite_eq_right (by simpa [w.upper_eq_bot ℚ hu'] using hg)]

lemma ofReal_weight_eq_M {j g} (hc : g ∈ w.frobCoset ℚ j) (hn : atom w j g ≠ 1) :
    ENNReal.ofReal (weight w j g) = M w (some 1) (some (atom w j g)) := by
  classical
  rw [weight, M, radius_some, radius_some]
  split
  next hj =>
    subst j
    have hg : g ≠ 1 := by rintro rfl; simp at hn
    simp only [TimeType.R, show (1 : F.Time).t = 0 by rfl, atom_t, Int.cast_zero, zero_mul, Real.exp_zero,
      ENNReal.ofReal_one, min_self, mul_one]
    rw [_root_.ite_eq_right hg, ENNReal.ofReal_mul (log_pos w).le]
    change ENNReal.ofReal (period w) * _ = _
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_ramDist w hg)
      (ae_of_all _ fun _ => Common.Law.nonneg ..)]
    rw [← Ioc_union_Ioi_eq_Ioi (show (-1:ℝ) ≤ 0 by norm_num),
      lintegral_union measurableSet_Ioi (disjoint_left.mpr fun u hu hu' => not_lt.mpr hu.2 hu')]
    congr 1
    · have e {u : ℝ} (hu : u ∈ Ioc (-1) 0) :
          ENNReal.ofReal (w.ramDist ℚ u g) = (index w : ℝ≥0∞)⁻¹ := by
        simp [ofReal_ramDist, density, w.upper_nonpos ℚ hu.2, index, show g ∈ w.inertiaOver ℚ by simpa using hc]
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun u hu => e hu)]
      simp
    · let s := indices w (some 1) (some (atom w 0 g))
      have es {u : ℝ} (hu : u ∈ Ioi 0) :
          ENNReal.ofReal (w.ramDist ℚ u g) = s.indicator (density w) u := by
        rw [ofReal_ramDist, indicator_apply]
        simp [s, show 0 < u from hu]
      rw [setLIntegral_congr_fun measurableSet_Ioi (fun u hu => es hu),
        lintegral_indicator (measurableSet_indices ..),
        Measure.restrict_restrict (measurableSet_indices ..),
        inter_eq_self_of_subset_left (indices_subset ..)]
  next hj =>
    have eh : indices w (some 1) (some (atom w j g)) = ∅ := by
      ext u
      have h : (0 : ℝ) ≠ j * Real.log w.p :=
        (mul_ne_zero (Int.cast_ne_zero.mpr hj) (log_pos w).ne').symm
      simp [h]
    rw [FPlace.frobDist_apply, _root_.ite_eq_left hc,
      ENNReal.ofReal_mul (mul_nonneg (log_pos w).le (by positivity)),
      ENNReal.ofReal_mul (log_pos w).le, ENNReal.ofReal_min,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos)]
    simp [index, period, eh, TimeType.R]

lemma atomBand_apply (j : ℤ) (s : Set F.Time) :
    atomBand w j s = ∑' g, ENNReal.ofReal (weight w j g) * s.indicator 1 (atom w j g) := by
  simp [atomBand, Measure.dirac_apply]

instance instIsFiniteMeasureAtomBand (j : ℤ) : IsFiniteMeasure (atomBand w j) :=
  ⟨by simp [atomBand_apply]⟩

end Displacement

lemma gamma_finite_apply (s : Set F.Time) :
    gamma F (.finite w) s = ∑' j, atomBand w j s :=
  Measure.sum_apply_of_countable ..

lemma gamma_finite_atom (j g) :
    gamma F (.finite w) {atom w j g} = ENNReal.ofReal (weight w j g) := by
  classical
  rw [gamma_finite_apply]
  rw [tsum_eq_single j]
  · simp [atomBand_apply, indicator_apply, atom_inj]
  · intro k hk
    simp [atomBand_apply, atom_inj, hk]

lemma gamma_finite_one : gamma F (.finite w) {1} = 0 := by
  simpa using gamma_finite_atom w 0 1

lemma ae_gamma_mem_deck : ∀ᵐ x ∂gamma F (.finite w), x ∈ deck w := by
  classical
  rw [ae_iff, gamma_finite_apply, ENNReal.tsum_eq_zero]
  intro j
  rw [atomBand_apply, ENNReal.tsum_eq_zero]
  intro g
  rw [indicator_apply]
  split
  next h =>
    rw [weight_eq_zero w (g := g) (fun hg => h ⟨j,rfl,hg⟩)]
    simp
  · simp

lemma gamma_finite_singleton_of_notMem {x} (hx : x ∉ deck w) :
    gamma F (.finite w) {x} = 0 :=
  measure_mono_null (singleton_subset_iff.mpr hx) (ae_gamma_mem_deck w)

lemma gamma_finite_singleton_of_mem {x} (hx : x ∈ deck w) (hn : x ≠ 1) :
    gamma F (.finite w) {x} = M w (some 1) (some x) := by
  rcases hx with ⟨j, ht, hg⟩
  have e : x = atom w j x.g := TimeType.ext ht rfl
  rw [e, gamma_finite_atom, ofReal_weight_eq_M w hg ((Ne.symm hn).trans_eq e).symm]

lemma gamma_finite_singleton_lt_top (x) :
    gamma F (.finite w) {x} < ∞ := by
  by_cases hx : x ∈ deck w
  · by_cases hn : x = 1
    · simp [hn, gamma_finite_one]
    rw [gamma_finite_singleton_of_mem w hx hn]
    exact M_lt_top w (by simpa using Ne.symm hn)
  rw [gamma_finite_singleton_of_notMem w hx]
  simp

lemma M_eq_gamma {x y : F.Time} (ho : SameOrbit w x y) (hn : x ≠ y) :
    M w (some x) (some y) = ENNReal.ofReal x.R * gamma F (.finite w) {x⁻¹ * y} := by
  rw [M_eq_radius_mul, gamma_finite_singleton_of_mem w ho (by simpa [inv_mul_eq_one])]

lemma lintegral_gamma_finite (f : F.Time → ℝ≥0∞) :
    (∫⁻ x, f x ∂gamma F (.finite w)) =
      ∑' x : deck w, f x * gamma F (.finite w) {x.val} :=
  calc
    _ = ∫⁻ x in deck w, f x ∂gamma F (.finite w) := by
      rw [Measure.restrict_eq_self_of_ae_mem (ae_gamma_mem_deck w)]
    _ = _ := lintegral_countable _ (deck_countable w)

lemma lintegral_gamma_finite_M {f : F.Time → ℝ≥0∞} (hf : f 1 = 0) :
    (∫⁻ x, f x ∂gamma F (.finite w)) =
      ∑' x : deck w, f x * M w (some 1) (some x) := by
  rw [lintegral_gamma_finite]
  apply tsum_congr
  intro x
  by_cases h : (x : F.Time) = 1
  · simp [h, hf]
  rw [gamma_finite_singleton_of_mem w x.2 h]

lemma lintegral_gamma_finite_orbit (x : F.Time) {f : F.Time → ℝ≥0∞} (hf : f x = 0) :
    ENNReal.ofReal x.R * (∫⁻ y, f (x*y) ∂gamma F (.finite w)) =
      ∑' y : orbit w x, f y * M w (some x) (some y) := by
  rw [lintegral_gamma_finite_M w (by simpa), ← ENNReal.tsum_mul_left]
  let e : deck w ≃ orbit w x :=
    { toFun := fun y => ⟨x * y, by simp [orbit, SameOrbit]⟩
      invFun := fun y => ⟨x⁻¹ * y, y.2⟩
      left_inv := fun y => Subtype.ext (inv_mul_cancel_left ..)
      right_inv := fun y => Subtype.ext (mul_inv_cancel_left ..) }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro y
  change _ = f (x * y) * _
  rw [mul_left_comm, M_eq_radius_mul w x]
  simp [e]

lemma gamma_finite_inv_singleton (x : F.Time) :
    gamma F (.finite w) {x} = ENNReal.ofReal x.R * gamma F (.finite w) {x⁻¹} := by
  by_cases hx : x ∈ deckGroup w
  · by_cases hn : x = 1
    · simp [hn]
    rw [gamma_finite_singleton_of_mem w hx hn, M_comm, M_eq_gamma]
    · simp
    · rw [SameOrbit, mul_one]
      exact (deckGroup w).inv_mem hx
    · exact hn
  have hx' : x⁻¹ ∉ deckGroup w := by simpa
  rw [gamma_finite_singleton_of_notMem w hx, gamma_finite_singleton_of_notMem w hx', mul_zero]

lemma lintegral_gamma_finite_inv (f : F.Time → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal x⁻¹.R * f x⁻¹ ∂gamma F (.finite w)) =
      ∫⁻ x, f x ∂gamma F (.finite w) := by
  let e : deck w ≃ deck w := Equiv.inv (deckGroup w)
  rw [lintegral_gamma_finite, lintegral_gamma_finite, ← e.tsum_eq]
  apply tsum_congr
  intro x
  rw [show (e x).val = x.val⁻¹ from rfl, inv_inv,
    gamma_finite_inv_singleton w x, mul_left_comm]
  ring

lemma gamma_finite_lt_top {s} (hs : IsCompact s) :
    gamma F (.finite w) s < ⊤ := by
  have hi : (s ∩ deck w).Finite :=
    (hs.inter_right (deck_closed_discrete w).1).finite
      ((deck_closed_discrete w).2.mono inter_subset_right)
  have hh := measure_biUnion_lt_top hi (fun x _ => gamma_finite_singleton_lt_top w x)
  rw [biUnion_of_singleton] at hh
  refine lt_of_eq_of_lt (measure_congr ?_) hh
  filter_upwards [ae_gamma_mem_deck w] with x hx using propext (and_iff_left hx).symm

open Level in
lemma lintegral_gamma_finite_restr {E : Level} (h : E ≤ F)
    {f : E.Time → ℝ≥0∞} (hf : f 1 = 0) :
    (∫⁻ x, f (restrTime h x) ∂gamma F (.finite w)) =
      ∫⁻ x, f x ∂gamma E (below h (.finite w)) := by
  rw [below_finite, lintegral_gamma_finite_M w (by simpa), lintegral_gamma_finite_M _ hf]
  have hh := tsum_orbit_M_restr h w 1 f
  rw [map_one, orbit_one, orbit_one] at hh
  exact hh

namespace Displacement

lemma atomBand_univ {j : ℤ} (hj : j ≠ 0) :
    atomBand w j univ =
      ENNReal.ofReal (Real.log w.p * min 1 (Real.exp (j * Real.log w.p))) := by
  rw [atomBand_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => weight_nonneg ..)]
  simp [weight, hj, ← Finset.mul_sum]

lemma atomBand_time (j : ℤ) (s : Set ℝ) :
    atomBand w j {x | x.t ∈ s} =
      s.indicator (fun _ => atomBand w j univ) (j * Real.log w.p) := by
  by_cases h : (j:ℝ) * Real.log w.p ∈ s <;> simp [h, atomBand_apply]

end Displacement

lemma gamma_finite_time (s : Set ℝ) :
    gamma F (.finite w) {x | x.t ∈ s} =
      ∑' j : ℤ, s.indicator (fun _ => atomBand w j univ) (j * Real.log w.p) := by
  simp_rw [gamma_finite_apply, atomBand_time]

lemma gamma_finite_time_singleton (j : ℤ) :
    gamma F (.finite w) {x | x.t = j * Real.log w.p} = atomBand w j univ := by
  change gamma F _ {x | x.t ∈ ({j * Real.log w.p} : Set ℝ)} = _
  rw [gamma_finite_time]
  classical
  simp [indicator_apply, mul_left_inj' (log_pos w).ne']

lemma gamma_finite_time_singleton_pos {j : ℤ} (hj : 0 < j) :
    gamma F (.finite w) {x | x.t = j * Real.log w.p} =
      ENNReal.ofReal (Real.log w.p) := by
  rw [gamma_finite_time_singleton, atomBand_univ w hj.ne',
    min_eq_left (Real.one_le_exp (mul_nonneg (by positivity) (log_pos w).le)), mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
