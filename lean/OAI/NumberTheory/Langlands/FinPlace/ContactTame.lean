module

public import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.Uniformizer

import OAI.NumberTheory.Langlands.Place.Map
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.FinPlace.RowSource
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.PadicIndices

/-!
# Displacement on the completion and tame contacts

For an inertia automorphism `g`, if its order is prime to p, it moves
an integral element by the radius of a uniformizer (unless trivial).
Direct argument iterating `g`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

theorem log_norm_uniformizer :
    Real.log ‖(uniformizer v.Comp : v.Comp)‖ = -(logPrime v.p / v.absRamIdx) := by
  have h := norm_uniformizer_eq ℚ_[v.p.val] v.Comp
  rw [norm_uniformizer_padic, v.ramIndex_padic_comp] at h
  rw [← neg_div, eq_div_iff (by exact_mod_cast v.absRamIdx_pos.ne'),
    mul_comm, ← Real.log_pow, ← h, Real.log_inv]
  rfl

variable (g : Gal(K/ℚ))

/-- Displacement is the maximum movement on the local integer ring. -/
theorem displacement_max {f : v.Comp → v.Comp} (hc : Continuous f)
    (he : ∀ x, f (algebraMap K _ x) = algebraMap K _ (g x)) :
    IsGreatest (Set.range fun x : integers v.Comp => ‖f x - x‖) (v.displacement g) := by
  have ha (x : 𝓞 K) :
      let y := algebraMap (𝓞 K) (integers v.Comp) x
      ‖f y - y‖ = v.toPlace.abv (g x - x) := by
    change ‖f (algebraMap K _ x) - algebraMap K _ x‖ = _
    rw [he, ← map_sub, Place.norm_algebraMap]
  constructor
  · obtain ⟨x, hx⟩ := v.exists_displacement g
    exact ⟨_, (ha x).trans hx.symm⟩
  · rintro _ ⟨x, rfl⟩
    induction x using v.denseRange_int.induction_on with
    | hp => exact isClosed_le (by fun_prop) continuous_const
    | ih a => exact (ha a).trans_le (v.le_displacement g a)

open IsUltrametricDist

private theorem tame_aux {M : Type} [NontriviallyNormedField M] [IsUltrametricDist M]
    (π : M) (hπ : ‖π‖ < 1) (f : M →+* M) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (x : M) (d : ℝ) (hd : ‖f x - x‖ = d) (hd0 : 0 < d)
    (hdle : ∀ z, ‖z‖ ≤ 1 → ‖f z - z‖ ≤ d) (n : ℕ) (hn : ‖(n : M)‖ = 1)
    (hx : f^[n] x = x) : ‖π‖ ≤ d := by
  by_contra! h
  let y := f x - x
  have hy : ‖y‖ = d := hd
  have hy' : ‖f y - y‖ < d := by
    have hp := hd0.trans h
    let z := y / π
    have hz : ‖z‖ < 1 := by simpa [z, norm_div, hy] using (div_lt_one hp).mpr h
    have he : f y - y = (f z - z) * f π + z * (f π - π) := by
      have e : y = z * π := (div_mul_cancel₀ _ (norm_pos_iff.mp hp)).symm
      rw [e, map_mul]
      ring
    rw [he]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_mul, hf, norm_mul]
    exact max_lt
      ((mul_le_mul_of_nonneg_right (hdle z hz.le) hp.le).trans_lt
        (mul_lt_of_lt_one_right hd0 hπ))
      ((mul_le_mul_of_nonneg_left (hdle π hπ.le) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left hd0 hz))
  have hi (k : ℕ) : ‖f^[k] x - x - k * y‖ < d := by
    induction k with
    | zero => simpa using hd0
    | succ k ih =>
      have he : f^[k+1] x - x - (k + 1 : ℕ) * y =
          f (f^[k] x - x - k * y) + k * (f y - y) := by
        rw [Function.iterate_succ_apply', map_sub, map_sub, map_mul, map_natCast,
          Nat.cast_add, Nat.cast_one]
        unfold y
        ring
      rw [he]
      apply (norm_add_le_max ..).trans_lt
      rw [hf, norm_mul]
      exact max_lt ih ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_natCast_le_one M k)).trans_lt hy')
  specialize hi n
  rw [hx, sub_self, zero_sub, norm_neg, norm_mul, hn, one_mul, hy] at hi
  exact lt_irrefl _ hi

theorem contact_of_pow_eq_one (hg : g ∈ v.inertia ℚ) (hne : g ≠ 1)
    {n : ℕ} (hn : ¬ v.p.val ∣ n) (he : g ^ n = 1) :
    v.contact g = logPrime v.p / v.absRamIdx := by
  have hg' := (v.toPlace.mem_decomp_iff _).mp (v.inertia_le_decomp ℚ hg)
  let f : v.Comp →+* v.Comp := Place.map g.toRingHom hg'
  have hf : Isometry f := Place.isometry_map _ _
  have hcomm (x) : f (algebraMap K _ x) = algebraMap K _ (g x) :=
    Place.map_algebraMap ..
  refine le_antisymm ?_ (v.le_contact hg hne)
  rw [← neg_le_neg_iff, ← log_norm_uniformizer, contact, neg_neg]
  apply Real.log_le_log (norm_pos_iff.mpr (uniformizer v.Comp).ne_zero)
  obtain ⟨⟨x, hx⟩, hm⟩ := v.displacement_max g hf.continuous hcomm
  refine tame_aux _ (norm_uniformizer_lt_one _) f
    (hf.norm_map_of_map_zero (map_zero _)) x _ hx (v.displacement_pos hne)
    (fun z hz => hm ⟨⟨z, hz⟩, rfl⟩) n ?_ ?_
  · rw [← map_natCast (algebraMap ℚ_[v.p.val] v.Comp), norm_algebraMap'']
    exact Padic.norm_natCast_eq_one_iff.mpr (v.p.prop.coprime_iff_not_dvd.mpr hn)
  · refine v.toPlace.comp_ext (hf.continuous.iterate _) continuous_id (fun z => ?_) _
    have he' (m : ℕ) : f^[m] (algebraMap K _ z) = algebraMap K _ ((g ^ m) z) := by
      induction m with
      | zero => rw [pow_zero]; rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hcomm, pow_succ', AlgEquiv.mul_apply]
    rw [he', he]; rfl

theorem contact_tame (hg : g ∈ v.inertia ℚ) (hne : g ≠ 1)
    {H : Subgroup Gal(K/ℚ)} (hH : ¬ v.p.val ∣ Nat.card H) (hgH : g ∈ H) :
    v.contact g = logPrime v.p / v.absRamIdx :=
  v.contact_of_pow_eq_one g hg hne hH
    (congrArg Subtype.val (show (⟨g, hgH⟩ : H) ^ _ = 1 from pow_card_eq_one'))

end OAI.NumberTheory.Langlands.FinPlace
