module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Algebraic closedness from a truncated valuation ring

If a complete field has the same ring of integers modulo a (fixed) valuation
cut as an algebraically closed one, then it is itself algebraically closed.
This elementary lemma is used with the tilt, in both directions.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private lemma approx_extension
    {L : Type*} [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L]
    (ρ : ℝ)
    (h : ∀ f : (LocalInt K)[X], f.Monic → 0 < f.natDegree →
      ∃ a, ‖(f.eval a).val‖ ≤ ρ)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hrρ : ρ ≤ r ^ Module.finrank K L)
    (x : L) (hx : ‖x‖ ≤ 1) : ∃ b : K, ‖x - algebraMap K L b‖ ≤ r := by
  have ix : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hm := minpoly.monic ix
  rw [NormedAlgebra.norm_eq_spectralNorm K, spectralNorm,
    spectralValue_le_one_iff hm] at hx
  let i : LocalInt K →+* K := (localSubring K).subtype
  obtain ⟨f, hf, hfd, hfm⟩ :=
    lifts_and_natDegree_eq_and_monic (f := i) (p := minpoly K x)
      ((lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hx n⟩, rfl⟩) hm
  obtain ⟨a, ha⟩ := h f hfm (hfd ▸ minpoly.natDegree_pos ix)
  refine ⟨i a, ?_⟩
  rw [NormedAlgebra.norm_eq_spectralNorm K, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    one_div, Real.rpow_inv_le_iff_of_pos (norm_nonneg _) hr
      (Nat.cast_pos.mpr (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _))),
    Real.rpow_natCast]
  apply le_trans _ (hrρ.trans (pow_le_pow_of_le_one hr hr' (minpoly.natDegree_le _)))
  rw [sub_eq_add_neg, ← map_neg, minpoly.add_algebraMap, coeff_zero_eq_eval_zero,
    eval_comp]
  rw [eval_sub, eval_X, eval_C, sub_neg_eq_add, zero_add, ← hf, eval_map_apply]
  exact ha

omit [IsUltrametricDist K] in
private lemma surj_of_approx
    {L : Type*} [NormedField L] [NormedAlgebra K L]
    (a : K) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1)
    (h : ∀ x : L, ‖x‖ ≤ 1 → ∃ b : K, ‖x - algebraMap K L b‖ ≤ ‖a‖) :
    Function.Surjective (algebraMap K L) := by
  let i := algebraMap K L
  have ni (c) : ‖i c‖ = ‖c‖ := norm_algebraMap' L c
  have hnt (n : ℕ) (x : L) (hx : ‖x‖ ≤ 1) : ∃ b, ‖x - i b‖ ≤ ‖a‖ ^ n := by
    induction n generalizing x with
    | zero => exact ⟨0, by simpa⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := h x hx
      obtain ⟨c, hc⟩ := ih ((x - i b) / i a) <| by
        rwa [norm_div, ni, div_le_one ha]
      have ha0 : i a ≠ 0 := norm_pos_iff.mp ((ni a).symm ▸ ha)
      rw [div_sub' ha0, norm_div, ni, div_le_iff₀ ha] at hc
      refine ⟨b + c*a, ?_⟩
      rw [map_add, map_mul, ← sub_sub, pow_succ]
      simpa [mul_comm] using hc
  have ii : Isometry i :=
    Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, ni, dist_eq_norm]
  have hh (x : L) (hx : ‖x‖ ≤ 1) : x ∈ Set.range i := by
    rw [← ii.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha'
    obtain ⟨b, hb⟩ := hnt n x hx
    exact ⟨_, ⟨b, rfl⟩, by rw [dist_eq_norm]; exact hb.trans_lt hn⟩
  intro x
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm K ‖x‖
  rw [← ni] at hc
  have hp := (norm_nonneg x).trans_lt hc
  obtain ⟨b, hb⟩ := hh (x / i c) (by rw [norm_div, div_le_one hp]; exact hc.le)
  exact ⟨b * c, show i (b*c) = x by rw [map_mul, hb, div_mul_cancel₀ _ (norm_pos_iff.mp hp)]⟩

/-- Approximate solvability at fixed precision suffices, if enough scaling factors exist. -/
public theorem isAlgClosed_of_monic_approx
    (ρ : ℝ)
    (hscale : ∀ n : ℕ, ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1 ∧ ρ ≤ ‖a‖ ^ n)
    (h : ∀ f : (LocalInt K)[X], f.Monic → 0 < f.natDegree →
      ∃ a, ‖(f.eval a).val‖ ≤ ρ) :
    IsAlgClosed K := by
  apply IsAlgClosed.of_exists_root
  intro f _ hf
  have : Fact (Irreducible f) := ⟨hf⟩
  let L := AdjoinRoot f
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let : NormedField L := spectralNorm.normedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  obtain ⟨a, ha, ha', hr⟩ := hscale (Module.finrank K L)
  have hs := surj_of_approx a ha ha' (approx_extension ρ h _ ha.le ha'.le hr)
  obtain ⟨x, hx⟩ := hs (AdjoinRoot.root f)
  use x
  apply (algebraMap K L).injective
  rw [map_zero, ← eval₂_at_apply, hx]
  exact AdjoinRoot.eval₂_root f

public lemma LocalInt.exists_root
    {L : Type*} [NormedField L] [IsUltrametricDist L] [IsAlgClosed L]
    (f : (LocalInt L)[X]) (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ a, f.eval a = 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L f (natDegree_pos_iff_degree_pos.mp hd).ne'
  have hi : IsIntegral (LocalInt L) x := ⟨f, hf, hx⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨a, Subtype.ext ?_⟩
  rw [aeval_def, eval₂_at_apply] at hx
  exact hx

/-- Transfer algebraic closedness via a truncated valuation ring. -/
public theorem isAlgClosed_of_prec
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [IsAlgClosed L]
    {R : Type*} [CommRing R]
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (f : LocalInt K →+* R) (g : LocalInt L →+* R) (hr : f.range = g.range)
    (hf : ∀ x, f x = 0 ↔ ‖x.val‖ ≤ ρ)
    (hg : ∀ x, g x = 0 ↔ ‖x.val‖ ≤ ρ) :
    IsAlgClosed K := by
  apply isAlgClosed_of_monic_approx ρ
  · intro n
    obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt L hρ
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx0 hρ'
    have mp : 0 < m := Nat.pos_of_ne_zero fun he => by
      rw [he, pow_zero] at hm
      exact not_lt_of_ge (hx.trans hρ').le hm
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x
      (show 0 < (n+1)*m by positivity)
    rw [← hy, norm_pow] at hm hx
    have ysmall : ‖y‖ < 1 := lt_of_not_ge fun h =>
      not_lt_of_ge (one_le_pow₀ h) (hx.trans hρ')
    have yn : ρ < ‖y‖^(n+1) := lt_of_not_ge fun h =>
      not_lt_of_ge (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h m) hm
    let b : LocalInt L := ⟨y, ysmall.le⟩
    obtain ⟨a, ha⟩ : g b ∈ f.range := hr.symm ▸ ⟨_, rfl⟩
    have eq (k) : ‖a.val‖^k ≤ ρ ↔ ‖y‖^k ≤ ρ := by
      simpa [b] using show ‖(a^k).val‖ ≤ ρ ↔ ‖(b^k).val‖ ≤ ρ by
        rw [← hf, ← hg, map_pow, map_pow, ha]
    have al : ‖a.val‖ < 1 := lt_of_not_ge fun h =>
      not_lt_of_ge (one_le_pow₀ h) (((eq _).mpr hx.le).trans_lt hρ')
    have ah := lt_of_not_ge ((eq _).not.mpr yn.not_ge)
    have apos : 0 < ‖a.val‖ := lt_of_le_of_ne (norm_nonneg _) fun he => by
      rw [← he, zero_pow (Nat.succ_ne_zero n)] at ah
      exact not_lt_of_ge hρ.le ah
    exact ⟨a, apos, al,
      ah.le.trans (pow_le_pow_of_le_one (norm_nonneg _) al.le (Nat.le_succ _))⟩
  · have : Nontrivial R := nontrivial_of_ne (f 1) 0 ((hf _).not.mpr (by simpa using hρ'.not_ge))
    intro F hm hd
    have hl : F.map f ∈ lifts g := (lifts_iff_coeff_lifts _).mpr fun n => by
      change _ ∈ g.range
      rw [coeff_map, ← hr]
      exact ⟨_, rfl⟩
    obtain ⟨G, he, hdeg, hGM⟩ := lifts_and_natDegree_eq_and_monic hl (hm.map _)
    obtain ⟨b, hb⟩ := LocalInt.exists_root G hGM (by rwa [hdeg, hm.natDegree_map])
    obtain ⟨a, ha⟩ : g b ∈ f.range := hr.symm ▸ ⟨_, rfl⟩
    use a
    rw [← hf, ← eval_map_apply, ha, ← he, eval_map_apply, hb, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
