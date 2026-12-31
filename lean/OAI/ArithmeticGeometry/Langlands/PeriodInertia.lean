module

public import OAI.ArithmeticGeometry.Langlands.UnramifiedConstants
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.ResidueGalSurjective
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Inertia description of the period unramified field
-/

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.periodUnram

open NumberTheory.Langlands

open IsLocalRing Multiplicative

variable {p : ℕ} [hp : Fact p.Prime]

local notation "L" => QpBar p
local notation "k" => resField L

private theorem cast_ne (n : ℕ) : (n : k) ≠ 0 ↔ p.Coprime n := by
  have : CharP k p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap (resField ℚ_[p]) k)]
    have h := cast_resCard (K := ℚ_[p])
    rw [resCard_padic] at h
    rw [h, map_zero]
  rw [Ne, CharP.cast_eq_zero_iff k p, hp.out.coprime_iff_not_dvd]

private theorem res_pow (g : Gp p) (m : ℕ) (hm : m ≠ 0) :
    (∀ x : k, ZHat.frob (resField ℚ_[p]) k (AbsGal.degree ℚ_[p] g) x = x ^ m) ↔
    (∀ (x : L) (n : ℕ), p.Coprime n → x ^ n = 1 → g x = x ^ m) := by
  rw [← residueGal_eq_frob]
  constructor
  · intro h x n hn hx
    have hn' : n ≠ 0 := by
      rintro rfl
      exact hp.out.ne_one (by simpa using hn)
    have hnorm : ‖x‖ ≤ 1 := by
      apply le_of_eq
      apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn' |>.mp
      rw [← norm_pow, hx, norm_one, one_pow]
    let y : integers L := ⟨x, hnorm⟩
    have hy : IsTeich y := Or.inr ⟨n, (cast_ne n).mpr hn, Subtype.ext hx⟩
    change g (y : L) = _
    rw [← integers.coe_gal, ← hy.teich_residue, integers.gal_teich, h,
      map_pow, hy.teich_residue]
    rfl
  · intro h x
    apply teich_injective
    rw [← integers.gal_teich, map_pow]
    rcases isTeich_teich x with h0 | ⟨n, hn, hn'⟩
    · rw [h0, map_zero, zero_pow hm]
    · apply Subtype.ext
      rw [integers.coe_gal]
      exact h _ n ((cast_ne n).mp hn) (congrArg Subtype.val hn')

public theorem isFrob_iff (g : Gp p) :
    IsFrob g ↔ AbsGal.degree ℚ_[p] g = ofAdd 1 := by
  rw [IsFrob, ← res_pow _ p hp.out.ne_zero,
    ← (ZHat.frob_injective (resField ℚ_[p]) k).eq_iff,
    ZHat.frob_one, DFunLike.ext_iff]
  have h : Nat.card (resField ℚ_[p]) = p := resCard_padic _
  simp only [finiteFrob_apply, h]

public theorem isFrob_aFrob (p : ℕ) [Fact p.Prime] :
    IsFrob (AbsGal.aFrob ℚ_[p]) :=
  (isFrob_iff _).mpr (AbsGal.degree_aFrob _)

variable (p)

public theorem fixingSubgroup_eq :
    (periodUnram p).fixingSubgroup = AbsGal.inertia ℚ_[p] := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff, AbsGal.mem_inertia,
    ← (ZHat.frob_injective (resField ℚ_[p]) k).eq_iff, map_one,
    DFunLike.ext_iff]
  have h := res_pow g 1 one_ne_zero
  simp only [pow_one] at h
  simp only [AlgEquiv.one_apply]
  rw [h]
  constructor
  · exact fun h x _ hn hx => h x (mem p hn hx)
  · intro h x hx
    have : g.toAlgHom.comp (periodUnram p).val = (periodUnram p).val :=
      hom_ext fun y n hn hy => h y n hn (congrArg Subtype.val hy)
    exact DFunLike.congr_fun this ⟨x, hx⟩

public theorem eq_maxUnram : periodUnram p = maxUnram ℚ_[p] := by
  rw [maxUnram, ← fixingSubgroup_eq, InfiniteGalois.fixedField_fixingSubgroup]

/-
An element of any subfield of QpBar with no fractional valuations
is unramified. No finite-generation or completeness hypothesis.
Proof: if inertia moves an integral x, it moves x^q strictly less
for q a suitable residue cardinality. Thus it moves the integral
(x - x^q)/p by a factor p more; impossible by iteration.
-/

private theorem card_for (x : k) : ∃ n : ℕ, (n : k) = 0 ∧ x ^ n = x := by
  have hp0 : (p : k) = 0 := by
    by_contra h
    exact ((hp.out.coprime_iff_not_dvd).mp ((cast_ne p).mp h)) dvd_rfl
  rcases isTeich_teich x with h | ⟨n, hn, h⟩
  · have : x = 0 := by rw [← residue_teich x, h, map_zero]
    exact ⟨p, hp0, by rw [this, zero_pow hp.out.ne_zero]⟩
  have hx : x ^ n = 1 := by rw [← residue_teich x, ← map_pow, h, map_one]
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (Nat.cast_zero)
  rcases (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)).eq_or_lt with he | he
  · have hn1 : n = 1 := he.symm
    rw [hn1, pow_one] at hx
    exact ⟨p, hp0, by rw [hx, one_pow]⟩
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((cast_ne n).mp hn) he
    exact ⟨p * m, by rw [Nat.cast_mul, hp0, zero_mul],
      by rw [← Nat.mod_add_div (p * m) n, hm, pow_add, pow_mul, hx, one_pow, mul_one, pow_one]⟩

private theorem moves (g : Gp p) (hg : g ∈ AbsGal.inertia ℚ_[p]) (x : L) (hx : ‖x‖ ≤ 1) :
    ‖g x - x‖ < 1 ∧
    ∃ n : ℕ, ‖x - x ^ n‖ < 1 ∧ (g x ≠ x → ‖g (x ^ n) - x ^ n‖ < ‖g x - x‖) := by
  let y : integers L := ⟨x, hx⟩
  let z := integers.gal ℚ_[p] L g y
  have h : residue _ z = residue _ y := by
    unfold z
    rw [← residueGal_residue, residueGal_eq_frob,
      (AbsGal.mem_inertia _ g).mp hg, map_one, AlgEquiv.one_apply]
  have hz : (z : L) = g x := integers.coe_gal _ _ g y
  constructor
  · rw [← dist_eq_norm_sub, ← hz]
    exact integers.residue_eq.mp h
  obtain ⟨n, hn, hr⟩ := card_for p (residue _ y)
  refine ⟨n, ?_, ?_⟩
  · rw [← dist_eq_norm_sub]
    change dist (y : L) (↑(y ^ n)) < 1
    rw [← integers.residue_eq, map_pow, hr]
  · intro hne
    rw [map_pow, ← dist_eq_norm_sub, ← dist_eq_norm_sub, ← hz]
    exact integers.pow_closer hn h (fun e => hne (hz.symm.trans (congrArg Subtype.val e)))

private theorem small (F : Subfield L) (hF : ∀ x ∈ F, ‖x‖ < 1 → ‖x‖ ≤ (p : ℝ)⁻¹)
    (g : Gp p) (hg : g ∈ AbsGal.inertia ℚ_[p])
    (m : ℕ) (x : L) (hx : x ∈ F) (h : ‖x‖ ≤ 1) :
    ‖g x - x‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  have hp' : (p : L) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have pn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap'', Padic.norm_p]
  induction m generalizing x with
  | zero => rw [pow_zero]; exact (moves p g hg x h).1.le
  | succ m ih =>
    by_cases e : g x = x
    · rw [e, sub_self, norm_zero]
      positivity
    obtain ⟨n, hlt, hn⟩ := (moves p g hg x h).2
    let y := x - x ^ n
    have hy : y ∈ F := F.sub_mem hx (F.pow_mem hx _)
    have hle : ‖y / p‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hp'), pn]
      exact hF _ hy hlt
    have hd := ih _ (F.div_mem hy (natCast_mem F _)) hle
    rw [map_div₀, map_natCast, ← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hp'),
      pn, ← pow_succ] at hd
    apply le_trans _ hd
    have e' : (g y - y) + (g (x ^ n) - x ^ n) = g x - x := by
      unfold y
      rw [map_sub]
      abel
    have hmax := IsUltrametricDist.norm_add_le_max (g y - y) (g (x ^ n) - x ^ n)
    rw [e', le_max_iff] at hmax
    exact hmax.resolve_right (not_le.mpr (hn e))

public theorem mem_of_gap (F : Subfield L) (hF : ∀ x ∈ F, ‖x‖ < 1 → ‖x‖ ≤ (p : ℝ)⁻¹)
    {x : L} (hx : x ∈ F) :
    x ∈ periodUnram p := by
  rw [eq_maxUnram, maxUnram, IntermediateField.mem_fixedField_iff]
  intro g hg
  have H (y : L) (hy : y ∈ F) (h : ‖y‖ ≤ 1) : g y = y := by
    by_contra e
    have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
      (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (inv_lt_one_of_one_lt₀ hp')
    exact (small p F hF g hg m y hy h).not_gt hm
  rcases le_total ‖x‖ 1 with hx' | hx'
  · exact H x hx hx'
  · have := H _ (F.inv_mem hx) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx')
    rwa [map_inv₀, inv_inj] at this

end OAI.ArithmeticGeometry.Langlands.periodUnram
