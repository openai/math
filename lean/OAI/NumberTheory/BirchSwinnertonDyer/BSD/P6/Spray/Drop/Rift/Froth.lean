module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Parse
import Mathlib.RingTheory.PowerSeries.Expand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Ax

/-!
# Frobenius and the p-basis approximation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace Rift

local notation "I" => Ideal.span {(p.val : ballCp p)}
local notation "T" => ballCp p ⧸ I
local notation "π" => Ideal.Quotient.mk I
local notation "κ" => ‖(p.val : Cp p)‖

private lemma low {x y : ballCp p} :
    π x = π y ↔ ‖x - y‖ ≤ κ := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, LocalInt.dvd_iff]; rfl

private lemma char : CharP T p := by
  have : Nontrivial T := ⟨π 1, π 0, by
    rw [Ne, low, sub_zero, norm_one]; exact (norm_char_lt _).not_ge⟩
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast π, ← map_zero π, low, sub_zero]
  exact le_rfl

local notation "ι" => algebraMap (Disk p) (Rift p)
local notation "τ" => algebraMap (DiskPos p) (Disk p)

private lemma frost_bound (a b : DiskPos p)
    (h : ∀ i, π (DiskPos.coeff i a) = π (DiskPos.coeff i b) ^ p.val) :
    ‖pull p.2.pos (ι (τ a)) - ι (τ b) ^ p.val‖ ≤ κ := by
  have : CharP T p := char
  have he : PowerSeries.map π (DiskPos.series (b ^ p.val)) =
      PowerSeries.expand p.val p.2.ne_zero (PowerSeries.map π (DiskPos.series a)) := by
    have h' : PowerSeries.map (frobenius T p) (PowerSeries.map π (DiskPos.series b)) =
        PowerSeries.map π (DiskPos.series a) := by
      ext i; simp [frobenius_def, h]
    rw [map_pow, map_pow, ← h', ← PowerSeries.map_expand]
    exact (MvPowerSeries.map_frobenius_expand _ _).symm
  have he' (i : ℕ) := congrArg (PowerSeries.coeff i) he
  simp only [PowerSeries.coeff_map, DiskPos.coeff_series] at he'
  rw [← map_pow, ← map_pow, norm_le]
  intro i
  rw [map_sub]
  by_cases hi : (p.val : ℤ) ∣ i
  · obtain ⟨j, rfl⟩ := hi
    rw [coeff_pull_mul]
    rcases lt_or_ge j 0 with hj|hj
    · rw [coeff_disk, _root_.ite_eq_left hj, coeff_disk,
        _root_.ite_eq_left (mul_neg_of_pos_of_neg (by exact_mod_cast p.2.pos) hj)]
      simp
    · lift j to ℕ using hj
      rw [← Nat.cast_mul, coeff_disk_nat, coeff_disk_nat, DiskPos.coeff_toDisk,
        DiskPos.coeff_toDisk]
      apply low.mp
      rw [he', PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, DiskPos.coeff_series]
  · rw [coeff_pull_zero _ _ hi]
    rcases lt_or_ge i 0 with hi'|hi'
    · rw [coeff_disk, _root_.ite_eq_left hi']
      simp
    · lift i to ℕ using hi'
      rw [coeff_disk_nat, DiskPos.coeff_toDisk]
      apply (low (x := 0)).mp
      rw [map_zero, he', PowerSeries.coeff_expand_of_not_dvd _ _ _ (by exact_mod_cast hi)]

private lemma pos : 0 < κ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

/-! ### The fixed-coefficient case -/

private lemma frost_fixed (x : ballCp p) (hx : ∀ g : Gp p, g • (x : Cp p) = x) :
    π x = π x ^ p.val := by
  obtain ⟨a, ha, hxa⟩ := Cp.ax ⊤ (fun g _ => hx g) pos
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed a).mpr (fun g => ha g trivial))
  rw [dist_eq_norm, ← IsScalarTower.algebraMap_apply] at hxa
  have hb : ‖b‖ ≤ 1 := by
    rw [← norm_algebraMap' (Cp p)]
    apply NA.le _ x.property
    rw [norm_sub_rev]; exact hxa.le.trans (norm_char_lt p).le
  obtain ⟨n, hn⟩ := (PadicInt.denseRange_natCast (p := p)).exists_dist_lt ⟨b, hb⟩ (pos (p := p))
  rw [dist_eq_norm] at hn
  have he : π x = π n := low.mpr (by
    change ‖(x : Cp p) - n‖ ≤ _
    apply NA.trans hxa.le
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), ← map_sub, norm_algebraMap']
    exact hn.le)
  have : CharP T p := char
  rw [he, map_natCast, ← frobenius_def, map_natCast]

/-! ### Root covers preserving relative total boundedness -/

local notation "ν" => algebraMap (UO p) (ballCp p)
local notation "ω" => algebraMap (ballCp p) (Cp p)

private lemma tb_cl {S : Set (ballCp p)} (h : RelTB (ω '' S)) :
    RelTB (ω '' (Subring.closure S : Set (ballCp p))) := by
  let A := Subring.closure (ω '' S)
  have he : Subring.closure S ≤ A.comap ω :=
    Subring.closure_le.mpr (fun _ hx => Subring.subset_closure ⟨_, hx, rfl⟩)
  exact (h.ringClosure (by rintro _ ⟨x, _, rfl⟩; exact x.property)).subset
    (by rintro _ ⟨x, hx, rfl⟩; exact he hx)

private lemma root_exists (x : ballCp p) : ∃ y, y ^ p.val = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : Cp p) p.2.pos
  have : ‖y‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) p.2.ne_zero, ← norm_pow, hy]
    exact x.property
  exact ⟨⟨y, this⟩, Subtype.ext hy⟩

private lemma leading {x a : ballCp p} (he : ‖a‖ = ‖x‖) (hx : 0 < ‖x‖) :
    ∃ b, ‖x - a * ν b ^ p.val‖ < ‖x‖ := by
  obtain ⟨z, rfl⟩ := LocalInt.dvd_iff.mpr he.ge
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (redHom _ z) p.2.pos
  obtain ⟨b, rfl⟩ := unred_surjective p c
  refine ⟨b, ?_⟩
  rw [← mul_sub, norm_mul, he]
  apply mul_lt_of_lt_one_right hx
  rw [← redHom_eq, map_pow, ← hc]; rfl

/-- Enlarge to get approximate roots; finitely many scales suffice, since
    within each scale we can subtract the leading digit using an unramified scalar. -/
private lemma roots_cover (A : Subring (ballCp p)) (ha : RelTB (ω '' (A : Set (ballCp p))))
    (hu : ∀ b, ν b ∈ A) :
    ∃ W : Subring (ballCp p), RelTB (ω '' (W : Set (ballCp p))) ∧
    ∀ x ∈ A, ∃ y ∈ W, π x = π y ^ p.val := by
  let s := (norm '' (A : Set (ballCp p))) ∩ Set.Ici κ
  have hs : s.Finite := by
    have := ha.finite_levels (pos (p := p))
    rw [Set.image_image] at this; exact this
  choose a haA hea using fun r : s => r.property.1
  choose b heb using fun r => root_exists (a r)
  let W := Subring.closure ((A : Set (ballCp p)) ∪ Set.range b)
  have inc : A ≤ W := fun _ hx => Subring.subset_closure (.inl hx)
  refine ⟨W, tb_cl ?_, ?_⟩
  · have := hs.to_subtype
    rw [Set.image_union]
    exact ha.union (.finite ((Set.finite_range b).image _))
  have : CharP T p := char
  let good (x : ballCp p) := ∃ y ∈ W, π x = π y ^ p.val
  change ∀ x ∈ A, good x
  by_contra! h
  let bad := {x ∈ (A : Set (ballCp p)) | ¬ good x}
  have hb : norm '' bad ⊆ s := by
    rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, show κ ≤ ‖x‖ from le_of_not_gt fun he => hn ⟨0, zero_mem _, ?_⟩⟩
    rw [← map_pow, zero_pow p.2.ne_zero, low, sub_zero]; exact he.le
  obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := Set.exists_min_image _ id (hs.subset hb)
    ((show bad.Nonempty from h).image _)
  let r : s := ⟨‖x‖, hb ⟨x, hx, rfl⟩⟩
  obtain ⟨c, hc⟩ := leading (hea r) (pos.trans_le r.property.2)
  have gx : good (x - a r * ν c ^ p.val) := by
    by_contra h'
    exact hc.not_ge (hmin _ ⟨_, ⟨sub_mem hx.1 (mul_mem (haA r) (pow_mem (hu c) _)), h'⟩, rfl⟩)
  obtain ⟨y, hy, he⟩ := gx
  have hbr : b r ∈ W := Subring.subset_closure (.inr ⟨r, rfl⟩)
  refine hx.2 ⟨y + b r * ν c, add_mem hy (mul_mem hbr (inc (hu c))), ?_⟩
  rw [map_add, add_pow_char, ← he, ← map_pow π, mul_pow, heb, ← map_add, sub_add_cancel]

private lemma frost_exists (a : DiskPos p) : ∃ b, ∀ i,
    π (DiskPos.coeff i a) = π (DiskPos.coeff i b) ^ p.val := by
  let S := Set.range (fun i => DiskPos.coeff i a) ∪ Set.range ν
  have hs : RelTB (ω '' S) := by
    unfold S
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    exact (DiskPos.relTB a).union (RelTB.UK_ball p)
  obtain ⟨W, hW, H⟩ := roots_cover _ (tb_cl hs)
    (fun b => Subring.subset_closure (.inr ⟨b, rfl⟩))
  choose y hy he using fun i => H (DiskPos.coeff i a) (Subring.subset_closure (.inl ⟨i, rfl⟩))
  exact ⟨DiskPos.mk y (hW.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, hy i, rfl⟩)),
    fun i => by rw [DiskPos.coeff_mk, he]⟩

/-! ### Approximate Frobenius roots -/

private lemma surj_pos (x : Rift p) (hx : ‖x‖ ≤ 1) :
    ∃ n : ℕ, ∃ a, x * X ^ n = ι (τ a) := by
  obtain ⟨n, a, h⟩ := x.surj
  obtain ⟨a, rfl⟩ := DiskPos.range.mpr (show ‖a‖ ≤ 1 by
    rw [← norm_disk, ← h, norm_mul, norm_pow, norm_X, one_pow, mul_one]; exact hx)
  exact ⟨n, a, h⟩

private lemma frost_transfer {x y : Rift p} {n : ℕ} {a b : DiskPos p}
    (ha : x * X ^ n = ι (τ a)) (hb : y * X ^ n = ι (τ b))
    (h : ∀ i, π (DiskPos.coeff i a) = π (DiskPos.coeff i b) ^ p.val) :
    ‖pull p.2.pos x - y ^ p.val‖ ≤ κ := by
  have := frost_bound a b h
  rwa [← ha, ← hb, map_mul, map_pow, pull_X, pow_right_comm, mul_pow, ← sub_mul,
    norm_mul, norm_pow, norm_pow, norm_X, one_pow, one_pow, mul_one] at this

theorem frost (x : Rift p) (hx : ‖x‖ ≤ 1) :
    ∃ y, ‖y‖ ≤ 1 ∧ ‖pull p.2.pos x - y ^ p.val‖ ≤ κ := by
  obtain ⟨n, a, ha⟩ := surj_pos x hx
  obtain ⟨b, h⟩ := frost_exists a
  obtain ⟨y, hb⟩ : X ^ n ∣ ι (τ b) := (isUnit_X.pow n).dvd
  rw [mul_comm] at hb
  refine ⟨y, ?_, frost_transfer ha hb.symm h⟩
  have := DiskPos.norm_le_one b
  rwa [← norm_disk, hb, norm_mul, norm_pow, norm_X, one_pow, mul_one] at this

theorem frost_self (x : Rift p) (hx : ‖x‖ ≤ 1) (hf : ∀ g : Gp p, g • x = x) :
    ‖pull p.2.pos x - x ^ p.val‖ ≤ κ := by
  obtain ⟨n, a, ha⟩ := surj_pos x hx
  refine frost_transfer ha ha (fun i => frost_fixed _ fun g => ?_)
  rw [← DiskPos.coeff_toDisk, ← coeff_disk_nat, ← coeff_smul, ← ha,
    smul_mul', hf, smul_pow', smul_X]

private lemma pBasis_aux (x : Rift p) (y : Fin p.val → Rift p)
    (h : ∀ i, ‖pull p.2.pos (slice i x) - y i ^ p.val‖ ≤ κ) :
    ∃ z, ‖z‖ ≤ 1 ∧ x = p.val * z + ∑ i, y i ^ p.val * X ^ i.val := by
  let r := ∑ i, y i ^ p.val * X ^ i.val
  have hb : ‖x - r‖ ≤ κ := by
    unfold r
    rw [← cover_slice p.2.pos x, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i _
    rw [← sub_mul, norm_mul, norm_pow, norm_X, one_pow, mul_one]
    exact h i
  refine ⟨(p.val : Cp p)⁻¹ • (x - r), ?_, ?_⟩
  · rw [norm_smul, norm_inv, inv_mul_le_iff₀ pos, mul_one]
    exact hb
  · rw [← map_natCast (algebraMap (Cp p) (Rift p)), ← Algebra.smul_def,
      smul_inv_smul₀ (norm_pos_iff.mp pos)]
    exact (sub_add_cancel x r).symm

theorem pBasis (x : Rift p) (hx : ‖x‖ ≤ 1) :
    ∃ (y : Fin p.val → Rift p) (z : Rift p),
    (∀ i, ‖y i‖ ≤ 1) ∧ ‖z‖ ≤ 1 ∧
    x = p.val * z + ∑ i, y i ^ p.val * X ^ i.val := by
  choose y hy h using fun i : Fin p.val => frost _ ((norm_slice_le i x).trans hx)
  obtain ⟨z, hz⟩ := pBasis_aux x y h
  exact ⟨y, z, hy, hz⟩

theorem pBasis_fixed (x : Rift p) (hx : ‖x‖ ≤ 1) (hf : ∀ g : Gp p, g • x = x) :
    ∃ (y : Fin p.val → Rift p) (z : Rift p),
    (∀ i, ‖y i‖ ≤ 1) ∧ ‖z‖ ≤ 1 ∧
    (∀ i (g : Gp p), g • y i = y i) ∧ (∀ g : Gp p, g • z = z) ∧
    x = p.val * z + ∑ i, y i ^ p.val * X ^ i.val := by
  let y (i : Fin p.val) := slice i x
  have hy (i) : ‖y i‖ ≤ 1 := (norm_slice_le i x).trans hx
  have hy' (i) (g : Gp p) : g • y i = y i := by
    ext j; rw [coeff_smul, coeff_slice, ← coeff_smul, hf]
  obtain ⟨z, hz, h⟩ := pBasis_aux x y (fun i => frost_self _ (hy i) (hy' i))
  refine ⟨y, z, hy, hz, hy', fun g => ?_, h⟩
  have hp : g • (p.val : Rift p) = p.val :=
    map_natCast (MulSemiringAction.toRingHom _ (Rift p) g) _
  have hg := hf g
  rw [h, smul_add, smul_mul', hp, Finset.smul_sum] at hg
  simp only [smul_mul', smul_pow', smul_X, hy', add_left_inj] at hg
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) hg

end Rift
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
