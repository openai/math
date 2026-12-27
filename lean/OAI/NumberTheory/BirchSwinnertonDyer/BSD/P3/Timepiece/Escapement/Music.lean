module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Valp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Herbrand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.CycloVal

/-!
# Mixed-characteristic price of a coset

At an open subgroup (not necessarily normal) of inertia, evaluate the price via
conjugate uniformizers, by the conjugate-polynomial calculation in the Herbrand proof.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P3.Timepiece.Escapement
open Common Herbrand Hodge LocalFld IntermediateField WithZero
open scoped LocalNorm Classical
variable {p : Nat.Primes}

private lemma val_iff {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [NormedAlgebra ℚ_[p] K] (x : K) (m : ℕ) :
    valp p x = ↑((m : ℝ) / localRam ℚ_[p] K) ↔
    LocalFld.val K x = exp (-(m : ℤ)) := by
  let e := localRam ℚ_[p] K
  have he : e ≠ 0 := NeZero.ne _
  have h := val_algebraMap ℚ_[p] K (p : ℚ_[p])
  rw [map_natCast, val_padic_p] at h
  have h' : LocalFld.val K ((p : K)^m) = exp (-(m : ℤ)) ^ e := by
    rw [map_pow, h, pow_right_comm, ← exp_nsmul]
    simp [e]
  rw [← pow_left_inj₀ (a := LocalFld.val K x) zero_le zero_le he, ← h', ← map_pow, val_eq_val,
    ← valp_eq_valp_iff p, AddValuation.map_pow, AddValuation.map_pow, valp_p]
  change valp p x = ↑((m : ℝ) / e) ↔ _
  induction valp p x
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero he
    simp [hj, add_smul]
  · rw [← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul]
    rw [WithTop.coe_eq_coe, WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul,
      eq_div_iff (Nat.cast_ne_zero.mpr he : (e : ℝ) ≠ 0), mul_comm, mul_one]

private abbrev Layer (p : Nat.Primes) := FiniteGaloisIntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])

private def shade (L : Layer p) : inert p →* Gal(L/ℚ_[p]) :=
  (GalAbs.quotient L.val).toMonoidHom.comp inert.gal.toMonoidHom

private lemma shade_val (L : Layer p) (x : L) (σ : inert p) :
    (shade L σ x : AlgebraicClosure ℚ_[p]) = inert.gal σ (x : AlgebraicClosure ℚ_[p]) :=
  GalAbs.quotient_apply L.val _ _

private lemma shade_one (L : Layer p) (σ : inert p) :
    shade L σ = 1 ↔ ∀ z ∈ L.toIntermediateField, inert.gal σ z = z := by
  constructor
  · intro h z hz
    have h' := shade_val L ⟨z, hz⟩ σ
    rw [h] at h'
    exact h'.symm
  · intro h
    ext x
    rw [shade_val, h x x.2]
    rfl

private lemma exists_layer (H : OpenSubgroup (inert p)) (y : AlgebraicClosure ℚ_[p]) :
    ∃ L : Layer p, y ∈ L.toIntermediateField ∧ (shade L).ker ≤ H.toSubgroup := by
  have any (z : AlgebraicClosure ℚ_[p]) : ∃ L : Layer p, z ∈ L.toIntermediateField :=
    ⟨_, FiniteGaloisIntermediateField.subset_adjoin ℚ_[p] {z} (Set.mem_singleton z)⟩
  let S (L : Layer p) := {σ | σ ∉ H ∧ shade L σ = 1}
  have anti : Antitone S := fun L K h σ e => ⟨e.1, (shade_one L σ).mpr fun z hz =>
    (shade_one K σ).mp e.2 z (h hz)⟩
  by_contra! he
  have hS (L : Layer p) : (S L).Nonempty := by
    obtain ⟨K, hK⟩ := any y
    obtain ⟨σ, hσ, hσ'⟩ := Set.not_subset.mp
      (he (K ⊔ L) ((le_sup_left : K ≤ K ⊔ L) hK))
    exact ⟨σ, anti (le_sup_right (a := K)) ⟨hσ', hσ⟩⟩
  have cl (L : Layer p) : IsClosed (S L) :=
    H.isOpen.isClosed_compl.inter (isClosed_eq
      ((GalAbs.quotient L.val).continuous.comp inert.gal.continuous) continuous_const)
  obtain ⟨σ, hσ⟩ := compact_exists S cl anti hS
  have e : σ = 1 := by
    apply inert.gal_injective
    rw [map_one]
    ext z
    obtain ⟨L, hL⟩ := any z
    exact (shade_one L σ).mp (hσ L).2 z hL
  exact (hσ ⊥).1 (e ▸ H.one_mem)

private lemma shade_upper (L : Layer p) (u : ℝ) :
    (inert.upper p u).map (shade L) = localUpperOver ℚ_[p] L u := by
  rw [shade, ← Subgroup.map_map, inert.map_upper]
  exact @map_localUpper ℚ_[p] inferInstance inferInstance L inferInstance inferInstance
    inferInstance inferInstance inferInstance L.val u

private lemma order {G : Type} [Group G] [Finite G] {H I : Subgroup G}
    (h : H ≤ I) : Nat.card H * H.relIndex I = Nat.card I := by
  apply mul_right_cancel₀ (show I.index ≠ 0 from Nat.card_pos.ne')
  rw [mul_assoc, Subgroup.relIndex_mul_index h, Subgroup.card_mul_index, Subgroup.card_mul_index]

section
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L] [IsGalois ℚ_[p] L]
  (φ : inert p →* Gal(L/ℚ_[p]))
  (hφ : ∀ u, (inert.upper p u).map φ = localUpperOver ℚ_[p] L u)
  (H : OpenSubgroup (inert p)) (k : φ.ker ≤ H.toSubgroup) (y : L)
include hφ

private lemma rangeφ : (⊤ : Subgroup (inert p)).map φ = localLower ℚ_[p] L 0 := by
  rw [← inert.upper_nonpos le_rfl, hφ, localUpperOver_nonpos _ _ le_rfl]

include k

private lemma uniformizer
    (hy : valp p y = ↑((1 : ℝ)/H.toSubgroup.index)) :
    LocalFld.val L y = exp (-(Nat.card (H.toSubgroup.map φ) : ℤ)) := by
  have e := order (Subgroup.map_mono (f := φ) (show H.toSubgroup ≤ ⊤ from le_top))
  rw [Subgroup.relIndex_map_map, sup_eq_left.mpr k, top_sup_eq, Subgroup.relIndex_top_right,
    rangeφ φ hφ, card_localLower_zero ℚ_[p] L] at e
  rw [← val_iff (p := p), ← e, Nat.cast_mul, ← div_div, div_self
    (Nat.cast_ne_zero.mpr (Nat.card_pos.ne'))]
  exact hy

private lemma displacement (fix : ∀ g ∈ H, φ g y = y)
    (hy : valp p y = ↑((1 : ℝ)/H.toSubgroup.index))
    (σ τ : inert p)
    (hs : φ (σ⁻¹ * τ) ∉ H.toSubgroup.map φ)
    [Fintype (H.toSubgroup.map φ)] :
    valp p (φ τ y - φ σ y) =
      ↑(∑ h : H.toSubgroup.map φ, mass (localUpperOver ℚ_[p] L) (φ (σ⁻¹ * τ) * h.val)) := by
  rw [show φ τ y - φ σ y = φ σ (φ (σ⁻¹ * τ) y - y) by
    rw [map_sub, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]]
  refine ((valp_eq_valp_iff p).mpr (norm_gal_apply ..)).trans ?_
  let D := H.toSubgroup.map φ
  let s := φ (σ⁻¹ * τ)
  have hm (h : D) : mass (localUpperOver ℚ_[p] L) (s * h.val) =
      (jump (localLower ℚ_[p] L) (s * h.val) : ℝ) / localRam ℚ_[p] L := by
    rw [← card_localLower_zero]
    refine (isLower_localLower ℚ_[p] L).mass_eq ?_
    intro hh
    have : s ∈ D := by rw [eq_inv_of_mul_eq_one_left hh]; exact D.inv_mem h.2
    exact hs this
  change valp p (s y - y) = ↑(∑ h : D, mass _ (s * h.val))
  simp_rw [hm]
  rw [← Finset.sum_div, ← Nat.cast_sum, val_iff]
  refine (sum_jump_coset ℚ_[p] L s ?_ D ?_ hs y ?_ (uniformizer φ hφ H k y hy)).symm
  · rw [← rangeφ φ hφ]; exact ⟨_, trivial, rfl⟩
  · rw [← rangeφ φ hφ]; exact Subgroup.map_mono le_top
  · apply (mem_fixedField_iff ..).mpr
    rintro _ ⟨g, hg, rfl⟩; exact fix g hg

private lemma price (fix : ∀ g ∈ H, φ g y = y)
    (hy : valp p y = ↑((1 : ℝ)/H.toSubgroup.index))
    (σ τ : inert p) (hs : τ⁻¹ * σ ∉ H)
    (f : Prof p) (c : ℝ) (hf : ∀ g, f g = if τ⁻¹ * g ∈ H then c else 0) :
    ∃ r : ℝ, valp p (φ τ y - φ σ y) = ↑r ∧ peek f σ = r * c := by
  let := Fintype.ofFinite (Gal(L/ℚ_[p]))
  let s := φ (σ⁻¹ * τ)
  let D := H.toSubgroup.map φ
  have mem (g) : φ g ∈ D ↔ g ∈ H := by
    change g ∈ Subgroup.comap φ (H.toSubgroup.map φ) ↔ _
    rw [Subgroup.comap_map_eq_self k]
    rfl
  have hs' : s ∉ D := fun h => hs (by simpa using H.inv_mem ((mem _).mp h))
  refine ⟨_, displacement φ hφ H k y fix hy σ τ hs', ?_⟩
  let F (g : Gal(L/ℚ_[p])) := if φ τ⁻¹ * g ∈ D then c else 0
  have fc (g) : f g = F (φ g) := by simp only [hf, F, ← map_mul, mem]
  rw [peek_calc φ _ (isUpper_localUpperOver ℚ_[p] L) hφ f F fc, hf σ, _root_.ite_eq_right hs,
    Finset.sum_mul]
  let P (g) := mass (localUpperOver ℚ_[p] L) g * (F (φ σ * g) - 0)
  have eq (g) : P (s * g) = mass (localUpperOver ℚ_[p] L) (s * g) *
      (if g ∈ D then c else 0) := by
    simp [P, F, s, mul_assoc]
  change ∑ g, P g = _
  rw [← Equiv.sum_comp (Equiv.mulLeft s) P]
  change ∑ g, P (s*g) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ D) (fun g => P (s*g))]
  rw [Finset.sum_eq_zero (f := fun g : {g // g ∉ D} => P (s*g.val))
    (fun g _ => by rw [eq, _root_.ite_eq_right g.prop, mul_zero]), add_zero]
  exact Finset.sum_congr rfl fun g _ => by rw [eq, _root_.ite_eq_left g.prop]

end

/-- Off a coset, the potential of constant height c on that coset is c times
the displacement of a uniformizer downstairs (valuation normalized by p). -/
public lemma coset_price (H : OpenSubgroup (inert p)) (y : AlgebraicClosure ℚ_[p])
    (fix : ∀ g ∈ H, inert.gal g y = y)
    (hy : valp p y = ↑((1 : ℝ)/H.toSubgroup.index))
    (σ τ : inert p) (hs : τ⁻¹ * σ ∉ H)
    (f : Prof p) (c : ℝ) (hf : ∀ g, f g = if τ⁻¹ * g ∈ H then c else 0) :
    ∃ r : ℝ, valp p (inert.gal τ y - inert.gal σ y) = ↑r ∧ peek f σ = r * c := by
  obtain ⟨L, hL, k⟩ := exists_layer H y
  let z : L := ⟨y, hL⟩
  have ez : ∀ g ∈ H, shade L g z = z :=
    fun g hg => Subtype.ext ((shade_val L z g).trans (fix g hg))
  obtain ⟨r, h₁, h₂⟩ := @price p L inferInstance inferInstance inferInstance
    inferInstance inferInstance (shade L) (shade_upper L) H k z ez hy σ τ hs f c hf
  refine ⟨r, ?_, h₂⟩
  change valp p (inert.gal τ (z : AlgebraicClosure ℚ_[p]) - inert.gal σ (z : AlgebraicClosure ℚ_[p])) = _
  rw [← shade_val, ← shade_val]
  exact h₁

end BSD.P3.Timepiece.Escapement

end

/-!
# Upper filtration on the cyclotomic line

Compute mass on finite cyclotomic quotients via the conjugate-uniformizer price formula.
The last upper parameter is exactly the last congruence depth.
-/

@[expose] public noncomputable section
namespace BSD.P3.Timepiece.Escapement
open Common Hodge Herbrand
open scoped LocalNorm Classical
variable {p : Nat.Primes}

abbrev Notes (p : Nat.Primes) (n : ℕ) := (ZMod ((p:ℕ)^n))ˣ

def flute (p : Nat.Primes) (n : ℕ) : inert p →* Notes p n :=
  (cycMod _ _).comp inert.gal.toMonoidHom

def phiP (p : Nat.Primes) (n : ℕ) : ℝ := Nat.card (Notes p n)

lemma phiP_pos (p : Nat.Primes) (n : ℕ) : 0 < phiP p n :=
  Nat.cast_pos.mpr Nat.card_pos

lemma phiP_succ (p : Nat.Primes) (n : ℕ) :
    phiP p (n+1) = (p : ℝ)^n * (p-1 : ℝ) := by
  unfold phiP Notes
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ p.2]
  push_cast [p.2.one_lt.le]
  rfl

lemma flute_surjective (p : Nat.Primes) (n : ℕ) : Function.Surjective (flute p n) := by
  cases n with
  | zero =>
    intro g
    have : Subsingleton (Notes p 0) := by unfold Notes; rw [pow_zero]; infer_instance
    exact ⟨1, Subsingleton.elim ..⟩
  | succ n =>
    have h := index_localInertia_cycMod ℚ_[p] p n
    rw [Module.finrank_self, Nat.dvd_one, Subgroup.index_eq_one, ← inert.gal_range] at h
    intro g
    obtain ⟨_, ⟨σ, rfl⟩, hg⟩ := h.ge (show g ∈ (⊤ : Subgroup (Notes p (n+1))) from trivial)
    exact ⟨σ, hg⟩

def mute (p : Nat.Primes) (n : ℕ) : OpenSubgroup (inert p) where
  toSubgroup := (flute p n).ker
  isOpen' := (cycMod_open_ker _ _).preimage inert.gal.continuous

lemma mute_index (p : Nat.Primes) (n : ℕ) :
    ((mute p n).toSubgroup.index : ℝ) = phiP p n :=
  congrArg Nat.cast (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (flute p n) (flute_surjective p n)).toEquiv)

lemma mute_val (x : inert p) (n : ℕ) :
    x ∈ mute p n ↔ PadicInt.toZModPow n (Cyc.χ x.val).val = 1 := by
  change cycMod _ _ (inert.gal x) = 1 ↔
    PadicInt.toZModPow n (cyc _ _ (inert.gal x)).val = 1
  rw [cyc_toZModPow, Units.ext_iff, Units.val_one]

lemma mute_zeta (x : inert p) (n : ℕ) :
    x ∈ mute p n ↔ inert.gal x (zeta p n) = zeta p n := by
  change cycMod _ _ (inert.gal x) = 1 ↔ _
  rw [Units.ext_iff, Units.val_one, ← Nat.cast_one, cycMod_unique_nat _ (zeta_primitive p n),
    pow_one]

lemma mute_zero (x : inert p) : x ∈ mute p 0 := by simp [mute_zeta]

lemma mute_anti (p : Nat.Primes) : Antitone (mute p) := by
  refine antitone_nat_of_succ_le fun n x h => ?_
  rw [mute_zeta] at h ⊢
  rw [← zeta_succ_pow, map_pow, h]

lemma mute_all (x : inert p) :
    x.val ∈ Cyc.J p ↔ ∀ n, x ∈ mute p n := by
  rw [Cyc.mem_J, and_iff_right (inert.deg_val x), Units.ext_iff, Units.val_one,
    ← PadicInt.ext_of_toZModPow]
  simp_rw [mute_val, map_one]

end BSD.P3.Timepiece.Escapement

end

noncomputable section
namespace BSD.P3.Timepiece.Escapement
open Common Hodge Herbrand
open scoped LocalNorm Classical

variable {p : Nat.Primes}

lemma zeta_power (p : Nat.Primes) (n j : ℕ) :
    zeta p (j+n) ^ ((p:ℕ)^n) = zeta p j := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, ← add_assoc, zeta_succ_pow, ih]

lemma distance (x : inert p) {j n : ℕ} (hj : j < n) (hx : x ∈ mute p j)
    (hx' : x ∉ mute p (j+1)) :
    valp p (inert.gal x (zeta p n) - zeta p n) = ↑((p:ℝ)^j / phiP p n) := by
  rw [mute_zeta] at hx hx'
  obtain ⟨i, rfl⟩ : ∃ i, n = j + (i+1) := ⟨n-j-1, by omega⟩
  let z : AlgebraicClosure ℚ_[p] := zeta p (j+(i+1))
  have nz : z ≠ 0 := (zeta_primitive ..).ne_zero (pow_ne_zero _ p.2.ne_zero)
  have prim : IsPrimitiveRoot (inert.gal x z / z) ((p:ℕ)^(i+1)) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_prime_pow
    · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ nz), ← map_pow]
      have : z ^ ((p:ℕ)^i) = zeta p (j+1) := by
        unfold z
        rw [show j+(i+1) = (j+1)+i by omega, zeta_power]
      rwa [this]
    · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ nz), ← map_pow]
      unfold z
      rw [zeta_power, hx]
  have vz : valp p z = 0 := by
    rw [← (valp p (K := AlgebraicClosure ℚ_[p])).map_one, valp_eq_valp_iff]
    have e := (zeta_primitive p (j+(i+1))).pow_eq_one
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (n := (p:ℕ)^(j+(i+1))) (pow_ne_zero _ p.2.ne_zero)]
    unfold z
    rw [← norm_pow, e, norm_one, one_pow]
  change valp p (inert.gal x z - z) = _
  rw [show inert.gal x z - z = (inert.gal x z / z - 1) * z by field_simp, AddValuation.map_mul,
    vz, add_zero, valp_cyclo' p prim, ← add_assoc, phiP_succ, pow_add, WithTop.coe_eq_coe]
  have hp : (1:ℝ) < p := by exact_mod_cast p.2.one_lt
  field_simp


lemma flute_lc (p : Nat.Primes) (n : ℕ) : IsLocallyConstant (flute p n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [((mute p n).isOpen.preimage ((continuous_const (y := x⁻¹)).mul continuous_id)).mem_nhds
    (x := x) (show x⁻¹*x ∈ mute p n by simp)]
  intro y hy
  change flute p n (x⁻¹*y) = 1 at hy
  rw [map_mul, map_inv, inv_mul_eq_one] at hy
  exact hy.symm

def voice (p : Nat.Primes) (n : ℕ) (r : ℝ) := (inert.upper p r).map (flute p n)

lemma voice_upper (p : Nat.Primes) (n : ℕ) : IsUpper (voice p n) :=
  inert.upper_isUpper _ (flute_lc p n)

lemma voice_mass {j n : ℕ} (x : inert p) (hj : j < n) (hx : x ∈ mute p j)
    (hx' : x ∉ mute p (j+1)) :
    mass (voice p n) (flute p n x) = (p:ℝ)^j / phiP p n := by
  have hxn : flute p n x ≠ 1 := fun e => hx' (mute_anti p hj e)
  let F (g : Notes p n) : ℝ := if g = flute p n x then 1 else 0
  let f : Prof p := ⟨_, (flute_lc p n).comp F⟩
  have hc : ∀ g, f g = if x⁻¹ * g ∈ mute p n then 1 else 0 := fun g => by
    have h : x⁻¹*g ∈ mute p n ↔ flute p n g = flute p n x := by
      change flute p n (x⁻¹*g) = 1 ↔ _
      rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
    change F (flute p n g) = _
    simp [F, h]
  have e : peek f 1 = mass (voice p n) (flute p n x) := by
    have h : f 1 = 0 := by
      change F (flute p n 1) = 0
      simp [F, Ne.symm hxn]
    rw [peek_calc (flute p n) _ (voice_upper p n) (fun _ => rfl) f F (fun _ => rfl)]
    simp [h, F]
  let y : AlgebraicClosure ℚ_[p] := zeta p n
  have hy : valp p (y - 1) = ↑((1:ℝ)/phiP p n) := by
    have hn : n ≠ 0 := by omega
    unfold y
    revert y
    generalize n = m at hn
    cases m with
    | zero => exact (hn rfl).elim
    | succ i =>
      intro y
      rw [phiP_succ]
      exact valp_cyclo' p (zeta_primitive p (i+1))
  obtain ⟨r, hr, cr⟩ := coset_price (mute p n) (y - 1)
    (fun g hg => by rw [map_sub, map_one, show inert.gal g y = y from (mute_zeta g n).mp hg])
    (by rwa [mute_index]) 1 x
    (by simpa using (show x ∉ mute p n from hxn)) f 1 hc
  rw [← e, cr, mul_one]
  rw [map_sub (inert.gal x), map_one (inert.gal x), map_one, AlgEquiv.one_apply, sub_sub_sub_cancel_right] at hr
  rw [← WithTop.coe_eq_coe, ← hr]
  exact distance x hj hx hx'


lemma exists_last {n : ℕ} {x : inert p} (hne : flute p n x ≠ 1) :
    ∃ j, j < n ∧ x ∈ mute p j ∧ x ∉ mute p (j+1) := by
  change x ∉ mute p n at hne
  induction n with
  | zero => exact (hne (mute_zero x)).elim
  | succ n ih =>
    by_cases h : x ∈ mute p n
    · exact ⟨n, by omega, h, hne⟩
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, by omega, hj'⟩

variable {n : ℕ}

def cap (j : ℕ) (g : Notes p n) : ℝ :=
  if g = 1 then (p:ℝ)^j / phiP p n
  else min ((p:ℝ)^j / phiP p n) (mass (voice p n) g)

lemma cap_high {j : ℕ} {x : inert p} (hx : x ∈ mute p j) :
    cap j (flute p n x) = (p:ℝ)^j / phiP p n := by
  unfold cap
  split
  · rfl
  rename_i e
  obtain ⟨i, hi, hu, hn⟩ := exists_last e
  have hji : j ≤ i := by_contra fun h => hn (mute_anti p (by omega : i+1 ≤ j) hx)
  rw [voice_mass x hi hu hn, min_eq_left]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast p.2.one_lt.le) hji)
    (phiP_pos p n).le

lemma cap_step {j : ℕ} (hj : j+1 ≤ n) :
    ∑ g : Notes p n, (cap (j+1) g - cap j g) = 1 := by
  let D := (mute p (j+1)).toSubgroup.map (flute p n)
  have k : (flute p n).ker ≤ (mute p (j+1)).toSubgroup := mute_anti p hj
  have e (g : Notes p n) : cap (j+1) g - cap j g =
      if g ∈ D then phiP p (j+1)/phiP p n else 0 := by
    split
    · rename_i h
      obtain ⟨x, hx, rfl⟩ := h
      rw [cap_high hx, cap_high (mute_anti p (Nat.le_succ j) hx), ← sub_div,
        pow_succ, phiP_succ]
      ring
    · rename_i h
      have hne : g ≠ 1 := fun hg => h (hg ▸ D.one_mem)
      obtain ⟨x, rfl⟩ := flute_surjective p n g
      obtain ⟨i, hi, hu, hn⟩ := exists_last hne
      have hij : i ≤ j := by_contra fun e => h ⟨x, mute_anti p (by omega : j+1 ≤ i) hu, rfl⟩
      have a (l : ℕ) (hl : i ≤ l) : mass (voice p n) (flute p n x) ≤ (p:ℝ)^l / phiP p n := by
        rw [voice_mass x hi hu hn]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast p.2.one_lt.le) hl)
          (phiP_pos p n).le
      rw [cap, cap, _root_.ite_eq_right hne, _root_.ite_eq_right hne, min_eq_right (a (j+1) (by omega)),
        min_eq_right (a j hij), sub_self]
  have iD : (D.index : ℝ) = phiP p (j+1) := by
    unfold D
    rw [← Subgroup.index_comap_of_surjective _ (flute_surjective p n),
      Subgroup.comap_map_eq_self k, mute_index]
  simp_rw [e]
  rw [← Finset.sum_filter,
    Finset.sum_subtype _ (p := (· ∈ D)) (by simp), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← iD, ← mul_div_assoc, ← Nat.cast_mul]
  change ↑(Nat.card D * D.index) / phiP p n = _
  rw [Subgroup.card_mul_index]
  exact div_self (phiP_pos p n).ne'

lemma sum_cap {j : ℕ} (hj : j ≤ n) :
    ∑ g : Notes p n, cap j g = j + 1 := by
  induction j with
  | zero =>
    have e (g : Notes p n) : cap 0 g = (p:ℝ)^0 / phiP p n := by
      obtain ⟨x, rfl⟩ := flute_surjective p n g
      exact cap_high (mute_zero x)
    simp only [e, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      pow_zero, Nat.cast_zero, zero_add]
    exact mul_one_div_cancel (phiP_pos p n).ne'
  | succ j ih =>
    rw [Nat.cast_succ, ← ih (by omega)]
    have e := cap_step (p := p) hj
    rw [Finset.sum_sub_distrib] at e
    exact sub_eq_iff_eq_add'.mp e

lemma voice_iff (x : inert p) {m : ℕ} (hm : m ≤ n) :
    flute p n x ∈ voice p n m ↔ x ∈ mute p m := by
  by_cases h : flute p n x = 1
  · exact iff_of_true (h ▸ (voice p n m).one_mem) (mute_anti p hm h)
  obtain ⟨j, hj, hx, hx'⟩ := exists_last h
  rw [(voice_upper p n).mem_iff h (by linarith)]
  simp_rw [voice_mass x hj hx hx']
  change (m:ℝ) + 1 ≤ ∑ g : Notes p n, cap j g ↔ _
  rw [sum_cap hj.le, add_le_add_iff_right, Nat.cast_le]
  exact ⟨fun h => mute_anti p h hx, fun h => by_contra fun he => hx' (mute_anti p
    (by omega : j+1 ≤ m) h)⟩

public lemma upper_mute (p : Nat.Primes) (m : ℕ) :
    inert.upper p m ≤ (mute p m).toSubgroup :=
  fun x hx => (voice_iff x le_rfl).mp ⟨x, hx, rfl⟩

public lemma mute_decomp {m : ℕ} {x : inert p} (hx : x ∈ mute p m) :
    ∃ y ∈ inert.upper p m, (x * y⁻¹).val ∈ Cyc.J p := by
  let S (n : ℕ) := {y ∈ inert.upper p m | x * y⁻¹ ∈ mute p n}
  have ha : Antitone S := fun i j h y hy => ⟨hy.1, mute_anti p h hy.2⟩
  have ne (n) : (S n).Nonempty := by
    obtain ⟨y, hy, e⟩ := (voice_iff x (le_max_left m n)).mpr hx
    refine ⟨y, ha (le_max_right m n) ⟨hy, ?_⟩⟩
    change flute p (max m n) (x*y⁻¹) = 1
    rw [map_mul, map_inv, e, mul_inv_cancel]
  have cl : IsClosed (inert.upper p m : Set (inert p)) :=
    (isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (inert.upper p m)))).isClosed
  obtain ⟨y, hy⟩ := compact_exists S (fun n => cl.inter ((mute p n).isClosed.preimage
    (continuous_const.mul continuous_inv))) ha ne
  exact ⟨y, (hy 0).1, (mute_all _).mpr fun n => (hy n).2⟩

end BSD.P3.Timepiece.Escapement

end
end OAI.NumberTheory.BirchSwinnertonDyer
