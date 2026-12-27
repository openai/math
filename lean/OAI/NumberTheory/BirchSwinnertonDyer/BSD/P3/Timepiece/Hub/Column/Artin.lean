module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Steps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Characters

/-!
# Reading characters on columns by Artin–Schreier roots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

namespace Column
open IsUltrametricDist
variable {H K : Level p} {C : Column p} {σ : J p} {b : ℕ} {t x : C.F}
variable {ψ : J p → ZMod p} {y : C.F}

/-- The Artin–Schreier operator. -/
def wp (C : Column p) : C.F →+ C.F :=
  (frobenius C.F p).toAddMonoidHom - AddMonoidHom.id _

lemma wp_eq (x : C.F) : C.wp x = x ^ (p : ℕ) - x := rfl

def prime (C : Column p) : ZMod p →+* C.F :=
  C.κ.comp (ZMod.castHom dvd_rfl _)

lemma norm_prime {a : ZMod p} (ha : a ≠ 0) : ‖C.prime a‖ = 1 :=
  C.norm_κ ((map_ne_zero _).mpr ha)

@[simp] lemma smul_prime (σ : J p) (a : ZMod p) :
    σ • C.prime a = C.prime a :=
  C.smul_κ ..

@[simp] lemma wp_prime (a : ZMod p) : C.wp (C.prime a) = 0 := by
  rw [wp_eq, ← map_pow, ZMod.pow_card, sub_self]

lemma wp_ker (hx : C.wp x = 0) : ∃ a, C.prime a = x :=
  show x ∈ C.prime.fieldRange from
    (bot_le : ⊥ ≤ C.prime.fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self C.F p).mpr (sub_eq_zero.mp hx))

lemma wp_smul (σ : J p) (x : C.F) : C.wp (σ • x) = σ • C.wp x := by
  rw [wp_eq, wp_eq, smul_sub, smul_pow']

lemma wp_S_pow (m : ℕ) (x : C.F) : C.wp ((C.S ^ m) x) = (C.S ^ m) (C.wp x) := by
  rw [wp_eq, wp_eq, map_sub, map_pow]

lemma wp_mul_prime (a : ZMod p) (x : C.F) :
    C.wp (C.prime a * x) = C.prime a * C.wp x := by
  rw [wp_eq, wp_eq, mul_pow, mul_sub, ← map_pow, ZMod.pow_card]

lemma wp_mem (R : Subfield C.F) (hx : x ∈ R) : C.wp x ∈ R :=
  R.sub_mem (R.pow_mem hx _) hx

/-- y reads the character ψ. -/
def Reads (C : Column p) (H : Level p) (ψ : J p → ZMod p) (y : C.F) : Prop :=
  ∀ σ ∈ H, σ • y - y = C.prime (ψ σ)

lemma Reads.fix (h : C.Reads H ψ y) (hs : σ ∈ H) :
    σ • y = y ↔ ψ σ = 0 := by
  rw [← sub_eq_zero, h σ hs, map_eq_zero]

lemma Reads.layer (h : C.Reads H ψ y) (k : KernelOf H K ψ) :
    y ∈ C.layer K :=
  fun _ hs => (h.fix (k.le hs)).mpr (k.zero hs)

lemma Reads.wp_mem (h : C.Reads H ψ y) : C.wp y ∈ C.layer H := by
  intro σ hs
  rw [← wp_smul, ← sub_eq_zero, ← map_sub, h σ hs, wp_prime]

lemma exists_psi_read (hy : C.wp y ∈ C.layer H) : ∃ ψ, C.Reads H ψ y := by
  have h (σ : J p) (hs : σ ∈ H) : ∃ a, C.prime a = σ • y - y :=
    wp_ker (by rw [map_sub, wp_smul, hy σ hs, sub_self])
  choose! ψ hψ using h
  exact ⟨ψ, fun σ hs => (hψ σ hs).symm⟩

lemma Reads.psi (h : C.Reads H ψ y) : Psi H ψ where
  mul {σ τ} hs ht := by
    apply C.prime.injective
    rw [← h _ (mul_mem hs ht), map_add, ← h σ hs, mul_smul,
      ← smul_prime σ (ψ τ), ← h τ ht, smul_sub]
    abel
  smooth := by
    obtain ⟨K, hy⟩ := C.smooth y
    filter_upwards [H.isOpen.mem_nhds (one_mem H), K.isOpen.mem_nhds (one_mem K)]
      with σ hs ht
    exact (h.fix hs).mp (hy σ ht)

lemma Reads.sub (h : C.Reads H ψ y) (hx : x ∈ C.layer H) :
    C.Reads H ψ (y - x) := by
  intro σ hs
  rw [smul_sub, hx σ hs, sub_sub_sub_cancel_right, h σ hs]

lemma Reads.sub_mem (hx : C.Reads H ψ x) (hy : C.Reads H ψ y) :
    x - y ∈ C.layer H := by
  intro σ hs
  rw [smul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact (hx σ hs).trans (hy σ hs).symm

lemma Reads.of_wp (h : C.Reads H ψ y) (he : C.wp x = C.wp y) :
    C.Reads H ψ x := by
  obtain ⟨a, ha⟩ : ∃ a, C.prime a = y - x := wp_ker (by rw [map_sub, he, sub_self])
  rw [← sub_sub_self y x, ← ha]
  exact h.sub fun σ _ => smul_prime σ a

lemma Reads.congr {φ : J p → ZMod p} (h : C.Reads H ψ y)
    (he : ∀ σ ∈ H, ψ σ = φ σ) : C.Reads H φ y :=
  fun σ hs => he σ hs ▸ h σ hs

lemma Reads.unique {φ : J p → ZMod p} (hx : C.Reads H ψ x) (hy : C.Reads H φ y)
    (he : C.wp x = C.wp y) : ∀ σ ∈ H, ψ σ = φ σ :=
  fun σ hs => C.prime.injective ((hx σ hs).symm.trans (hy.of_wp he σ hs))

/-- On layer K with σ^p trivial, σ−1 is nilpotent; if also nonzero,
the end of a chain produces an element transformed by +1. -/
private lemma translation (C : Column p) (hs : Stable K σ.val)
    (hp : σ ^ (p : ℕ) ∈ K) (hne : σ ∉ K) :
    ∃ y ∈ C.layer K, σ • y - y = 1 := by
  let A : AddMonoid.End C.F :=
    (MulSemiringAction.toRingHom (J p) C.F σ).toAddMonoidHom
  have ha (n : ℕ) (x : C.F) : (A ^ n) x = σ ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_smul, ← ih]
      rfl
  let D := A - 1
  obtain ⟨t, ht, hn⟩ := C.parameter K
  have hz : (D ^ (p : ℕ)) t = 0 := by
    have : Nontrivial (AddMonoid.End C.F) :=
      ⟨0, 1, fun he => (zero_ne_one' C.F) (DFunLike.congr_fun he 1)⟩
    have := CharP.of_ringHom_of_ne_zero (Module.toAddMonoidEnd C.F C.F) p p.2.ne_zero
    rw [show D = A - 1 from rfl, sub_pow_char_of_commute _ (Commute.one_right _), one_pow]
    change (A ^ (p : ℕ)) t - t = 0
    rw [ha, ht _ hp, sub_self]
  suffices ∀ n : ℕ, ∀ x ∈ C.layer K, σ • x ≠ x → (D ^ n) x = 0 →
      ∃ y ∈ C.layer K, σ • y - y = 1 from
    this _ t ht (moves_parameter hs hne ht hn) hz
  intro n
  induction n with
  | zero =>
    intro x _ hm he
    rw [pow_zero, AddMonoid.End.one_apply] at he
    exact (hm (by rw [he, smul_zero])).elim
  | succ n ih =>
    intro x hx hm he
    have mem : D x ∈ C.layer K :=
      (C.layer K).sub_mem (C.smul_mem_layer hs hx) hx
    by_cases hf : σ • D x = D x
    · refine ⟨x / D x, (C.layer K).div_mem hx mem, ?_⟩
      rw [smul_div₀', hf, ← sub_div]
      exact div_self (sub_ne_zero.mpr hm)
    · rw [pow_succ] at he
      exact ih _ mem hf he

lemma exists_read (C : Column p) (h : Psi H ψ) : ∃ y, C.Reads H ψ y := by
  by_cases ho : Surj H ψ
  · obtain ⟨K, k⟩ := h.exists_kernel
    obtain ⟨σ, hs, he⟩ := ho 1
    have hn := k.notMem (he.symm ▸ one_ne_zero)
    have hp : σ ^ (p : ℕ) ∈ K := by
      rw [← h.rel_eq k ho]
      exact (h.under k).pow hs
    obtain ⟨y, hy, heq⟩ := C.translation ((h.under k).stable hs) hp hn
    have eq (n : ℕ) : σ ^ n • y - y = n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_smul, ← sub_add_sub_cancel _ (σ ^ n • y) y, ih,
          ← smul_sub, heq, smul_one, add_comm, Nat.cast_succ]
    refine ⟨y, fun τ ht => ?_⟩
    have mem : τ⁻¹ * σ ^ (ψ τ).val ∈ K :=
      (k _).mpr ⟨mul_mem (inv_mem ht) (pow_mem hs _), by
        rw [h.mul (inv_mem ht) (pow_mem hs _), h.inv ht, h.pow hs,
          ZMod.natCast_zmod_val, he, mul_one, neg_add_cancel]⟩
    have hv := hy _ mem
    rw [mul_smul, inv_smul_eq_iff] at hv
    rw [← hv, eq, ← map_natCast C.prime, ZMod.natCast_zmod_val]
  · refine ⟨0, fun σ hs => ?_⟩
    have he : ψ σ = 0 := by_contra fun hn => ho (h.surj hs hn)
    rw [smul_zero, sub_self, he, map_zero]

lemma norm_of_wp (h : 1 < ‖C.wp y‖) : ‖C.wp y‖ = ‖y‖ ^ (p : ℕ) := by
  rw [wp_eq, sub_eq_add_neg] at h ⊢
  have hy : 1 < ‖y‖ := by
    by_contra! hle
    exact h.not_ge ((norm_add_le_max ..).trans (max_le
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hle)
      (by rwa [norm_neg])))
  have hgt : ‖-y‖ < ‖y ^ (p : ℕ)‖ := by
    rw [norm_pow, norm_neg]
    simpa using pow_lt_pow_right₀ hy p.2.one_lt
  rw [norm_add_eq_max_of_norm_ne_norm hgt.ne', max_eq_left hgt.le, norm_pow]

lemma wp_pole (hb : ¬ (p : ℕ) ∣ b) (hy : ‖C.wp y‖ = (ρ H)⁻¹ ^ b) :
    ‖y‖ ^ (p : ℕ) = (ρ H)⁻¹ ^ b := by
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  rw [← norm_of_wp, hy]
  exact hy.symm ▸ one_lt_pow₀ ((one_lt_inv₀ (ρ_pos H)).mpr (ρ_lt_one H)) hb0

/-- Pole of prime-to-p order obstructs a root in the same layer. -/
lemma notMem_wp_pole (hb : ¬ (p : ℕ) ∣ b) (hy : ‖C.wp y‖ = (ρ H)⁻¹ ^ b) :
    y ∉ C.layer H := by
  have he := wp_pole hb hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow p.2.ne_zero] at he
    exact (pow_pos (inv_pos.mpr (ρ_pos H)) b).ne he
  intro hmem
  obtain ⟨z, hz⟩ := C.discrete H _ hmem hy0
  have hv : z * (p : ℕ) = -(b : ℤ) := by
    apply (ρ_zpow_strictAnti H).injective
    dsimp only
    rw [zpow_mul, zpow_natCast, ← hz, he, zpow_neg, zpow_natCast, inv_pow]
  have hd : ((p : ℕ) : ℤ) ∣ b := by rw [← dvd_neg, ← hv]; exact dvd_mul_left ..
  apply hb
  exact_mod_cast hd

lemma Reads.surj_pole (h : C.Reads H ψ y) (hb : ¬ (p : ℕ) ∣ b)
    (hy : ‖C.wp y‖ = (ρ H)⁻¹ ^ b) : Surj H ψ := by
  by_contra hn
  exact notMem_wp_pole hb hy (fun _ hs =>
    (h.fix hs).mpr (by_contra fun he => hn (h.psi.surj hs he)))

/-- A pole at order prime to p reads off the lower break exactly.
Use the upstairs uniformizer supplied by Bezout (the
`norm_act_sub_coprime` displacement identity). -/
theorem Reads.lower_pole (h : C.Reads H ψ y) (hb : ¬ (p : ℕ) ∣ b)
    (hy : ‖C.wp y‖ = (ρ H)⁻¹ ^ b) (k : KernelOf H K ψ)
    (hs : σ ∈ H) (hn : σ ∉ K) : C.Lower K σ b := by
  obtain ⟨t, ht, ht'⟩ := C.parameter H
  have e : ρ H = ρ K ^ (p : ℕ) := by
    rw [ρ_eq_pow k.le, h.psi.rel_eq k (h.surj_pole hb hy)]
  have tp : ‖t‖ = ρ K ^ ((p : ℕ) : ℤ) := by rw [ht', e, zpow_natCast]
  have yp : ‖y‖ = ρ K ^ (-(b : ℤ)) := by
    have hp := zpow_pos (ρ_pos K) (-(b : ℤ))
    rw [← pow_left_inj₀ (norm_nonneg _) hp.le p.2.ne_zero,
      wp_pole hb hy, e, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_right_comm ..
  have he := norm_act_sub_coprime (h.layer k) (C.layer_anti k.le ht) yp tp
    (p.2.coprime_iff_not_dvd.mpr hb).symm.isCoprime.neg_left (ht σ hs)
  rw [h σ hs, norm_prime (k.ne hs hn), yp, zpow_neg, zpow_natCast,
    eq_inv_mul_iff_mul_eq₀ (pow_pos (ρ_pos K) b).ne', mul_one] at he
  exact lower_iff_jump.mpr he.symm

/-- Solve on the open unit ball by minimizing the error in a compact layer. -/
private lemma wp_small (hx : x ∈ C.layer H) (hn : ‖x‖ < 1) :
    ∃ y ∈ C.layer H, C.wp y = x := by
  obtain ⟨m, hm, hxm⟩ := (eventually_pos.and (C.eventually_mem_fixed hx)).exists
  let S := {z ∈ C.fixed H m | ‖z‖ ≤ 1}
  have h0 : (0 : C.F) ∈ S := ⟨zero_mem _, by simp⟩
  have hc : Continuous (fun y => ‖C.wp y - x‖) := by
    simp_rw [wp_eq]
    fun_prop
  obtain ⟨y, ⟨hy, hy'⟩, hmin⟩ := (C.compact hm H 1).exists_isMinOn ⟨_, h0⟩ hc.continuousOn
  refine ⟨y, hy.1, ?_⟩
  let e := C.wp y - x
  have he : ‖e‖ < 1 :=
    (show ‖e‖ ≤ ‖C.wp 0 - x‖ from hmin h0).trans_lt (by simpa)
  have he' : e ∈ C.fixed H m := sub_mem (wp_mem _ hy) hxm
  have hv : y + e ∈ S :=
    ⟨add_mem hy he', (norm_add_le_max ..).trans (max_le hy' he.le)⟩
  have hle : ‖e‖ ≤ ‖C.wp (y + e) - x‖ := hmin hv
  rw [map_add, wp_eq e, show C.wp y + (e ^ (p : ℕ) - e) - x = e ^ (p : ℕ) by
    dsimp [e]; abel, norm_pow] at hle
  by_contra hb
  have hp : 0 < ‖e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  exact hle.not_gt (by simpa using pow_lt_pow_right_of_lt_one₀ hp he p.2.one_lt)

lemma wp_integral (hx : x ∈ C.layer H) (hn : ‖x‖ ≤ 1) :
    ∃ y ∈ C.layer H, C.wp y = x := by
  obtain ⟨a, ha⟩ := C.residue hn
  obtain ⟨c, hc⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    1 (-1) (-a) (CharP.cast_eq_zero _ p) p.2.two_le (by simp)
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero] at hc
  obtain ⟨y, hy, he⟩ := wp_small ((C.layer H).sub_mem hx (C.κ_mem_layer _ _)) ha
  refine ⟨_, (C.layer H).add_mem hy (C.κ_mem_layer c _), ?_⟩
  rw [map_add, he, wp_eq, ← map_pow, ← map_sub, hc, sub_add_cancel]

end Column

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
