module

public import OAI.NumberTheory.Langlands.AdeleRat
public import OAI.NumberTheory.Langlands.AdeleSplit
public import OAI.NumberTheory.Langlands.PrimeFact
import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Removing the scalar twist rationally

Across all places except the reading donor we need an exact scalar
period match (exact at infinity, up to units elsewhere).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Analysis.Langlands Langlands

open _root_.NumberField Filter

def ree : Idele ℚ →* ℝˣ := Units.map Adele.real.toMonoidHom

def pee (p : Nat.Primes) : Idele ℚ →* (ℚ_[p.val])ˣ :=
  Units.map (Adele.padic p.val).toMonoidHom

lemma pee_principal (p : Nat.Primes) (x : ℚˣ) :
    (pee p (Idele.principal ℚ x)).val = algebraMap ℚ _ x.val := by
  change Adele.padic _ (algebraMap ℚ _ _) = _
  simp

lemma pee_norm (p : Nat.Primes) (x) :
    ‖(pee p x).val‖ = ‖(x (FinPlace.rat p.val).toPlace).val‖ :=
  Adele.norm_padic x.val

def cashP (p : Nat.Primes) : ℚˣ := Units.mk0 p.val (by exact_mod_cast p.prop.ne_zero)

lemma pee_cashP (p q : Nat.Primes) :
    (pee p (Idele.principal ℚ (cashP q))).val = q.val := by
  rw [pee_principal]
  exact map_natCast _ _

lemma neutralize_finite (x : Idele ℚ) :
    ∃ q : ℚˣ, ∀ p, ‖(pee p (Idele.principal ℚ q * x)).val‖ = 1 := by
  classical
  let f (p : Nat.Primes) := (FinPlace.rat p.val).toPlace
  have hf : Function.Injective f := by
    intro p q hp
    exact FinPlace.ratEquiv.symm.injective (Place.finite.inj hp)
  have h : ∀ᶠ p in cofinite, ‖(pee p x).val‖ = 1 := by
    filter_upwards [hf.tendsto_cofinite.eventually (Idele.eventually_modulusUnits x)] with p hp
    rw [pee_norm]
    exact (modulusUnits_eq_one_iff ..).mp hp
  suffices ∀ (s : Finset Nat.Primes) (x : Idele ℚ),
      (∀ p ∉ s, ‖(pee p x).val‖ = 1) →
      ∃ q : ℚˣ, ∀ p, ‖(pee p (Idele.principal ℚ q * x)).val‖ = 1 by
    exact this (mem_cofinite.mp h).toFinset x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    exact ⟨1, by simpa using hx⟩
  | @insert p s _ ih =>
    intro x hx
    let n := -(pee p x).val.valuation
    let a := cashP p ^ n
    have hi (q) (hq : q ∉ s) : ‖(pee q (Idele.principal ℚ a * x)).val‖ = 1 := by
      rw [map_mul, Units.val_mul, norm_mul]
      unfold a
      rw [map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, pee_cashP]
      by_cases he : q = p
      · subst q
        rw [Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation (pee p x).ne_zero,
          ←zpow_add₀ (by exact_mod_cast p.prop.ne_zero)]
        simp [n]
      have hnorm : ‖(p.val : ℚ_[q.val])‖ = 1 := by
        rw [Padic.norm_natCast_eq_one_iff, Nat.coprime_primes q.prop p.prop]
        exact fun e => he (Subtype.ext e)
      rw [norm_zpow, hnorm, one_zpow, one_mul]
      exact hx q (by simp [hq, he])
    obtain ⟨r,hr⟩ := ih _ hi
    exact ⟨r * a, by simp only [map_mul (Idele.principal ℚ), mul_assoc]; exact hr⟩

lemma ree_norm_one (x : Idele ℚ)
    (ht : Idele.time ℚ x = 1) (hf : ∀ p, ‖(pee p x).val‖ = 1) :
    |(ree x).val| = 1 := by
  have hm := (Idele.mem_modOne ..).mp ((Idele.mem_modOne_iff_time ..).mpr ht)
  let w := (default : InfinitePlace ℚ).toPlace
  rw [Idele.modulus_apply, tprod_eq_mulSingle w] at hm
  · have hn := (modulusUnits_eq_one_iff ..).mp hm
    simpa only [Real.norm_eq_abs] using!
      (((w.standardRat_isometry ℝ).norm_map_of_map_zero (map_zero _) (x w).val).trans hn)
  · rintro (v|v) h
    · apply (modulusUnits_eq_one_iff ..).mpr
      have := hf v.p
      rwa [pee_norm, ←v.eq_rat] at this
    exact False.elim (h (congrArg Place.infinite (Subsingleton.elim ..)))


lemma ree_principal (q : ℚˣ) :
    (ree (Idele.principal ℚ q)).val = algebraMap ℚ ℝ q.val := by
  change Adele.real (algebraMap ℚ _ q.val) = _
  simp

lemma normalize (x : Idele ℚ) (ht : Idele.time ℚ x = 1) :
    ∃ q : ℚˣ, ree (Idele.principal ℚ q * x) = 1 ∧
      ∀ p, ‖(pee p (Idele.principal ℚ q * x)).val‖ = 1 := by
  obtain ⟨q,hq⟩ := neutralize_finite x
  rcases abs_eq (zero_le_one : (0:ℝ) ≤ 1) |>.mp (ree_norm_one _ (by simp [ht]) hq) with h|h
  · exact ⟨q, Units.ext h, hq⟩
  refine ⟨(-1)*q, ?_⟩
  simp only [map_mul (Idele.principal ℚ), mul_assoc]
  constructor
  · apply Units.ext
    rw [map_mul, Units.val_mul, h, ree_principal]
    simp
  · intro p
    rw [map_mul, Units.val_mul, norm_mul, hq, pee_principal]
    simp

def arch (t : ℝ) := Idele.archScalar ℚ (logEquiv.symm (.ofAdd t))

lemma time_arch (t : ℝ) : (Idele.time ℚ (arch t)).toAdd = -t := by
  simp [Idele.time_apply, arch, negLogEquiv_apply, coe_logEquiv_symm_apply]

lemma ree_arch (t : ℝ) : (ree (arch t)).val = Real.exp t := by
  let w := (default : InfinitePlace ℚ).toPlace
  change w.standardRat ℝ ((arch t) w).val = _
  simp only [arch, w, Idele.archScalar_infinite, Idele.scalarAt_val,
    ←Place.standardRat_symm, RingEquiv.apply_symm_apply]
  exact coe_logEquiv_symm_apply _


lemma pee_arch (p : Nat.Primes) (t : ℝ) : pee p (arch t) = 1 := by
  let w := (FinPlace.rat p.val).toPlace
  apply Units.ext
  change w.standardRat ℚ_[p.val] ((arch t) w).val = 1
  simp [arch, w]

structure Compensated (p : Nat.Primes) (k : ℤ) (y : Idele ℚ) : Prop where
  arch : ree y = 1
  away (r : Nat.Primes) (hr : r ≠ p) : ‖(pee r y).val‖ = 1
  here : ‖(p.val : ℚ_[p.val]) ^ k * (pee p y).val‖ = 1

theorem compensate (p : Nat.Primes) (k : ℤ) (x : Idele ℚ)
    (h : (Idele.time ℚ x).toAdd = -(k * Real.log p.val)) :
    ∃ q : ℚˣ, Compensated p k (Idele.principal ℚ q * x) := by
  let t := k * Real.log p.val
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  have ht : Idele.time ℚ (x / arch t) = 1 := by
    rw [map_div, div_eq_one]
    exact Multiplicative.toAdd.injective (h.trans (time_arch t).symm)
  obtain ⟨q,hq,hf⟩ := normalize _ ht
  let y := Idele.principal ℚ q * (x / arch t)
  refine ⟨cashP p ^ (-k) * q, ?_⟩
  rw [map_mul, map_zpow, mul_assoc,
    show Idele.principal ℚ q * x = y * arch t by unfold y; rw [mul_assoc, div_mul_cancel]]
  constructor
  · rw [map_mul, map_mul, map_zpow, hq]
    apply Units.ext
    rw [one_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, ree_principal, ree_arch]
    simp only [cashP, Units.val_mk0, map_natCast, t, zpow_neg, ←Real.log_zpow,
      Real.exp_log (zpow_pos hp _), inv_mul_cancel₀ (zpow_ne_zero _ hp.ne'), Units.val_one]
  · intro r hr
    rw [map_mul, map_mul, map_zpow, pee_arch, mul_one, Units.val_mul, norm_mul,
      hf, Units.val_zpow_eq_zpow_val, pee_cashP, norm_zpow]
    rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes r.prop p.prop).mpr
      (fun he => hr (Subtype.ext he))), one_zpow, mul_one]
  · rw [map_mul, map_mul, map_zpow, pee_arch, mul_one, Units.val_mul,
      Units.val_zpow_eq_zpow_val, pee_cashP, ←mul_assoc, ←zpow_add₀
        (by exact_mod_cast p.prop.ne_zero : (p.val : ℚ_[p.val]) ≠ 0)]
    rw [add_neg_cancel, zpow_zero, one_mul, hf]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
