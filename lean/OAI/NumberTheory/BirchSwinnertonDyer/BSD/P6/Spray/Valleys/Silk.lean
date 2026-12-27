module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Tinsel.Tinsel
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Integral q-expansion of theta products

We track integrality and unit-leading property, including for
quotients. For ξ a valuation unit, a one-sided theta product qualifies if in the case of
a horizontal term the corresponding 1 − ξ is a unit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys

open Filter Topology
open Modular.GF Tinsel HahnSeries UpperHalfPlane
open scoped LaurentSeries

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Has a Laurent expansion, integral with unit leading term. -/
def Bright (v : Valuation ℂ Γ) (D : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ s, Gold v s ∧ ∀ᶠ z : ℍ in atImInfty, Reads s (qp D z) (f z)

/-- Quotient of functions with such expansions. -/
def Lustrous (v : Valuation ℂ Γ) (D : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ n d : ℍ → ℂ, Bright v D n ∧ Bright v D d ∧ ∀ z, f z = n z / d z

variable {v : Valuation ℂ Γ} {D : ℕ} {f g : ℍ → ℂ}

lemma Bright.one : Bright v D (fun _ => 1) :=
  ⟨1, Gold.one, .of_forall fun _ => Reads.C 1⟩

lemma Bright.mul (h : Bright v D f) (k : Bright v D g) :
    Bright v D (fun z => f z * g z) := by
  obtain ⟨s,hs,es⟩ := h
  obtain ⟨t,ht,et⟩ := k
  exact ⟨_, hs.mul ht, (es.and et).mono (fun _ h => h.1.mul h.2 (qp_ne _))⟩

lemma Bright.lustrous (h : Bright v D f) : Lustrous v D f :=
  ⟨f, _, h, one, fun _ => (div_one _).symm⟩

namespace Lustrous

lemma mul (h : Lustrous v D f) (k : Lustrous v D g) :
    Lustrous v D (fun z => f z * g z) := by
  obtain ⟨_, _, hn, hd, e⟩ := h
  obtain ⟨_, _, hn', hd', e'⟩ := k
  exact ⟨_, _, hn.mul hn', hd.mul hd', fun z => by simp only [e,e',div_mul_div_comm]⟩

lemma inv (h : Lustrous v D f) : Lustrous v D (fun z => (f z)⁻¹) := by
  obtain ⟨_, _, hn, hd, e⟩ := h
  exact ⟨_, _, hd, hn, fun z => by simp only [e,inv_div]⟩

lemma pow (h : Lustrous v D f) (n : ℕ) : Lustrous v D (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Bright.one.lustrous
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma monomial {a : ℂ} (h : v a = 1) (n : ℕ) :
    Lustrous v D (fun z => a * qp D z ^ n) := by
  simp only [← zpow_natCast]
  exact Bright.lustrous ⟨_,Gold.single n h,.of_forall fun _ => Reads.single _ _⟩

lemma neg (h : Lustrous v D f) : Lustrous v D (fun z => -f z) := by
  simpa using (monomial (show v (-1) = 1 by simp) 0).mul h

lemma div (h : Lustrous v D f) (k : Lustrous v D g) : Lustrous v D (fun z => f z / g z) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

lemma gold (h : Lustrous v D f) (hp : 0 < D) {u : ℂ⸨X⸩}
    (hu : ∀ᶠ z : ℍ in atImInfty, Reads u (qp D z) (f z)) : Gold v u := by
  obtain ⟨n,d,⟨s,hs,es⟩,⟨t,ht,et⟩,e⟩ := h
  have eq : s = u * t := by
    refine Reads.unique_germ (qp_lim hp) es ?_
    have ne := (Reads.tending (qp_lim hp) et).eventually_ne (leadingCoeff_ne_zero.mpr ht.ne)
    filter_upwards [hu, et, ne] with z hz htz hn
    have hd : d z ≠ 0 := fun h => hn (by rw [h,zero_div])
    simpa [e,hd] using hz.mul htz (qp_ne _)
  rw [← mul_inv_cancel_right₀ ht.ne u, ← eq]
  exact hs.mul ht.inv

end Lustrous

variable {ξ : ℂ}

private lemma norm_lt (hD : 0 < D) (z : ℍ) : ‖qp D z ^ D‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _)
    (Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hD) z.im_pos) hD.ne'

open Finset in
private lemma veil_positive (hD : 0 < D) (hξ : v ξ = 1) {m : ℕ} (hm : 0 < m) :
    Bright v D (fun z => veil (qp D z ^ D) (ξ * qp D z ^ m)) := by
  -- Expand by finite subsets; each subset gives a monomial of degree e S.
  let e (S : Finset ℕ) := ∑ i ∈ S, (D * i + m)
  have sub (n) (S : Finset ℕ) (hs : e S = n) : S ⊆ range n := by
    subst n
    intro i hi
    rw [mem_range]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => D * i + m)
      (fun _ _ => Nat.zero_le _) hi)
    exact lt_add_of_le_of_pos (Nat.le_mul_of_pos_left i hD) hm
  let ft (n) : Fintype {S // e S = n} :=
    Set.Finite.fintype (s := {S | e S = n}) <|
      (range n).powerset.finite_toSet.subset (fun S h => mem_powerset.mpr (sub n S h))
  let c (n) := ∑ S : {S // e S = n}, (-ξ) ^ S.val.card
  have cle (n) : v (c n) ≤ 1 := by
    unfold c
    refine v.map_sum_le (fun S _ => ?_)
    simp [hξ]
  have c0 : c 0 = 1 := by
    let s : {S // e S = 0} := ⟨∅, by simp [e]⟩
    unfold c
    rw [Fintype.sum_eq_single s]
    · simp [s]
    · intro t h
      exact (h (Subtype.ext (show t.val = ∅ from by simpa using sub _ _ t.property))).elim
  refine ⟨↑(PowerSeries.mk c), ?_, .of_forall (fun z => ?_)⟩
  · refine Gold.of_coeff (i := 0) (fun j => ?_) ?_ (fun j hj => ?_)
    · rw [PowerSeries.coeff_coe]
      split
      · simp
      · rw [PowerSeries.coeff_mk]; exact cle _
    · rw [PowerSeries.coeff_coe]
      simp [c0]
    · rw [PowerSeries.coeff_coe, _root_.ite_eq_left hj]
  let Q := qp D z
  let a (i : ℕ) := -((Q ^ D) ^ i * (ξ * Q ^ m))
  have hs : Summable (fun i => ‖a i‖) := by
    simp only [a, norm_neg, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg _) D)
      (by simpa using norm_lt hD z)).mul_right _
  have hs' := summable_finsetProd_of_summable_norm hs
  rw [Reads.powerSeries]
  change HasSum _ (∏' i, (1 + a i))
  rw [tprod_one_add hs']
  refine ((Equiv.sigmaFiberEquiv e).hasSum_iff.mpr hs'.hasSum).sigma (fun n => ?_)
  change HasSum (fun S : {S // e S = n} => ∏ i ∈ S.val, a i) _
  rw [PowerSeries.coeff_mk]
  unfold c
  rw [sum_mul]
  refine (hasSum_fintype _).congr_fun (fun S => ?_)
  have he : Q ^ n = ∏ i ∈ S.val, Q ^ (D * i + m) := by
    rw [prod_pow_eq_pow_sum, show ∑ i ∈ S.val, _ = n from S.property]
  change _ = (-ξ) ^ S.val.card * Q ^ n
  rw [he, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  rw [pow_add, pow_mul]
  unfold a; ring

private lemma step (hξ : v ξ = 1) {a : ℤ} (ha : a ≤ 0)
    (h0 : a = 0 → v (1 - ξ) = 1) :
    Bright v D (fun z => 1 - ξ * qp D z ^ a) := by
  rcases ha.lt_or_eq with lt | rfl
  · refine ⟨C 1 - single a ξ, ?_, .of_forall (fun z => (Reads.C 1).sub (Reads.single _ _))⟩
    refine Gold.of_coeff (i := a) ?_ ?_ ?_
    · exact (CoeffIn.C v.integer.one_mem).sub (CoeffIn.single _ hξ.le)
    · simp [lt.ne, hξ]
    · intro j hj
      simp [hj.ne, (hj.trans lt).ne]
  · simp only [zpow_zero, mul_one]
    exact ⟨C _, Gold.single _ (h0 rfl), .of_forall fun _ => Reads.C _⟩

lemma bright_veil (hD : 0 < D) (hξ : v ξ = 1) {a : ℤ}
    (h0 : (D : ℤ) ∣ a → v (1 - ξ) = 1) :
    Bright v D (fun z => veil (qp D z ^ D) (ξ * qp D z ^ a)) := by
  induction h : (1 - a).toNat using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases lt_or_ge 0 a with ha | ha
    · simpa [← zpow_natCast, Int.toNat_of_nonneg ha.le] using
        veil_positive hD hξ (show 0 < a.toNat by omega)
    have hnext := ih (1 - (a + D)).toNat (by omega) (a := a + D)
      (fun hd => h0 (by simpa using hd)) rfl
    have hstep := step (D := D) hξ ha (fun e => h0 (e ▸ dvd_zero _))
    refine (show (fun z : ℍ => veil (qp D z ^ D) (ξ * qp D z ^ a)) =
        (fun z : ℍ => (1 - ξ * qp D z ^ a) * veil (qp D z ^ D) (ξ * qp D z ^ (a+D)))
        from ?_).symm ▸ hstep.mul hnext
    funext z
    rw [veil_step (norm_lt hD z), zpow_add₀ (qp_ne _), zpow_natCast,
      ← mul_assoc ξ, mul_comm (ξ * _) _]

lemma bright_fan (hD : 0 < D) (hξ : v ξ = 1) {a : ℤ}
    (h0 : (D : ℤ) ∣ a → v (1 - ξ) = 1) :
    Bright v D (fun z => fan (qp D z ^ D) (ξ * qp D z ^ a)) := by
  have e (z : ℍ) : qp D z ^ D * (ξ * qp D z ^ a)⁻¹ = ξ⁻¹ * qp D z ^ ((D : ℤ)-a) := by
    rw [zpow_sub₀ (qp_ne _), zpow_natCast, mul_inv]
    ring
  simp only [fan, e]
  refine (bright_veil hD hξ h0).mul <| bright_veil hD (by simp [hξ]) (fun hd => ?_)
  have hn := v.pos_iff.mp (show 0 < v ξ from hξ ▸ one_pos)
  rw [show (1 - ξ⁻¹) = -(1 - ξ)/ξ by field_simp; ring,
    map_div₀, v.map_neg, hξ, div_one]
  exact h0 (by simpa using hd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys
