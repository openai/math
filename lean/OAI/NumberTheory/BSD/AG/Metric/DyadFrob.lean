module

public import OAI.NumberTheory.BSD.AG.Metric.ArithFrob
public import OAI.NumberTheory.BSD.AG.Metric.ArithFrobField
public import OAI.NumberTheory.BSD.AG.Metric.AuxTurn
public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.RankCircuits.EC.Fiber
import OAI.NumberTheory.RankCircuits.EC.Hasse
import OAI.NumberTheory.ShaFiniteness.Twist.Inertia
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
## Arithmetic Frobenius on dyadic points

At good primes, `dyadFrob` reduces to the Frobenius morphism of
the special fiber. This characterizes it and gives its quadratic
equation. We also record the stronger congruence modulo the rational
prime on affine coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits RankCircuits.EC ShaFiniteness

variable {E : Geo} {p : Nat.Primes}

public lemma dyadFrob_defined (e : Pad p) {K : Amb} [Normal ℚ K]
    {P : Dyad} (hP : (P : Pt) ∈ Defined E K) :
    (dyadFrob E e P : Pt) ∈ Defined E K := by
  rw [mem_defined] at hP ⊢
  rw [coe_dyadFrob, Model.auto_x, Model.auto_y]
  exact ⟨arithFrob_mem e hP.1, arithFrob_mem e hP.2⟩

section
variable (hp : E.Good p) (e : Pad p)
include hp

private lemma not_dvd (n : ℕ) : ¬ p.val ∣ 2 ^ n :=
  fun h => (show 2 < p.val from lt_of_lt_of_le (by decide) hp.1).not_ge
    (Nat.le_of_dvd (by decide) (p.property.dvd_of_dvd_pow h))

public lemma rho_dyad {P : Dyad} (hne : P ≠ 0) :
    E.rho (.fin e) P = 1 := by
  obtain ⟨n,h⟩ := P.exists_mem_grid
  exact E.rho_grid_unit _ ((World.v_nat_unit ..).mpr (not_dvd hp n)) h
    (fun h => hne (Subtype.ext h))

public lemma dyad_x_le_one (P : Dyad) : ‖e (E.T.x P)‖ ≤ 1 := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  · exact (E.xy_int _ (rho_dyad hp e h)).1

public lemma dyad_y_le_one (P : Dyad) : ‖e (E.T.y P)‖ ≤ 1 := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  · exact (E.xy_int _ (rho_dyad hp e h)).2

private lemma dyad_unram (P : Dyad) :
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K),
      Unram K p ∧ (P : Pt) ∈ Defined E K := by
  let : Pads := pads
  obtain ⟨n,h⟩ := P.exists_mem_grid
  exact ⟨gridField E (2 ^ n), inferInstance, inferInstance,
    unram_gridField hp (not_dvd hp n), grid_defined E _ h⟩

public lemma dyadFrob_x (P : Dyad) :
    ‖e (E.T.x (dyadFrob E e P) - E.T.x P ^ p.val)‖ ≤ (p.val : ℝ)⁻¹ := by
  obtain ⟨K,_,_,hu,hP⟩ := dyad_unram hp P
  rw [coe_dyadFrob, Model.auto_x]
  exact arithFrob_congr_of_unram hu e (mem_defined.mp hP).1 (dyad_x_le_one hp e P)

public lemma dyadFrob_y (P : Dyad) :
    ‖e (E.T.y (dyadFrob E e P) - E.T.y P ^ p.val)‖ ≤ (p.val : ℝ)⁻¹ := by
  obtain ⟨K,_,_,hu,hP⟩ := dyad_unram hp P
  rw [coe_dyadFrob, Model.auto_y]
  exact arithFrob_congr_of_unram hu e (mem_defined.mp hP).2 (dyad_y_le_one hp e P)

public lemma reduce_dyad_injective :
    Function.Injective (fun P : Dyad => hp.reduce e P) := by
  intro P Q h
  by_contra hn
  have := (hp.reduce_eq e P Q).mp h
  exact this.ne (rho_dyad hp e (sub_ne_zero.mpr hn))

private lemma reduce_dyad_of (P Q : Dyad) (hz : P = 0 ↔ Q = 0)
    (hx : ‖e (E.T.x Q - E.T.x P ^ p.val)‖ < 1)
    (hy : ‖e (E.T.y Q - E.T.y P ^ p.val)‖ < 1) :
    hp.reduce e Q = hp.frob (hp.reduce e P) := by
  rcases eq_or_ne P 0 with h|h
  · simp [h, hz.mp h]
  have huv := rho_dyad hp e h
  have hv := rho_dyad hp e (hz.not.mp h)
  apply hp.fiber.ext
  · rw [hp.frob_zero, hp.reduce_zero, hp.reduce_zero, hv, huv]
  · rw [hp.frob_x]
    exact ((hp.red_x e hv).eq_iff ((hp.red_x e huv).pow p.val)).mpr hx
  · rw [hp.frob_y]
    exact ((hp.red_y e hv).eq_iff ((hp.red_y e huv).pow p.val)).mpr hy

omit hp in
private lemma inv_lt : (p.val : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)

public lemma reduce_dyadFrob (P : Dyad) :
    hp.reduce e (dyadFrob E e P) = hp.frob (hp.reduce e P) :=
  reduce_dyad_of hp e _ _ (by simp) ((dyadFrob_x hp e P).trans_lt inv_lt)
    ((dyadFrob_y hp e P).trans_lt inv_lt)

public lemma dyadFrob_relation (P : Dyad) :
    dyadFrob E e (dyadFrob E e P) -
      frobTrace E p • dyadFrob E e P + p.val • P = 0 := by
  apply reduce_dyad_injective hp e
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
    AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, map_add, map_sub, map_zsmul,
    map_nsmul, map_zero, reduce_dyadFrob]
  exact hp.frob_char _

variable {e}

/-- Dependence only on a finite place when the label is defined over
a Galois number field (which need not be unramified itself). -/
public lemma dyadFrob_congr {e' : Pad p} {K : Amb} [Normal ℚ K]
    (h : ∀ x : K, ‖e x‖ = ‖e' x‖) {P : Dyad} (hP : (P : Pt) ∈ Defined E K) :
    dyadFrob E e P = dyadFrob E e' P := by
  apply reduce_dyad_injective hp e
  change hp.reduce e (dyadFrob E e P) = _
  rw [reduce_dyadFrob]
  obtain ⟨hx',hy'⟩ := mem_defined.mp (dyadFrob_defined e' hP)
  obtain ⟨hx,hy⟩ := mem_defined.mp hP
  symm
  apply reduce_dyad_of hp e _ _ (by simp)
  · exact (h ⟨_, K.sub_mem hx' (pow_mem hx p.val)⟩).trans_lt
      ((dyadFrob_x hp e' P).trans_lt inv_lt)
  · exact (h ⟨_, K.sub_mem hy' (pow_mem hy p.val)⟩).trans_lt
      ((dyadFrob_y hp e' P).trans_lt inv_lt)

end

public lemma arithFrob_I (hp : p.val % 4 = 3) (e : Pad p) :
    arithFrob e Complex.I = -Complex.I := by
  have hv : ‖e Complex.I‖ = 1 := by
    have h2 : ‖e Complex.I‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow, Complex.I_sq]
      simp
    nlinarith [norm_nonneg (e Complex.I)]
  have h := arithFrob_congr e Complex.I hv.le
  have hs : arithFrob e Complex.I ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1 | h1
  · have he : Complex.I ^ p.val = -Complex.I := by
      rw [show p.val = 4 * (p.val / 4) + (2 + 1) by omega, pow_add, pow_mul,
        pow_succ _ 2, Complex.I_sq]
      simp
    have hu : ‖e (2 : ℂ)‖ = 1 := by
      exact (World.v_nat_unit e 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [h1, he, sub_neg_eq_add, ← two_mul, map_mul, norm_mul, hu, hv, mul_one] at h
    exact False.elim (lt_irrefl _ h)
  · exact h1

public lemma dyadFrob_turnDyad (hp : p.val % 4 = 3) (e : Pad p) (P : Dyad) :
    dyadFrob auxCurve e (turnDyad P) = -turnDyad (dyadFrob auxCurve e P) :=
  Subtype.ext (auto_turnPt_neg (arithFrob_I hp e) P)

end OAI.NumberTheory.BSD
