module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Bench.Division
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.TestBranch
import OAI.NumberTheory.Langlands.ValuationFraction
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
## Instances and basic divisors on bounded disks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]

private lemma resid_reg : IsRegular (residue p (BKF.z p)) :=
  reg_of_zero (fun _ h => (mul_eq_zero.mp h).resolve_left (depth_z p).ne_zero)

lemma pclose : Closed (p:AinfC p) :=
  Closed.of_mem (Ideal.mem_span_singleton.mpr dvd_rfl)

lemma pair_base : Pair (p:AinfC p) (BKF.z p) :=
  let h := Witt.regularPair (ξ:=z p) (resid_reg p)
  ⟨h.regular, h.swap.regular, fun {_} => h.dvd_of_mul _⟩

private lemma resid_closed : Closed (residue p (BKF.z p)) := by
  have hn : ‖residue p (BKF.z p)‖ = (p : ℝ)⁻¹ := by
    simpa [Depth, pRad, Real.rpow_neg (Nat.cast_nonneg p)] using depth_z p
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ha := unitBall.isAdic (π := residue p (BKF.z p)) (by rw [hn];positivity)
    (by rw [hn];exact inv_lt_one_of_one_lt₀ hp)
  have := ha.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  exact Closed.of_mem (Ideal.mem_span_singleton.mpr dvd_rfl)

private lemma dvd : ∀ {x : AinfC p}, (p:AinfC p) ∣ x ↔ residue p x = 0 :=
  fun {_} => Witt.p_dvd _

lemma zclose : Closed (BKF.z p) := by
  apply Closed.lift (pclose p) (fun _ => (pair_base p).cancel) (pair_base p).fst
  · intro x hx
    rw [dvd]
    refine (resid_closed p).sep _ fun n => ?_
    obtain ⟨y, hy⟩ := hx n
    rw [dvd, map_sub, sub_eq_zero, map_mul, map_pow] at hy
    exact ⟨_, hy⟩
  · intro x
    obtain ⟨y, hy⟩ := (resid_closed p).solve (fun i => residue p (x i))
    have h a : residue p (WittVector.teichmuller p a)=a := by simp [residue]
    exact ⟨fun i => WittVector.teichmuller p (y i), fun i => by
      dsimp
      rw [dvd, map_sub, sub_eq_zero, map_add, map_mul, h, h]
      exact (hy i).symm⟩

def board : Bench p (AinfC p) := ⟨z p, pair_base p, pclose p, zclose p⟩

variable {p} {R : Type*} [CommRing R]

def Test.Sound.bench {T : Test p R} (h : T.Sound) : Bench p R where
  z := T.Z
  ok := h.pair
  pClosed :=
    letI := h.complete
    .of_mem (I:= Ideal.span {(p : R), T.Z}) (Ideal.subset_span (by simp))
  zClosed :=
    letI := h.complete
    .of_mem (I:= Ideal.span {(p : R), T.Z}) (Ideal.subset_span (by simp))

namespace Bench

variable {b : Bench p R} {x : AinfC p →+* R}
    (hx : x (BKF.z p)=b.z)

include hx

lemma good_depth {n : ℕ} (hn : 0 < n) {w d}
    (hw : Depth p (residue p w) d) (hd : d ≤ (↑(n - 1 : ℕ) : ℝ)) :
    b.Good n (x w) 1 := by
  obtain ⟨u, v, e⟩ := map_depth_div x hw _ hd
  rw [hx] at e
  exact b.good hn e

lemma good_delta {m n : ℕ} (hn : p ^ m<n) :
    b.Good n (x (δ p ↑((m : ℤ) + 1))) 2 := by
  have le : (p : ℝ) ^ (m : ℤ) ≤ ↑(n - 1 : ℕ) := by
    rw [zpow_natCast]
    exact_mod_cast (show p ^ m ≤ n - 1 from by omega)
  rw [δ_succ, map_mul]
  refine Good.mul (c := 1) (k := 1) (good_depth hx (by omega) (depth_δ p _) ?_)
    ((good_depth hx (by omega) (depth_ξ p _) le).of_dvd
      (map_dvd _ (ξ_assoc_xi p _).symm.dvd))
  rw [hz_coe]
  exact (div_le_self (by positivity)
    (by have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        linarith)).trans le

lemma ξ_unit {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : n ≤ p ^ m) :
    IsUnit (b.i n (x (ξ p m))) := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le hm
  let a := b.inD n (b.z ^ k)
  let t := b.T n * a
  have : b.inD n (x (ξ p m)) = -((p : b.D n) * (1 - t)) := by
    rw [ξ_nat, e, pow_add, map_sub, map_mul, map_pow, map_pow, map_natCast, hx, map_sub,
      map_natCast, map_mul, ← b.ptD]
    dsimp [t, a]
    ring
  have htu : IsUnit (1 - t) := ((b.tClosed hn).dvd (dvd_mul_right _ a)).unit
  rw [i, RingHom.comp_apply, this, map_neg, map_mul, map_natCast]
  exact ((b.unit_p n).mul (htu.map _)).neg

lemma ξ_E_unit (j : ℤ) : IsUnit (b.base (x (ξ p j))) := by
  let w := b.base (x (phi p j (BKF.z p)))
  have hc : Closed w := by
    rcases le_total j 0 with le | le
    · have hp := (Fact.out : p.Prime).pos
      apply Closed.of_pow (n := p ^ (0 - j).toNat) _ (by positivity)
      dsimp [w]
      rw [← map_pow, ← map_pow, phi_z_pow p le, phi_zero, hx]
      exact b.closed
    · apply b.closed.dvd
      unfold w
      rw [← phi_z_pow p le, phi_zero, map_pow, hx, map_pow]
      exact dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨v, e⟩ := b.punit.exists_right_inv
  have : b.base (x (ξ p j)) = -((p : b.E) * (1 - w * v)) := by
    rw [ξ, map_sub, map_natCast, map_sub, map_natCast, mul_sub, mul_left_comm _ w v, e, mul_one, mul_one]
    exact (neg_sub _ _).symm
  rw [this]
  exact (b.punit.mul (hc.dvd (dvd_mul_right _ v)).unit).neg

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
