module

public import OAI.NumberTheory.Langlands.Duality.Cup
public import OAI.NumberTheory.Langlands.FRep.Dagger
public import OAI.GroupTheory.Langlands.GC.Local
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Rational local Tate pairing and Euler characteristic
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open ArithmeticGeometry.Langlands GroupTheory.Langlands

open GC (Mu)
open Function Module

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharZero K]

-- Same recursion as OAI.ArithmeticGeometry.Langlands.Sen.Zeta.

private lemma rootLift (n : ℕ) (x : AlgClosure K) (hx : IsPrimitiveRoot x (p ^ n)) :
    ∃ y, IsPrimitiveRoot y (p ^ (n + 1)) ∧ y ^ p = x := by
  have hp := Fact.out (p := p.Prime)
  cases n with
  | zero =>
    obtain ⟨y, hy⟩ := HasEnoughRootsOfUnity.prim (M := AlgClosure K) (n := p)
    refine ⟨y, by simpa using hy, ?_⟩
    rw [hy.pow_eq_one]
    simpa using hx.pow_eq_one.symm
  | succ n =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
    have : orderOf y = p ^ (n + 1 + 1) := by
      apply orderOf_eq_prime_pow
      · rw [pow_succ', pow_mul, hy]
        exact hx.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
          (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _))
      · rw [pow_succ', pow_mul, hy, hx.pow_eq_one]
    exact ⟨y, this ▸ IsPrimitiveRoot.orderOf y, hy⟩

private def rootSystem :
    { z : ℕ → AlgClosure K // ∀ n, IsPrimitiveRoot (z n) (p ^ n) ∧ z (n + 1) ^ p = z n } := by
  let z : ∀ n, {x : AlgClosure K // IsPrimitiveRoot x (p ^ n)} :=
    Nat.rec ⟨1, by rw [pow_zero]; exact .one⟩ fun n x ↦
      ⟨(rootLift p (K := K) n x x.property).choose, (rootLift p (K := K) n x x.property).choose_spec.1⟩
  exact ⟨_, fun n ↦ ⟨(z n).property, (rootLift p (K := K) n _ (z n).property).choose_spec.2⟩⟩

theorem exists_phase :
    Nonempty (Phase (cycloQ K p) (GC.roots K p)) := by
  obtain ⟨r,hr⟩ := rootSystem p (K := K)
  choose z hz using fun n => Mu.exists_val (hr n).1.pow_eq_one
  have step n : p • z (n+1) = z n := Mu.ext (by rw [Mu.val_nsmul,hz,hz,(hr n).2])
  have ord n : addOrderOf (z n) = p^n := by
    apply Nat.dvd_antisymm
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact Mu.ext (by rw [Mu.val_nsmul,hz,(hr n).1.pow_eq_one, Mu.val_zero])
    · apply (hr n).1.dvd_of_pow_eq_one
      rw [← hz, ← Mu.val_nsmul, addOrderOf_nsmul_eq_zero, Mu.val_zero]
  obtain ⟨f,hf,ker⟩ := exists_char z step ord
  refine ⟨⟨f, fun g => ?_, ker⟩⟩
  let ρ := (GC.roots K p).ρ g
  suffices h : f.comp (AddMonoidHom.mulLeft (cycloQ K p g)) = ρ.comp f from
    DFunLike.congr_fun h
  apply char_ext
  · intro x hx
    change f (cycloQ K p g * x) = ρ (f x)
    rw [(ker x).mpr hx, map_zero, ker, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((cyclo K p g).val).prop).trans hx
  · intro n
    change f (cycloQ K p g * _) = (GC.roots K p).ρ g _
    rw [mul_comm, cycloQ_apply, char_zp f (fun x => (ker x).mpr), hf]
    apply Mu.ext
    rw [Mu.val_nsmul, Mu.val_act, hz, cyclo_spec p g _ (hr n).1.pow_eq_one]

end

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation pairing with a twisted dual. -/
def evaluation {G : Type} [Group G] (χ : G →* ℚ_[p])
    (X : FRep ℚ_[p] G) : Form χ X (X.dual.twist χ) where
  b := LinearMap.id.flip
  equiv g x y := by
    let f : Module.Dual ℚ_[p] X := y
    change χ g * f (X.ρ g⁻¹ (X.ρ g x)) = χ g * f x
    simp

theorem evaluation_bijective {G : Type} [Group G] (χ : G →* ℚ_[p])
    (X : FRep ℚ_[p] G) : Bijective (evaluation χ X).b.flip :=
  bijective_id

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (t : GC.LocalTheory p K)
variable {χ : AbsGal K → ℚ_[p]} (w : Phase χ (GC.roots K p))
variable {X Y : FRep ℚ_[p] (AbsGal K)} {P : Form χ X Y}
variable {I : Type} [Finite I] {L : Lat X I} {M : Lat Y I}

include t

theorem local_red_finite (L : Lat X I) (n) :
    Finite ((L.red n).H 1) :=
  (t.finite (L.finiteP n)).one

theorem local_finite (hX : X.IsContinuous) : FiniteDimensional ℚ_[p] X.H1 := by
  obtain ⟨L⟩ := Lat.exists_lat hX
  exact (slope_one L (local_red_finite t L)).1

theorem Form.Dual.local_injective (H : P.Dual L M) :
    Injective (P.tatePair w L.cont M.cont t.inv) :=
  H.tate_injective w _ (local_red_finite t M)
    (fun n e he => (t.dual_one e (L.finiteP n) (M.finiteP n) he).left)

include w

theorem Form.Dual.local_euler [IsUltrametricDist K] (H : P.Dual L M) :
    finrank ℚ_[p] X.H1 = X.h0 + Y.h0 +
      X.dim * (if (resChar K).val = p then absDegree K else 0) := by
  refine (slope_one L (local_red_finite t L)).2.same
    (((slope_zero L).mul (slope_zero M)).mul ((slope_space L).pow _)) (fun n => ?_)
  obtain ⟨e,he,_⟩ := H.finite_pair w n
  exact t.euler e (L.finiteP n) (M.finiteP n) he

theorem Form.Dual.local_euler_arch [IsArch K] (H : P.Dual L M) :
    finrank ℚ_[p] X.H1 + X.dim * absDegree K = X.h0 + Y.h0 := by
  refine ((slope_one L (local_red_finite t L)).2.mul ((slope_space L).pow _)).same
    ((slope_zero L).mul (slope_zero M)) (fun n => ?_)
  obtain ⟨e,he,_⟩ := H.finite_pair w n
  exact t.euler_arch e (L.finiteP n) (M.finiteP n) he

end OAI.NumberTheory.Langlands.Duality
