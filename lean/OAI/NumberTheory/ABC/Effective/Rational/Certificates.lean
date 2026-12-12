module

public import OAI.NumberTheory.ABC.Effective.Line.Statement
public import OAI.NumberTheory.ABC.Effective.Rational.Replacement
public import OAI.NumberTheory.ABC.Certificate
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Rational.Residual
import OAI.NumberTheory.ABC.Rational.Split

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC ABC.Rational ABC.Witt Filter MvPolynomial

private lemma eventual_nonzero {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.natAbs] with p hp h
  have := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [Int.natAbs_natCast] at this
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) this)

-- For standard coordinates x,y; swapped coordinates y,x; and x+y,y.
private lemma direction_ne {p s : ℕ} [Fact p.Prime] [NeZero s] (v : Fin 3 → ℤ)
    (h : v 0 + v 1 = v 2) (hne : ∀ i, (v i : ZMod p) ≠ 0) (i : Fin 3) :
    let c := fromDir (R := W p s (ZMod p)) i
    W.base (c 0 1) -
      W.base (v 0 : W p s (ZMod p)) / W.base (v 1 : W p s (ZMod p)) * W.base (c 1 1) ≠ 0 := by
  dsimp only
  rw [map_intCast, map_intCast]
  have h3 : (v 0 : ZMod p) / v 1 ≠ -1 := by
    intro he
    rw [div_eq_iff (hne 1), neg_one_mul] at he
    apply hne 2
    rw [← h, Int.cast_add, he, neg_add_cancel]
  fin_cases i <;> simp [fromDir, hne, sub_eq_zero, Ne.symm h3]

/-- Certificates throughout any finite family of labels, for all large primes. -/
public lemma certificates (line : Line.Nonvanishing) (P : Param)
    {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι]
    (F : Form σ P.E) (z : ι → σ → ℤ) (hz : ∀ i, IsLabel F (z i))
    (T : ℕ) (hT : P.s ^ 6 + 2 ≤ T) (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : ι),
      HasCert
        (fun i j => (z i j : W p P.s (ZMod p)))
        (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
        0 target ((P.s : ℝ) ^ 2 * (T * (p : ℝ) ^ (P.s - 1)))
        (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  have hs : 3 ≤ P.s := by
    exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  let : NeZero P.s := ⟨by omega⟩
  have hn := line P.epos P.ele P.sbig (by omega) hT
  let v i ℓ := eval (z i) (F.a ℓ)
  have hu : ∀ᶠ p : ℕ in atTop, ∀ i ℓ, (v i ℓ : ZMod p) ≠ 0 :=
    eventually_all.mpr fun i =>
      eventually_all.mpr fun ℓ => eventual_nonzero ((hz i).2 ℓ)
  filter_upwards [eventually_gt_atTop P.E, hn, hu] with p hp haux hne
  intro inst i
  obtain ⟨f, hf, hhit⟩ := haux fromDir fromDir_rightInverse
    (v i 0 : W p P.s (ZMod p)) (v i 1)
    (by rw [map_intCast]; exact hne i 1)
    (direction_ne (v i) (hz i).1 (hne i))

  have hres : HasResidual p P.s F P.eps P.rho T z i := by
    refine residual_of_stability Vanishing.stability ?_ F hp (fun j => (hz j).1) hf hhit
    exact P.rho_small.trans (by linarith only [P.epos])
  exact splitLemma hres hs P.rho_pos.le (P.rho_le.trans (by linarith only [P.ele])) haxis

end OAI.NumberTheory.ABC.Effective.Rational
