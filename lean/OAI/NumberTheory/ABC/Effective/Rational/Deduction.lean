module

public import OAI.NumberTheory.ABC.Effective.Statement
public import OAI.NumberTheory.ABC.Effective.Line.Statement
public import OAI.NumberTheory.ABC.Effective.Criterion
import OAI.NumberTheory.ABC.Effective.Rational.Certificates
import OAI.NumberTheory.ABC.Effective.Rational.Estimates
import OAI.NumberTheory.ABC.Effective.Rational.ParameterChoice
import OAI.NumberTheory.ABC.Rational.Transfer
import OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Effective.Bounds

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC ABC.Rational Probes NumberField Filter
open ABC.Witt (W)
open Real (exp log)

/-! ### Passing integer data to criterion over ℚ -/

private lemma congr_dvd {p s : ℕ} {x y : ℤ}
    (h : (y : ZMod (p ^ s)) = x) : (p : ℤ) ^ s ∣ x - y := by
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]

private lemma congr_probe {p s : ℕ} [NeZero s] {x y : ℤ}
    (h : (y : ZMod (p ^ s)) = x) : (p : 𝓞 ℚ) ∣ x - (y : 𝓞 ℚ) := by
  obtain ⟨k, hk⟩ := (dvd_pow_self _ (NeZero.ne s)).trans (congr_dvd h)
  exact ⟨k, by rw [← Int.cast_sub, hk, Int.cast_mul, Int.cast_natCast]⟩

private lemma from_integers (P : Params)
    {Axis Row Col : Type} [Fintype Axis] [Fintype Row] [Fintype Col]
    [Nonempty Axis] [Nonempty Row] [Nonempty Col] [DecidableEq Axis] [DecidableEq Col]
    (z : P.Label → Axis → ℤ)
    (M : P.Label → Fin 3 → Matrix Row Col ℤ)
    (axis : Fintype.card Axis ≤ P.Q)
    (row : log (Fintype.card Row) ≤ P.X ^ 5)
    (col : log (Fintype.card Col) ≤ P.X ^ 5)
    (aspect : log (Fintype.card Row) ≤ P.σ.n + log (Fintype.card Col))
    (z_none : ∀ j, |(z none j : ℝ)| ≤ exp (2 * P.H / P.k))
    (z_some : ∀ ℓ j, |(z (some ℓ) j : ℝ)| ≤ exp (P.X ^ 5))
    (z_congr : ∀ ℓ j, (z (some ℓ) j : ZMod (ℓ.val ^ P.s)) = z none j)
    (cong : ∀ ℓ l r c, (M (some ℓ) l r c : ZMod (ℓ.val ^ P.s)) = M none l r c)
    (disjoint : ∀ i l, l ≠ 0 → ∀ r c c', M i 0 r c * M i l r c' = 0)
    (upper : ∀ i l r c, |(M i l r c : ℝ)| ≤ exp (3 * P.height i))
    (saving : Saving (P.σ.zeta * P.height none) (M none))
    (cert : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : P.Label),
      HasCert
        (fun i j => (z i j : W p P.s (ZMod p)))
        (fun i l => (M i l).map Int.cast)
        0 target (P.σ.Cstar * (P.T * (p : ℝ) ^ (P.s - 1)))
        (P.σ.rho * (P.T * (p : ℝ) ^ (P.s - 1)))) :
    Nonempty (Example P ℚ) := by
  let d : LooseProbeData ℚ P.σ P.Label :=
    { Row := Row, Col := Col, Alt := Fin 3
      rowDec := Classical.typeDecidableEq Row
      first := 0
      another := ⟨1, by decide⟩
      halt := le_trans (by norm_num) P.σ.hS
      h := P.height
      h_pos := P.height_pos
      probe i l := (M i l).map Int.cast
      upper i l v r c := by
        simpa only [Matrix.map_apply, map_intCast] using place_upper (upper i l r c) v
      disjoint i l hl r c h c' := by
        apply (mul_eq_zero.mp ?_).resolve_left h
        rw [Matrix.map_apply, Matrix.map_apply, ← Int.cast_mul,
          disjoint i l hl r c c', Int.cast_zero]
      aspect := aspect }
  have ctl : Controlled P d := by
    refine ⟨rfl, row, col, ?_, fun ℓ l r c => congr_probe (cong ℓ l r c)⟩
    obtain ⟨f, hf, h⟩ := saving.place (K := ℚ)
    refine ⟨f, hf.light, ?_, ?_⟩
    · rw [hf.eq, neg_mul]
    · simpa only [d, Matrix.map_apply, map_intCast] using h
  refine ⟨
    { toLooseProbeData := d
      controlled := ctl
      Axis := Axis
      axis_bound := axis
      z := z
      z_none := z_none
      z_some := z_some
      z_congr ℓ x := congr_dvd (z_congr ℓ x)
      cert := ?_ }⟩
  have freq : ∃ᶠ p : ℕ in atTop, p.Prime :=
    frequently_atTop.mpr fun _ => Nat.exists_infinite_primes _
  refine (freq.and_eventually cert).mono ?_
  rintro p ⟨hp, hc⟩
  let : Fact p.Prime := ⟨hp⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨inferInstance, red, fun target => ?_⟩
  have he : (fun i l => (d.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  rw [he, mul_assoc, mul_assoc]
  exact hc target

/-! ### The criterion input -/

private lemma build (line : Line.Nonvanishing) (C : Case) :
    Nonempty (Example C.toParams ℚ) := by
  obtain ⟨R⟩ := exists_record C.param C.t
  let F := digitForm R.c
  obtain ⟨z, target, label, cong, cheap⟩ := C.labels R
  let M (i : C.Label) := F.S C.ε C.T (C.param.J C.T) (z i)
  have good : GoodProbe (C.σ.zeta * C.height none) (C.height none) (M none) := by
    have h : C.height none = C.T * C.t.H := by rw [← C.H_target]; rfl
    unfold M
    rw [h, target]
    exact R.good C.bad C.digit_square_le_degree
  have fits := Probes.fits R.c C.digit_square_le_degree
  refine from_integers C.toParams z M ?_
    (C.log_dimension_bound Fintype.card_pos fits.row)
    (C.log_dimension_bound Fintype.card_pos fits.col) ?_ ?_
    cheap cong (fun ℓ => probe_mod F (cong ℓ) C.ε C.T (C.param.J C.T))
    ?_ ?_ good.2.1
    (certificates line C.param F z label C.T C.length_bound_le_degree
      ((axis_le C.param).trans C.digit_square_le_degree))
  · refine (axis_le C.param).trans ?_
    change C.k ^ 2 ≤ C.k ^ 3
    exact pow_le_pow_right₀ (NeZero.pos C.k) (by decide)
  · refine fits.aspect.trans (add_le_add ?_ le_rfl)
    change (C.k : ℝ) ^ 5 ≤ (C.k ^ 6 : ℕ)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ C.one_le_k (by decide)
  · intro j
    rw [target, C.H_target]
    exact R.small C.bad j
  · intro i l h r c c'
    unfold M
    rw [Form.S_apply, Form.S_apply]
    split
    · next hr => rw [ite_eq_right (hr.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]
  · rintro (_ | ℓ)
    · exact good.1
    · exact C.cheap_probe _ _ (cheap ℓ)

/-- B2 from the line nonvanishing and the one-target criterion. -/
public theorem log_radical_bound_of_nonvanishing (line : Line.Nonvanishing) (crit : Criterion) : LogRadicalBound := by
  apply log_radical_bound_of_no_exception
  intro C
  obtain ⟨data⟩ := build line C
  exact crit _ _ data

end OAI.NumberTheory.ABC.Effective.Rational
