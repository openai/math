module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Early.Flint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Bell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Early.Hearth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Epsilon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong

/-!
# Elliptic local determinant at the coefficient prime
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 P4 P6.LocalEps GaleSlope Module _root_.CategoryTheory CategoryTheory
variable (E : EC ℚ) (p ℓ : Nat.Primes)


private abbrev sys := (E.cof.atPrime p ℓ).V

private theorem notch_eq : notch (sys E p ℓ).ρ = E.codimAux ℓ p := by
  funext r
  let U := localUpper ℚ_[p] r
  let ρ := (sys E p ℓ).ρ.pull U.subtype
  let e : (sys E p ℓ) ≃ₗ[ℚ_[ℓ]] E.Vp ℓ :=
    (CRep.forgetModule.mapIso (E.vpCofIso ℓ)).toLinearEquiv
  have he (g : U) (x) :
      e (ρ g x) = E.ρV ℓ ((ratPlace p).loc g) (e x) :=
    (E.vpCofIso ℓ).hom.comm ((ratPlace p).loc g) x

  have hd : finrank ℚ_[ℓ] (sys E p ℓ) = 2 := (E.ellKit p).dim ℓ
  rw [notch, hd, Nat.cast_ofNat, codimAux]
  refine congrArg (fun k : ℕ => (2 : ℝ) - k)
    ((e.ofSubmodules ρ.invariants _ ?_).finrank_eq)
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    Representation.mem_invariants, mem_inertiaSpace]
  constructor
  · rintro h _ ⟨g,hg,rfl⟩
    exact (he ⟨g,hg⟩ x).symm.trans (congrArg e (h _))
  · intro h g
    exact e.injective ((he g x).trans (h _ ⟨g,g.property,rfl⟩))


theorem ell_slope (n : ℕ) (hn : 1 ≤ n) (S : Slope p) :
    S.s ((E.cof.localRep p).V.tateTwist p n) = padicValRat p (E.conductor : ℚ) := by
  refine (slope_ellKit S (sys E p) (E.ellKit p) n (by omega)
    (ell_positive p E n hn) (E.dualTwist p p n (Iso.refl _))
    _ (auxPrime_ne (ratPlace p))).trans ?_
  rw [padicValRat.of_nat, ← Nat.factorization_def _ p.property, Int.cast_natCast,
    E.factorization_conductor, tax, notch_eq]
  rfl

open North Early

open Brand in
/-- Paired unit frames with de Rham interpolation. -/
theorem ell_frame (A : Accounts (ellHue p E)) (x : (ellHue p E).Frames) :
    ∃ u : Branch p → (Λ p)ˣ,
      (∀ b, (A.coin (strike p E) b).val * (u b).val * reverse p (u (-b)) = -1) ∧
      ∀ b n, (A.wire b).y x (padicValRat p (E.conductor : ℚ)) n = ev p n (u b) := by
  obtain ⟨S⟩ := existsSlope p
  have h := nice p E
  have kiss := pair p E A x
  refine breeze (interpolation p) h kiss
    (calibrated A x _ _ (mates p E) h S ?_ _ kiss)
  intro i hi
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  exact E.ell_slope p m (by omega) S

theorem fee_diag (E : EC ℚ) (n : ℕ) (hn : 2 ≤ n) (p : Nat.Primes) :
    (E.cof.shift n).feeP p ((SampleSeed.ell E).bp n p) =
      padicValRat p (E.pFactor p n) - padicValRat p (E.pFactor p (-(n : ℤ))) -
        padicValRat p ((E.conductor : ℚ)^n * (n - 1).factorial * n.factorial) := by
  have h := nice p E
  let A := accounts _ h.int
  obtain ⟨x⟩ := framed p E
  obtain ⟨u,_,hu⟩ := E.ell_frame p A x
  have e := accurate A x _ _ (mates p E) h _ (pair p E A x) u hu n (by omega)
  rw [← move p E n (by omega) (x.bk _ _),
    (factors p E n (by omega) (by omega) ((ellHue p E).atT n).V (Iso.refl _)).2.2,
    step_pos, fact] at e
  have := E.conductor_pos
  rw [mul_assoc, padicValRat.mul (by positivity) (by positivity), padicValRat.pow,
    ← Padic.valuation_ratCast (((n - 1).factorial : ℚ) * n.factorial),
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
