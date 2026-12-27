module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.CasselsElliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

variable (E F : EC ℚ)

/-- After a coefficient calculation: force Sha to be trivial by the bound,
no 2-torsion, and Cassels–Tate squareness. -/
theorem clear_sha (no2 : ∀ x : E.Sha, 2 • x = 0 → x = 0) (D : ℝ)
    (hc : ‖E.leadingCoeff‖ = D * Nat.card E.Sha)
    (bd : ‖E.leadingCoeff‖ < 9 * D) :
    Nat.card E.Sha = 1 := by
  have pos := norm_pos_iff.mpr E.leadingCoeff_ne
  have d : 0 < D := by linarith
  rw [hc] at bd pos
  rw [mul_comm 9, mul_lt_mul_iff_of_pos_left d] at bd
  have small : Nat.card E.Sha < 9 := by exact_mod_cast bd
  have nz : 0 < Nat.card E.Sha := by
    exact_mod_cast pos_of_mul_pos_right pos d.le
  have := (Nat.card_pos_iff.mp nz).2
  have odd : ¬2 ∣ Nat.card E.Sha := by
    intro h
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' 2 h
    have hx0 := addOrderOf_nsmul_eq_zero x
    rw [hx] at hx0
    simp [no2 x hx0] at hx
  obtain ⟨k,hk⟩ := AV.square_sha_of_dim_one E.dim_eq_one
  have : k < 3 := by nlinarith
  interval_cases k <;> omega

private theorem same_level (h : E.Isogenous F.toGS) :
    E.conductor = F.conductor := by
  obtain ⟨f,hf⟩ := h
  have same : E.codim = F.codim := by
    funext q r
    let v := ratPlace q
    unfold codim codimAux
    rw [(inertiaEquiv (hf.equivVp (auxPrime v)) (v.absUpper r)).toLinearEquiv.finrank_eq]
  have ex : E.conductorExp = F.conductorExp := by unfold conductorExp; rw [same]
  have has : E.HasConductor = F.HasConductor :=
    funext fun _ => propext
      ⟨fun m => ⟨m.pos, by rw [← ex]; exact m.factorization⟩,
       fun m => ⟨m.pos, by rw [ex]; exact m.factorization⟩⟩
  classical
  exact congrArg (fun P : ℕ → Prop => if h : ∃ n, P n then h.choose else 1) has

theorem hom_zero (h : E.rank ≠ F.rank ∨ E.conductor ≠ F.conductor)
    (f : E.Hom F.toAV) : f = 0 := by
  by_contra hf
  -- Apply the [isogeny argument](../../P6/Higher/Ell/Tine/AbHom.lean) to f ≠ 0.
  have i : E.Isogenous F.toGS :=
    ⟨f,(f.finiteIsogeny_iff_surj.mpr
      ⟨f.surjective_one F.dim_eq_one.le hf,
       E.dim_eq_one.le.trans F.dim_eq_one.ge⟩).isIsogeny⟩
  exact h.elim (· (AV.rank_isogenous i)) (· (same_level E F i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
