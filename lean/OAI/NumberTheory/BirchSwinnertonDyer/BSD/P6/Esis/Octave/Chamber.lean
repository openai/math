module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Fly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Sieve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.Lit.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kite.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove.Harbor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Power

/-!
# Portrait at powers

The cocycles reading the arithmetic edges
match the mark of the slant cone up to coboundary.
Reuses the interpolation-with-edges and portrait comparisons. In `Concert.por_flies`, the sum
of the flying cochains represents the marked class multiplied by
`hushSign` and the two smoothing factors.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave

open CategoryTheory Common P4 Plate Patch Sing Spray Garden Polar
open scoped Common.Analytic
open Nat (Primes)

variable {p : Primes} {s : Stair p} {g : Tail s} {E : EC ℚ}
variable {t : ℕ} {ι : Type} [Fintype ι]

private def crossHigh (t : ℕ) (u : Γ → Betti (E.pt here) ℤ_[p]) :
    Γ → Betti (E.pt here) ℚ_[p] :=
  fun σ => bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom
    ((-1:ℤ)^(t*(t+1)/2+t) • u σ)

/-- Interpolation uses the same edge. Apply this with u
the witness from cone comparison. -/
private lemma power_coin {φ : Pose s E} {k : Kite g}
    {χ : Γ →* ℤ_[p]} {z : Γ → E.cofShape → ℤ_[p]}
    (hz : Flies φ k χ z) (hχ : ∀ σ, χ σ = (cyc ℚ p σ).val ^ (t+1))
    {u : Γ → Betti (E.pt here) ℤ_[p]}
    (hu : ∀ j, ∃ e, (k.rise Vista.qq t j).Sends e ∧ ∀ σ,
        bCoeff _ (PadicInt.toZModPow j).toAddMonoidHom (u σ) =
          (φ.feedsLow 0 here).pour _ (e σ)) :
    Coin ((E.cof.shift (t+1)).actQ p)
      ((hushSign t : ℚ_[p]) • rinse (algebraMap _ _) z)
      (E.fetch here ℚ_[p] ∘ crossHigh t u) := by
  have hc : Coin (E.gear p χ) z (E.fetch here ℤ_[p] ∘ u) := by
    refine coin_of_pow p (fun j => ?_)
    obtain ⟨e, he, eq⟩ := hu j
    refine (hz.spray (PadicInt.toZModPow j) (lc_finite _) (Nat.zero_le j)
      (.id _) (s.pitch le_rfl ((t+1:ℕ):ℤ))
        (fun σ => by rw [hχ, Stair.pitch_padic]) e he).trans (Coin.of_eq ?_)
    refine funext fun σ => ?_
    erw [← eq σ, E.fetch_bCoeff]
    rfl
  rw [E.gear_eq_shift hχ] at hc
  refine ((hc.map (algebraMap _ ℚ_[p])).smul _).trans (Coin.of_eq ?_)
  funext σ
  rw [Pi.smul_apply, Function.comp_apply, crossHigh, map_zsmul,
    map_zsmul, E.fetch_bCoeff, ← Int.cast_smul_eq_zsmul ℚ_[p],
    hushSign]
  push_cast
  rfl

open Tame.Trove in
private theorem comparison (t) (φ : Pose s E) (k : Kite g)
    (hl : t = 0 → Color (k.P 0)) (hr : t = 0 → Color (s.Q 0)) :
    ∃ z : GalAbs ℚ → Betti (E.pt here) ℤ_[p],
      (∀ j, ∃ y, (k.rise Vista.qq t j).Sends y ∧ ∀ σ,
        bCoeff _ (PadicInt.toZModPow j).toAddMonoidHom (z σ) =
          (φ.feedsLow 0 here).pour _ (y σ)) ∧
      ∀ a b, (family (s.D 0) t).Ray (bean (t+1) g.l.c (k.P 0)) a →
        (family (s.D 0) t).Ray (bean (t+1) g.r.c (s.Q 0)) b →
        (lamp (s.D 0) t).Lit (φ.feedsHigh t here) p a b (crossHigh t z) := by
  by_cases ht : 0 < t
  · rw [lamp_pos _ ht]
    exact k.power_comparison φ ht
  obtain rfl : t = 0 := by omega
  obtain ⟨z, hz⟩ := vine_flits p (unit g.l.c (k.P 0)) (unit g.r.c (s.Q 0))
  refine ⟨fun σ ↦ (φ.feedsHigh 0 here).pour _ (z σ), fun j ↦ ?_, fun a b ha hb ↦ ?_⟩
  · rw [k.rise_zero]
    refine ⟨_, hz j, fun σ ↦ ?_⟩
    dsimp only
    erw [← Scene.Feeds.pour_bCoeff]
    congr 3
    rw [Pose.low_zero, PoseD.high, foot_zero_id, Category.id_comp]
  · unfold crossHigh
    simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero, pow_zero, one_smul, lamp_zero]
    rw [Moment.ray_zero g.l.coprime6 (bright_tile (g.l.coprime 0) (k.P_ne_zero 0)) ha,
      Moment.ray_zero g.r.coprime6 (bright_tile (g.r.coprime 0) (s.Q_ne_zero 0)) hb]
    refine centered_lit _ (center_unit g.l.coprime6 (g.l.coprime 0) (hl rfl))
      (center_unit g.r.coprime6 (g.r.coprime 0) (hr rfl)) ?_ hz
    rw [← lamp_zero]
    exact lamp_dark _ _

section
variable {H l F : Type*} [Group H] [Fintype l] [DecidableEq l] [Field F]
    {ρ : RepMat H l F} {u Z : ι → H → l → F}

private lemma coin_sum (h : ∀ i, Coin ρ (u i) (Z i)) :
    Coin ρ (∑ i, u i) (∑ i, Z i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end

/-- Matching a packet. The projected edges of smoothed cups, on power
specialization, read the discrepancy for the raw cup, times the explicit
slant-to-coefficient sign and smoothing factor. -/
public theorem Concert.por_flies {y : E.cofShape → ℤ} {Λ : ℂ → ℂ}
    (φ : Pose s E) (k : ι → Kite g)
    (C : Concert φ.toPoseD t y (fun i => (k i).P 0) (s.Q 0) Λ)
    (L : C.T.Link)
    {χ : Γ →* ℤ_[p]} (hχ : ∀ σ, χ σ = (cyc ℚ p σ).val ^ (t+1))
    (hl : g.l.c ≡ 1 [MOD s.D 0]) (hr : g.r.c ≡ 1 [MOD s.D 0])
    {z : ι → Γ → E.cofShape → ℤ_[p]} (hz : ∀ i, Flies φ (k i) χ (z i)) :
    Coin ((E.cof.shift (t+1)).actQ p)
      (∑ i, rinse (algebraMap ℤ_[p] ℚ_[p]) (z i))
      (((hushSign t : ℚ_[p]) * ↑(sieve t g.l.c) * ↑(sieve t g.r.c)) • (C.mark L).z p) := by
  choose u hu hlit using fun i =>
    comparison t φ (k i) (C.left i).2 C.right.2
  let q := sieve t g.l.c
  let r := sieve t g.r.c
  have hq : q ≠ 0 := sieve_ne_zero _ g.l.gt
  have hr' : r ≠ 0 := sieve_ne_zero _ g.r.gt
  let v i := (q⁻¹ * r⁻¹) • crossHigh t (u i)
  have hv i : (lamp (s.D 0) t).Lit (φ.feedsHigh t here) p
      (raw t ((k i).P 0)) (raw t (s.Q 0)) (v i) := by
    have h := hlit i _ _ ((C.ray_left i).sieve hl) (C.ray_right.sieve hr)
    have h' := h.scale q⁻¹ r⁻¹
    rw [inv_smul_smul₀ hq, inv_smul_smul₀ hr'] at h'
    exact h'
  refine Coin.trans ?_ ((C.coin L p v hv).smul _).symm
  rw [Finset.smul_sum]
  refine coin_sum fun i => ?_
  have h := (power_coin (hz i) hχ (hu i)).smul (hushSign t : ℚ_[p])
  rw [← mul_smul, hushSign_sq, one_smul] at h
  refine h.trans (Coin.of_eq ?_)
  funext σ
  rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, Function.comp_apply]
  change _ = ((hushSign t : ℚ_[p]) * ↑q * ↑r) •
    E.fetch here ℚ_[p] ((q⁻¹ * r⁻¹) • _)
  rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℚ_[p], ← mul_smul]
  congr 1
  push_cast
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave
