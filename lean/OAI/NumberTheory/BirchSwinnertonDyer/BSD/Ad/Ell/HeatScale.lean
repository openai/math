module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Passes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.HeatCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scale

/-!
# Heat estimate from a close field

Combine EVI with Hardy for the theta trial, keeping the parameter
`D` (distance from reference activation) unbounded.
-/
public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open scoped Real

section
open _root_.Matrix Matrix World Pad RS.Modular
open scoped UpperHalfPlane MatrixGroups

variable {S : World}

/-- Field within distance D of the doubled activation, in all frames. -/
@[expose] def Tether (A : S.Pad .unit (Fin 2)) (F : ℍ → S.Pad .unit (Fin 2 ⊕ Fin 2))
    (D : ℝ) : Prop :=
  ∀ g : SL(2,ℝ),
    let x := A.act (labelSL g).val
    dist (F (g • UpperHalfPlane.I)) (x.ten x) ≤ D

/-- Small cost after heat of the double. B budgets the marker b, K are frames
needed to trigger the estimate. If `D² = O(r)` and `T = O(rk)`, this gives an
`O(r)` bound after `T` heat steps. -/
@[expose] def HeatBound : Prop :=
  ∃ C > 0, ∀ (B : ℝ), ∀ ε > 0, ∃ K : Set (Matrix (Fin 2) (Fin 2) ℝ),
  IsCompact K ∧ (∀ g ∈ K, g.det = 1) ∧
  ∀ B', ∃ k₀, ∀ (S : World), k₀ ≤ S.k → (∃ p : ℕ, S.k = (2^p)^2) →
    ∀ A : S.Pad .unit (Fin 2), A.Passes (ell UpperHalfPlane.I).toLinearMap K S.r B' →
    ∀ F b D, Tether A F D → Tether A b (B*√S.r) →
    ∀ ρ σ, Valid arena ρ F → (∃ L, LipschitzWith L F) → Valid arena σ b → J arena b ≤ B →
    ∀ T : ℕ, d2sq (prox T F) F + T * J arena (prox T F) ≤ ε*S.r + C*(D^2 + T/S.k)

end

/-! ## Numerical lemma for the proof -/

/-- Absolute heat constant `C`. Accuracy `ε` achieved for all heat
scales `(k,r)` with `r` large (in use `r ≈ log k`). Requires Hardy
at height `H` and approximation to `δ√r` on that core.
Trial energy `Jψ ≤ p/k`. Distance squares: `d` moved during heat,
`u,v` to trial (after and before). -/
structure PaysHeat (p fee c C B ε H δ k r : ℝ) : Prop where
  bound (D T : ℝ) (hT : 0 ≤ T) {d u v J Jψ Jb : ℝ}
      (hu : 0 ≤ u)
      (tri : d ≤ 2*(u+v))
      (hardy : v ≤ fee * ((D+δ*√r)^2 + (D+B*√r)^2/H + Jψ + Jb))
      (evi : u + c*T*J ≤ v + c*T*Jψ)
      (cost : Jψ ≤ p/k) (b : Jb ≤ B) (nonneg : 0 ≤ J) :
    d + T*J ≤ ε*r + C*(D^2 + T/k)


variable {p fee c : ℝ}

private lemma chooseHardy (hp : 0 < p) (B : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ H > (2:ℝ), ∃ δ > (0:ℝ), ∃ r₀ : ℝ, ∀ r ≥ r₀, ∀ k ≥ 1, ∀ D : ℝ,
      (D+δ*√r)^2 + (D+B*√r)^2/H + p/k + B ≤ 4*D^2 + e*r := by
  obtain ⟨H,hH,hB⟩ : ∃ H > (2:ℝ), B^2/H ≤ e/8 := by
    obtain ⟨H,hH,hB⟩ := (exists_gt (max 2 (B^2/(e/8)))).imp fun _ => max_lt_iff.mp
    exact ⟨H,hH,(div_le_iff₀ (by linarith)).mpr
      ((div_lt_iff₀' (by positivity)).mp hB).le⟩
  refine ⟨H,hH,√(e/8),by positivity,max 0 ((p+B)/(e/2)),?_⟩
  intro r hr k hk D
  obtain ⟨hr,hpB⟩ := max_le_iff.mp hr
  have Hpos : 0 < H := by linarith only [hH]
  have ht : (D+B*√r)^2/H ≤ 2*(D^2 + e/8*r) := by
    apply (div_le_div_of_nonneg_right add_sq_le Hpos.le).trans
    rw [mul_pow, Real.sq_sqrt hr, mul_div_assoc, add_div, mul_div_right_comm (B^2)]
    gcongr
    exact div_le_self (sq_nonneg _) (by linarith)
  have hδ : (D+√(e/8)*√r)^2 ≤ 2*(D^2 + e/8*r) := by
    apply add_sq_le.trans_eq
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr]
  linarith only [ht,hδ,div_le_self hp.le hk,(div_le_iff₀ (by positivity)).mp hpB]


theorem chooseHeat (hp : 0 < p) (hf : 0 < fee) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ B : ℝ, ∀ ε > (0:ℝ), ∃ H > (2:ℝ), ∃ δ > (0:ℝ), ∃ r₀ : ℝ,
      ∀ (r k : ℝ), r₀ ≤ r → 1 ≤ k → PaysHeat p fee c C B ε H δ k r := by
  let a := max 2 c⁻¹
  have ha : 2 ≤ a := le_max_left ..
  have hac : 1 ≤ a*c := (div_le_iff₀ hc).mp (by rw [one_div]; exact le_max_right ..)
  have apos : 0 < a := by linarith
  let M := (a+2)*fee
  have hM : 0 < M := by unfold M; positivity
  refine ⟨max (4*M) (a*c*p), by positivity, fun B ε hε => ?_⟩
  obtain ⟨H,hH,δ,hδ,r₀,h⟩ := chooseHardy hp B (div_pos hε hM)
  refine ⟨H,hH,δ,hδ,r₀,fun r k hr hk => ⟨?_⟩⟩
  intro D T hT d u v J Jψ Jb hu tri hardy evi cost b nonneg
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hv : v ≤ fee * (4*D^2 + (ε/M)*r) := hardy.trans
    (mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl cost) b).trans
      (h r hr k hk D)) hf.le)
  calc
    d + T*J ≤ a*(u + c*T*J) + 2*v := by
      linarith only [tri,mul_le_mul_of_nonneg_right ha hu,
        mul_le_mul_of_nonneg_right hac (mul_nonneg hT nonneg)]

    _ ≤ a*(v + c*T*Jψ) + 2*v := by gcongr
    _ = (a+2)*v + a*c*T*Jψ := by ring
    _ ≤ (a+2)*(fee * (4*D^2 + (ε/M)*r)) + a*c*T*(p/k) := by gcongr
    _ = ε*r + ((4*M)*D^2 + (a*c*p)*(T/k)) := by
      rw [← mul_assoc]
      change M * _ + _ = _
      rw [mul_add, ← mul_assoc M (ε/M), mul_div_cancel₀ _ hM.ne']
      ring
    _ ≤ _ := by
      rw [mul_add (max _ _)]
      gcongr
      · exact le_max_left ..
      · exact le_max_right ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
