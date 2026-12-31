module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Exists
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardFrob.Frob
public import OAI.NumberTheory.Langlands.AutCore
import OAI.NumberTheory.Langlands.AutCentral
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.GlobalLanglandsGroupLevel
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.Class.LineUnit

/-! Determinant and action of time. -/

public section

namespace OAI.NumberTheory.Langlands

namespace URep.Class

variable {G : Type*} [Group G] [TopologicalSpace G] (x : Class G)

theorem rep_det_eq : x.rep.det = x.det :=
  x.rep_iso.det

theorem det_continuous : Continuous x.det := by
  rw [← rep_det_eq]
  exact x.urep.isContinuous_rep.continuous_det

end URep.Class

namespace GlobalLanglandsGroup.Forward

open _root_.NumberField _root_.Filter URep.Class

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {x : URep.Class (ZF K ι)} {n : ℕ} {π : UCusp F n}

private theorem time_trivial (hx : x.Simple) (hdet : ∀ t, x.det (t, 1) = 1)
    (t : Multiplicative ℝ) : x.ρ (t, 1) = 1 := by
  apply (x.urep.ρ_eq_one_iff_act _).mpr
  change x.rep.ρ (t, 1) = 1
  have hs : x.rep.Simple := hx
  let u := Multiplicative.ofAdd (t.toAdd / x.rep.dim)
  have hu : u ^ x.rep.dim = t := by
    apply Multiplicative.toAdd.injective
    change x.rep.dim • (t.toAdd / x.rep.dim) = _
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.dim_pos.ne')
  have c (g) : Commute (x.rep.ρ (u, 1)) (x.rep.ρ g) :=
    Commute.map (by unfold Commute SemiconjBy; ext <;> simp [mul_comm]) _
  obtain ⟨a, ha⟩ := hs.exists_smul_of_commutes _ c
  have e : LinearMap.det (x.rep.ρ (u, 1)) = 1 :=
    show x.rep.det _ = 1 by rw [rep_det_eq, hdet]
  rw [ha, LinearMap.det_smul, LinearMap.det_id, mul_one] at e
  change a ^ x.rep.dim = 1 at e
  change x.rep.ρ _ = a • 1 at ha
  have ut : (t, 1) = ((u, 1) : ZF K ι) ^ x.rep.dim :=
    Prod.ext hu.symm (one_pow _).symm
  rw [ut, map_pow, ha, smul_pow, e,
    one_smul, one_pow]

variable [HasPicard K]

theorem centered_of_det [Picard K] [NeZero n] (hx : x.Simple)
    (hd : ∀ z, x.det z = π.central (picard K ι z))
    (h : π.Centered) (t : Multiplicative ℝ) :
    x.ρ (t, 1) = 1 := by
  apply time_trivial hx
  intro u
  rw [hd, Picard.split, HeckeChar.coe_apply_sectionTime, π.centered_iff.mp h]
  simp

theorem MatchesX.det [Stabilizers K] [PicardFrob K] [PrimeDistribution K]
    (hx : MatchesX K ι π x)
    (hc : ∀ᶠ v in cofinite,
      (π.satake v).prod = π.central.localComponent v (uniformizer _)) (z) :
    x.det z = π.central (picard K ι z) := by
  let D : ZF K ι →ₜ* ℂ := ⟨x.det, x.det_continuous⟩
  have hd (z) : ‖D z‖ = 1 := x.norm_det z
  have e : line D hd = lineUnit (π.central.comp (picard K ι)) (fun _ ↦ π.central_unitary _) := by
    apply urep_eq_of_frobs
    apply degreeOne_le_cofinite
    filter_upwards [hx, hc, PicardFrob.eventually (K := K) ι π.central]
      with v hv hcv hp f hf
    erw [char_line, char_lineUnit]
    change x.det f = π.central (picard K ι f)
    rw [← prod_roots, hv f hf, hcv, hp f hf]
  change D z = _
  erw [← char_line D hd, e, char_lineUnit]
  rfl

end GlobalLanglandsGroup.Forward
end OAI.NumberTheory.Langlands
