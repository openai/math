module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Grid.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.AAn

/-! Two inputs from CM theory: coefficients by primary sums, lattice. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Source

open Grid Prim _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open Complex (I)
open scoped West

private noncomputable def push (p : ℤ × ℤ) : Gauss ℤ := ⟨p.1, 2*p.2⟩

private theorem push_size (p : ℤ × ℤ) : gNorm (push p) = size p := by
  rw [← Int.ofNat_inj, gNorm_ref, cast_size]
  dsimp [push]
  ring

private theorem push_main (p : ℤ × ℤ) (h : hue p = 1) : IsMain (push p) := by
  rw [isMain_ref]
  unfold hue at h
  refine ⟨⟨(p.1 + 2*p.2 - 1)/4, (2*p.2 - p.1 + 1)/4⟩, ?_⟩
  ext <;> simp [push,gF] <;> omega

private theorem unpush (a : Gauss ℤ) (h : IsMain a) :
    ∃ p, hue p = 1 ∧ push p = a := by
  obtain ⟨z,h⟩ := to_F h
  rw [QuadraticAlgebra.ext_iff] at h
  simp [gF] at h
  refine ⟨(a.re, z.re+z.im), ?_, ?_⟩
  · dsimp [hue]
    omega
  · ext <;> dsimp [push]
    omega

private def spread (n : ℕ) :
    {p // hue p = 1 ∧ size p = n} ≃ {a // IsMain a ∧ gNorm a = n} := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨_, push_main _ p.prop.1, (push_size _).trans p.prop.2⟩)
    ⟨?_, ?_⟩
  · intro p q e
    replace e : push p = push q := congrArg Subtype.val e
    simpa [QuadraticAlgebra.ext_iff, push, Subtype.ext_iff, Prod.ext_iff] using e
  · rintro ⟨a,h,h'⟩
    obtain ⟨p,hp,rfl⟩ := unpush _ h
    exact ⟨⟨p,hp,(push_size _).symm.trans h'⟩, rfl⟩

theorem coefficients : Primary (E 1) := by
  intro n
  have h := (spread n).hasSum_iff.mpr (an_gauss n)
  have h' : HasSum (fun p : {p // hue p = 1 ∧ size p = n} ↦ (p.val.1 : ℝ)) (refE.an n : ℝ) := by
    have := Complex.hasSum_re h
    rw [Complex.intCast_re] at this
    refine this.congr_fun (fun p => ?_)
    change _ = (gArch (push p.val)).re
    simp [push,gArch_apply]
  simpa using Complex.hasSum_ofReal.mpr h'

theorem kernel (v : (E 1).LieOver ℂ) :
    (E 1).expOver ℂ v = 0 ↔
    ∃ a b : ℤ, dtOver (W 1) ℂ v = (((E 1).period / 2 : ℝ):ℂ) * (a + b * I) := by
  have h := wave_eq_zero (dtOver (W 1) ℂ v / Omega)
  rw [wave_def, flatExp_def, mul_div_cancel₀ _ Omega_ne, LinearEquiv.symm_apply_apply] at h
  rw [h, half_period]
  simp only [gArch_apply, West.gRoot_ref, eq_div_iff Omega_ne]
  exact ⟨fun ⟨z,hz⟩ => ⟨z.re,z.im,by rw [← hz,mul_comm]⟩,
    fun ⟨a,b,e⟩ => ⟨⟨a,b⟩,by rw [e,mul_comm]⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Source
